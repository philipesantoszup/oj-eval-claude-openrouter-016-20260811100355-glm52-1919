#include <bits/stdc++.h>
using namespace std;

/* Disk-paged B+ tree key-value store.
   Key = (index[64 zero-padded], value:int). Ordered by index then value.
   Supports insert / delete / find (find returns all values for an index,
   ascending). Tree pages persist in "bptree.db" across runs. */

static const int LEAF_MAX = 60;
static const int LEAF_MIN = 30;
static const int INTERNAL_MAX = 56;
static const int INTERNAL_MIN = 28;
static const int MAXPAGES = 12000;

struct Key { char idx[64]; int value; };

struct Page {
    int type;     // 1 leaf, 2 internal, 0 free
    int count;    // leaf: #keys ; internal: #keys (children = count+1)
    int next;     // leaf: next leaf id ; free: free-list link
    Key keys[60];
    int children[57];
};

static Page* pages;
static int pageCount = 0;
static int freeHead = -1;
static int root = -1;

static inline bool keyLess(const Key& a, const Key& b) {
    int c = memcmp(a.idx, b.idx, 64);
    if (c) return c < 0;
    return a.value < b.value;
}
static inline bool keyEq(const Key& a, const Key& b) {
    return memcmp(a.idx, b.idx, 64) == 0 && a.value == b.value;
}

static int allocPage() {
    int p;
    if (freeHead != -1) { p = freeHead; freeHead = pages[p].next; }
    else { p = pageCount++; }
    memset(&pages[p], 0, sizeof(Page));
    return p;
}
static void freePage(int p) {
    pages[p].type = 0;
    pages[p].next = freeHead;
    freeHead = p;
}

static int leafLowerBound(const Page& L, const Key& K) {
    int lo = 0, hi = L.count;
    while (lo < hi) { int mid = (lo+hi)>>1; if (keyLess(L.keys[mid], K)) lo = mid+1; else hi = mid; }
    return lo;
}
static int internalChild(const Page& I, const Key& K) {
    // count of keys <= K  -> child index
    int lo = 0, hi = I.count;
    while (lo < hi) { int mid=(lo+hi)>>1; if (!keyLess(K, I.keys[mid])) lo = mid+1; else hi = mid; }
    return lo;
}

struct Split { bool split; Key key; int newPage; };

static Split insertRec(int pid, const Key& K) {
    Page& P = pages[pid];
    if (P.type == 1) {
        int pos = leafLowerBound(P, K);
        if (pos < P.count && keyEq(P.keys[pos], K)) return {false,{},0}; // duplicate (idx,value): skip
        if (P.count < LEAF_MAX) {
            for (int i = P.count; i > pos; i--) P.keys[i] = P.keys[i-1];
            P.keys[pos] = K; P.count++;
            return {false,{},0};
        }
        Key tmp[61];
        for (int i = 0; i < pos; i++) tmp[i] = P.keys[i];
        tmp[pos] = K;
        for (int i = pos; i < LEAF_MAX; i++) tmp[i+1] = P.keys[i];
        int leftCount = (LEAF_MAX+1+1)/2;   // 31
        int rightCount = (LEAF_MAX+1) - leftCount; // 30
        for (int i = 0; i < leftCount; i++) P.keys[i] = tmp[i];
        P.count = leftCount;
        int r = allocPage();
        pages[r].type = 1;
        for (int i = 0; i < rightCount; i++) pages[r].keys[i] = tmp[leftCount+i];
        pages[r].count = rightCount;
        pages[r].next = P.next;
        P.next = r;
        return {true, pages[r].keys[0], r};
    } else {
        int pos = internalChild(P, K);
        int child = P.children[pos];
        Split s = insertRec(child, K);
        if (!s.split) return {false,{},0};
        if (P.count < INTERNAL_MAX) {
            for (int i = P.count; i > pos; i--) { P.keys[i] = P.keys[i-1]; P.children[i+1] = P.children[i]; }
            P.keys[pos] = s.key; P.children[pos+1] = s.newPage; P.count++;
            return {false,{},0};
        }
        Key tkeys[57]; int tchild[58];
        for (int i = 0; i < pos; i++) { tkeys[i] = P.keys[i]; tchild[i] = P.children[i]; }
        tchild[pos] = P.children[pos];
        tkeys[pos] = s.key; tchild[pos+1] = s.newPage;
        for (int i = pos; i < INTERNAL_MAX; i++) { tkeys[i+1] = P.keys[i]; tchild[i+2] = P.children[i+1]; }
        int mid = 28;
        Key upKey = tkeys[mid];
        for (int i = 0; i < mid; i++) { P.keys[i] = tkeys[i]; P.children[i] = tchild[i]; }
        P.children[mid] = tchild[mid];
        P.count = mid;
        int r = allocPage();
        pages[r].type = 2;
        int rc = INTERNAL_MAX - mid; // 28
        for (int i = 0; i < rc; i++) { pages[r].keys[i] = tkeys[mid+1+i]; pages[r].children[i] = tchild[mid+1+i]; }
        pages[r].children[rc] = tchild[57];
        pages[r].count = rc;
        return {true, upKey, r};
    }
}

static void insertKey(const Key& K) {
    Split s = insertRec(root, K);
    if (s.split) {
        int nr = allocPage();
        pages[nr].type = 2;
        pages[nr].count = 1;
        pages[nr].keys[0] = s.key;
        pages[nr].children[0] = root;
        pages[nr].children[1] = s.newPage;
        root = nr;
    }
}

static bool fixUnderflow(int parent, int pos);

static bool deleteRec(int pid, const Key& K) {
    Page& P = pages[pid];
    if (P.type == 1) {
        int pos = leafLowerBound(P, K);
        if (pos < P.count && keyEq(P.keys[pos], K)) {
            for (int i = pos; i < P.count-1; i++) P.keys[i] = P.keys[i+1];
            P.count--;
            return P.count < LEAF_MIN;
        }
        return false; // not present
    } else {
        int pos = internalChild(P, K);
        int child = P.children[pos];
        bool under = deleteRec(child, K);
        if (!under) return false;
        return fixUnderflow(pid, pos);
    }
}

static bool fixUnderflow(int parent, int pos) {
    Page& P = pages[parent];
    int child = P.children[pos];
    if (pages[child].type == 1) {
        // leaf child underflow
        if (pos > 0) {
            int left = P.children[pos-1];
            if (pages[left].count > LEAF_MIN) {
                Page& L = pages[left]; Page& C = pages[child];
                for (int i = C.count; i > 0; i--) C.keys[i] = C.keys[i-1];
                C.keys[0] = L.keys[L.count-1];
                C.count++; L.count--;
                P.keys[pos-1] = C.keys[0];
                return P.count < INTERNAL_MIN;
            }
        }
        if (pos < P.count) {
            int right = P.children[pos+1];
            if (pages[right].count > LEAF_MIN) {
                Page& C = pages[child]; Page& R = pages[right];
                C.keys[C.count++] = R.keys[0];
                for (int i = 0; i < R.count-1; i++) R.keys[i] = R.keys[i+1];
                R.count--;
                P.keys[pos] = R.keys[0];
                return P.count < INTERNAL_MIN;
            }
        }
        if (pos > 0) {
            int left = P.children[pos-1];
            Page& L = pages[left]; Page& C = pages[child];
            for (int i = 0; i < C.count; i++) L.keys[L.count++] = C.keys[i];
            L.next = C.next;
            for (int i = pos-1; i < P.count-1; i++) P.keys[i] = P.keys[i+1];
            for (int i = pos; i < P.count; i++) P.children[i] = P.children[i+1];
            P.count--;
            freePage(child);
            return P.count < INTERNAL_MIN;
        } else {
            int right = P.children[pos+1];
            Page& C = pages[child]; Page& R = pages[right];
            for (int i = 0; i < R.count; i++) C.keys[C.count++] = R.keys[i];
            C.next = R.next;
            for (int i = pos; i < P.count-1; i++) P.keys[i] = P.keys[i+1];
            for (int i = pos+1; i < P.count; i++) P.children[i] = P.children[i+1];
            P.count--;
            freePage(right);
            return P.count < INTERNAL_MIN;
        }
    } else {
        // internal child underflow
        if (pos > 0) {
            int left = P.children[pos-1];
            if (pages[left].count > INTERNAL_MIN) {
                Page& L = pages[left]; Page& C = pages[child];
                for (int i = C.count; i > 0; i--) C.keys[i] = C.keys[i-1];
                for (int i = C.count+1; i > 0; i--) C.children[i] = C.children[i-1];
                C.keys[0] = P.keys[pos-1];
                C.children[0] = L.children[L.count];
                P.keys[pos-1] = L.keys[L.count-1];
                L.count--; C.count++;
                return P.count < INTERNAL_MIN;
            }
        }
        if (pos < P.count) {
            int right = P.children[pos+1];
            if (pages[right].count > INTERNAL_MIN) {
                Page& C = pages[child]; Page& R = pages[right];
                C.keys[C.count] = P.keys[pos];
                C.children[C.count+1] = R.children[0];
                C.count++;
                P.keys[pos] = R.keys[0];
                for (int i = 0; i < R.count-1; i++) R.keys[i] = R.keys[i+1];
                for (int i = 0; i < R.count; i++) R.children[i] = R.children[i+1];
                R.count--;
                return P.count < INTERNAL_MIN;
            }
        }
        if (pos > 0) {
            int left = P.children[pos-1];
            Page& L = pages[left]; Page& C = pages[child];
            int lk = L.count;
            L.keys[lk] = P.keys[pos-1];
            for (int i = 0; i < C.count; i++) L.keys[lk+1+i] = C.keys[i];
            for (int i = 0; i <= C.count; i++) L.children[lk+1+i] = C.children[i];
            L.count = lk + 1 + C.count;
            for (int i = pos-1; i < P.count-1; i++) P.keys[i] = P.keys[i+1];
            for (int i = pos; i < P.count; i++) P.children[i] = P.children[i+1];
            P.count--;
            freePage(child);
            return P.count < INTERNAL_MIN;
        } else {
            int right = P.children[pos+1];
            Page& C = pages[child]; Page& R = pages[right];
            int ck = C.count;
            C.keys[ck] = P.keys[pos];
            for (int i = 0; i < R.count; i++) C.keys[ck+1+i] = R.keys[i];
            for (int i = 0; i <= R.count; i++) C.children[ck+1+i] = R.children[i];
            C.count = ck + 1 + R.count;
            for (int i = pos; i < P.count-1; i++) P.keys[i] = P.keys[i+1];
            for (int i = pos+1; i < P.count; i++) P.children[i] = P.children[i+1];
            P.count--;
            freePage(right);
            return P.count < INTERNAL_MIN;
        }
    }
}

static void deleteKey(const Key& K) {
    deleteRec(root, K);
    if (pages[root].type == 2 && pages[root].count == 0) {
        int nr = pages[root].children[0];
        freePage(root);
        root = nr;
    }
}

/* ---------- output ---------- */
static char obuf[1<<20];
static int opos = 0;
static inline void oc(char c){ obuf[opos++]=c; if(opos==(1<<20)){ fwrite(obuf,1,opos,stdout); opos=0; } }
static inline void oint(int v){
    if(v<0){ oc('-'); v=-v; }
    if(v==0){ oc('0'); return; }
    char tmp[12]; int t=0;
    while(v){ tmp[t++]=(char)('0'+v%10); v/=10; }
    while(t) oc(tmp[--t]);
}
static inline void ostr(const char* s){ while(*s) oc(*s++); }
static inline void oflush(){ if(opos){ fwrite(obuf,1,opos,stdout); opos=0; } }

/* ---------- input ---------- */
static char sbuf[1<<20];
static inline bool isWS(int c){ return c==' '||c=='\n'||c=='\r'||c=='\t'||c==EOF; }
static inline void readToken(char* out, int maxLen){
    int c = getchar_unlocked();
    while (c != EOF && isWS(c)) c = getchar_unlocked();
    int len = 0;
    while (c != EOF && !isWS(c)) { if (len < maxLen) out[len++] = (char)c; c = getchar_unlocked(); }
    for (int i = len; i < maxLen; i++) out[i] = 0;
}
static inline int readInt(){
    int c = getchar_unlocked(); bool neg=false;
    while (c != EOF && isWS(c)) c = getchar_unlocked();
    if (c=='-'){ neg=true; c=getchar_unlocked(); }
    int v=0;
    while (c!=EOF && !isWS(c)){ if(c>='0'&&c<='9') v=v*10+(c-'0'); c=getchar_unlocked(); }
    return neg?-v:v;
}

static void findIdx(const char* target){
    Key K; memcpy(K.idx, target, 64); K.value = INT_MIN;
    int pid = root;
    while (pages[pid].type == 2) {
        int pos = internalChild(pages[pid], K);
        pid = pages[pid].children[pos];
    }
    bool any = false; bool first = true;
    while (pid != -1) {
        Page& L = pages[pid];
        for (int i = 0; i < L.count; i++) {
            int c = memcmp(L.keys[i].idx, target, 64);
            if (c == 0) {
                any = true;
                if (!first) oc(' ');
                oint(L.keys[i].value);
                first = false;
            } else if (c > 0) {
                goto done;
            }
        }
        pid = L.next;
    }
    done:
    if (!any) ostr("null");
    oc('\n');
}

static const char* DBFILE = "bptree.db";

int main(){
    setvbuf(stdin, sbuf, _IOFBF, sizeof sbuf);
    pages = new Page[MAXPAGES];
    FILE* f = fopen(DBFILE, "rb");
    if (f) {
        int meta[3];
        if (fread(meta, sizeof(int), 3, f) == 3) {
            root = meta[0]; pageCount = meta[1]; freeHead = meta[2];
            if (pageCount > 0) fread(pages, sizeof(Page), pageCount, f);
        }
        fclose(f);
    }
    if (root == -1) {
        root = allocPage();
        pages[root].type = 1; pages[root].count = 0; pages[root].next = -1;
    }
    int n = readInt();
    char cmd[8]; char idx[64];
    for (int i = 0; i < n; i++) {
        readToken(cmd, 8);
        readToken(idx, 64);
        if (cmd[0]=='i' || cmd[0]=='d') {
            int v = readInt();
            Key K; memcpy(K.idx, idx, 64); K.value = v;
            if (cmd[0]=='i') insertKey(K); else deleteKey(K);
        } else {
            findIdx(idx);
        }
    }
    oflush();
    FILE* g = fopen(DBFILE, "wb");
    if (g) {
        int meta[3] = {root, pageCount, freeHead};
        fwrite(meta, sizeof(int), 3, g);
        fwrite(pages, sizeof(Page), pageCount, g);
        fclose(g);
    }
    return 0;
}
