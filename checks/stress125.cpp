// Run the proof as an algorithm on many configurations of K(9,4).
//
// For 126 pebbles, the strategies of Sections 3-11 should reach the root.
// Every move is executed on the actual Kneser graph. move() stops the program if two
// vertices are not disjoint or if a pebble is missing, so each success is a real solution.
// We sample some of the free choices. The backup index j is deterministic.
// An unsuccessful trial need not be unsolvable. This is a sample, not a proof.
// The fourth argument sets an exact count of distinct piles, or -1 for mixed cases.
//
// Build: c++ -O3 -std=c++17 stress125.cpp -o stress
// Run: ./stress 125 TRIALS SEED INITIAL_PILES FINAL_FILLED
// INITIAL_PILES: 0 to 6, or -1 for mixed. FINAL_FILLED: 0 to 5 or -1 for unchanged.
// Rebalancing may change the pile count. This strategy is incomplete at 125.
#include <algorithm>
#include <array>
#include <bitset>
#include <charconv>
#include <cstring>
#include <numeric>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <utility>
#include <vector>
using namespace std;

mt19937_64 rng;
int pick(int n) { return int(rng() % n); }
// Fixed order of random draws across standard library implementations.
template<class T> void reorder(vector<T>& items) {
    for (int n = int(items.size()); n > 1; --n)
        swap(items[n-1], items[pick(n)]);
}
void fail(const char* text) { printf("ERROR: %s\n", text); exit(1); }

// ---- The graph. Labels are 9-bit masks. Bits 0-3 form the root R, bits 4-8 form U. ----
const int ROOT = 0;
vector<int> label;                       // vertex -> mask
int S[5], B[5][4], C[5][5][4], D[5][5][4][4];
vector<int> outer;                       // the 60 vertices of layer four
int find(int mask) { return int(std::find(label.begin(), label.end(), mask) - label.begin()); }
void build() {
    label.push_back(15);
    for (int m = 0; m < 512; m++) if (bitset<9>(m).count() == 4 && m != 15) label.push_back(m);
    const int U = 31 << 4;
    for (int e = 0; e < 5; e++) {
        int ue = 16 << e;
        S[e] = find(U ^ ue);
        for (int i = 0; i < 4; i++) B[e][i] = find((15 ^ (1 << i)) | ue);
        for (int f = 0; f < 5; f++) if (f != e) for (int i = 0; i < 4; i++) {
            int uf = 16 << f;
            C[e][f][i] = find((U ^ ue ^ uf) | (1 << i));
            for (int j = 0; j < 4; j++) if (j != i) D[e][f][i][j] = find((15 ^ (1 << i) ^ (1 << j)) | ue | uf);
        }
    }
    for (int v = 1; v < 126; v++) if (bitset<9>(label[v] & 15).count() == 2) outer.push_back(v);
}

using Loads = array<int, 126>;
void move(Loads& p, int from, int to, int times = 1) {
    if (from < 0 || from >= 126 || to < 0 || to >= 126 || times < 0) fail("invalid move");
    if (label[from] & label[to]) fail("the two labels are not disjoint");
    if (p[from] < 2 * times) fail("not enough pebbles for this move");
    p[from] -= 2 * times;
    p[to] += times;
}

// A donor with pairs that can go to x or to y.
struct Donor { int from, x, y, pairs; };

// Section 5. Send everything except one reserved pair per forest edge at random.
// Then use the reserved pairs to make every nonroot vertex of each tree even.
void force_even(Loads& p, vector<Donor> donors) {
    reorder(donors);
    vector<int> parent(126);
    for (int v = 0; v < 126; v++) parent[v] = v;
    auto top = [&](int v) { while (parent[v] != v) v = parent[v]; return v; };
    vector<Donor> tree;
    for (auto& d : donors) {
        int a = top(d.x), b = top(d.y), extra = d.pairs;
        if (a != b) { parent[a] = b; tree.push_back(d); extra--; }
        while (extra-- > 0) move(p, d.from, pick(2) ? d.x : d.y);
    }
    while (!tree.empty()) {              // peel leaves of the forest
        for (size_t t = 0; t < tree.size(); t++) {
            int degree_x = 0, degree_y = 0;
            for (auto& d : tree) {
                degree_x += d.x == tree[t].x || d.y == tree[t].x;
                degree_y += d.x == tree[t].y || d.y == tree[t].y;
            }
            if (degree_x > 1 && degree_y > 1) continue;
            int leaf = degree_x == 1 ? tree[t].x : tree[t].y, other = leaf == tree[t].x ? tree[t].y : tree[t].x;
            move(p, tree[t].from, p[leaf] % 2 ? leaf : other);
            if (p[leaf] % 2) fail("forest parity");
            tree.erase(tree.begin() + t);
            break;
        }
    }
}

bool push_inner(Loads p, int e) {        // C -> B -> S -> R inside branch e
    for (int f = 0; f < 5; f++) if (f != e) for (int i = 0; i < 4; i++) move(p, C[e][f][i], B[e][i], p[C[e][f][i]] / 2);
    for (int i = 0; i < 4; i++) move(p, B[e][i], S[e], p[B[e][i]] / 2);
    move(p, S[e], ROOT, p[S[e]] / 2);
    return p[ROOT] > 0;
}

// Sections 5 and 6 for one branch, after the leaf moves.
bool push_parents(Loads p, int e) {
    vector<Donor> donors;
    for (int f = 0; f < 5; f++) if (f != e) for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) {
        int v = D[e][f][i][j];
        if (p[v] > 1) donors.push_back({v, C[e][f][i], C[e][f][j], p[v] / 2});
    }
    for (int f = 0; f < 5; f++) if (f != e) for (int i = 0; i < 4; i++) {   // eight pairs at one C
        int c = C[e][f][i], pairs = 0;
        for (auto& d : donors) if (d.x == c || d.y == c) pairs += d.pairs;
        if (pairs >= 8) {
            for (auto& d : donors) if (d.x == c || d.y == c) move(p, d.from, c, d.pairs);
            return push_inner(p, e);
        }
    }
    if (donors.empty()) return push_inner(p, e);
    reorder(donors);
    auto big = max_element(donors.begin(), donors.end(), [](const Donor& a, const Donor& b) { return a.pairs < b.pairs; });
    if (big->pairs < 2) { force_even(p, donors); return push_inner(p, e); }
    Donor held = *big;                   // set aside two pairs, decide their common target last
    big->pairs -= 2;
    if (big->pairs == 0) donors.erase(big);
    force_even(p, donors);
    Loads q = p;
    move(p, held.from, held.x, 2);
    move(q, held.from, held.y, 2);
    return push_inner(p, e) || push_inner(q, e);
}

// Sections 7 to 9: the leaf moves of branch e.
bool branch(Loads p, int e, bool two_full_piles, bool single_pile) {
    vector<Donor> donors;
    for (int v : outer) if (!(label[v] >> (4 + e) & 1) && p[v] > 1) {
        vector<int> to;
        for (int w : outer) if (!(label[v] & label[w]) && (label[w] >> (4 + e) & 1)) to.push_back(w);
        if (to.size() != 2) fail("a leaf must have two parents");
        donors.push_back({v, to[0], to[1], p[v] / 2});
    }
    if (two_full_piles && donors.size() == 2) {                      // Section 8 with z = 0
        for (int t = 0; t < 2; t++) {
            Donor a = donors[t], b = donors[1 - t];
            if (a.x == b.x || a.x == b.y) swap(a.x, a.y);            // now a.x is exclusive
            if (a.pairs % 2) move(p, a.from, a.x, a.pairs);
            else { move(p, a.from, a.x); move(p, a.from, a.y, a.pairs - 1); }
        }
    } else if (single_pile && donors.size() == 1 && donors[0].pairs >= 2) {         // Section 9
        Donor d = donors[0];
        if (d.pairs >= 4) { int k = 2 + pick(d.pairs - 3); move(p, d.from, d.x, k); move(p, d.from, d.y, d.pairs - k); }
        else if (p[d.x] && p[d.y]) { move(p, d.from, d.x); move(p, d.from, d.y, d.pairs - 1); }
        else move(p, d.from, p[d.x] ? d.x : d.y, d.pairs);
    } else force_even(p, donors);
    return push_parents(p, e);
}

// Sections 10 and 11. No vertex of layer four holds a pair here.
bool inner(Loads p) {
    int offer[5][4], active[5];
    for (int e = 0; e < 5; e++) {
        active[e] = -1;
        int at_s = p[S[e]];
        for (int i = 0; i < 4; i++) {
            offer[e][i] = p[B[e][i]];
            for (int f = 0; f < 5; f++) if (f != e) offer[e][i] += p[C[e][f][i]] / 2;
            at_s += offer[e][i] / 2;
            if (offer[e][i] >= 2) active[e] = i;
        }
        if (at_s >= 2) return push_inner(p, e);
    }
    for (int e = 0; e < 5; e++) for (int f = 0; f < 5; f++) {
        if (e == f || active[f] < 0 || (active[e] < 0 && !p[S[e]])) continue;
        bool clean = true;
        int even = 0;
        for (int i = 0; i < 4; i++) {
            clean &= p[C[e][f][i]] % 2 == 1;
            even += offer[e][i] % 2 == 0;
            for (int j = i + 1; j < 4; j++) clean &= p[D[e][f][i][j]] > 0;
        }
        int k = active[f], i = active[e];
        bool shared = i == k && p[C[e][f][k]] >= 2;
        if (!clean || even > 1 || (shared && offer[e][i] < 3)) continue;
        int j = 0;
        while (j < 4 && (j == k || j == i || offer[e][j] != 1)) j++;
        if (j == 4) fail("no backup index, contrary to Section 11");
        Loads q = p;
        auto supply = [&](int row, int index, int goal, int keep) {
            for (int g = 0; g < 5; g++) if (g != row) {
                bool own = (row == e && g == f) || (row == f && g == e);
                while (q[B[row][index]] < goal && q[C[row][g][index]] >= 2 + (own ? keep : 0)) move(q, C[row][g][index], B[row][index]);
            }
            if (q[B[row][index]] < goal) fail("an offer was not available, contrary to Section 11");
        };
        if (i >= 0) supply(e, i, 2, shared ? 3 : 1);
        supply(e, j, 1, 1);
        if (!shared) { supply(f, k, 2, 1); move(q, B[f][k], C[e][f][k]); }
        move(q, C[e][f][k], D[e][f][k][j]);
        move(q, D[e][f][k][j], C[e][f][j]);
        move(q, C[e][f][j], B[e][j]);
        move(q, B[e][j], S[e]);
        if (i >= 0) move(q, B[e][i], S[e]);
        move(q, S[e], ROOT);
        return true;
    }
    return false;
}

bool solve(const Loads& p) {
    vector<int> piles;
    int zeros_and_evens = 0;
    for (int v : outer) { if (p[v] > 1) piles.push_back(v); zeros_and_evens += p[v] % 2 == 0; }
    bool two_full = piles.size() == 2 && zeros_and_evens == 0;
    for (int e = 0; e < 5; e++) if (branch(p, e, two_full, piles.size() == 1)) return true;
    if (piles.size() > 1 || (piles.size() == 1 && p[piles[0]] > 3)) return false;
    Loads q = p;
    if (!piles.empty()) {
        vector<int> to;
        for (int v = 1; v < 126; v++) if (!(label[v] & label[piles[0]]) && bitset<9>(label[v] & 15).count() == 1) to.push_back(v);
        if (to.size() != 2) fail("wrong number of third-layer neighbours");
        move(q, piles[0], to[pick(int(to.size()))]);
    }
    return inner(q);
}

// Configurations close to one pebble per vertex, where the inequalities are tight.
Loads configuration(int n, int piles) {
    Loads p; p.fill(1); p[ROOT] = 0;
    bool mixed = piles < 0;
    for (int e = 0; e < 5; e++) p[S[e]] = mixed ? pick(2) : pick(8) == 0;
    for (int t = pick(3) ? 0 : pick(5); t > 0; t--) p[outer[pick(60)]] = 0;
    for (int t = 0; t < piles; t++) {
        int v;
        do { v = outer[pick(60)]; } while (p[v] > 1);
        p[v] = 2 + pick(pick(3) ? 5 : 14);
    }
    vector<int> target;
    for (int e = 0; e < 5; e++) for (int i = 0; i < 4; i++) {
        target.push_back(B[e][i]);
        for (int f = e + 1; f < 5; f++) target.push_back(C[e][f][i]);
    }
    if (mixed) for (int v : outer) target.push_back(v);
    for (int t = pick(mixed ? 60 : pick(3) ? 8 : 40); t > 0; t--) {
        int u = target[pick(int(target.size()))], w = target[pick(int(target.size()))];
        int k = p[u] > 1 && pick(2) ? 2 : min(1, p[u]);
        p[u] -= k; p[w] += k;
    }
    int total = 0, singles = 0;
    for (int x : p) { total += x; singles += (x == 1); }
    // Preserve all pile locations. Rare high-load samples can exhaust the
    // singletons. Trim the largest remaining pile in that case.
    while (total > n) {
        if (singles) {
            int v = 1 + pick(125);
            if (p[v] != 1) continue;
            p[v] = 0;
            --singles;
        } else {
            auto largest = max_element(p.begin(), p.end());
            if (*largest < 3) fail("cannot trim piles");
            --*largest;
        }
        --total;
    }
    while (total < n) { int k = n - total > 1 && pick(2) ? 2 : 1; p[target[pick(int(target.size()))]] += k; total += k; }
    if (accumulate(p.begin(), p.end(), 0) != n || p[ROOT] != 0) fail("wrong total or root");
    if (!mixed && count_if(outer.begin(), outer.end(), [&](int v) { return p[v] >= 2; }) != piles)
        fail("wrong pile count");
    return p;
}

template<class T> T read_number(const char* arg) {
    T value = 0;
    const char* end = arg + strlen(arg);
    auto result = from_chars(arg, end, value);
    if (result.ec != errc{} || result.ptr != end) fail("invalid numeric argument");
    return value;
}

int main(int argc,char**argv){
  if (argc != 6) return 2;
  int n=atoi(argv[1]); long tests=atol(argv[2]); rng.seed(atol(argv[3])); int piles=atoi(argv[4]); int amode=atoi(argv[5]);
  if(n != 125 || tests < 1 || piles < -1 || piles > 6 || amode < -1 || amode > 5)
    fail("invalid parameters");
  build(); long frozen=0,other=0;
  for(long t=0;t<tests;t++){
    Loads p=configuration(n,piles);
    // Adjust S. Add on B/C or subtract from any occupied non-S vertex.
    if(amode>=0){ vector<int> tg; for(int e=0;e<5;e++)for(int i=0;i<4;i++){tg.push_back(B[e][i]);for(int f=e+1;f<5;f++)tg.push_back(C[e][f][i]);}
      int perm[5]={0,1,2,3,4}; for(int x=4;x>0;x--) swap(perm[x],perm[pick(x+1)]);
      for(int q=0;q<5;q++){int v=S[perm[q]],w=q<amode; while(p[v]>w){p[v]--;p[tg[pick(tg.size())]]++;}
        if(p[v]<w){ int u; int g=0; do{u=1+pick(125);g++;}while((p[u]==0||__builtin_popcount(label[u]&15)==0) && g<10000); if(g>=10000)fail("insufficient compensation"); p[u]--;p[v]++; } } }
    if (accumulate(p.begin(),p.end(),0)!=125) fail("wrong mass");
    if (amode>=0 && accumulate(begin(S),end(S),0,[&](int a, int v){return a+p[v];})!=amode) fail("wrong neighbour count");
    if(!solve(p)){ bool all1=true; for(int v=1;v<126;v++) all1&=p[v]==1; if(all1)frozen++; else { other++; if(other<=20){printf("X"); for(int v=0;v<126;v++)printf(" %d",p[v]); puts("");} } }
  }
  printf("n=%d piles=%d a=%d: %ld tests, frozen %ld, other unresolved %ld\n",n,piles,amode,tests,frozen,other);
}
