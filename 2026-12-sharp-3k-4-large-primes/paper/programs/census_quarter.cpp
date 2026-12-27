// Exhaustive census of exceptional trios on the circle R/4Z with endpoints on the grid (1/g)Z.
//
// Model.  Put K = 4g.  A body of measure one with endpoints in (1/g)Z is a union of g of the K unit
// cells [i,i+1] of R/KZ; it is stored as a K-bit word S.  Then
//   A+B has cell set S_A + S_B + {0,1};   C = -cl(circle minus (A+B)) has cells -i-1, i not in S_{A+B};
//   hX has cell set {h i + j : i in S_X, 0 <= j < h};   components = cyclic runs of cells.
// The census runs over all pairs (A,B) of bodies of measure one with mu(A+B) = 3 (so C has measure one).
// An exception is a trio for which no h >= 1 puts hA, hB, hC in closed arcs of length <= 2.  As a
// component has length >= 1/g, only h <= 2g need be tested.
//
// Counting.  Exceptions are counted as classes of unordered trios {A,B,C}: translations of each set
// and a common reflection are divided out.  (Raw counts of pairs depend on the normalization chosen.)
//
// Usage:  census_quarter all g        every pair of bodies, any number of components   (g <= 8)
//         census_quarter g m n        pairs with m and n components, m <= n            (g <= 16)
// Integer arithmetic only.   g++ -O3 -march=native -fopenmp -o census_quarter census_quarter.cpp
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <vector>
typedef uint64_t u64;
static int g, K; static u64 FULL;
static inline u64 rot(u64 x, int r) { r %= K; if (r < 0) r += K; return r ? ((x << r) | (x >> (K - r))) & FULL : x; }
static int runs(u64 x) { return x == FULL ? 1 : __builtin_popcountll(x & ~rot(x, 1)); }
static u64 refl(u64 x) { u64 y = 0; for (int i = 0; i < K; i++) if (x >> i & 1) y |= 1ULL << (K - 1 - i); return y; }
static u64 canon(u64 x) { u64 b = x; for (int r = 1; r < K; r++) b = std::min(b, rot(x, r)); return b; }  // up to translation
static bool periodic(u64 x) { for (int r = 1; r < K; r++) if (rot(x, r) == x) return true; return false; }
static int hull(u64 x) {   // length of the shortest closed arc containing the body
  if (x == FULL) return K;
  int best = 0, cur = 0;
  for (int i = 0; i < 2 * K; i++) if (x >> (i % K) & 1) cur = 0; else best = std::max(best, ++cur);
  return K - best;
}
static u64 mult(u64 x, int h) { u64 y = 0; for (int i = 0; i < K; i++) if (x >> i & 1) for (int j = 0; j < h; j++) y |= 1ULL << ((h * i + j) % K); return y; }
static bool solved(u64 a, u64 b, u64 c) {
  for (int h = 1; h <= 2 * g; h++)
    if (hull(mult(a, h)) <= 2 * g && hull(mult(b, h)) <= 2 * g && hull(mult(c, h)) <= 2 * g) return true;
  return false;
}
static void words(int m, std::vector<u64> &out) {   // bodies of measure one, m runs (m = 0: any), up to translation
  std::set<u64> seen;
  if (!m) {
    for (u64 s = (1ULL << (g - 1)) - 1; s < (1ULL << (K - 1)); ) {   // cell 0 occupied
      seen.insert(canon((s << 1) | 1));
      u64 c = s & -s, r = s + c; s = (((r ^ s) >> 2) / c) | r;
    }
  } else {
    std::vector<int> w(m), e(m);
    auto rec = [&](auto &&self, int i, int rw, int rg) -> void {
      if (i == m) { if (rw || rg) return; u64 x = 0; int p = 0; for (int k = 0; k < m; k++) { for (int j = 0; j < w[k]; j++) x |= 1ULL << (p + j); p += w[k] + e[k]; } seen.insert(canon(x)); return; }
      for (w[i] = 1; w[i] <= rw; w[i]++) for (e[i] = 1; e[i] <= rg; e[i]++) { int a = w[i], b = e[i]; self(self, i + 1, rw - a, rg - b); w[i] = a; e[i] = b; }
    };
    rec(rec, 0, g, 3 * g);
  }
  out.assign(seen.begin(), seen.end());
}
int main(int argc, char **argv) {
  bool all = !strcmp(argv[1], "all"); g = atoi(argv[all ? 2 : 1]); int m = all ? 0 : atoi(argv[2]), n = all ? 0 : atoi(argv[3]);
  assert(g >= 2 && g <= 16 && m <= n && (!all || g <= 8)); K = 4 * g; FULL = K == 64 ? ~0ULL : (1ULL << K) - 1;
  std::vector<u64> LA, LB; words(m, LA); if (m == n) LB = LA; else words(n, LB);
  long na = LA.size(), nb = LB.size(), pairs = 0, hits = 0;
  std::set<std::array<u64, 3>> exc; const int B = (K + 7) / 8;
  #pragma omp parallel for schedule(dynamic, 16) reduction(+ : pairs, hits)
  for (long i = 0; i < na; i++) {
    u64 a = LA[i]; if (canon(refl(a)) < a) continue;          // common reflection: A minimal
    u64 t[8][256]; u64 ta = a | rot(a, 1);
    for (int k = 0; k < B; k++) { t[k][0] = 0; for (int v = 1; v < 256; v++) { int lo = __builtin_ctz(v); t[k][v] = t[k][v & (v - 1)] | (8 * k + lo < K ? rot(ta, 8 * k + lo) : 0); } }
    for (long j = 0; j < nb; j++) {
      u64 b = LB[j], s = 0; for (int k = 0; k < B; k++) s |= t[k][b >> (8 * k) & 255];
      pairs++;
      if (__builtin_popcountll(s) != 3 * g) continue;
      hits++;
      u64 c = refl(~s & FULL);                                  // cells -i-1 of the complement
      if (solved(a, b, c)) continue;
      std::array<u64, 3> x = {canon(a), canon(b), canon(c)}, y = {canon(refl(a)), canon(refl(b)), canon(refl(c))};
      std::sort(x.begin(), x.end()); std::sort(y.begin(), y.end());
      #pragma omp critical
      exc.insert(std::min(x, y));
    }
  }
  std::map<std::string, long> shape;
  for (auto &x : exc) {
    int c[3] = {runs(x[0]), runs(x[1]), runs(x[2])}; std::array<int, 3> d = {c[0], c[1], c[2]}; std::sort(d.begin(), d.end());
    int per = periodic(x[0]) + periodic(x[1]) + periodic(x[2]);
    const char *tr = x[0] == x[1] && x[1] == x[2] ? "three translates" : (x[0] == x[1] || x[1] == x[2] || x[0] == x[2]) ? "two translates" : "no translates";
    bool two = false; for (int p = 0; p < 3; p++) for (int q = p + 1; q < 3; q++) if (x[p] == x[q] && c[p] == d[0]) two = true;
    char buf[200]; snprintf(buf, sizeof buf, "counts (%d,%d,%d), %s%s, periodic sets %d", d[0], d[1], d[2], tr, two && d[0] < d[2] ? " (the two sets of least count)" : "", per); shape[buf]++;
  }
  if (all) printf("g=%d all", g); else printf("g=%d m=%d n=%d", g, m, n);
  printf(": pairs %ld, with mu(A+B)=3: %ld, exceptional classes %zu\n", pairs, hits, exc.size());
  for (auto &p : shape) printf("    %s: %ld\n", p.first.c_str(), p.second);
}
