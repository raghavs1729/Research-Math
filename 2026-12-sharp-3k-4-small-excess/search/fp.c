/*
 * fp.c -- exhaustive check of the finite proposition FP_r (smallexcess/notes/lean-plan.md).
 *
 * For a prime p and excess r (0..3) it enumerates every trio (A,B,C) of subsets of Z/p with
 *   (Q1) 0 notin A+B+C, |A|+|B|+|C| = p - r, a=|A| <= b=|B| <= c=|C|;
 *   (Q2) saturation: C = -(G \ (A+B)), A = {x : x+B ⊆ A+B}, B = {y : A+y ⊆ A+B};
 *   (Q3) admissibility with both delta corrections (Trio.lean `Admissible`);
 *   (Q4) caps: i_A(t) <= R-1 and i_B(t) <= capB (R, or R-1 if b = a) for t != 0, R = r+3,
 *        where i_X(t) = |X ∩ (X+t)|;
 *   (Q5) normalisation: 0 ∈ A, -1 ∉ A, i_A(1) >= a-(r+2) (at most r+2 runs in step 1),
 *        i_A(t) <= i_A(1) for all t != 0 (step 1 is a direction of maximal overlap); 0 ∈ B;
 *   (Q6) size window: R <= a <= 2r+4, a <= b <= min(2a, 2r+5), b^2 <= R(a+b+r)+2b, p < T(r,a,b);
 *   (Q7) if a >= R+1 or b >= R+2: every element of A+B has at least two representations;
 *   (Q8) runs of B and of A+B in step 1 are at most K = u-1+max(0,R-(a-u)), u = runs of A in step 1;
 *   (Q9) for every t != 0: i_A(t) = j >= 1 => i_B(t) >= j+b-a+1-max(0,R-j);
 *        i_B(t) = x >= 1 => i_A(t) >= x+a-b+1-max(e,R-x), e = 0 if b = a else 1;
 *   (Q10) B is connected in the graph y ~ y' iff y - y' ∈ A - A;
 *   (Q11) if a = b: sum_{t != 0} i_A(t)^2 >= sum_{t != 0} i_B(t)^2 (labelling of the two smallest sets);
 *   (Q12) if a = R and b = R+1: for every z = x+y with a single representation in A+B,
 *         B \ {y} is a translate of A;
 * and reports every such trio that is NOT solved (Trio.lean `Solved`). Expected output: none.
 *
 * Pruning (each a consequence of the conditions, never an extra assumption):
 *   - |A+B'| and all overlap counts only grow as B' grows; the least fill of a set to at most K runs
 *     only grows as the set grows;
 *   - energy: sum_{t != 0} i_A(t) i_B(t) = E(A,B) - ab >= Emin(ab,s) - ab (Cauchy-Schwarz over the
 *     s sums, integer version); the left side is at most the value of the packing problem
 *     max sum_t i_A(t) x_t, lo(i_A(t)) <= x_t <= hi(i_A(t)), sum_t x_t = b(b-1) (Q4, Q9), which
 *     is solved exactly by taking every lower bound and filling greedily by descending i_A(t);
 *   - symmetry: Q is invariant under translating A by a run start, and under x -> -x followed by
 *     such a translation (B, C moved by the same affine map, B re-translated to contain 0); Solved
 *     is invariant. So only A whose cyclic (run, gap) word is least among its rotations and
 *     reversed rotations is searched;
 *   - singleton completion (Q7): a sum z with one representation in A+B' must get a second one
 *     from an element of (z - A) \ B'; sibling branches exclude earlier candidates.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXP 2048
#define MAXA 16
#define MAXB 16

/* ---------------------------------------------------------------- parameters and state */
static int P, r, R;
static int a, b, s, c, capA, capB, needL, Krun, U;
static int Tthr[8][32][32];   /* T(r,a,b): search only p < T */

static unsigned char inA[MAXP], inB[MAXP], inS[MAXP], inC[MAXP];
static int Aelt[MAXA], Belt[MAXB], nA, nB;
static int ell[MAXA], gap[MAXA];
static int histA[MAXP], histB[MAXP];
static int rep[MAXP], Ssize;
static int forbid[MAXP];
static int occ[MAXP];
static int nosingle;
static int bList[MAXB], nbList;
static int hiBtab[MAXA + 2], loBtab[MAXA + 2];
static long sqA, sqB;   /* sum of squared overlaps of A, and of the current B' */
#define NW (MAXP / 64)
static uint64_t Sbits[NW], U1bits[NW];   /* {z : rep[z] > 0}, {z : rep[z] == 1} */
static int nW;
static inline void setb_(uint64_t *bs, int z) { bs[z >> 6] |= 1ULL << (z & 63); }
static inline void clrb_(uint64_t *bs, int z) { bs[z >> 6] &= ~(1ULL << (z & 63)); }
static int vcA[MAXA + 2];  /* vcA[v] = #{t != 0 : i_A(t) = v}, maintained incrementally */
static int needT[MAXP], needV[MAXP], nNeed;   /* directions t with loB(i_A(t)) > 0 and the bound */
static int loBall[MAXB][MAXA + 2], massAll[MAXB];   /* per allowed b: loB table and b(b-1) */
static int special;     /* (Q12) mode */

static long long cntA = 0, cntAcanon = 0, cntAenergy = 0, cntLeaf = 0, cntSat = 0, cntAdm = 0, cntUnsolved = 0;
static long long nodesB = 0;
static int dumpQ = 0;   /* environment FP_DUMP=1: print every pair satisfying Q */

static inline int md(int x) { x %= P; if (x < 0) x += P; return x; }
static int emin(int n, int ss) { int q = n / ss, w = n % ss; return (ss - w) * q * q + w * (q + 1) * (q + 1); }

/* ---------------------------------------------------------------- Q9 bounds */
static int loB(int j) { if (j < 1) return 0; int m = R - j > 0 ? R - j : 0; int v = j + b - a + 1 - m; return v > 0 ? v : 0; }
static int hiB(int j) {
    int e = (b == a) ? 0 : 1, best = 0;
    for (int x = 1; x <= capB; x++) { int m = R - x > e ? R - x : e; if (j >= x + a - b + 1 - m) best = x; }
    return best;
}

/* ---------------------------------------------------------------- energy bound on |X - X| */
/* max over histograms on nsupp ordered directions, entries in [1,capX], total x(x-1), of the greedy
   packing value against Y's mass y(y-1) with cap capY (the concentrated histogram majorises all) */
static long best_hist_value(int x, int nsupp, int capX, long massY, int capY) {
    long tot = (long)x * (x - 1);
    if (nsupp > tot || (long)nsupp * capX < tot) return -1;
    long extra = tot - nsupp, k = capX > 1 ? extra / (capX - 1) : 0, rem = capX > 1 ? extra % (capX - 1) : 0;
    long val = 0, left = massY;
    /* k entries capX, one entry 1+rem (if rem), the rest 1 */
    long take = k * capY; if (take > left) take = left; val += take * capX; left -= take;
    if (rem && left > 0) { long t2 = capY < left ? capY : left; val += t2 * (1 + rem); left -= t2; }
    long rest = nsupp - k - (rem ? 1 : 0);
    if (left > 0 && rest > 0) { long t3 = rest * capY; if (t3 > left) t3 = left; val += t3; left -= t3; }
    return val;
}
/* largest |X - X| (= nsupp + 1) compatible with sum_t i_X i_Y >= L */
static int dmaxXY(int x, int y, int capX, int capY, long L) {
    int best = 1;
    for (int n = 1; n <= x * (x - 1); n++) if (best_hist_value(x, n, capX, (long)y * (y - 1), capY) >= L) best = n + 1;
    return best;
}
static int DAmax;                    /* bound on |A - A| over the allowed b */
static int DBtab[MAXB];              /* per allowed b: bound on |B - B| */
static int DB, nzB;                  /* current bound and current number of t != 0 with i_B(t) > 0 */

/* ---------------------------------------------------------------- runs */
static int runs_occ(const int *o) {
    int m = 0;
    for (int z = 0; z < P; z++) if (o[z] && !o[(z + P - 1) % P]) m++;
    return m;
}
/* least fill to at most K runs, from the sorted list of the n elements of a set (cyclic) */
static int minfill_list(const int *el, int n, int K) {
    if (n == 0) return 0;
    int gaps[MAXP]; int m = 0;
    for (int i = 0; i < n; i++) {
        int nxt = (i + 1 < n) ? el[i + 1] : el[0] + P;
        int g = nxt - el[i] - 1;
        if (g > 0) gaps[m++] = g;
    }
    if (m <= K) return 0;
    for (int i = 1; i < m; i++) { int v = gaps[i], j = i - 1; while (j >= 0 && gaps[j] > v) { gaps[j + 1] = gaps[j]; j--; } gaps[j + 1] = v; }
    int f = 0; for (int i = 0; i < m - K; i++) f += gaps[i];
    return f;
}
static int bits_to_list(const uint64_t *bs, int *el) {
    int n = 0;
    for (int w = 0; w < nW; w++) { uint64_t x = bs[w]; while (x) { int bpos = __builtin_ctzll(x); el[n++] = (w << 6) + bpos; x &= x - 1; } }
    return n;
}
static int sorted_B(int *el) {
    for (int i = 0; i < nB; i++) el[i] = Belt[i];
    for (int i = 1; i < nB; i++) { int v = el[i], j = i - 1; while (j >= 0 && el[j] > v) { el[j + 1] = el[j]; j--; } el[j + 1] = v; }
    return nB;
}

/* ---------------------------------------------------------------- Solved and delta */
static int span_of(const unsigned char *in, int d) {
    int best = 0, cur = 0;
    for (int k = 0; k < 2 * P; k++) {
        int x = (int)((long)k * d % P);
        if (in[x]) { if (cur > best) best = cur; cur = 0; } else cur++;
    }
    if (cur > best) best = cur;
    if (best >= P) return 0;
    return P - best;
}
static int slack = 0;   /* environment FP_SLACK=k (positive control only): require length <= |X|+r+1-k */
static int solved(const unsigned char *X, int nx, const unsigned char *Y, int ny, const unsigned char *Z, int nz, int rr) {
    int L = rr + 1 - slack;
    for (int d = 1; d <= (P - 1) / 2; d++)
        if (span_of(X, d) <= nx + L && span_of(Y, d) <= ny + L && span_of(Z, d) <= nz + L) return 1;
    return 0;
}
static int is_translate(const unsigned char *X, const unsigned char *Y) {
    int nx = 0, ny = 0, x0 = -1;
    for (int i = 0; i < P; i++) { if (X[i]) { nx++; if (x0 < 0) x0 = i; } if (Y[i]) ny++; }
    if (nx != ny) return 0;
    if (nx == 0) return 1;
    for (int y0 = 0; y0 < P; y0++) if (Y[y0]) {
        int t = md(x0 - y0), ok = 1;
        for (int i = 0; i < P && ok; i++) if (Y[i] && !X[md(i + t)]) ok = 0;
        if (ok) return 1;
    }
    return 0;
}
static int delta(int rr, const unsigned char *X, const unsigned char *Y, int ny, const unsigned char *Z, int nz) {
    if (rr >= 0 && (is_translate(X, Y) || is_translate(X, Z))) return 1;
    if (rr >= 2 && ny == rr + 4 && nz == rr + 4 && is_translate(Y, Z)) return 1;
    return 0;
}

/* ---------------------------------------------------------------- leaf: check every condition */
static void leaf(void) {
    cntLeaf++;
    int ss = 0;
    for (int z = 0; z < P; z++) { inS[z] = rep[z] > 0; ss += inS[z]; }
    if (ss != s) return;
    /* Q4 for B (histB is exact here) */
    for (int t = 1; t < P; t++) if (histB[t] > capB) return;
    /* Q9 */
    for (int t = 1; t < P; t++) {
        int j = histA[t], x = histB[t];
        if (j >= 1 && x < loB(j)) return;
        if (x >= 1 && x > hiB(j)) return;
    }
    /* Q8 */
    for (int z = 0; z < P; z++) occ[z] = inB[z];
    if (runs_occ(occ) > Krun) return;
    for (int z = 0; z < P; z++) occ[z] = inS[z];
    if (runs_occ(occ) > Krun) return;
    /* Q7 */
    if (nosingle) for (int z = 0; z < P; z++) if (rep[z] == 1) return;
    /* Q11 */
    if (a == b && sqB > sqA) return;
    /* Q12 */
    if (special) for (int z = 0; z < P; z++) if (rep[z] == 1) {
        int y = -1;
        for (int i = 0; i < nB; i++) if (inA[md(z - Belt[i])]) y = Belt[i];
        /* is B \ {y} a translate of A ? */
        int found = 0;
        for (int t = 0; t < P && !found; t++) {
            int ok = 1;
            for (int i = 0; i < nB && ok; i++) if (Belt[i] != y && !inA[md(Belt[i] - t)]) ok = 0;
            if (ok) found = 1;
        }
        if (!found) return;
    }
    /* Q10: B connected under steps in A - A */
    {
        int seen[MAXB] = {0}, stack[MAXB], sp = 0, cnt = 1;
        seen[0] = 1; stack[sp++] = 0;
        static int isdiff[MAXP]; static int st3 = 0; st3++;
        for (int u1 = 0; u1 < a; u1++) for (int u2 = 0; u2 < a; u2++) if (u1 != u2) isdiff[md(Aelt[u1] - Aelt[u2])] = st3;
        while (sp) {
            int i = stack[--sp];
            for (int j = 0; j < nB; j++) if (!seen[j] && isdiff[md(Belt[j] - Belt[i])] == st3) { seen[j] = 1; cnt++; stack[sp++] = j; }
        }
        if (cnt != nB) return;
    }
    /* Q2: saturation of A and B */
    for (int x = 0; x < P; x++) {
        int ok = 1;
        for (int i = 0; i < nB && ok; i++) if (!inS[md(x + Belt[i])]) ok = 0;
        if (ok != inA[x]) return;
    }
    for (int y = 0; y < P; y++) {
        int ok = 1;
        for (int i = 0; i < a && ok; i++) if (!inS[md(Aelt[i] + y)]) ok = 0;
        if (ok != inB[y]) return;
    }
    cntSat++;
    int nc = 0;
    for (int z = 0; z < P; z++) inC[md(-z)] = !inS[z];
    for (int z = 0; z < P; z++) nc += inC[z];
    if (nc != c) { fprintf(stderr, "internal: |C| mismatch\n"); exit(2); }
    /* Q3 */
    int dA = delta(r, inA, inB, b, inC, c), dB = delta(r, inB, inA, a, inC, c), dC = delta(r, inC, inA, a, inB, b);
    if (a < r + 3 + dA || b < r + 3 + dB || c < r + 3 + dC) return;
    cntAdm++;
    if (dumpQ) {   /* every pair satisfying all of Q, for comparison with other programs */
        printf("Q %d %d %d %d A=", P, r, a, b);
        int first = 1;
        for (int z = 0; z < P; z++) if (inA[z]) { printf(first ? "%d" : ",%d", z); first = 0; }
        printf(" B=");
        first = 1;
        for (int z = 0; z < P; z++) if (inB[z]) { printf(first ? "%d" : ",%d", z); first = 0; }
        printf("\n");
    }
    if (!solved(inA, a, inB, b, inC, c, r)) {
        cntUnsolved++;
        printf("UNSOLVED p=%d r=%d a=%d b=%d c=%d A=", P, r, a, b, c);
        for (int i = 0; i < a; i++) printf("%d,", Aelt[i]);
        printf(" B=");
        for (int i = 0; i < nB; i++) printf("%d,", Belt[i]);
        printf("\n");
        fflush(stdout);
    }
}

/* ---------------------------------------------------------------- B search */
static inline int addB(int y) {   /* 0 if a (monotone) cap is violated; state updated anyway */
    int ok = 1;
    for (int i = 0; i < nB; i++) {
        int t1 = md(y - Belt[i]), t2 = md(Belt[i] - y);
        sqB += 2 * (2 * histB[t1] + 1);   /* t1 and t2 = -t1 both increase by one */
        if (histB[t1] == 0) nzB += 2;
        histB[t1]++; histB[t2]++;
        if (histB[t1] > capB || histB[t1] > hiBtab[histA[t1]]) ok = 0;
    }
    for (int i = 0; i < a; i++) {
        int z = md(Aelt[i] + y);
        int v = rep[z]++;
        if (v == 0) { Ssize++; setb_(Sbits, z); setb_(U1bits, z); }
        else if (v == 1) clrb_(U1bits, z);
    }
    inB[y] = 1; Belt[nB++] = y;
    return ok;
}
static inline void delB(void) {
    int y = Belt[--nB]; inB[y] = 0;
    for (int i = 0; i < a; i++) {
        int z = md(Aelt[i] + y);
        int v = --rep[z];
        if (v == 0) { Ssize--; clrb_(Sbits, z); clrb_(U1bits, z); }
        else if (v == 1) setb_(U1bits, z);
    }
    for (int i = 0; i < nB; i++) { int t1 = md(y - Belt[i]); histB[t1]--; histB[md(Belt[i] - y)]--; sqB -= 2 * (2 * histB[t1] + 1); if (histB[t1] == 0) nzB -= 2; }
}
static void searchB(void) {
    nodesB++;
    if (Ssize > s) return;
    {
        int el[MAXP]; int n = bits_to_list(Sbits, el);
        if (minfill_list(el, n, Krun) > s - Ssize) return;
        n = sorted_B(el);
        if (minfill_list(el, n, Krun) > b - nB) return;
    }
    if (a == b && sqB > sqA) return;          /* (Q11), monotone */
    if (nzB + 1 > DB) return;                 /* |B' - B'| only grows; energy bound on |B - B| */
    /* (Q9) lower bounds: each of the b - nB missing elements raises i_B(t) by at most 2 */
    for (int k = 0; k < nNeed; k++) if (histB[needT[k]] + 2 * (b - nB) < needV[k]) return;
    if (nB == b) { leaf(); return; }
    if (special) {
        /* (Q12): a singleton z with representation x+y forces B_final \ {y} = A + t; otherwise z gets a
           second representation. Branch: (i) all t with B' \ {y} ⊆ A + t (direct check of the
           candidate B = (A+t) ∪ {y}); (ii) second representation as in singleton completion. */
        int zs = -1, ys = -1;
        for (int w = 0; w < nW && zs < 0; w++) if (U1bits[w]) zs = (w << 6) + __builtin_ctzll(U1bits[w]);
        if (zs >= 0) {
            for (int i = 0; i < nB && ys < 0; i++) if (inA[md(zs - Belt[i])]) ys = Belt[i];
            /* (i) */
            for (int t = 0; t < P; t++) {
                int ok = 1;
                if (inA[md(ys - t)]) continue;                  /* y must lie outside A + t */
                for (int i = 0; i < nB && ok; i++) if (Belt[i] != ys && !inA[md(Belt[i] - t)]) ok = 0;
                if (!ok) continue;
                /* build B = (A + t) ∪ {ys}: add missing elements, check, remove */
                int added = 0, okc = 1;
                for (int i = 0; i < a; i++) { int y = md(Aelt[i] + t); if (!inB[y]) { if (forbid[y]) okc = 0; if (!addB(y)) okc = 0; added++; } }
                if (okc && nB == b) { nodesB++; if (Ssize == s && !(a == b && sqB > sqA)) leaf(); }
                for (int k = 0; k < added; k++) delB();
            }
            /* (ii) the singleton gets a second representation */
            int cand[MAXA], k = 0;
            for (int i = 0; i < a; i++) { int y = md(zs - Aelt[i]); if (!inB[y] && !forbid[y]) cand[k++] = y; }
            for (int i = 0; i < k; i++) {
                if (addB(cand[i])) searchB();
                delB();
                forbid[cand[i]]++;
            }
            for (int i = 0; i < k; i++) forbid[cand[i]]--;
            return;
        }
    }
    if (nosingle) {
        int zs = -1, best = MAXA + 1;
        for (int w = 0; w < nW && best > 0; w++) { uint64_t x = U1bits[w]; while (x) {
            int z = (w << 6) + __builtin_ctzll(x); x &= x - 1;
            int k = 0;
            for (int i = 0; i < a; i++) { int y = md(z - Aelt[i]); if (!inB[y] && !forbid[y]) k++; }
            if (k < best) { best = k; zs = z; if (k == 0) break; }
        } }
        if (zs >= 0) {
            int cand[MAXA], k = 0;
            for (int i = 0; i < a; i++) { int y = md(zs - Aelt[i]); if (!inB[y] && !forbid[y]) cand[k++] = y; }
            for (int i = 0; i < k; i++) {
                if (addB(cand[i])) searchB();
                delB();
                forbid[cand[i]]++;
            }
            for (int i = 0; i < k; i++) forbid[cand[i]]--;
            return;
        }
    }
    /* no forced choice. (Q10) B is connected under steps in A-A, so B_final \ B' contains an element
       y with y - y' ∈ A - A for some y' ∈ B'. Branch over these neighbours (increasing order), later
       siblings excluding earlier candidates. */
    static int mark2[MAXP]; static int stamp2 = 0;
    int cand[MAXP], k = 0;
    stamp2++;
    for (int i = 0; i < nB; i++) for (int u1 = 0; u1 < a; u1++) for (int u2 = 0; u2 < a; u2++) if (u1 != u2) {
        int y = md(Belt[i] + Aelt[u1] - Aelt[u2]);
        if (inB[y] || forbid[y] || mark2[y] == stamp2) continue;
        mark2[y] = stamp2; cand[k++] = y;
    }
    /* sort candidates (any fixed order works; increasing for reproducibility) */
    for (int i = 1; i < k; i++) { int v = cand[i], j = i - 1; while (j >= 0 && cand[j] > v) { cand[j + 1] = cand[j]; j--; } cand[j + 1] = v; }
    for (int i = 0; i < k; i++) {
        if (addB(cand[i])) searchB();
        delB();
        forbid[cand[i]]++;
    }
    for (int i = 0; i < k; i++) forbid[cand[i]]--;
}

/* ---------------------------------------------------------------- A side */
static int energy_ok(void) {
    int seenMax = 0;
    for (int v = capA + 1; v <= MAXA; v++) if (vcA[v]) return 0;
    for (int v = 1; v <= capA; v++) if (vcA[v]) seenMax = v;
    int vc[MAXA + 2];
    for (int v = 0; v <= seenMax; v++) vc[v] = vcA[v];
    sqA = 0; for (int v = 1; v <= seenMax; v++) sqA += (long)vc[v] * v * v;
    if (a == b && sqA < needL) return 0;   /* (Q11) + Cauchy-Schwarz: L <= sum i_A i_B <= sqA */
    for (int v = 0; v <= seenMax; v++) {
        hiBtab[v] = hiB(v); if (hiBtab[v] > capB) hiBtab[v] = capB;
        loBtab[v] = loB(v);
        if (vc[v] && loBtab[v] > hiBtab[v]) return 0;
    }
    for (int v = seenMax + 1; v <= MAXA + 1; v++) { hiBtab[v] = 0; loBtab[v] = 0; }
    long mass = (long)b * (b - 1), lo = 0, hi = 0, val = 0;
    for (int v = 0; v <= seenMax; v++) { lo += (long)vc[v] * loBtab[v]; hi += (long)vc[v] * hiBtab[v]; val += (long)vc[v] * loBtab[v] * v; }
    if (lo > mass || hi < mass) return 0;
    long left = mass - lo;
    for (int v = seenMax; v >= 1 && left > 0; v--) {
        long take = (long)vc[v] * (hiBtab[v] - loBtab[v]); if (take > left) take = left;
        val += take * v; left -= take;
    }
    return val >= needL;
}
static int canonical(void) {
    int w[2 * MAXA], v[2 * MAXA];
    for (int k = 0; k < U; k++) { w[2 * k] = ell[k]; w[2 * k + 1] = gap[k]; }
    for (int rot = 1; rot < U; rot++) {
        for (int k = 0; k < U; k++) { v[2 * k] = ell[(k + rot) % U]; v[2 * k + 1] = gap[(k + rot) % U]; }
        for (int i = 0; i < 2 * U; i++) { if (v[i] != w[i]) { if (v[i] < w[i]) return 0; break; } }
    }
    for (int rot = 0; rot < U; rot++) {
        for (int k = 0; k < U; k++) {
            int orig = ((rot - k) % U + U) % U;
            v[2 * k] = ell[orig];
            v[2 * k + 1] = gap[(orig - 1 + U) % U];
        }
        for (int i = 0; i < 2 * U; i++) { if (v[i] != w[i]) { if (v[i] < w[i]) return 0; break; } }
    }
    return 1;
}
static void setb(int bb) {
    b = bb; c = P - r - a - b; s = a + b + r;
    capB = (b == a) ? R - 1 : R;
    needL = emin(a * b, s) - a * b;
}
static void processA(void) {
    cntA++;
    if (!canonical()) return;
    cntAcanon++;
    for (int k = 0; k < nbList; k++) {
        setb(bList[k]);
        if (!energy_ok()) continue;
        cntAenergy++;
        nNeed = 0;
        for (int t = 1; t < P; t++) if (histA[t] >= 1) { int L = loB(histA[t]); if (L > 0) { needT[nNeed] = t; needV[nNeed] = L; nNeed++; } }
        memset(rep, 0, sizeof(int) * P); Ssize = 0; nB = 0;
        memset(Sbits, 0, sizeof Sbits); memset(U1bits, 0, sizeof U1bits);
        memset(histB, 0, sizeof(int) * P); memset(forbid, 0, sizeof(int) * P); memset(inB, 0, P);
        nosingle = (a >= R + 1 || b >= R + 2);
        special = (a == R && b == R + 1);
        sqB = 0; nzB = 0; DB = DBtab[k];
        { int m1 = a - U; Krun = U - 1 + (R - m1 > 0 ? R - m1 : 0); }
        addB(0);
        searchB();
        delB();
    }
}
static inline void bumpA(int t, int d) {   /* histA[t] += d, keeping vcA */
    int v = histA[t];
    if (v <= MAXA) vcA[v]--;
    histA[t] = v + d;
    if (v + d <= MAXA) vcA[v + d]++;
}
static void addRun(int pos, int len, int *ok) {
    for (int j = 0; j < len; j++) {
        int x = md(pos + j);
        for (int i = 0; i < nA; i++) {
            int t1 = md(x - Aelt[i]), t2 = md(Aelt[i] - x);
            bumpA(t1, 1); bumpA(t2, 1);
            if (histA[t1] > capA || histA[t1] > a - U) *ok = 0;   /* (Q4), (Q5): i_A(t) <= i_A(1) = a - U */
        }
        inA[x] = 1; Aelt[nA++] = x;
    }
}
static void delRun(int len) {
    for (int j = 0; j < len; j++) {
        int x = Aelt[--nA]; inA[x] = 0;
        for (int i = 0; i < nA; i++) { bumpA(md(x - Aelt[i]), -1); bumpA(md(Aelt[i] - x), -1); }
    }
}
/* the compulsory partner mass sum_t loB(i_A(t)) only grows as A grows; prune if it exceeds b(b-1)
   for every allowed b */
static int comp_ok(void) {
    for (int k = 0; k < nbList; k++) {
        long m = 0;
        for (int v = 1; v <= capA; v++) m += (long)vcA[v] * loBall[k][v];
        if (m <= massAll[k]) return 1;
    }
    return 0;
}
static void placeRuns(int k, int pos) {
    if (k == U) {
        int g = P - pos;
        if (g < 1) return;
        gap[U - 1] = g;
        processA();
        return;
    }
    int remA = a; for (int i = 0; i < k; i++) remA -= ell[i];
    int runsLeft = U - k;
    for (int L = 1; L <= remA - (runsLeft - 1); L++) {
        if (runsLeft == 1 && L != remA) continue;
        ell[k] = L;
        int ok = 1;
        addRun(pos, L, &ok);
        if (ok && !comp_ok()) ok = 0;
        if (ok && (P - 1 - vcA[0]) + 1 > DAmax) ok = 0;   /* |A' - A'| only grows */
        if (ok) {
            if (k == U - 1) placeRuns(k + 1, pos + L);
            else {
                int maxg = P - (pos + L) - (remA - L) - (runsLeft - 1);
                for (int g = 1; g <= maxg; g++) {
                    gap[k] = g;
                    if (k > 0 && (ell[k] < ell[0] || (ell[k] == ell[0] && g < gap[0]))) continue;
                    placeRuns(k + 1, pos + L + g);
                }
            }
        }
        delRun(L);
    }
}

static int readThresholds(const char *fn) {
    FILE *f = fopen(fn, "r");
    if (!f) return 0;
    int rr, aa, bb, T;
    while (fscanf(f, "%d %d %d %d", &rr, &aa, &bb, &T) == 4) if (rr < 8 && aa < 32 && bb < 32) Tthr[rr][aa][bb] = T;
    fclose(f);
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: fp r p thresholds.txt [a]\n"); return 1; }
    r = atoi(argv[1]); P = atoi(argv[2]);
    int onlyA = argc > 4 ? atoi(argv[4]) : 0;
    int onlyU = argc > 5 ? atoi(argv[5]) : 0;
    if (!readThresholds(argv[3])) { fprintf(stderr, "cannot read thresholds\n"); return 1; }
    if (P >= MAXP) { fprintf(stderr, "p too large\n"); return 1; }
    R = r + 3; capA = R - 1;
    dumpQ = getenv("FP_DUMP") != NULL;
    if (getenv("FP_SLACK")) slack = atoi(getenv("FP_SLACK"));
    nW = (P + 63) / 64;
    for (int q = 2; q * q <= P; q++) if (P % q == 0) { fprintf(stderr, "p not prime\n"); return 1; }
    for (a = R; a <= 2 * r + 4; a++) {
        if (onlyA && a != onlyA) continue;
        nbList = 0;
        for (int bb = a; bb <= 2 * a && bb <= 2 * r + 5; bb++) {
            if (bb * bb > R * (a + bb + r) + 2 * bb) continue;
            if (P - r - a - bb < bb) continue;
            if (!(P < Tthr[r][a][bb])) continue;
            bList[nbList++] = bb;
        }
        if (nbList == 0) continue;
        for (U = 1; U <= r + 2 && U <= a; U++) {
            if (a - U > capA) continue;
            if (onlyU && U != onlyU) continue;
            memset(histA, 0, sizeof(int) * P); memset(inA, 0, P); nA = 0;
            memset(vcA, 0, sizeof vcA); vcA[0] = P - 1;
            DAmax = 0;
            for (int k = 0; k < nbList; k++) {
                setb(bList[k]);
                massAll[k] = b * (b - 1);
                for (int v = 0; v <= MAXA + 1; v++) loBall[k][v] = loB(v);
                int dA = dmaxXY(a, b, capA, capB, needL), dB = dmaxXY(b, a, capB, capA, needL);
                if (dA > DAmax) DAmax = dA;
                DBtab[k] = dB;
            }
            placeRuns(0, 0);
        }
    }
    printf("p=%d r=%d A=%lld canon=%lld A_energy=%lld leaves=%lld saturated=%lld admissible=%lld unsolved=%lld nodesB=%lld\n",
           P, r, cntA, cntAcanon, cntAenergy, cntLeaf, cntSat, cntAdm, cntUnsolved, nodesB);
    return 0;
}
