/*
 * naive_q.c -- deliberately simple enumeration of the pairs satisfying the predicate Q_r of
 * lowdensity/LowDensity/SmallExcess/FP.lean (structure `Q`), for validating the fast search fp.c
 * (and the second program) at small primes. Written from the Lean definition, not from fp.c.
 *
 * Enumeration: every A with 0 ∈ A, -1 ∉ A, |A| = a and at most r+2 runs of step 1 (all of them,
 * no symmetry reduction); every B with 0 ∈ B, |B| = b, grown in increasing order with only two
 * prunes that are obviously monotone in B: |A + B| <= a + b + r and |B ∩ (B + t)| <= r + 3.
 * At each complete pair every field of Q is checked literally. Pairs satisfying Q are printed as
 *   Q p r a b A=x,x,... B=y,y,...
 * and each is then tested for Solved (Trio.lean); a failure is printed as UNSOLVED.
 *
 * usage: naive_q r p thresholds.txt [a [b]]
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXP 128
static int P, r, a, b, s;
static int T[8][32][32];
static int inA[MAXP], inB[MAXP], inS[MAXP], inC[MAXP], rep[MAXP];
static int A[32], B[32], nA, nB;
static long long cntPairs = 0, cntQ = 0, cntUnsolved = 0;

static int md(int x) { x %= P; return x < 0 ? x + P : x; }
static int card(const int *X) { int n = 0; for (int i = 0; i < P; i++) n += X[i]; return n; }
/* ov X t = |X ∩ (X + t)| = #{x ∈ X : x - t ∈ X} */
static int ov(const int *X, int t) { int n = 0; for (int x = 0; x < P; x++) if (X[x] && X[md(x - t)]) n++; return n; }
/* runs X 1 = |(X + 1) \ X| = #{x ∈ X : x + 1 ∉ X} */
static int runs1(const int *X) { int n = 0; for (int x = 0; x < P; x++) if (X[x] && !X[md(x + 1)]) n++; return n; }
/* IsTranslate X Y : X = Y + t for some t */
static int isTranslate(const int *X, const int *Y) {
    for (int t = 0; t < P; t++) {
        int ok = 1;
        for (int x = 0; x < P && ok; x++) if (X[x] != Y[md(x - t)]) ok = 0;
        if (ok) return 1;
    }
    return 0;
}
/* Lean `delta r X Y Z` */
static int delta(int rr, const int *X, const int *Y, const int *Z) {
    if (rr >= 0 && (isTranslate(X, Y) || isTranslate(X, Z))) return 1;
    if (rr >= 2 && isTranslate(Y, Z) && card(Y) == rr + 4 && card(Z) == rr + 4) return 1;
    return 0;
}
/* Lean `CoveredBy d L X`: X inside {x0 + i d : 0 <= i < n}, n <= L. Minimal n = p - longest gap. */
static int coveredBy(int d, int L, const int *X) {
    int n = card(X);
    if (n == 0) return L >= 0;
    int best = 0;
    for (int start = 0; start < P; start++) {      /* longest run of non-members along d */
        int len = 0;
        while (len < P && !X[md(start + len * d)]) len++;
        if (len > best) best = len;
    }
    return P - best <= L;
}
static int solved(int rr, const int *X, const int *Y, const int *Z) {
    for (int d = 1; d < P; d++)
        if (coveredBy(d, card(X) + rr + 1, X) && coveredBy(d, card(Y) + rr + 1, Y) && coveredBy(d, card(Z) + rr + 1, Z))
            return 1;
    return 0;
}
static int imax(int x, int y) { return x > y ? x : y; }

static int checkQ(void) {
    /* sumset, representation counts, C = -(G \ (A+B)) */
    memset(rep, 0, sizeof rep);
    for (int i = 0; i < nA; i++) for (int j = 0; j < nB; j++) rep[md(A[i] + B[j])]++;
    for (int z = 0; z < P; z++) inS[z] = rep[z] > 0;
    for (int z = 0; z < P; z++) inC[z] = !inS[md(-z)];
    int sz = card(inS), c = card(inC);
    /* 1. sizes */
    if (!(r + 3 <= a && a <= b && b <= c)) return 0;
    if (sz != a + b + r) return 0;
    if (!(a <= 2 * r + 4 && b <= 2 * r + 5)) return 0;
    if (!(P < T[r][a][b])) return 0;
    /* 2. saturation */
    for (int x = 0; x < P; x++) {
        int all = 1;
        for (int j = 0; j < nB; j++) if (!inS[md(x + B[j])]) all = 0;
        if (all && !inA[x]) return 0;
    }
    for (int y = 0; y < P; y++) {
        int all = 1;
        for (int i = 0; i < nA; i++) if (!inS[md(A[i] + y)]) all = 0;
        if (all && !inB[y]) return 0;
    }
    /* 3. Admissible A B C */
    if (a == 0 || b == 0 || c == 0) return 0;
    for (int i = 0; i < nA; i++) for (int j = 0; j < nB; j++) for (int z = 0; z < P; z++)
        if (inC[z] && md(A[i] + B[j] + z) == 0) return 0;
    int tr = P - a - b - c;   /* trioR */
    if (a < tr + 3 + delta(tr, inA, inB, inC)) return 0;
    if (b < tr + 3 + delta(tr, inB, inA, inC)) return 0;
    if (c < tr + 3 + delta(tr, inC, inA, inB)) return 0;
    /* 4. caps */
    for (int t = 1; t < P; t++) {
        if (ov(inA, t) > r + 2) return 0;
        if (ov(inB, t) > r + 3) return 0;
        if (a == b && ov(inB, t) > r + 2) return 0;
    }
    /* 5. normalisation */
    if (!inA[0] || inA[P - 1] || !inB[0]) return 0;
    if (runs1(inA) > r + 2) return 0;
    int ovA1 = ov(inA, 1);
    for (int t = 1; t < P; t++) if (ov(inA, t) > ovA1) return 0;
    /* 6. two representations */
    if (r + 4 <= a || r + 5 <= b) for (int z = 0; z < P; z++) if (inS[z] && rep[z] < 2) return 0;
    /* 7. step-1 runs of B and C */
    int K = runs1(inA) - 1 + imax(0, r + 3 - ovA1);
    if (runs1(inB) > K || runs1(inC) > K) return 0;
    /* 8. coupling */
    for (int t = 1; t < P; t++) {
        int ia = ov(inA, t), ib = ov(inB, t);
        if (ia >= 1 && ib < ia + b - a + 1 - imax(0, r + 3 - ia)) return 0;
        if (ib >= 1 && ia < ib + a - b + 1 - imax(a == b ? 0 : 1, r + 3 - ib)) return 0;
    }
    /* 9. connectivity of B under steps in A - A */
    {
        int diff[MAXP] = {0}, seen[MAXP] = {0}, stack[MAXP], sp = 0, cnt = 0;
        for (int i = 0; i < nA; i++) for (int j = 0; j < nA; j++) diff[md(A[i] - A[j])] = 1;
        seen[B[0]] = 1; stack[sp++] = B[0]; cnt = 1;
        while (sp) {
            int u = stack[--sp];
            for (int j = 0; j < nB; j++) {
                int v = B[j];
                if (!seen[v] && (diff[md(u - v)] || diff[md(v - u)])) { seen[v] = 1; stack[sp++] = v; cnt++; }
            }
        }
        if (cnt != nB) return 0;
    }
    /* 10. labels */
    if (a == b) {
        long sa = 0, sb = 0;
        for (int t = 1; t < P; t++) { int x = ov(inA, t), y = ov(inB, t); sa += (long)x * x; sb += (long)y * y; }
        if (sb > sa) return 0;
    }
    /* 11. boundary sizes */
    if (a == r + 3 && b == r + 4) {
        for (int i = 0; i < nA; i++) for (int j = 0; j < nB; j++) {
            int z = md(A[i] + B[j]);
            if (rep[z] <= 1) {
                int Be[MAXP];
                memcpy(Be, inB, sizeof Be);
                Be[B[j]] = 0;
                if (!isTranslate(Be, inA)) return 0;
            }
        }
    }
    return 1;
}

static void leaf(void) {
    cntPairs++;
    if (!checkQ()) return;
    cntQ++;
    printf("Q %d %d %d %d A=", P, r, a, b);
    for (int i = 0; i < nA; i++) printf(i ? ",%d" : "%d", A[i]);
    printf(" B=");
    for (int j = 0; j < nB; j++) printf(j ? ",%d" : "%d", B[j]);
    printf("\n");
    if (!solved(r, inA, inB, inC)) { cntUnsolved++; printf("UNSOLVED\n"); }
}

/* B: increasing elements; prunes |A+B'| <= s and ov(B', t) <= r+3 (both only grow with B') */
static void growB(int next) {
    if (nB == b) { leaf(); return; }
    for (int y = next; y < P; y++) {
        if (P - y < b - nB) break;
        inB[y] = 1; B[nB++] = y;
        int ok = 1;
        int S2[MAXP] = {0}, n2 = 0;
        for (int i = 0; i < nA; i++) for (int j = 0; j < nB; j++) { int z = md(A[i] + B[j]); if (!S2[z]) { S2[z] = 1; n2++; } }
        if (n2 > s) ok = 0;
        for (int t = 1; t < P && ok; t++) if (ov(inB, t) > r + 3) ok = 0;
        if (ok) growB(y + 1);
        nB--; inB[y] = 0;
    }
}

/* A: 0 ∈ A, -1 ∉ A, increasing elements in [0, p-2], at most r+2 runs of step 1 */
static int onlyB = 0;
static void growA(int next, int runsSoFar) {
    if (nA == a) {
        /* filters on A alone that are fields of Q: caps and largest overlap at step 1 */
        int ovA1 = ov(inA, 1);
        for (int t = 1; t < P; t++) { int v = ov(inA, t); if (v > r + 2 || v > ovA1) return; }
        for (b = a; b <= 2 * r + 5; b++) {
            if (onlyB && b != onlyB) continue;
            if (!(P < T[r][a][b])) continue;
            s = a + b + r;
            inB[0] = 1; B[0] = 0; nB = 1;
            growB(1);
            inB[0] = 0; nB = 0;
        }
        return;
    }
    for (int x = next; x <= P - 2; x++) {
        int nr = runsSoFar + ((x == 0 || !inA[x - 1]) ? 1 : 0);
        if (nr > r + 2) continue;
        inA[x] = 1; A[nA++] = x;
        growA(x + 1, nr);
        nA--; inA[x] = 0;
    }
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: naive_q r p thresholds.txt [a [b]]\n"); return 1; }
    r = atoi(argv[1]); P = atoi(argv[2]);
    int onlyA = argc > 4 ? atoi(argv[4]) : 0;
    onlyB = argc > 5 ? atoi(argv[5]) : 0;
    if (P >= MAXP) { fprintf(stderr, "p too large\n"); return 1; }
    FILE *f = fopen(argv[3], "r");
    if (!f) { fprintf(stderr, "cannot read thresholds\n"); return 1; }
    int rr, aa, bb, tt;
    while (fscanf(f, "%d %d %d %d", &rr, &aa, &bb, &tt) == 4) if (rr < 8 && aa < 32 && bb < 32) T[rr][aa][bb] = tt;
    fclose(f);
    for (a = r + 3; a <= 2 * r + 4; a++) {
        if (onlyA && a != onlyA) continue;
        inA[0] = 1; A[0] = 0; nA = 1;
        growA(1, 1);
        inA[0] = 0; nA = 0;
    }
    printf("naive p=%d r=%d pairs=%lld Q=%lld unsolved=%lld\n", P, r, cntPairs, cntQ, cntUnsolved);
    return 0;
}
