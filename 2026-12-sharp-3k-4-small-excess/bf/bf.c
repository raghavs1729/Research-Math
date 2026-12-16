/*
 * bf.c -- brute-force ground truth for Conjecture 1.2 of arXiv:2402.15028v1
 * (both corrections), transcribed from lowdensity/LowDensity/Statement.lean.
 *
 * For a prime p <= 31 it enumerates every pair (A,B) of subsets of Z/p up to
 * the symmetries that preserve Hyp and Concl:
 *   - a common affine map x -> l*x + m applied to A and B (C moves by an affine map);
 *   - a separate translation of B.
 * A runs over one representative of each affine orbit of nonempty subsets;
 * B runs over all subsets containing 0 (with safe pruning, see below).
 * For each pair with Hyp(A,B) it evaluates Concl(A,B) and reports failures.
 *
 * Options select weakened statements as positive controls:
 *   -nodB   : ignore the correction delta in the first inequality (B side)
 *   -nodC   : ignore the correction delta in the second inequality (C side)
 *   -nosec  : ignore only the second clause (r>=2, Y,Z translates of size r+4) of delta
 * Output: counts of Hyp pairs per excess r, and every failure found.
 *
 * Definitions (Statement.lean):
 *   r = |A+B| - |A| - |B|;  C = -(G \ (A+B)).
 *   delta(r,X,Y,Z) = 1 iff (r>=0 and (X~Y or X~Z)) or (r>=2 and Y~Z and |Y|=|Z|=r+4),
 *     where ~ means "is a translate of".
 *   Hyp: A,B nonempty, A+B != G, |B| <= |A|,
 *        |A+B| <= |A| + 2|B| - 3 - delta(r,B,A,C),
 *        |A+B| <= p - r - 3 - delta(r,C,A,B).
 *   Concl: exists d != 0 with each of A,B,C inside an AP of difference d with at most
 *        |X| + r + 1 terms.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef uint32_t mask;

static int P;
static mask FULL;
static int opt_nodB = 0, opt_nodC = 0, opt_nosec = 0, opt_verbose = 0;
static long long opt_part = 0, opt_nparts = 1;
static int opt_rprint = 1; /* process orbit k iff k % nparts == part */

static inline mask rot(mask x, int k) { /* x + k */
    k %= P; if (k < 0) k += P;
    if (k == 0) return x;
    return ((x << k) | (x >> (P - k))) & FULL;
}
static inline int pc(mask x) { return __builtin_popcount(x); }

static mask negm(mask x) {
    mask y = 0;
    for (int i = 0; i < P; i++) if (x >> i & 1) y |= 1u << ((P - i) % P);
    return y;
}
static mask dil(mask x, int l) { /* l * x */
    mask y = 0;
    for (int i = 0; i < P; i++) if (x >> i & 1) y |= 1u << ((long)i * l % P);
    return y;
}
static mask sumset(mask a, mask b) {
    mask s = 0;
    for (int i = 0; i < P; i++) if (b >> i & 1) s |= rot(a, i);
    return s;
}
static int is_translate(mask x, mask y) {
    if (pc(x) != pc(y)) return 0;
    for (int t = 0; t < P; t++) if (rot(y, t) == x) return 1;
    return 0;
}
static int delta(int r, mask X, mask Y, mask Z) {
    if (r >= 0 && (is_translate(X, Y) || is_translate(X, Z))) return 1;
    if (!opt_nosec && r >= 2 && is_translate(Y, Z) && pc(Y) == r + 4 && pc(Z) == r + 4) return 1;
    return 0;
}
/* least n such that X lies in {a + i d : 0 <= i < n} (X nonempty) */
static int span(mask X, int d) {
    /* walk the cycle 0, d, 2d, ... and find the longest run of non-members */
    int best = 0, cur = 0, first = -1;
    /* go around twice to handle wrap */
    for (int k = 0; k < 2 * P; k++) {
        int x = (int)((long)k * d % P);
        if (X >> x & 1) { if (cur > best) best = cur; cur = 0; }
        else cur++;
    }
    if (cur > best) best = cur;
    (void)first;
    if (best >= P) return 0; /* empty set */
    return P - best;
}
static int concl(mask A, mask B, mask C, int r) {
    int a = pc(A), b = pc(B), c = pc(C);
    for (int d = 1; d <= (P - 1) / 2; d++) {
        if (span(A, d) <= a + r + 1 && span(B, d) <= b + r + 1 && span(C, d) <= c + r + 1)
            return 1;
    }
    return 0;
}

static long long hypcount[64];
static long long failcount = 0;

static void check_pair(mask A, mask B, mask S) {
    if (S == FULL) return;
    int a = pc(A), b = pc(B), s = pc(S);
    if (b > a) return;
    int r = s - a - b;
    mask C = negm(FULL & ~S);
    int dB = opt_nodB ? 0 : delta(r, B, A, C);
    if (s > a + 2 * b - 3 - dB) return;
    int dC = opt_nodC ? 0 : delta(r, C, A, B);
    if (s > P - r - 3 - dC) return;
    hypcount[r + 1]++;
    if (opt_verbose && r == opt_rprint) {
        printf("HYP p=%d r=%d |A|=%d |B|=%d |C|=%d A=", P, r, a, b, pc(C));
        for (int i = 0; i < P; i++) if (A >> i & 1) printf("%d,", i);
        printf(" B=");
        for (int i = 0; i < P; i++) if (B >> i & 1) printf("%d,", i);
        printf(" C=");
        for (int i = 0; i < P; i++) if (C >> i & 1) printf("%d,", i);
        printf(" concl=%d\n", concl(A, B, C, r));
    }
    if (!concl(A, B, C, r)) {
        failcount++;
        printf("FAIL p=%d r=%d |A|=%d |B|=%d |C|=%d A=", P, r, a, b, pc(C));
        for (int i = 0; i < P; i++) if (A >> i & 1) printf("%d,", i);
        printf(" B=");
        for (int i = 0; i < P; i++) if (B >> i & 1) printf("%d,", i);
        printf(" C=");
        for (int i = 0; i < P; i++) if (C >> i & 1) printf("%d,", i);
        printf("\n");
    }
}

/* DFS over B containing 0, elements added in increasing order. */
static mask curA; static int curAsize;
static void dfs(mask B, int bsize, mask S, int next) {
    check_pair(curA, B, S);
    if (bsize >= curAsize) return;
    for (int x = next; x < P; x++) {
        mask S2 = S | rot(curA, x);
        int s2 = pc(S2);
        if (S2 == FULL) continue;                   /* supersets keep S = G */
        if (s2 > 3 * curAsize - 3) continue;        /* |S| <= |A|+2|B|-3 <= 3|A|-3 */
        if (2 * s2 > P + 2 * curAsize - 3) continue;/* 2|S| <= p+|A|+|B|-3 <= p+2|A|-3 */
        dfs(B | (1u << x), bsize + 1, S2, x + 1);
    }
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: bf p [-nodB] [-nodC] [-nosec] [-v r] [-part k n]\n"); return 1; }
    P = atoi(argv[1]);
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i], "-nodB")) opt_nodB = 1;
        else if (!strcmp(argv[i], "-nodC")) opt_nodC = 1;
        else if (!strcmp(argv[i], "-nosec")) opt_nosec = 1;
        else if (!strcmp(argv[i], "-v") && i + 1 < argc) { opt_verbose = 1; opt_rprint = atoi(argv[i+1]); i++; }
        else if (!strcmp(argv[i], "-part") && i + 2 < argc) { opt_part = atoll(argv[i+1]); opt_nparts = atoll(argv[i+2]); i += 2; }
    }
    if (P < 2 || P > 31) { fprintf(stderr, "p out of range\n"); return 1; }
    for (int q = 2; q * q <= P; q++) if (P % q == 0) { fprintf(stderr, "p not prime\n"); return 1; }
    FULL = (P == 32) ? 0xffffffffu : ((1u << P) - 1);
    size_t nmasks = (size_t)1 << P;
    uint8_t *seen = calloc(nmasks / 8 + 1, 1);
    long long orbits = 0;
    for (size_t m = 1; m < nmasks; m++) {
        if (seen[m >> 3] >> (m & 7) & 1) continue;
        orbits++;
        /* mark the affine orbit of m; m is its least element */
        for (int l = 1; l < P; l++) {
            mask d = dil((mask)m, l);
            for (int t = 0; t < P; t++) {
                mask y = rot(d, t);
                seen[y >> 3] |= (uint8_t)(1u << (y & 7));
            }
        }
        if ((orbits - 1) % opt_nparts != opt_part) continue;
        curA = (mask)m; curAsize = pc(curA);
        dfs(1u, 1, curA, 1);
    }
    printf("p=%d part=%lld/%lld orbits(A)=%lld", P, opt_part, opt_nparts, orbits);
    for (int r = -1; r < 40; r++) if (hypcount[r + 1]) printf(" hyp[r=%d]=%lld", r, hypcount[r + 1]);
    printf(" failures=%lld\n", failcount);
    free(seen);
    return 0;
}
