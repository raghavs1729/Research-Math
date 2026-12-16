// Command fast is an exhaustive verifier for the finite proposition
//
//	FPsmall: for every prime p <= 29 and every pair (A, B) of subsets of Z/p with
//	         Hyp A B and excess A B <= 3, Concl A B holds,
//
// where IsTranslate, CoveredBy, excess, negCompl, delta, Hyp and Concl are the definitions in
// lowdensity/LowDensity/Statement.lean (the source of truth). Their translation is in the section
// "Definitions" below (isTranslate, coveredBy, hypModes, concl).
//
// For each prime it prints, for r = -1..3,
//
//	N(p, r) = sum over the affine orbits O of subsets A of Z/p (one representative A in O) of
//	          #{B subset of Z/p : 0 in B, Hyp A B, excess A B = r},
//
// the number of orbits, and every pair violating Concl. The same search also evaluates three
// weakened hypotheses (positive controls). Modes:
//
//	mode 0: the exact statement;
//	mode 1 (switch 1): the delta term is dropped from the first Hyp inequality (delta_B := 0);
//	mode 2 (switch 2): the delta term is dropped from the second Hyp inequality (delta_C := 0);
//	mode 3 (switch 3): the second clause of delta (the one with 2 <= r) is dropped everywhere.
//
// ENCODING. Z/p = {0, ..., p-1}; a subset X is the bitmask sum_{x in X} 2^x (p <= 29 < 32).
// X + t is a cyclic rotation of the low p bits, uX is computed with byte tables.
//
// REDUCTIONS AND THEIR JUSTIFICATION. Notation: G = Z/p, a = |A|, k = |B|, S = A+B,
// r = |S| - a - k (the excess), C = negCompl A B = -(G \ S), c = |C| = p - |S|.
//
// (R1) Affine symmetry. Fix u != 0 and v, w in G and put A' = uA+v, B' = uB+w. Then
// A'+B' = u(A+B) + (v+w), so |A'+B'| = |A+B|, the excess is unchanged, and A'+B' = G iff A+B = G.
// Also C' := negCompl A' B' = -(G \ (u(A+B)+v+w)) = uC - (v+w). So all three sets are moved by
// affine maps with the same multiplier u; since X = Y + t iff uX+al = (uY+be) + (ut+al-be),
// IsTranslate between any two of A, B, C is preserved, and so are all cardinalities; hence both
// delta values (in every mode) and Hyp are preserved. For Concl: X is contained in
// {al + i d : i < n} iff uX+be is contained in {u al + be + i (ud) : i < n}, and d != 0 iff ud != 0,
// so CoveredBy d L X <-> CoveredBy (ud) L (uX+be), and Concl A' B' <-> Concl A B.
// Consequently (a) it suffices to treat one A per orbit of the affine group {x -> ux+v};
// (b) for that A it suffices to treat the B with 0 in B: every nonempty B has a translate B+w
// containing 0, and (A, B+w) is the image of (A, B) under (u, v, w) = (1, 0, w).
//
// (R1') N(p, r) does not depend on the representatives. If A' = uA+v, then B -> uB is a bijection of
// {B : 0 in B} onto itself and (A', uB) is the image of (A, B) under (u, v, 0), so Hyp and the excess
// agree: #{B : 0 in B, Hyp A' B, excess = r} = #{B : 0 in B, Hyp A B, excess = r}. (Also checked
// numerically: the naive program checks that this count is constant on every orbit for p <= 13,
// and the option -altrep repeats the search with another member of the orbit as representative,
// for all orbits where the chosen affine map does not fix the set; the number is printed.)
//
// (R2) Orbit representatives. The representative of an orbit is its member with the smallest
// bitmask. If a nonempty X has smallest element m > 0, then X - m has bitmask mask(X) >> m, which is
// smaller; so the minimum over the translates of a nonempty set D is attained at a translate D - x
// with x in D, and every representative contains 0. Hence A (with 0 in A) is the representative iff
// mask(uA - x) >= mask(A) for every u != 0 and every x in uA (isOrbitMin). The number of orbits
// found is compared with Burnside's lemma, size by size.
//
// (R3) Necessary conditions used for pruning (valid in all four modes). Hyp gives k <= a. Every
// delta value is 0 or 1 (each switch only replaces a delta by 0 or removes a disjunct), so the
// first Hyp inequality gives |S| <= a + 2k - 3, and the second gives |S| <= p - r - 3 =
// p - |S| + a + k - 3, i.e. 2|S| <= p + a + k - 3. The restriction excess <= R (R = 3 unless
// -rmax is given, see below) gives |S| <= a + k + R. If B_j is a subset of B then A+B_j is a subset of A+B, so an upper bound on |A+B|
// for the final B bounds |A+B_j| for every partial set B_j built on the way to it: these pruning
// conditions are monotone (once violated, they stay violated as B grows).
//
// (R4) Case split. Every pair has either k <= c (Case I) or k > c (Case II).
//
// Case I (k <= c). Then |S| = p - c <= p - k and k <= p - a. The sets B with 0 in B are enumerated
// depth first, adding elements in increasing order; a partial set B_j is abandoned when |A+B_j|
// exceeds the largest of the bounds of (R3) and p - k over the final sizes k >= |B_j| that are still
// possible (k <= min(a, p-a)). Every B with 0 in B is reached through a chain of its own subsets
// containing 0, so no solution is lost. Pairs met here with k > c are left to Case II.
//
// Case II (k > c). By the definition of C, x + y + z != 0 for x in A, y in B, z in C (z is in C iff
// -z is not in A+B). Hence B is contained in M := -(G \ (A+C)) = {y : -y not in A+C}, and
// A+M is contained in G \ (-C) = A+B. Since B is nonempty, A+C != G, and by the Cauchy-Davenport
// theorem |A+C| >= a + c - 1, so |M| = p - |A+C| <= p - a - c + 1 = k + r + 1: B = M \ E with
// |E| = |M| - k <= r + 1 <= R + 1. (The program checks |A+C| >= min(p, a+c-1) every time it relies
// on it and aborts otherwise.) Further |A+C| = p - |M| <= p - k = a + c + r, and r <= R, r <= c - 3
// (second Hyp inequality: c = p - |S| >= r + 3 + delta_C >= r + 3) and k >= c + 1 give
// |A+C| <= min(a+c+R, a+2c-3, p-c-1); also c < k <= a. These bounds are monotone in C, so the sets C
// are enumerated depth first exactly like B in Case I (with 0 in C, see below). For each final C,
// every B = M \ E with |E| <= R+1 and k = |M|-|E| in [c+1, a] and A+B = G \ (-C) (that is,
// negCompl A B = C) is examined. Removing more elements from M can only shrink A+(M\E), so E is only
// enlarged while A+(M\E) = G \ (-C) still holds.
//
// Normalisation in Case II. For fixed A, the set of Case II solutions B is closed under translation
// and negCompl A (B+w) = C - w. For p prime the p translates of a set X with X != empty, X != G are
// pairwise distinct (X + t = X with t != 0 would make X a union of cosets of <t> = G), so C has
// exactly c distinct translates containing 0; the one with the smallest bitmask is the normalised
// one. Each translation class {B+w} of solutions has exactly one member whose C is normalised and
// exactly |B| members containing 0. So the Case II solutions with 0 in B are counted by enumerating
// normalised sets C and adding the weight |B| for each solution B found; Concl and Hyp are
// translation invariant by (R1), so testing that one member decides the whole class.
//
// Option -shift t (default 0) moves the boundary between the two cases: Case I is k <= c + t and
// Case II is k > c + t. The arguments above go through with c replaced by c + t where the case
// condition is used: Case I gives |S| = p - c <= p - k + t and k <= p - a + t; Case II gives
// |A+C| <= p - k <= p - c - t - 1, c <= a - t - 1 and |E| = |M| - k <= |M| - c - t - 1 (the bound
// |E| <= R + 1 does not use the case condition). The results must not depend on t; comparing several
// values of t cross-checks the Case II machinery on different sets of pairs.
//
// Option -rmax R (default 3) treats every excess r <= R (used for the extension to r = 4, 5). In
// the arguments above r <= 3 was used only for |S| <= a + k + 3 (now a + k + R) and, in Case II, for
// |E| <= r + 1 <= 4 and |A+C| <= a + c + r <= a + c + 3 (now |E| <= R + 1 and |A+C| <= a + c + R);
// everything else comes from Hyp, the case condition or Cauchy-Davenport. So the constants 3 and 4
// of the search become R and R + 1, and with R = 3 the program is exactly the r <= 3 verifier.
// Remark: Hyp gives |B| >= r + 3 and |C| >= r + 3 (shown in (R3), (R4)), |A| >= |B| and
// |A| + |B| + |C| = p - r, hence p >= 4r + 9: r = 4 and r = 5 can occur only for p = 29 (r = 5 only
// with |A| = |B| = |C| = 8), so N(p, 4) = N(p, 5) = 0 for p <= 23.
//
// Option -rmin q (default -1 = off; only with -split=false) counts only the pairs with r >= q. For
// such a pair c >= r + 3 >= q + 3, so |S| <= p - q - 3, and a + k = p - r - c <= p - 2q - 3; both are
// added to the bounds of the search over B. This gives a check of the pairs with r >= 4 at p = 29
// that does not use Case II.
//
// Every candidate pair that survives the pruning is re-checked with the full literal Hyp (hypModes).
package main

import (
	"bufio"
	"flag"
	"fmt"
	"math/bits"
	"os"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
)

const nModes = 4

const maxR = 9 // largest admissible value of -rmax

var modeNames = [nModes]string{
	"mode0 (exact statement)",
	"mode1 (switch 1: delta_B dropped from the first Hyp inequality)",
	"mode2 (switch 2: delta_C dropped from the second Hyp inequality)",
	"mode3 (switch 3: clause with 2 <= r dropped from delta everywhere)",
}

func pc(x uint32) int { return bits.OnesCount32(x) }

func b2i(b bool) int {
	if b {
		return 1
	}
	return 0
}

func imin(x int, ys ...int) int {
	for _, y := range ys {
		if y < x {
			x = y
		}
	}
	return x
}

func imax(x int, ys ...int) int {
	for _, y := range ys {
		if y > x {
			x = y
		}
	}
	return x
}

// ------------------------------------------------------------------------------------------------
// Arithmetic on subsets of Z/p.

type field struct {
	p    int
	full uint32
	inv  [32]int
	dil  [32][4][256]uint32 // dil[u][i][b]: u * (the elements 8i..8i+7 encoded by the byte b)
}

func newField(p int) *field {
	f := &field{p: p, full: uint32(1)<<uint(p) - 1}
	for u := 1; u < p; u++ {
		for v := 1; v < p; v++ {
			if u*v%p == 1 {
				f.inv[u] = v
			}
		}
		for i := 0; i < 4; i++ {
			for byt := 0; byt < 256; byt++ {
				var m uint32
				for bit := 0; bit < 8; bit++ {
					x := 8*i + bit
					if x < p && byt>>uint(bit)&1 == 1 {
						m |= uint32(1) << uint(u*x%p)
					}
				}
				f.dil[u][i][byt] = m
			}
		}
	}
	return f
}

// tr returns X + t for 0 <= t < p.
func (f *field) tr(m uint32, t int) uint32 {
	if t == 0 {
		return m
	}
	return (m<<uint(t) | m>>uint(f.p-t)) & f.full
}

// dilate returns uX for 1 <= u < p.
func (f *field) dilate(m uint32, u int) uint32 {
	d := &f.dil[u]
	return d[0][m&0xff] | d[1][m>>8&0xff] | d[2][m>>16&0xff] | d[3][m>>24]
}

// neg returns -X.
func (f *field) neg(m uint32) uint32 { return f.dilate(m, f.p-1) }

// sumset returns A + B.
func (f *field) sumset(A, B uint32) uint32 {
	var S uint32
	for t := B; t != 0; t &= t - 1 {
		S |= f.tr(A, bits.TrailingZeros32(t))
	}
	return S
}

// minTranslate returns the smallest bitmask among the translates of X.
func (f *field) minTranslate(m uint32) uint32 {
	best := m
	for t := 1; t < f.p; t++ {
		if y := f.tr(m, t); y < best {
			best = y
		}
	}
	return best
}

// canonPair returns the lexicographically smallest (mask(uA+v), mask(uB+w)) over u != 0 and all
// v, w. For fixed u, v and w vary independently, so the minimum over (v, w) is
// (minTranslate(uA), minTranslate(uB)).
func (f *field) canonPair(A, B uint32) (uint32, uint32) {
	bestA, bestB := ^uint32(0), ^uint32(0)
	for u := 1; u < f.p; u++ {
		x := f.minTranslate(f.dilate(A, u))
		y := f.minTranslate(f.dilate(B, u))
		if x < bestA || (x == bestA && y < bestB) {
			bestA, bestB = x, y
		}
	}
	return bestA, bestB
}

// isOrbitMin reports whether the nonempty set m (with 0 in m) has the smallest bitmask in its
// orbit under x -> ux+v; see (R2).
func (f *field) isOrbitMin(m uint32) bool {
	p := f.p
	for u := 1; u < p; u++ {
		d := f.dilate(m, u)
		for t := d; t != 0; t &= t - 1 {
			x := bits.TrailingZeros32(t)
			if f.tr(d, (p-x)%p) < m {
				return false
			}
		}
	}
	return true
}

// ------------------------------------------------------------------------------------------------
// Definitions of Statement.lean.

// isTranslate decides IsTranslate X Y: exists t with X = {y + t : y in Y}.
func (f *field) isTranslate(X, Y uint32) bool {
	for t := 0; t < f.p; t++ {
		if f.tr(Y, t) == X {
			return true
		}
	}
	return false
}

// arcLen returns, for a nonempty Y, the least n such that Y lies in {b, b+1, ..., b+n-1} for some b,
// namely p - g + 1 where g is the largest gap between cyclically consecutive elements of Y
// (g = p when |Y| = 1).
func (f *field) arcLen(Y uint32) int {
	first := bits.TrailingZeros32(Y)
	prev, maxGap := first, 0
	for t := Y & (Y - 1); t != 0; t &= t - 1 {
		x := bits.TrailingZeros32(t)
		if x-prev > maxGap {
			maxGap = x - prev
		}
		prev = x
	}
	if g := first + f.p - prev; g > maxGap {
		maxGap = g
	}
	return f.p - maxGap + 1
}

// coveredBy decides CoveredBy d L X for d != 0: exists al in Z/p and n in N with n <= L and X
// contained in {al + i d : 0 <= i < n}. Multiplication by d^-1 is a bijection of Z/p mapping
// {al + i d : i < n} onto {al/d + i : i < n}, and al/d runs over Z/p with al; so the condition says
// that Y = d^-1 X lies in some n <= L consecutive residues. Those sets grow with n and are all of Z/p
// for n >= p. For nonempty Y the least possible n is arcLen(Y) (<= p), so the condition is
// arcLen(Y) <= L. For X empty, n = 0 works iff L >= 0.
func (f *field) coveredBy(d, L int, X uint32) bool {
	if X == 0 {
		return L >= 0
	}
	return f.arcLen(f.dilate(X, f.inv[d])) <= L
}

// hypModes evaluates Hyp A B in the four modes: bit m of the result is set iff Hyp holds in mode m.
// It also returns excess A B.
func (f *field) hypModes(A, B uint32) (uint8, int) {
	p := f.p
	S := f.sumset(A, B)
	a, k, s := pc(A), pc(B), pc(S)
	r := s - a - k // excess A B
	// A.Nonempty, B.Nonempty, A + B != univ, B.card <= A.card
	if a == 0 || k == 0 || S == f.full || k > a {
		return 0, r
	}
	C := f.neg(f.full &^ S) // negCompl A B = -(G \ (A+B))
	c := pc(C)
	// delta r X Y Z = 1 iff (0 <= r and (IsTranslate X Y or IsTranslate X Z)) or
	//                       (2 <= r and IsTranslate Y Z and |Y| = r+4 and |Z| = r+4).
	// First inequality: delta r B A C (X=B, Y=A, Z=C). Second: delta r C A B (X=C, Y=A, Z=B).
	bCl1 := 0 <= r && (f.isTranslate(B, A) || f.isTranslate(B, C))
	bCl2 := 2 <= r && f.isTranslate(A, C) && a == r+4 && c == r+4
	cCl1 := 0 <= r && (f.isTranslate(C, A) || f.isTranslate(C, B))
	cCl2 := 2 <= r && f.isTranslate(A, B) && a == r+4 && k == r+4
	var res uint8
	for m := 0; m < nModes; m++ {
		var dB, dC int
		switch m {
		case 0:
			dB, dC = b2i(bCl1 || bCl2), b2i(cCl1 || cCl2)
		case 1:
			dB, dC = 0, b2i(cCl1 || cCl2)
		case 2:
			dB, dC = b2i(bCl1 || bCl2), 0
		case 3:
			dB, dC = b2i(bCl1), b2i(cCl1)
		}
		// |A+B| <= |A| + 2|B| - 3 - delta_B  and  |A+B| <= p - r - 3 - delta_C
		if s <= a+2*k-3-dB && s <= p-r-3-dC {
			res |= 1 << uint(m)
		}
	}
	return res, r
}

// concl evaluates Concl A B: there is d != 0 such that A, B and C = negCompl A B are covered by
// progressions of difference d with at most |A|+r+1, |B|+r+1 and |C|+r+1 terms (r = excess A B).
func (f *field) concl(A, B uint32) bool {
	S := f.sumset(A, B)
	C := f.neg(f.full &^ S)
	r := pc(S) - pc(A) - pc(B)
	LA, LB, LC := pc(A)+r+1, pc(B)+r+1, pc(C)+r+1
	for d := 1; d < f.p; d++ {
		if f.coveredBy(d, LA, A) && f.coveredBy(d, LB, B) && f.coveredBy(d, LC, C) {
			return true
		}
	}
	return false
}

// ------------------------------------------------------------------------------------------------
// Accumulation of results.

type example struct {
	A, B uint32
	r    int
}

type acc struct {
	N, F      [nModes][maxR + 2]int64 // index r+1
	pairs     [nModes]int64    // solutions met (one per pair (A, B) actually examined)
	failPairs [nModes]int64
	orbitsSol [nModes]int64 // orbits of A having at least one solution
	ex        [nModes][]example
	nodes     int64
	cdChecks  int64
	altUsed   int64 // orbits searched with a representative other than the minimal one
	lines     map[string]struct{}
}

const maxExamples = 3 // examples kept per switch mode (mode 0 keeps every failure)

func newAcc() *acc { return &acc{lines: map[string]struct{}{}} }

func exLess(x, y example) bool {
	sx, sy := pc(x.A)+pc(x.B), pc(y.A)+pc(y.B)
	if sx != sy {
		return sx < sy
	}
	if x.A != y.A {
		return x.A < y.A
	}
	return x.B < y.B
}

func (ac *acc) addExample(m int, e example) {
	ac.ex[m] = append(ac.ex[m], e)
	sort.Slice(ac.ex[m], func(i, j int) bool { return exLess(ac.ex[m][i], ac.ex[m][j]) })
	if m != 0 && len(ac.ex[m]) > maxExamples {
		ac.ex[m] = ac.ex[m][:maxExamples]
	}
}

func (ac *acc) record(f *field, A, B uint32, r int, w int64, modes uint8, ok, dump bool) {
	var cA, cB uint32
	if dump {
		cA, cB = f.canonPair(A, B)
	}
	for m := 0; m < nModes; m++ {
		if modes>>uint(m)&1 == 0 {
			continue
		}
		ac.N[m][r+1] += w
		ac.pairs[m]++
		if !ok {
			ac.F[m][r+1] += w
			ac.failPairs[m]++
			Bn := f.tr(B, (f.p-bits.TrailingZeros32(B))%f.p) // translate of B containing 0
			ac.addExample(m, example{A, Bn, r})
		}
		if dump {
			ac.lines[fmt.Sprintf("V %d %d %d %d", m, r, cA, cB)] = struct{}{}
			if !ok {
				ac.lines[fmt.Sprintf("X %d %d %d %d", m, r, cA, cB)] = struct{}{}
			}
		}
	}
}

func (ac *acc) merge(o *acc) {
	for m := 0; m < nModes; m++ {
		for i := range ac.N[m] {
			ac.N[m][i] += o.N[m][i]
			ac.F[m][i] += o.F[m][i]
		}
		ac.pairs[m] += o.pairs[m]
		ac.failPairs[m] += o.failPairs[m]
		ac.orbitsSol[m] += o.orbitsSol[m]
		for _, e := range o.ex[m] {
			ac.addExample(m, e)
		}
	}
	ac.nodes += o.nodes
	ac.cdChecks += o.cdChecks
	ac.altUsed += o.altUsed
	for l := range o.lines {
		ac.lines[l] = struct{}{}
	}
}

// ------------------------------------------------------------------------------------------------
// The search for one representative A.

type search struct {
	f     *field
	p     int
	split bool
	shift int
	rmax  int // pairs with excess r <= rmax are treated (3 for the original statement)
	rmin  int // -1, or (search over B only) only pairs with r >= rmin are counted
	dump  bool
	A     uint32
	a     int
	rotA  [32]uint32
	kmaxI int
	UB    [34]int // UB[j]: bound on |A+B_j| for a partial B_j with |B_j| = j
	cmax  int
	UC    [34]int // UC[j]: bound on |A+C_j| for a partial C_j with |C_j| = j (Case II)
	UCown [34]int // UCown[c]: bound on |A+C| for a final C with |C| = c (Case II)
	found uint8
	ac    *acc
}

func (s *search) setA(A uint32) {
	p := s.p
	s.A, s.a = A, pc(A)
	for t := 0; t < p; t++ {
		s.rotA[t] = s.f.tr(A, t)
	}
	a := s.a
	for j := range s.UB {
		s.UB[j], s.UC[j], s.UCown[j] = -1, -1, -1
	}
	// Final sizes of B: 1 <= k <= kmaxI.
	s.kmaxI = a // Hyp: |B| <= |A|
	if s.split {
		s.kmaxI = imin(a, p-a+s.shift) // Case I: k <= c + t = p - |A+B| + t <= p - a + t
	} else if s.rmin >= 0 {
		s.kmaxI = imin(a, p-2*s.rmin-3-a) // -rmin: a + k <= p - 2q - 3
	}
	for k := 1; k <= s.kmaxI; k++ {
		u := imin(a+k+s.rmax, a+2*k-3, (p+a+k-3)/2) // (R3); p+a+k-3 >= 0
		if s.split {
			u = imin(u, p-k+s.shift) // Case I: |A+B| = p - c <= p - k + t
		} else if s.rmin >= 0 {
			u = imin(u, p-s.rmin-3) // -rmin: c >= r + 3 >= q + 3
		}
		for j := 1; j <= k; j++ {
			s.UB[j] = imax(s.UB[j], u)
		}
	}
	// Case II: final sizes of C: 1 <= c <= a-t-1 (c + t < k <= a).
	s.cmax = 0
	if s.split {
		s.cmax = imin(a-s.shift-1, p)
		for c := 1; c <= s.cmax; c++ {
			u := imin(a+c+s.rmax, a+2*c-3, p-c-s.shift-1) // (R4), Case II
			s.UCown[c] = u
			for j := 1; j <= c; j++ {
				s.UC[j] = imax(s.UC[j], u)
			}
		}
	}
}

func (s *search) run(A uint32) {
	s.setA(A)
	s.found = 0
	if s.kmaxI >= 1 && s.a <= s.UB[1] {
		s.dfsB(1, A, 1, 0)
	}
	if s.cmax >= 1 && s.a <= s.UC[1] {
		s.dfsC(1, A, 1, 0)
	}
	for m := 0; m < nModes; m++ {
		if s.found>>uint(m)&1 == 1 {
			s.ac.orbitsSol[m]++
		}
	}
}

// sumA returns A + X.
func (s *search) sumA(X uint32) uint32 {
	var S uint32
	for t := X; t != 0; t &= t - 1 {
		S |= s.rotA[bits.TrailingZeros32(t)]
	}
	return S
}

// dfsB visits B (0 in B, |B| = j, largest element last) with S = A + B.
func (s *search) dfsB(B, S uint32, j, last int) {
	s.ac.nodes++
	if !s.split || j <= s.p-pc(S)+s.shift { // Case I: k <= c + t (without the split: every B)
		s.evaluate(B, S, j, 1)
	}
	if j >= s.kmaxI {
		return
	}
	lim := s.UB[j+1]
	for x := last + 1; x < s.p; x++ {
		S2 := S | s.rotA[x]
		if pc(S2) <= lim {
			s.dfsB(B|uint32(1)<<uint(x), S2, j+1, x)
		}
	}
}

// dfsC visits C (0 in C, |C| = j, largest element last) with T = A + C (Case II).
func (s *search) dfsC(C, T uint32, j, last int) {
	s.ac.nodes++
	s.leafC(C, T, j)
	if j >= s.cmax {
		return
	}
	lim := s.UC[j+1]
	for x := last + 1; x < s.p; x++ {
		T2 := T | s.rotA[x]
		if pc(T2) <= lim {
			s.dfsC(C|uint32(1)<<uint(x), T2, j+1, x)
		}
	}
}

// leafC treats C as the final set negCompl A B of a Case II solution.
func (s *search) leafC(C, T uint32, c int) {
	f, p, a := s.f, s.p, s.a
	t := pc(T)
	if t > s.UCown[c] {
		return
	}
	// Normalisation: C is the smallest-bitmask translate of itself among those containing 0.
	for y := C &^ 1; y != 0; y &= y - 1 {
		if f.tr(C, p-bits.TrailingZeros32(y)) < C {
			return
		}
	}
	if T == f.full {
		return // M would be empty
	}
	s.ac.cdChecks++
	if t < imin(p, a+c-1) {
		panic(fmt.Sprintf("Cauchy-Davenport violated: p=%d A=%#x C=%#x", p, s.A, C))
	}
	M := f.full &^ f.neg(T)      // M = -(G \ (A+C)) = {y : -y not in A+C}
	target := f.full &^ f.neg(C) // G \ (-C): the sumset A+B of every solution B with this C
	if s.sumA(M) != target {
		return
	}
	m := pc(M)
	emin := imax(0, m-a)              // k = m - |E| <= a
	emax := imin(s.rmax+1, m-c-s.shift-1, m+a+c-p+s.rmax) // |E| <= r+1 <= R+1; k >= c+t+1; r = p-c-a-m+|E| <= R
	if emin > emax {
		return
	}
	var el [32]int
	n := 0
	for y := M; y != 0; y &= y - 1 {
		el[n] = bits.TrailingZeros32(y)
		n++
	}
	s.enumE(el[:n], 0, 0, 0, M, target, emin, emax)
}

// enumE runs over the sets E of elements of M with |E| <= emax (each once, elements in increasing
// order), enlarging E only while A + (M \ E) = target.
func (s *search) enumE(el []int, start, size int, E, M, target uint32, emin, emax int) {
	B := M &^ E
	SB := s.sumA(B)
	if SB != target {
		return
	}
	if size >= emin {
		k := pc(B)
		s.evaluate(B, SB, k, int64(k))
	}
	if size == emax {
		return
	}
	for i := start; i < len(el); i++ {
		s.enumE(el, i+1, size+1, E|uint32(1)<<uint(el[i]), M, target, emin, emax)
	}
}

// evaluate examines the pair (A, B) with S = A + B, |B| = k, counted with weight w.
func (s *search) evaluate(B, S uint32, k int, w int64) {
	p, a := s.p, s.a
	if S == s.f.full || k > a {
		return
	}
	sz := pc(S)
	r := sz - a - k
	if r > s.rmax {
		return
	}
	if r < -1 {
		panic(fmt.Sprintf("Cauchy-Davenport violated: p=%d A=%#x B=%#x", p, s.A, B))
	}
	if r < s.rmin {
		return
	}
	if sz > a+2*k-3 || 2*sz > p+a+k-3 { // implied by Hyp in every mode, see (R3)
		return
	}
	modes, r2 := s.f.hypModes(s.A, B)
	if r2 != r {
		panic("excess mismatch")
	}
	if modes == 0 {
		return
	}
	ok := s.f.concl(s.A, B)
	s.ac.record(s.f, s.A, B, r, w, modes, ok, s.dump)
	s.found |= modes
}

// ------------------------------------------------------------------------------------------------
// Orbits.

// forEachRep calls visit for the representative (R2) of every orbit of a-element subsets.
func forEachRep(f *field, a int, visit func(uint32)) {
	p := f.p
	if a < 1 || a > p {
		return
	}
	if a == 1 {
		if f.isOrbitMin(1) {
			visit(1)
		}
		return
	}
	// x runs over the subsets of {1..p-1} (shifted down by one) with a-1 elements (Gosper's hack).
	x := uint32(1)<<uint(a-1) - 1
	limit := uint32(1) << uint(p-1)
	for x < limit {
		m := x<<1 | 1
		if f.isOrbitMin(m) {
			visit(m)
		}
		c := x & -x
		rr := x + c
		x = (((rr ^ x) >> 2) / c) | rr
	}
}

// burnside returns the number of orbits of a-element subsets (a = 0..p) under x -> ux+v.
// Cycle types: identity (p fixed points); x -> x+v, v != 0 (one p-cycle); x -> ux+v with u != 1
// (one fixed point v/(1-u) and (p-1)/ord(u) cycles of length ord(u); p maps for each u).
func burnside(p int) ([]int64, int64) {
	binom := make([][]int64, p+1)
	for n := 0; n <= p; n++ {
		binom[n] = make([]int64, p+1)
		binom[n][0] = 1
		for j := 1; j <= n; j++ {
			binom[n][j] = binom[n-1][j-1]
			if j <= n-1 {
				binom[n][j] += binom[n-1][j]
			}
		}
	}
	tot := make([]int64, p+1)
	for a := 0; a <= p; a++ {
		tot[a] += binom[p][a]
	}
	tot[0] += int64(p - 1)
	tot[p] += int64(p - 1)
	for u := 2; u < p; u++ {
		o := 1
		for x := u; x != 1; x = x * u % p {
			o++
		}
		poly := make([]int64, p+1)
		poly[0], poly[1] = 1, 1 // the fixed point: 1 + z
		for i := 0; i < (p-1)/o; i++ {
			np := make([]int64, p+1)
			for d := 0; d <= p; d++ {
				np[d] += poly[d]
				if d+o <= p {
					np[d+o] += poly[d]
				}
			}
			poly = np
		}
		for a := 0; a <= p; a++ {
			tot[a] += int64(p) * poly[a]
		}
	}
	G := int64(p * (p - 1))
	orbits := make([]int64, p+1)
	var total int64
	for a := 0; a <= p; a++ {
		if tot[a]%G != 0 {
			panic("Burnside count not divisible")
		}
		orbits[a] = tot[a] / G
		total += orbits[a]
	}
	return orbits, total
}

// altRep returns another member of the orbit of the representative m (used with -altrep).
func altRep(f *field, m uint32) uint32 {
	p := f.p
	u := 1 + int(m%uint32(p-1))
	v := int((m / 7) % uint32(p))
	return f.tr(f.dilate(m, u), v)
}

// ------------------------------------------------------------------------------------------------

type options struct {
	split   bool
	shift   int
	rmax    int
	rmin    int
	altrep  bool
	dump    string
	workers int
}

func setString(X uint32, p int) string {
	var parts []string
	for x := 0; x < p; x++ {
		if X>>uint(x)&1 == 1 {
			parts = append(parts, strconv.Itoa(x))
		}
	}
	return "{" + strings.Join(parts, ",") + "}"
}

func joinInts(v []int64) string {
	parts := make([]string, len(v))
	for i, x := range v {
		parts[i] = strconv.FormatInt(x, 10)
	}
	return strings.Join(parts, ",")
}

func runPrime(p int, o options, out *bufio.Writer) {
	start := time.Now()
	f := newField(p)
	burn, burnTotal := burnside(p)

	var orbitCount [33]int64
	reps := make(chan []uint32, 64)
	go func() {
		batch := make([]uint32, 0, 256)
		for a := 1; a <= p-1; a++ { // A = empty and A = G never satisfy Hyp
			forEachRep(f, a, func(m uint32) {
				orbitCount[a]++
				batch = append(batch, m)
				if len(batch) == cap(batch) {
					reps <- batch
					batch = make([]uint32, 0, 256)
				}
			})
		}
		if len(batch) > 0 {
			reps <- batch
		}
		close(reps)
	}()
	accs := make([]*acc, o.workers)
	var wg sync.WaitGroup
	for w := range accs {
		accs[w] = newAcc()
		wg.Add(1)
		go func(ac *acc) {
			defer wg.Done()
			s := &search{f: f, p: p, split: o.split, shift: o.shift, rmax: o.rmax, rmin: o.rmin, dump: o.dump != "", ac: ac}
			for batch := range reps {
				for _, m := range batch {
					A := m
					if o.altrep {
						A = altRep(f, m)
						if A != m {
							ac.altUsed++
						}
					}
					s.run(A)
				}
			}
		}(accs[w])
	}
	wg.Wait()
	ac := newAcc()
	for _, x := range accs {
		ac.merge(x)
	}
	elapsed := time.Since(start)

	// Orbit counts versus Burnside.
	orbitCount[0], orbitCount[p] = 1, 1 // the empty set and G
	var total int64
	orbitsOK := true
	for a := 0; a <= p; a++ {
		total += orbitCount[a]
		if orbitCount[a] != burn[a] {
			orbitsOK = false
		}
	}
	fmt.Fprintf(out, "=== p = %d ===\n", p)
	fmt.Fprintf(out, "affine orbits of subsets of Z/%d: %d (Burnside: %d, sizes 0..p agree: %v)\n",
		p, total, burnTotal, orbitsOK && total == burnTotal)
	if !orbitsOK || total != burnTotal {
		fmt.Fprintf(out, "ERROR: orbit enumeration disagrees with Burnside\n")
	}
	bySize := make([]int64, p+1)
	for a := 0; a <= p; a++ {
		bySize[a] = orbitCount[a]
	}
	fmt.Fprintf(out, "orbits by size a=0..%d: %s\n", p, joinInts(bySize))
	fmt.Fprintf(out, "search: split=%v shift=%d altrep=%v (non-minimal representative used for %d orbits) workers=%d nodes=%d CD-checks=%d time=%.3fs\n",
		o.split, o.shift, o.altrep, ac.altUsed, o.workers, ac.nodes, ac.cdChecks, elapsed.Seconds())
	if o.rmax != 3 || o.rmin != -1 {
		fmt.Fprintf(out, "excess range treated: %d <= r <= %d\n", imax(-1, o.rmin), o.rmax)
	}
	fmt.Fprintf(out, "ORBITS p=%d total=%d\n", p, total)
	nr := o.rmax + 2 // entries r = -1..rmax
	rs := make([]string, 0, nr)
	for r := -1; r <= o.rmax; r++ {
		rs = append(rs, strconv.Itoa(r))
	}
	for m := 0; m < nModes; m++ {
		var sumN int64
		for i := 0; i < nr; i++ {
			sumN += ac.N[m][i]
		}
		fmt.Fprintf(out, "%s\n", modeNames[m])
		fmt.Fprintf(out, "  N(p,r) for r=%s: %s (sum %d); pairs examined %d; orbits of A with a solution %d\n",
			strings.Join(rs, ","), joinInts(ac.N[m][:nr]), sumN, ac.pairs[m], ac.orbitsSol[m])
		if ac.failPairs[m] == 0 {
			fmt.Fprintf(out, "  Concl failures: none\n")
		} else {
			fmt.Fprintf(out, "  Concl FAILURES: weighted count F(p,r) for r=-1..%d: %s; pairs examined failing %d\n",
				o.rmax, joinInts(ac.F[m][:nr]), ac.failPairs[m])
			for _, e := range ac.ex[m] {
				S := f.sumset(e.A, e.B)
				C := f.neg(f.full &^ S)
				fmt.Fprintf(out, "    FAIL p=%d r=%d A=%s B=%s |A|=%d |B|=%d A+B=%s C=%s\n",
					p, e.r, setString(e.A, p), setString(e.B, p), pc(e.A), pc(e.B), setString(S, p), setString(C, p))
			}
		}
		fmt.Fprintf(out, "COUNTS p=%d mode=%d N=%s F=%s\n", p, m, joinInts(ac.N[m][:nr]), joinInts(ac.F[m][:nr]))
	}
	out.Flush()
	if o.dump != "" {
		lines := make([]string, 0, len(ac.lines))
		for l := range ac.lines {
			lines = append(lines, l)
		}
		sort.Strings(lines)
		fn := fmt.Sprintf("%s_p%d.txt", o.dump, p)
		fh, err := os.Create(fn)
		if err != nil {
			panic(err)
		}
		w := bufio.NewWriter(fh)
		for _, l := range lines {
			fmt.Fprintln(w, l)
		}
		w.Flush()
		fh.Close()
	}
}

func isPrime(n int) bool {
	if n < 2 {
		return false
	}
	for d := 2; d*d <= n; d++ {
		if n%d == 0 {
			return false
		}
	}
	return true
}

func main() {
	primes := flag.String("p", "2,3,5,7,11,13,17,19,23,29", "comma-separated primes, each <= 29")
	split := flag.Bool("split", true, "Case I / Case II split (false: depth-first search over B only)")
	shift := flag.Int("shift", 0, "Case I is |B| <= |C| + shift, Case II is |B| > |C| + shift")
	rmax := flag.Int("rmax", 3, "treat the pairs with excess r <= rmax (3: the statement FPsmall)")
	rmin := flag.Int("rmin", -1, "with -split=false only: count only the pairs with excess r >= rmin")
	altrep := flag.Bool("altrep", false, "use another member of each orbit as its representative")
	dump := flag.String("dump", "", "file prefix: write the classes of all solutions/failures to <prefix>_p<p>.txt")
	workers := flag.Int("workers", 1, "number of worker threads")
	flag.Parse()
	if *workers < 1 {
		*workers = 1
	}
	if *rmax < -1 || *rmax > maxR || *rmin < -1 || *rmin > *rmax || (*rmin >= 0 && *split) {
		fmt.Fprintf(os.Stderr, "need -1 <= rmax <= %d, -1 <= rmin <= rmax, and -rmin only with -split=false\n", maxR)
		os.Exit(2)
	}
	runtime.GOMAXPROCS(*workers)
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	for _, ps := range strings.Split(*primes, ",") {
		p, err := strconv.Atoi(strings.TrimSpace(ps))
		if err != nil || !isPrime(p) || p > 29 {
			fmt.Fprintf(os.Stderr, "bad prime %q\n", ps)
			os.Exit(2)
		}
		runPrime(p, options{split: *split, shift: *shift, rmax: *rmax, rmin: *rmin, altrep: *altrep, dump: *dump, workers: *workers}, out)
	}
}
