// Command naive is the slow reference used to validate the fast verifier (../fast).
//
// It enumerates ALL pairs (A, B) of subsets of Z/p (2^p * 2^p pairs: no symmetry reduction and no
// pruning of the enumeration) and evaluates the definitions of
// lowdensity/LowDensity/Statement.lean literally, with set operations done element by element
// (functions add, negCompl, isTranslate, coveredBy, delta, hyp, concl below).
//
// Modes: 0 = exact statement; 1 = delta_B dropped from the first Hyp inequality; 2 = delta_C dropped
// from the second Hyp inequality; 3 = the clause with 2 <= r dropped from delta everywhere.
//
// Output, per mode and r = -1..3:
//
//	N(p, r) = (1/(p(p-1))) * sum over all pairs (A, B) with 0 in B, Hyp A B, excess = r of |Stab(A)|,
//
// where Stab(A) is the stabiliser of A in the affine group {x -> ux+v} (order p(p-1)), computed by
// brute force. Justification: n(A) = #{B : 0 in B, Hyp A B, excess A B = r} is constant on orbits
// (this program checks it for every A and every group element), and by orbit-stabiliser
// |O(A)| = p(p-1)/|Stab(A)|, so sum_A n(A)|Stab(A)|/(p(p-1)) = sum_O sum_{A in O} n(A)/|O| =
// sum_O n(A_O), which is the definition of N(p, r). F(p, r) is the same sum restricted to pairs
// with "not Concl A B". The number of orbits is sum_A |Stab(A)|/(p(p-1)).
//
// With -dump it writes, for every class of pairs under (A, B) -> (uA+v, uB+w) that contains a pair
// satisfying Hyp (in mode m) with excess r <= 3, the line "V m r A B" for the class member (A, B)
// with the lexicographically smallest pair of bitmasks, and "X m r A B" if Concl fails.
//
// With -checkA/-checkB it only evaluates Hyp (all modes), the excess and Concl for one given pair.
//
// -rmax R (default 3) treats the excess range r <= R instead of r <= 3 (the extension to r = 4, 5).
//
// -checkfile F re-evaluates every line "V m r A B" / "X m r A B" of a class list F written by -dump
// (of this program or of the fast one) with the literal definitions: Hyp A B must hold in mode m with
// excess A B = r, and Concl A B must fail exactly for the classes that have an X line.
//
// Faster variants, used beyond p = 13 (both are cross-checked against the default at p <= 13):
//
//	-dp    still enumerates every pair, but for each A computes A+B for all B at once with the
//	       recurrence A + B = (A + B') ∪ (A + x), where x is the smallest element of B and
//	       B' = B \ {x} (A + empty = empty), instead of the double loop over elements.
//	-reps  lets A run over one set per affine orbit only, namely the member with the smallest
//	       bitmask (found by brute force over all p(p-1) maps), and B over all subsets; then
//	       N(p, r) = sum over these A of #{B : 0 in B, Hyp A B, excess = r} directly, by definition.
//	       (Reduction (R1) of the fast program; the orbit invariance itself is checked by the
//	       default mode at p <= 13.)
package main

import (
	"bufio"
	"flag"
	"fmt"
	"os"
	"sort"
	"strconv"
	"strings"
	"time"
)

const nModes = 4

const maxR = 9 // largest admissible -rmax

var p int

var rmax = 3 // pairs with excess r <= rmax are treated

type set = uint32 // bit x is set iff x is in the set; all operations below loop over elements

func mem(X set, x int) bool { return (X>>uint(x))&1 == 1 }

func single(x int) set { return set(1) << uint(x) }

func modp(x int) int {
	x %= p
	if x < 0 {
		x += p
	}
	return x
}

func card(X set) int {
	n := 0
	for x := 0; x < p; x++ {
		if mem(X, x) {
			n++
		}
	}
	return n
}

func univ() set {
	var U set
	for x := 0; x < p; x++ {
		U |= single(x)
	}
	return U
}

// image returns {g(x) mod p : x in X}.
func image(X set, g func(int) int) set {
	var Y set
	for x := 0; x < p; x++ {
		if mem(X, x) {
			Y |= single(modp(g(x)))
		}
	}
	return Y
}

// add returns A + B = {x + y : x in A, y in B}.
func add(A, B set) set {
	var S set
	for x := 0; x < p; x++ {
		if !mem(A, x) {
			continue
		}
		for y := 0; y < p; y++ {
			if mem(B, y) {
				S |= single(modp(x + y))
			}
		}
	}
	return S
}

func compl(X set) set {
	var Y set
	for x := 0; x < p; x++ {
		if !mem(X, x) {
			Y |= single(x)
		}
	}
	return Y
}

func subset(X, Y set) bool {
	for x := 0; x < p; x++ {
		if mem(X, x) && !mem(Y, x) {
			return false
		}
	}
	return true
}

// IsTranslate X Y := exists t : ZMod p, X = Y.image (fun y => y + t)
func isTranslate(X, Y set) bool {
	for t := 0; t < p; t++ {
		tt := t
		if X == image(Y, func(y int) int { return y + tt }) {
			return true
		}
	}
	return false
}

// CoveredBy d L X := exists (a : ZMod p) (n : Nat), (n : Int) <= L and
//
//	X ⊆ (Finset.range n).image (fun i => a + (i : ZMod p) * d)
//
// n runs over 0..L (L <= p + 4 in all calls here; no n exists when L < 0). For each a the set
// P_n = (range n).image (i -> a + i d) is built for n = 0, 1, ..., L by adding a + (n mod p) d,
// and covered = |X ∩ P_n| is maintained, so that X ⊆ P_n iff covered = |X|.
func coveredBy(d, L int, X set) bool {
	nX := card(X)
	for a := 0; a < p; a++ {
		var P set
		covered := 0
		for n := 0; n <= L; n++ {
			if covered == nX {
				return true
			}
			y := modp(a + (n%p)*d)
			if !mem(P, y) {
				P |= single(y)
				if mem(X, y) {
					covered++
				}
			}
		}
	}
	return false
}

// excess A B := |A+B| - |A| - |B|
func excess(A, B set) int { return card(add(A, B)) - card(A) - card(B) }

// negCompl A B := ((A + B)ᶜ).image (fun x => -x)
func negCompl(A, B set) set { return image(compl(add(A, B)), func(x int) int { return -x }) }

// delta r X Y Z := if (0 <= r and (IsTranslate X Y or IsTranslate X Z)) or
//
//	(2 <= r and IsTranslate Y Z and |Y| = r+4 and |Z| = r+4) then 1 else 0
//
// (clause2 = false drops the second clause: mode 3).
func delta(r int, X, Y, Z set, clause2 bool) int {
	c1 := 0 <= r && (isTranslate(X, Y) || isTranslate(X, Z))
	c2 := clause2 && 2 <= r && isTranslate(Y, Z) && card(Y) == r+4 && card(Z) == r+4
	if c1 || c2 {
		return 1
	}
	return 0
}

// Hyp A B := A.Nonempty and B.Nonempty and A + B != univ and |B| <= |A| and
//
//	|A+B| <= |A| + 2|B| - 3 - delta (excess A B) B A (negCompl A B) and
//	|A+B| <= p - excess A B - 3 - delta (excess A B) (negCompl A B) A B
func hyp(A, B set, mode int) bool {
	clause2 := mode != 3
	deltaB := func() int {
		if mode == 1 {
			return 0
		}
		return delta(excess(A, B), B, A, negCompl(A, B), clause2)
	}
	deltaC := func() int {
		if mode == 2 {
			return 0
		}
		return delta(excess(A, B), negCompl(A, B), A, B, clause2)
	}
	return card(A) > 0 && card(B) > 0 && add(A, B) != univ() && card(B) <= card(A) &&
		card(add(A, B)) <= card(A)+2*card(B)-3-deltaB() &&
		card(add(A, B)) <= p-excess(A, B)-3-deltaC()
}

// Concl A B := exists d : ZMod p, d != 0 and CoveredBy d (|A| + r + 1) A and
//
//	CoveredBy d (|B| + r + 1) B and CoveredBy d (|C| + r + 1) C, with r = excess A B, C = negCompl A B
func concl(A, B set) bool {
	r := excess(A, B)
	C := negCompl(A, B)
	for d := 1; d < p; d++ {
		if coveredBy(d, card(A)+r+1, A) && coveredBy(d, card(B)+r+1, B) && coveredBy(d, card(C)+r+1, C) {
			return true
		}
	}
	return false
}

// isOrbitMin reports whether X has the smallest bitmask among image(X, ux+v), u != 0, v in Z/p.
func isOrbitMin(X set) bool {
	for u := 1; u < p; u++ {
		for v := 0; v < p; v++ {
			uu, vv := u, v
			if image(X, func(x int) int { return uu*x + vv }) < X {
				return false
			}
		}
	}
	return true
}

// isClassMin reports whether (A, B) is the lexicographically smallest pair of bitmasks among
// (image(A, ux+v), image(B, ux+w)), u != 0, v, w in Z/p (brute force over all p^2(p-1) maps).
func isClassMin(A, B set) bool {
	for u := 1; u < p; u++ {
		for v := 0; v < p; v++ {
			uu, vv := u, v
			A2 := image(A, func(x int) int { return uu*x + vv })
			if A2 > A {
				continue // (A2, anything) > (A, B)
			}
			for w := 0; w < p; w++ {
				ww := w
				B2 := image(B, func(x int) int { return uu*x + ww })
				if A2 < A || B2 < B {
					return false
				}
			}
		}
	}
	return true
}

func setString(X set) string {
	var parts []string
	for x := 0; x < p; x++ {
		if mem(X, x) {
			parts = append(parts, strconv.Itoa(x))
		}
	}
	return "{" + strings.Join(parts, ",") + "}"
}

func parseSet(s string) set {
	var X set
	for _, f := range strings.Split(s, ",") {
		f = strings.TrimSpace(f)
		if f == "" {
			continue
		}
		x, err := strconv.Atoi(f)
		if err != nil {
			panic(err)
		}
		X |= single(modp(x))
	}
	return X
}

func joinInts(v []int64) string {
	parts := make([]string, len(v))
	for i, x := range v {
		parts[i] = strconv.FormatInt(x, 10)
	}
	return strings.Join(parts, ",")
}

func checkPair(A, B set) {
	S := add(A, B)
	fmt.Printf("p=%d A=%s B=%s |A|=%d |B|=%d A+B=%s |A+B|=%d excess=%d C=negCompl=%s |C|=%d\n",
		p, setString(A), setString(B), card(A), card(B), setString(S), card(S), excess(A, B),
		setString(negCompl(A, B)), card(negCompl(A, B)))
	r := excess(A, B)
	C := negCompl(A, B)
	fmt.Printf("delta_B (delta r B A C) = %d, without the 2<=r clause = %d\n", delta(r, B, A, C, true), delta(r, B, A, C, false))
	fmt.Printf("delta_C (delta r C A B) = %d, without the 2<=r clause = %d\n", delta(r, C, A, B, true), delta(r, C, A, B, false))
	for m := 0; m < nModes; m++ {
		fmt.Printf("Hyp in mode %d: %v\n", m, hyp(A, B, m))
	}
	fmt.Printf("Concl: %v\n", concl(A, B))
	for d := 1; d < p; d++ {
		fmt.Printf("  d=%2d covered: A %v  B %v  C %v\n", d,
			coveredBy(d, card(A)+r+1, A), coveredBy(d, card(B)+r+1, B), coveredBy(d, card(C)+r+1, C))
	}
}

type example struct {
	A, B set
	r    int
}

func run(nofilter, dp, reps bool, dumpPrefix string, out *bufio.Writer) {
	start := time.Now()
	U := univ()
	nsets := 1 << uint(p)
	cards := make([]int8, nsets)
	low := make([]int8, nsets) // smallest element (sets B != empty)
	for X := 0; X < nsets; X++ {
		cards[X] = int8(card(set(X)))
		for x := 0; x < p; x++ {
			if mem(set(X), x) {
				low[X] = int8(x)
				break
			}
		}
	}
	var elems [][]int
	if !dp {
		elems = make([][]int, nsets)
		for X := 0; X < nsets; X++ {
			for x := 0; x < p; x++ {
				if mem(set(X), x) {
					elems[X] = append(elems[X], x)
				}
			}
		}
	}
	G := int64(p * (p - 1))
	// The sets A to run over and their weights: all sets with weight |Stab(A)| (divisor p(p-1)),
	// or (-reps) one set per orbit with weight 1 (divisor 1).
	var As []int
	var stab []int64
	var orbits, divisor int64
	if reps {
		for X := 0; X < nsets; X++ {
			if isOrbitMin(set(X)) {
				As = append(As, X)
			}
		}
		orbits, divisor = int64(len(As)), 1
	} else {
		stab = make([]int64, nsets)
		var stabSum int64
		for X := 0; X < nsets; X++ {
			As = append(As, X)
			for u := 1; u < p; u++ {
				for v := 0; v < p; v++ {
					uu, vv := u, v
					if image(set(X), func(x int) int { return uu*x + vv }) == set(X) {
						stab[X]++
					}
				}
			}
			stabSum += stab[X]
		}
		if stabSum%G != 0 {
			panic("orbit count not an integer")
		}
		orbits, divisor = stabSum/G, G
	}

	var Nw, Fw, T, TF [nModes][maxR + 2]int64
	var cnt, fcnt [][nModes][maxR + 2]int32 // per A (full mode): #{B : 0 in B, Hyp, excess = r}, with not Concl
	if !reps {
		cnt = make([][nModes][maxR + 2]int32, nsets)
		fcnt = make([][nModes][maxR + 2]int32, nsets)
	}
	var SA []set
	if dp {
		SA = make([]set, nsets)
	}
	lines := map[string]struct{}{}
	var ex [nModes][]example
	var hypPairs, pairsVisited int64
	for _, A := range As {
		a := int(cards[A])
		w := int64(1)
		if !reps {
			w = stab[A]
		}
		if dp {
			var trA [32]set
			for x := 0; x < p; x++ {
				xx := x
				trA[x] = image(set(A), func(y int) int { return y + xx })
			}
			SA[0] = 0
			for B := 1; B < nsets; B++ {
				x := int(low[B])
				SA[B] = SA[B&^int(single(x))] | trA[x]
			}
		}
		for B := 0; B < nsets; B++ {
			pairsVisited++
			k := int(cards[B])
			if !nofilter {
				// Conditions implied by "Hyp A B and excess A B <= rmax" in every mode (every delta
				// value is 0 or 1): they only skip pairs for which the literal test below is false.
				var S set
				if dp {
					S = SA[B]
				} else {
					for _, x := range elems[A] {
						for _, y := range elems[B] {
							S |= single((x + y) % p)
						}
					}
				}
				s := int(cards[S])
				r := s - a - k
				if a == 0 || k == 0 || S == U || k > a || r > rmax || s > a+2*k-3 || s > p-r-3 {
					continue
				}
			}
			var hm [nModes]bool
			anyMode := false
			for m := 0; m < nModes; m++ {
				hm[m] = hyp(set(A), set(B), m)
				anyMode = anyMode || hm[m]
			}
			if !anyMode {
				continue
			}
			r := excess(set(A), set(B))
			if r > rmax {
				continue // the proposition only concerns excess <= 3 (<= rmax with -rmax)
			}
			if r < -1 {
				panic("excess < -1 although A+B != G")
			}
			hypPairs++
			ok := concl(set(A), set(B))
			classMin := dumpPrefix != "" && isClassMin(set(A), set(B))
			for m := 0; m < nModes; m++ {
				if !hm[m] {
					continue
				}
				T[m][r+1]++
				if mem(set(B), 0) {
					Nw[m][r+1] += w
					if !reps {
						cnt[A][m][r+1]++
					}
				}
				if !ok {
					TF[m][r+1]++
					if mem(set(B), 0) {
						Fw[m][r+1] += w
						if !reps {
							fcnt[A][m][r+1]++
						}
						if len(ex[m]) < 3 {
							ex[m] = append(ex[m], example{set(A), set(B), r})
						}
					}
				}
				if classMin {
					lines[fmt.Sprintf("V %d %d %d %d", m, r, A, B)] = struct{}{}
					if !ok {
						lines[fmt.Sprintf("X %d %d %d %d", m, r, A, B)] = struct{}{}
					}
				}
			}
		}
	}
	// Full mode: the per-A counts must be constant on affine orbits (claim (R1') of the fast program).
	invariant := true
	if !reps {
		for A := 0; A < nsets; A++ {
			for u := 1; u < p; u++ {
				for v := 0; v < p; v++ {
					uu, vv := u, v
					A2 := image(set(A), func(x int) int { return uu*x + vv })
					if cnt[A2] != cnt[A] || fcnt[A2] != fcnt[A] {
						invariant = false
					}
				}
			}
		}
	}
	elapsed := time.Since(start)
	what := "all pairs"
	if reps {
		what = "one A per orbit, all B"
	}
	fmt.Fprintf(out, "=== p = %d (naive: %s, %d pairs visited, filter=%v, dp=%v) ===\n", p, what, pairsVisited, !nofilter, dp)
	fmt.Fprintf(out, "affine orbits of subsets: %d\n", orbits)
	if !reps {
		fmt.Fprintf(out, "per-A counts #{B : 0 in B, Hyp, excess=r} (and failures) constant on orbits: %v\n", invariant)
		if !invariant {
			fmt.Fprintf(out, "ERROR: orbit invariance fails\n")
		}
	}
	fmt.Fprintf(out, "pairs with Hyp in some mode and excess <= %d: %d; time %.3fs\n", rmax, hypPairs, elapsed.Seconds())
	fmt.Fprintf(out, "ORBITS p=%d total=%d\n", p, orbits)
	for m := 0; m < nModes; m++ {
		nr := rmax + 2 // entries r = -1..rmax
		N, F := make([]int64, nr), make([]int64, nr)
		for i := 0; i < nr; i++ {
			if Nw[m][i]%divisor != 0 || Fw[m][i]%divisor != 0 {
				panic("weighted count not divisible by p(p-1)")
			}
			N[i], F[i] = Nw[m][i]/divisor, Fw[m][i]/divisor
		}
		fmt.Fprintf(out, "mode %d: pairs visited with Hyp, by r=-1..%d: %s; failing: %s\n", m, rmax, joinInts(T[m][:nr]), joinInts(TF[m][:nr]))
		for _, e := range ex[m] {
			fmt.Fprintf(out, "  FAIL p=%d r=%d A=%s B=%s\n", p, e.r, setString(e.A), setString(e.B))
		}
		fmt.Fprintf(out, "COUNTS p=%d mode=%d N=%s F=%s\n", p, m, joinInts(N), joinInts(F))
	}
	out.Flush()
	if dumpPrefix != "" {
		ls := make([]string, 0, len(lines))
		for l := range lines {
			ls = append(ls, l)
		}
		sort.Strings(ls)
		fh, err := os.Create(fmt.Sprintf("%s_p%d.txt", dumpPrefix, p))
		if err != nil {
			panic(err)
		}
		w := bufio.NewWriter(fh)
		for _, l := range ls {
			fmt.Fprintln(w, l)
		}
		w.Flush()
		fh.Close()
	}
}

// checkFile re-evaluates the class list fn (lines "V m r A B" and "X m r A B", A and B bitmasks)
// with the literal definitions above.
func checkFile(fn string, out *bufio.Writer) {
	fh, err := os.Open(fn)
	if err != nil {
		panic(err)
	}
	defer fh.Close()
	type key struct {
		m, r int
		A, B set
	}
	V, X := map[key]bool{}, map[key]bool{}
	sc := bufio.NewScanner(fh)
	for sc.Scan() {
		f := strings.Fields(sc.Text())
		if len(f) != 5 {
			panic("bad line: " + sc.Text())
		}
		m, err1 := strconv.Atoi(f[1])
		r, err2 := strconv.Atoi(f[2])
		A, err3 := strconv.ParseUint(f[3], 10, 32)
		B, err4 := strconv.ParseUint(f[4], 10, 32)
		if err1 != nil || err2 != nil || err3 != nil || err4 != nil || (f[0] != "V" && f[0] != "X") {
			panic("bad line: " + sc.Text())
		}
		k := key{m, r, set(A), set(B)}
		if f[0] == "V" {
			V[k] = true
		} else {
			X[k] = true
		}
	}
	errs := 0
	conclOf := map[[2]set]bool{}
	byR := map[int]int{}
	for k := range V {
		byR[k.r]++
		if !hyp(k.A, k.B, k.m) || excess(k.A, k.B) != k.r {
			errs++
			fmt.Fprintf(out, "CHECKFILE ERROR (Hyp/excess) m=%d r=%d A=%s B=%s\n", k.m, k.r, setString(k.A), setString(k.B))
		}
		c, ok := conclOf[[2]set{k.A, k.B}]
		if !ok {
			c = concl(k.A, k.B)
			conclOf[[2]set{k.A, k.B}] = c
		}
		if c == X[k] {
			errs++
			fmt.Fprintf(out, "CHECKFILE ERROR (Concl) m=%d r=%d A=%s B=%s\n", k.m, k.r, setString(k.A), setString(k.B))
		}
	}
	for k := range X {
		if !V[k] {
			errs++
			fmt.Fprintf(out, "CHECKFILE ERROR (X line without V line) m=%d r=%d\n", k.m, k.r)
		}
	}
	rsorted := make([]int, 0, len(byR))
	for r := range byR {
		rsorted = append(rsorted, r)
	}
	sort.Ints(rsorted)
	parts := make([]string, 0, len(rsorted))
	for _, r := range rsorted {
		parts = append(parts, fmt.Sprintf("r=%d:%d", r, byR[r]))
	}
	fmt.Fprintf(out, "CHECKFILE p=%d %s: %d V lines (%s) and %d X lines re-checked literally, %d distinct pairs, %d errors\n",
		p, fn, len(V), strings.Join(parts, " "), len(X), len(conclOf), errs)
}

func main() {
	primes := flag.String("p", "2,3,5,7,11,13", "comma-separated primes")
	nofilter := flag.Bool("nofilter", false, "evaluate the literal Hyp on every pair (no shortcut)")
	dp := flag.Bool("dp", false, "compute A+B for all B by the recurrence (faster; still every pair)")
	reps := flag.Bool("reps", false, "A over one member per affine orbit only (B over all subsets)")
	dump := flag.String("dump", "", "file prefix for the list of classes")
	checkA := flag.String("checkA", "", "check one pair: elements of A")
	checkB := flag.String("checkB", "", "check one pair: elements of B")
	rmaxFlag := flag.Int("rmax", 3, "treat the pairs with excess r <= rmax (3: the statement FPsmall)")
	checkfile := flag.String("checkfile", "", "re-check every line of this class list (single prime)")
	flag.Parse()
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	if *rmaxFlag < -1 || *rmaxFlag > maxR {
		fmt.Fprintf(os.Stderr, "need -1 <= rmax <= %d\n", maxR)
		os.Exit(2)
	}
	rmax = *rmaxFlag
	for _, ps := range strings.Split(*primes, ",") {
		q, err := strconv.Atoi(strings.TrimSpace(ps))
		if err != nil || q < 2 || q > 31 {
			fmt.Fprintf(os.Stderr, "bad prime %q\n", ps)
			os.Exit(2)
		}
		for d := 2; d*d <= q; d++ {
			if q%d == 0 {
				fmt.Fprintf(os.Stderr, "%d is not prime\n", q)
				os.Exit(2)
			}
		}
		p = q
		if *checkA != "" || *checkB != "" {
			checkPair(parseSet(*checkA), parseSet(*checkB))
			continue
		}
		if *checkfile != "" {
			checkFile(*checkfile, out)
			continue
		}
		run(*nofilter, *dp, *reps, *dump, out)
	}
}
