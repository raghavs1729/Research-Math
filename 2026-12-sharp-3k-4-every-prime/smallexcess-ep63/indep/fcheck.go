package main

// (F)  the hypothesis hF of Extremal.adaptive_bound:
//
//	∀ s x z w : ℝ, 0 ≤ s → 0 ≤ x → 0 ≤ z → x ≤ A.card → z ≤ B.card → |w| ≤ s * x * z →
//	  (s + x ≤ (B.card : ℝ) + trioR A B C ∨ s + z ≤ (A.card : ℝ) + trioR A B C) →
//	  0 ≤ θ.fourier s x z w
//
// Reduction (exact, no approximation):
//  1. fourier is affine in w with slope θ.w, and |w| ≤ s x z with s x z ≥ 0, so
//     fourier(s,x,z,w) ≥ G(s,x,z) := fourier(s,x,z,0) − |θ.w| s x z, with equality at
//     w = −sign(θ.w) s x z, which is admissible.  So hF ⟺ G ≥ 0 on the domain
//     D = D_B ∪ D_A,  D_B = {0≤x≤a, 0≤z≤b, s≥0, s+x ≤ b+r},  D_A = {0≤x≤a, 0≤z≤b, s≥0, s+z ≤ a+r}.
//  2. D_B ⊆ [0,b+r]×[0,a]×[0,b] and D_A ⊆ [0,a+r]×[0,a]×[0,b].  Each piece is covered by a
//     branch-and-bound over dyadic sub-boxes of that root box.  A box is discarded when it misses
//     the piece (exact test on its lower corner), and otherwise accepted only if one of four
//     exact certificates shows G ≥ 0 on the box (S: on the part of the box inside the piece):
//     (G) all tensor Bernstein coefficients (degree 4 per variable) of G on the box are ≥ 0;
//     (H) all Bernstein coefficients (degree 2 per variable) of the AM-GM minorant H_ε
//     (below) in the squared variables (S,X,Z) = (s²,x²,z²) on the squared box are ≥ 0;
//     (L) the origin lemma (below) applies to the box [0,h_s]×[0,h_x]×[0,h_z] ⊇ box;
//     (S) for a box crossing the slanted face s + v = c of its piece (v = x, c = b+r for D_B;
//     v = z, c = a+r for D_A): with u = c − s − v, the box (u,x,z) ∈ [0, c−l_s−l_v]×[l_x,h_x]×[l_z,h_z]
//     maps onto a parallelogram containing box ∩ {s + v ≤ c}, and all Bernstein coefficients
//     (degree 4) of G̃(u,x,z) = G(c−v−u, x, z) on it are ≥ 0.
//     Boxes not accepted are bisected; the union of accepted and discarded boxes is the root box.
//
// AM-GM minorant.  For θ.Ps > 0, 0 ≤ ε < 1 and K = θ.w²/(4(1−ε)θ.Ps):
//
//	(1−ε)Ps s² + K x²z² − |w| s x z = (√((1−ε)Ps)·s − √K·x z)² ≥ 0,
//
// so G ≥ H_ε := εPs s² + Px x² + Pz z² + s4 s⁴ + s2x2 s²x² + s2z2 s²z² + x4 x⁴ + z4 z⁴ + c' x²z²
// with c' = x2z2 − K.  (If θ.w = 0 we take ε = 1, K = 0, H = G.)  H_ε is a polynomial of degree ≤ 2
// in each of S, X, Z.
//
// Origin lemma (L).  Write H_ε = S(εPs + s4 S + s2x2 X + s2z2 Z) + (Px X + Pz Z)
// + (x4 X² + z4 Z² + c' X Z).  Suppose Px, Pz, x4, z4 ≥ 0 and either c' ≥ 0 or c'² ≤ 4 x4 z4
// (then x4X² + z4Z² ≥ 2√(x4 z4) XZ ≥ |c'| XZ for X, Z ≥ 0).  On [0,h_s]×[0,h_x]×[0,h_z] the first
// bracket is ≥ εPs + min(s4,0)h_s² + min(s2x2,0)h_x² + min(s2z2,0)h_z²; if that number is ≥ 0
// then H_ε ≥ 0, hence G ≥ 0, on the whole box.  All these conditions are checked exactly.

import (
	"fmt"
	"math"
	"math/big"
)

type hvar struct {
	eps   *big.Rat
	cp    *big.Rat // c' = x2z2 − K
	H     *poly3   // in (S, X, Z)
	lemma bool     // global hypotheses of the origin lemma hold
	c0    *big.Rat // ε·Ps
	nS4   *big.Rat // min(s4, 0)
	nS2x2 *big.Rat
	nS2z2 *big.Rat
}

type FPiece struct {
	Name                                      string
	OK                                        bool
	Boxes, Pruned, LeafG, LeafH, LeafL, LeafS int
	MaxDepth                                  int
	Fail                                      string
}

type FResult struct {
	OK       bool
	Pieces   []FPiece
	Variants []string
	Fail     string
}

type fctx struct {
	c        *Cert
	sz       Size
	G        *poly3
	hv       []*hvar
	maxBoxes int
	maxDepth int
}

// gPoly returns G(s,x,z) = fourier(s,x,z,0) − |w| s x z as a monomial list.
func gPoly(c *Cert) *poly3 {
	return newPoly3(4, []mono{
		{[3]int{2, 0, 0}, c.Ps}, {[3]int{0, 2, 0}, c.Px}, {[3]int{0, 0, 2}, c.Pz},
		{[3]int{4, 0, 0}, c.S4}, {[3]int{2, 2, 0}, c.S2x2}, {[3]int{2, 0, 2}, c.S2z2},
		{[3]int{0, 4, 0}, c.X4}, {[3]int{0, 0, 4}, c.Z4}, {[3]int{0, 2, 2}, c.X2z2},
		{[3]int{1, 1, 1}, neg(absQ(c.W))},
	})
}

// gWorst evaluates G through the transcribed `fourier`, at the worst admissible w.
func gWorst(c *Cert, s, x, z *big.Rat) *big.Rat {
	w := mul(s, x, z)
	if c.W.Sign() > 0 {
		w.Neg(w)
	}
	return c.Fourier(s, x, z, w)
}

// newHvar builds H_ε; returns nil if the AM-GM step is not available for this ε.
func newHvar(c *Cert, eps *big.Rat) *hvar {
	one := q(1)
	K := q(0)
	if c.W.Sign() != 0 {
		if c.Ps.Sign() <= 0 || eps.Sign() < 0 || eps.Cmp(one) >= 0 {
			return nil
		}
		K = new(big.Rat).Quo(mul(c.W, c.W), mul(q(4), sub(one, eps), c.Ps))
	} else if eps.Cmp(one) != 0 {
		return nil
	}
	h := &hvar{eps: eps, cp: sub(c.X2z2, K)}
	h.c0 = mul(eps, c.Ps)
	h.H = newPoly3(2, []mono{
		{[3]int{1, 0, 0}, h.c0}, {[3]int{0, 1, 0}, c.Px}, {[3]int{0, 0, 1}, c.Pz},
		{[3]int{2, 0, 0}, c.S4}, {[3]int{1, 1, 0}, c.S2x2}, {[3]int{1, 0, 1}, c.S2z2},
		{[3]int{0, 2, 0}, c.X4}, {[3]int{0, 0, 2}, c.Z4}, {[3]int{0, 1, 1}, h.cp},
	})
	copos := h.cp.Sign() >= 0 || mul(h.cp, h.cp).Cmp(mul(q(4), c.X4, c.Z4)) <= 0
	h.lemma = c.Px.Sign() >= 0 && c.Pz.Sign() >= 0 && c.X4.Sign() >= 0 && c.Z4.Sign() >= 0 && copos
	h.nS4, h.nS2x2, h.nS2z2 = negPart(c.S4), negPart(c.S2x2), negPart(c.S2z2)
	return h
}

// dyadicFloor returns floor(x·2^bits)/2^bits for x ≥ 0.
func dyadicFloor(x *big.Rat, bits uint) *big.Rat {
	num := new(big.Int).Lsh(x.Num(), bits)
	fl := new(big.Int).Quo(num, x.Denom())
	return new(big.Rat).SetFrac(fl, new(big.Int).Lsh(big.NewInt(1), bits))
}

// chooseEps picks a few ε values (any admissible ε gives a valid minorant; the choice only
// affects how much of the box is accepted).
func chooseEps(c *Cert) []*big.Rat {
	if c.W.Sign() == 0 {
		return []*big.Rat{q(1)}
	}
	if c.Ps.Sign() <= 0 {
		return nil
	}
	K0 := new(big.Rat).Quo(mul(c.W, c.W), mul(q(4), c.Ps)) // K at ε = 0
	var out []*big.Rat
	if c.X2z2.Cmp(K0) > 0 {
		// c' ≥ 0  ⟺  ε ≤ 1 − K0/x2z2 =: εmax
		emax := sub(q(1), new(big.Rat).Quo(K0, c.X2z2))
		out = append(out, dyadicFloor(emax, 20), dyadicFloor(mul(emax, qf(1, 2)), 20))
	} else if c.X4.Sign() > 0 && c.Z4.Sign() > 0 {
		// c' < 0; copositivity needs K ≤ x2z2 + 2√(x4 z4)
		x4, _ := c.X4.Float64()
		z4, _ := c.Z4.Float64()
		x2z2, _ := c.X2z2.Float64()
		k0, _ := K0.Float64()
		t := x2z2 + 2*math.Sqrt(x4*z4)
		if t > k0 {
			eb := 1 - k0/t
			for _, f := range []float64{0.97, 0.5} {
				e := new(big.Rat)
				e.SetFloat64(math.Floor(f*eb*(1<<20)) / (1 << 20))
				out = append(out, e)
			}
		}
	}
	return out
}

func (h *hvar) lemmaBox(hs, hx, hz *big.Rat) bool {
	if !h.lemma {
		return false
	}
	v := add(h.c0, mul(h.nS4, hs, hs), mul(h.nS2x2, hx, hx), mul(h.nS2z2, hz, hz))
	return v.Sign() >= 0
}

func (h *hvar) String() string {
	e, _ := h.eps.Float64()
	cp, _ := h.cp.Float64()
	return fmt.Sprintf("eps=%s(%.4g) c'=%.4g lemma=%v", h.eps.RatString(), e, cp, h.lemma)
}

// inDomain tests membership of a point in D (exact).
func (f *fctx) inDomain(s, x, z *big.Rat) bool {
	a, b, r := q(f.sz.A), q(f.sz.B), q(f.sz.R)
	if s.Sign() < 0 || x.Sign() < 0 || z.Sign() < 0 || x.Cmp(a) > 0 || z.Cmp(b) > 0 {
		return false
	}
	return add(s, x).Cmp(add(b, r)) <= 0 || add(s, z).Cmp(add(a, r)) <= 0
}

type fbox struct {
	ax    [3]iAxis
	depth int
}

type piece struct {
	name string
	root [3]int64 // upper ends of the root box (lower ends 0)
	// the piece is {s + v_v ≤ bound} ∩ root box, v = 1 (x) or 2 (z)
	v     int
	bound int64
	Gt    *poly3 // G in sheared coordinates (u, x, z), u = bound − s − v_v
}

// shearPoly returns G̃(u, x, z) = G(c − v_v − u, x, z) (exact expansion).
func shearPoly(G *poly3, c int64, v int) *poly3 {
	acc := map[[3]int]*big.Rat{}
	fact := []int64{1, 1, 2, 6, 24, 120, 720, 5040, 40320}
	for _, m := range G.mons {
		i := m.e[0]
		// (c − v − u)^i = Σ_{p+qq+t=i} i!/(p! qq! t!) c^p (−v)^qq (−u)^t
		for pp := 0; pp <= i; pp++ {
			for qq := 0; pp+qq <= i; qq++ {
				t := i - pp - qq
				coef := mul(m.c, q(fact[i]/(fact[pp]*fact[qq]*fact[t])), pow(q(c), pp))
				if (qq+t)%2 == 1 {
					coef = neg(coef)
				}
				e := [3]int{t, m.e[1], m.e[2]}
				e[v] += qq
				if acc[e] == nil {
					acc[e] = q(0)
				}
				acc[e] = add(acc[e], coef)
			}
		}
	}
	var mons []mono
	for e, c := range acc {
		mons = append(mons, mono{e, c})
	}
	return newPoly3(G.n, mons)
}

func (f *fctx) meets(pc piece, bx fbox) bool {
	return add(bx.ax[0].lo(), bx.ax[pc.v].lo()).Cmp(q(pc.bound)) <= 0
}

// straddles: the box meets the piece but is not contained in its half-space.
func (f *fctx) straddles(pc piece, bx fbox) bool {
	return add(bx.ax[0].hi(), bx.ax[pc.v].hi()).Cmp(q(pc.bound)) > 0
}

// shearAxes returns the box (u, x, z) ∈ [0, c − l_s − l_v] × [l_x,h_x] × [l_z,h_z].  Its image under
// s = c − v − u contains (box ∩ {s + v ≤ c}): for such a point u = c − s − v ∈ [0, c − l_s − l_v].
// Every image point satisfies s + v ≤ c, so it never leaves the half-space.
func (f *fctx) shearAxes(pc piece, bx fbox) [3]iAxis {
	as, av := bx.ax[0], bx.ax[pc.v]
	e := as.e
	if av.e > e {
		e = av.e
	}
	U := new(big.Int).Lsh(big.NewInt(pc.bound), e)
	U.Sub(U, new(big.Int).Lsh(as.L, e-as.e))
	U.Sub(U, new(big.Int).Lsh(av.L, e-av.e))
	if U.Sign() < 0 {
		panic("shearAxes on a box that misses the piece")
	}
	return [3]iAxis{{big.NewInt(0), U, e}, bx.ax[1], bx.ax[2]}
}

// boxScore: a float estimate of how close the box is to being accepted (larger is better).
func (f *fctx) boxScore(pc piece, bx fbox) float64 {
	if !f.meets(pc, bx) {
		return math.Inf(1)
	}
	var l, h, l2, h2 [3]float64
	for v := 0; v < 3; v++ {
		l[v], h[v] = bx.ax[v].lof(), bx.ax[v].hif()
		l2[v], h2[v] = l[v]*l[v], h[v]*h[v]
	}
	hsR, hxR, hzR := bx.ax[0].hi(), bx.ax[1].hi(), bx.ax[2].hi()
	for _, hv := range f.hv {
		if hv.lemmaBox(hsR, hxR, hzR) {
			return math.Inf(1)
		}
	}
	m, sc := f.G.floatMin(l, h)
	best := m / (sc + 1e-300)
	for _, hv := range f.hv {
		mh, sch := hv.H.floatMin(l2, h2)
		if r := mh / (sch + 1e-300); r > best {
			best = r
		}
	}
	if f.straddles(pc, bx) {
		ua := f.shearAxes(pc, bx)
		mt, sct := pc.Gt.floatMin([3]float64{0, l[1], l[2]}, [3]float64{ua[0].hif(), h[1], h[2]})
		if r := mt / (sct + 1e-300); r > best {
			best = r
		}
	}
	return best
}

const ftol = 1e-9

// accept tries the certificates; returns "G", "H", "L", "S" (sheared G) or "".
func (f *fctx) accept(pc piece, bx fbox) string {
	hsR, hxR, hzR := bx.ax[0].hi(), bx.ax[1].hi(), bx.ax[2].hi()
	for _, hv := range f.hv {
		if hv.lemmaBox(hsR, hxR, hzR) {
			return "L"
		}
	}
	var l, h, l2, h2 [3]float64
	for v := 0; v < 3; v++ {
		l[v], h[v] = bx.ax[v].lof(), bx.ax[v].hif()
		l2[v], h2[v] = l[v]*l[v], h[v]*h[v]
	}
	if m, sc := f.G.floatMin(l, h); m >= -ftol*sc {
		if f.G.exactNonneg(bx.ax) {
			return "G"
		}
	}
	var sq [3]iAxis
	for v := 0; v < 3; v++ {
		sq[v] = bx.ax[v].squared()
	}
	for _, hv := range f.hv {
		if m, sc := hv.H.floatMin(l2, h2); m >= -ftol*sc {
			if hv.H.exactNonneg(sq) {
				return "H"
			}
		}
	}
	if f.straddles(pc, bx) {
		ua := f.shearAxes(pc, bx)
		if m, sc := pc.Gt.floatMin([3]float64{0, l[1], l[2]}, [3]float64{ua[0].hif(), h[1], h[2]}); m >= -ftol*sc {
			if pc.Gt.exactNonneg(ua) {
				return "S"
			}
		}
	}
	return ""
}

// counterexample looks for a point of D in the box (corners, centre) where G < 0 exactly.
func (f *fctx) counterexample(bx fbox) string {
	var pts [][3]*big.Rat
	for c := 0; c < 8; c++ {
		var p [3]*big.Rat
		for v := 0; v < 3; v++ {
			if c>>v&1 == 0 {
				p[v] = bx.ax[v].lo()
			} else {
				p[v] = bx.ax[v].hi()
			}
		}
		pts = append(pts, p)
	}
	pts = append(pts, [3]*big.Rat{bx.ax[0].mid(), bx.ax[1].mid(), bx.ax[2].mid()})
	// also probe s = |w| x z / (2 Ps), the minimiser of Ps s² − |w| s x z, at each (x, z) used
	if f.c.Ps.Sign() > 0 {
		n := len(pts)
		for _, p := range pts[:n] {
			s := new(big.Rat).Quo(mul(absQ(f.c.W), p[1], p[2]), mul(q(2), f.c.Ps))
			s = maxQ(bx.ax[0].lo(), minQ(bx.ax[0].hi(), s))
			pts = append(pts, [3]*big.Rat{s, p[1], p[2]})
		}
	}
	for _, p := range pts {
		var pf [3]float64
		for v := 0; v < 3; v++ {
			pf[v], _ = p[v].Float64()
		}
		if f.G.evalFloat(pf) > 1e-6 {
			continue
		}
		if !f.inDomain(p[0], p[1], p[2]) {
			continue
		}
		if g := gWorst(f.c, p[0], p[1], p[2]); g.Sign() < 0 {
			w := mul(p[0], p[1], p[2])
			if f.c.W.Sign() > 0 {
				w.Neg(w)
			}
			return fmt.Sprintf("fourier(s=%s, x=%s, z=%s, w=%s) = %s < 0",
				p[0].RatString(), p[1].RatString(), p[2].RatString(), w.RatString(), g.FloatString(6))
		}
	}
	return ""
}

func (f *fctx) runPiece(pc piece) FPiece {
	res := FPiece{Name: pc.name}
	root := fbox{}
	for v := 0; v < 3; v++ {
		root.ax[v] = iAxis{big.NewInt(0), big.NewInt(pc.root[v]), 0}
	}
	stack := []fbox{root}
	for len(stack) > 0 {
		bx := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		res.Boxes++
		if bx.depth > res.MaxDepth {
			res.MaxDepth = bx.depth
		}
		if res.Boxes > f.maxBoxes {
			res.Fail = fmt.Sprintf("undecided: box budget %d exhausted", f.maxBoxes)
			return res
		}
		if !f.meets(pc, bx) {
			res.Pruned++
			continue
		}
		switch f.accept(pc, bx) {
		case "G":
			res.LeafG++
			continue
		case "H":
			res.LeafH++
			continue
		case "L":
			res.LeafL++
			continue
		case "S":
			res.LeafS++
			continue
		}
		if cx := f.counterexample(bx); cx != "" {
			res.Fail = "counterexample: " + cx
			return res
		}
		if bx.depth >= f.maxDepth {
			res.Fail = fmt.Sprintf("undecided: depth %d reached at s∈[%s,%s] x∈[%s,%s] z∈[%s,%s]",
				bx.depth, bx.ax[0].lo().FloatString(6), bx.ax[0].hi().FloatString(6),
				bx.ax[1].lo().FloatString(6), bx.ax[1].hi().FloatString(6),
				bx.ax[2].lo().FloatString(6), bx.ax[2].hi().FloatString(6))
			return res
		}
		// choose the bisection axis whose worse child looks best, among axes whose width is at
		// least a quarter of the widest one (so that every box keeps shrinking)
		wmax := 0.0
		var wd [3]float64
		for v := 0; v < 3; v++ {
			wd[v] = bx.ax[v].hif() - bx.ax[v].lof()
			wmax = math.Max(wmax, wd[v])
		}
		bestV, bestScore := -1, math.Inf(-1)
		var bestKids [2]fbox
		for v := 0; v < 3; v++ {
			if bx.ax[v].L.Cmp(bx.ax[v].H) == 0 || wd[v] < wmax/4 {
				continue
			}
			lo, hi := bx.ax[v].split()
			k1, k2 := bx, bx
			k1.ax[v], k2.ax[v] = lo, hi
			k1.depth, k2.depth = bx.depth+1, bx.depth+1
			sc := math.Min(f.boxScore(pc, k1), f.boxScore(pc, k2))
			if bestV < 0 || sc > bestScore {
				bestV, bestScore, bestKids = v, sc, [2]fbox{k1, k2}
			}
		}
		if bestV < 0 {
			res.Fail = "degenerate box"
			return res
		}
		stack = append(stack, bestKids[1], bestKids[0])
	}
	res.OK = true
	return res
}

func newFctx(c *Cert, sz Size, maxBoxes, maxDepth int) (*fctx, []piece, []string) {
	f := &fctx{c: c, sz: sz, G: gPoly(c), maxBoxes: maxBoxes, maxDepth: maxDepth}
	var vs []string
	for _, e := range chooseEps(c) {
		if h := newHvar(c, e); h != nil {
			f.hv = append(f.hv, h)
			vs = append(vs, h.String())
		}
	}
	pieces := []piece{
		{name: "B", root: [3]int64{sz.B + sz.R, sz.A, sz.B}, v: 1, bound: sz.B + sz.R}, // s+x ≤ b+r
		{name: "A", root: [3]int64{sz.A + sz.R, sz.A, sz.B}, v: 2, bound: sz.A + sz.R}, // s+z ≤ a+r
	}
	for i := range pieces {
		pieces[i].Gt = shearPoly(f.G, pieces[i].bound, pieces[i].v)
	}
	return f, pieces, vs
}

// CheckF decides hF: first a cheap search for an explicit counterexample (float search, exact
// confirmation; it can only make F fail), then the exact branch-and-bound certification.
func CheckF(c *Cert, sz Size, maxBoxes, maxDepth int) FResult {
	f, pieces, vs := newFctx(c, sz, maxBoxes, maxDepth)
	res := FResult{OK: true, Variants: vs}
	if cx, _ := f.searchMin(pieces, 24); cx != "" {
		res.OK = false
		res.Fail = "counterexample: " + cx
		return res
	}
	for _, pc := range pieces {
		pr := f.runPiece(pc)
		res.Pieces = append(res.Pieces, pr)
		if !pr.OK {
			res.OK = false
			res.Fail = fmt.Sprintf("piece %s: %s", pr.Name, pr.Fail)
			return res
		}
	}
	return res
}

// searchMin samples G (floating point) on an N³ grid of each piece, refines the lowest points by
// a pattern search that stays inside the piece, and evaluates the final points exactly (through
// the transcribed `fourier`).  Returns a description of an exact counterexample if one is found,
// and the smallest float value seen.  Used to report explicit counterexamples and as an
// independent cross-check of the certification; it never makes F pass.  The returned minimum is
// taken over the points visited with s + x + z ≥ 1 (G vanishes at the origin).
func (f *fctx) searchMin(pieces []piece, N int) (string, float64) {
	gmin := math.Inf(1)
	note := func(p [3]float64, g float64) {
		if p[0]+p[1]+p[2] >= 1 && g < gmin {
			gmin = g
		}
	}
	for _, pc := range pieces {
		c := float64(pc.bound)
		hiB := [3]float64{float64(pc.root[0]), float64(pc.root[1]), float64(pc.root[2])}
		clamp := func(p [3]float64) [3]float64 {
			for v := 0; v < 3; v++ {
				p[v] = math.Max(0, math.Min(hiB[v], p[v]))
			}
			if p[0]+p[pc.v] > c {
				p[0] = math.Max(0, c-p[pc.v])
			}
			return p
		}
		type cand struct {
			p [3]float64
			g float64
		}
		var best []cand
		for i := 0; i <= N; i++ {
			for j := 0; j <= N; j++ {
				for k := 0; k <= N; k++ {
					p := clamp([3]float64{hiB[0] * float64(i) / float64(N), hiB[1] * float64(j) / float64(N), hiB[2] * float64(k) / float64(N)})
					g := f.G.evalFloat(p)
					note(p, g)
					if len(best) < 8 || g < best[len(best)-1].g {
						best = append(best, cand{p, g})
						for x := len(best) - 1; x > 0 && best[x].g < best[x-1].g; x-- {
							best[x], best[x-1] = best[x-1], best[x]
						}
						if len(best) > 8 {
							best = best[:8]
						}
					}
				}
			}
		}
		for _, cd := range best {
			p, g := cd.p, cd.g
			step := hiB[0] / float64(N)
			for it := 0; it < 400 && step > 1e-12; it++ {
				improved := false
				for v := 0; v < 3; v++ {
					for _, d := range []float64{-1, 1} {
						q := p
						q[v] += d * step
						q = clamp(q)
						gq := f.G.evalFloat(q)
						note(q, gq)
						if gq < g {
							p, g, improved = q, gq, true
						}
					}
				}
				if !improved {
					step /= 2
				}
			}
			if g < 0 {
				var pr [3]*big.Rat
				for v := 0; v < 3; v++ {
					pr[v] = new(big.Rat).SetFloat64(p[v])
				}
				// exact projection into the piece
				if add(pr[0], pr[pc.v]).Cmp(q(pc.bound)) > 0 {
					pr[0] = maxQ(q(0), sub(q(pc.bound), pr[pc.v]))
				}
				if f.inDomain(pr[0], pr[1], pr[2]) {
					if gx := gWorst(f.c, pr[0], pr[1], pr[2]); gx.Sign() < 0 {
						w := mul(pr[0], pr[1], pr[2])
						if f.c.W.Sign() > 0 {
							w.Neg(w)
						}
						return fmt.Sprintf("fourier(s=%s, x=%s, z=%s, w=%s) = %s < 0  [≈ (%.6g, %.6g, %.6g)]",
							pr[0].RatString(), pr[1].RatString(), pr[2].RatString(), w.RatString(),
							gx.FloatString(6), p[0], p[1], p[2]), gmin
					}
				}
			}
		}
	}
	return "", gmin
}
