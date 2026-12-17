package main

import (
	"math/big"
	"math/rand"
	"os"
	"testing"
)

const certFile = "../results/pass2.jsonl"

func loadJobs(t *testing.T, n int) []Job {
	if _, err := os.Stat(certFile); err != nil {
		t.Skip("certificate file not present")
	}
	jobs, _, _, err := readJobs(certFile)
	if err != nil {
		t.Fatal(err)
	}
	if len(jobs) < n {
		n = len(jobs)
	}
	return jobs[:n]
}

func randRat(rng *rand.Rand, max int64) *big.Rat {
	return big.NewRat(rng.Int63n(max*1000+1), 1000)
}

// Bernstein basis polynomial B^n_I(t) exactly.
func bernBasis(n, I int, t *big.Rat) *big.Rat {
	return mul(q(binom[n][I]), pow(t, I), pow(sub(q(1), t), n-I))
}

// The Bernstein coefficients reproduce the polynomial, and exactNonneg agrees with them.
func TestBernsteinReconstruct(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	for trial := 0; trial < 30; trial++ {
		n := 4
		if trial%2 == 1 {
			n = 2
		}
		var mons []mono
		for k := 0; k < 8; k++ {
			e := [3]int{rng.Intn(n + 1), rng.Intn(n + 1), rng.Intn(n + 1)}
			mons = append(mons, mono{e, big.NewRat(rng.Int63n(2001)-1000, rng.Int63n(50)+1)})
		}
		mons = append(mons, mono{[3]int{0, 0, 0}, big.NewRat(rng.Int63n(4000000), 1)})
		p := newPoly3(n, mons)
		var ax [3]iAxis
		var lo, hi [3]*big.Rat
		for v := 0; v < 3; v++ {
			e := uint(rng.Intn(5))
			L := rng.Int63n(40)
			H := L + 1 + rng.Int63n(40)
			ax[v] = iAxis{big.NewInt(L), big.NewInt(H), e}
			lo[v], hi[v] = ax[v].lo(), ax[v].hi()
		}
		b := p.bernCoeffRat(lo, hi)
		minNonneg := true
		for I := 0; I <= n; I++ {
			for J := 0; J <= n; J++ {
				for K := 0; K <= n; K++ {
					if b[I][J][K].Sign() < 0 {
						minNonneg = false
					}
				}
			}
		}
		if got := p.exactNonneg(ax); got != minNonneg {
			t.Fatalf("trial %d: exactNonneg=%v, rational coefficients say %v", trial, got, minNonneg)
		}
		for k := 0; k < 5; k++ {
			var x, tt [3]*big.Rat
			for v := 0; v < 3; v++ {
				tt[v] = big.NewRat(rng.Int63n(1001), 1000)
				x[v] = add(lo[v], mul(tt[v], sub(hi[v], lo[v])))
			}
			s := new(big.Rat)
			for I := 0; I <= n; I++ {
				for J := 0; J <= n; J++ {
					for K := 0; K <= n; K++ {
						s.Add(s, mul(b[I][J][K], bernBasis(n, I, tt[0]), bernBasis(n, J, tt[1]), bernBasis(n, K, tt[2])))
					}
				}
			}
			if s.Cmp(p.evalRat(x)) != 0 {
				t.Fatalf("trial %d: Bernstein form does not reproduce the polynomial", trial)
			}
		}
	}
}

// The monomial list used by the search equals the transcribed `fourier` at the worst w, and the
// AM-GM minorant H_ε really is below it.
func TestGPolyMatchesFourierAndMinorant(t *testing.T) {
	rng := rand.New(rand.NewSource(2))
	for _, j := range loadJobs(t, 40) {
		G := gPoly(j.cert)
		var hs []*hvar
		for _, e := range chooseEps(j.cert) {
			if h := newHvar(j.cert, e); h != nil {
				hs = append(hs, h)
			}
		}
		for k := 0; k < 20; k++ {
			x := [3]*big.Rat{randRat(rng, 30), randRat(rng, 30), randRat(rng, 30)}
			g := gWorst(j.cert, x[0], x[1], x[2])
			if g.Cmp(G.evalRat(x)) != 0 {
				t.Fatalf("G polynomial differs from fourier at worst w")
			}
			// any admissible w gives a value ≥ G
			w := mul(x[0], x[1], x[2], big.NewRat(rng.Int63n(2001)-1000, 1000))
			if j.cert.Fourier(x[0], x[1], x[2], w).Cmp(g) < 0 {
				t.Fatalf("worst-w reduction violated")
			}
			sq := [3]*big.Rat{mul(x[0], x[0]), mul(x[1], x[1]), mul(x[2], x[2])}
			for _, h := range hs {
				if h.H.evalRat(sq).Cmp(g) > 0 {
					t.Fatalf("H_eps exceeds G")
				}
			}
		}
	}
}

// The sheared polynomial equals G(c − v − u, x, z).
func TestShearPoly(t *testing.T) {
	rng := rand.New(rand.NewSource(3))
	for _, j := range loadJobs(t, 20) {
		G := gPoly(j.cert)
		for _, v := range []int{1, 2} {
			c := j.sz.B + j.sz.R
			if v == 2 {
				c = j.sz.A + j.sz.R
			}
			Gt := shearPoly(G, c, v)
			for k := 0; k < 20; k++ {
				u, x, z := randRat(rng, 30), randRat(rng, 30), randRat(rng, 30)
				vv := x
				if v == 2 {
					vv = z
				}
				s := sub(sub(q(c), vv), u)
				if Gt.evalRat([3]*big.Rat{u, x, z}).Cmp(G.evalRat([3]*big.Rat{s, x, z})) != 0 {
					t.Fatalf("shear polynomial mismatch")
				}
			}
		}
	}
}

// Cross-check: the exact branch-and-bound alone (without the counterexample pre-pass) and an
// independent floating-point search must agree: a certified certificate has no sampled point with
// G < 0, and the search finds nothing negative on the certified ones.
func TestFCertifiedAgreesWithSampling(t *testing.T) {
	jobs := loadJobs(t, 1000)
	step := len(jobs)/60 + 1
	for i := 0; i < len(jobs); i += step {
		j := jobs[i]
		f, pieces, _ := newFctx(j.cert, j.sz, 200000, 90)
		certified := true
		for _, pc := range pieces {
			if !f.runPiece(pc).OK {
				certified = false
			}
		}
		_, gmin := f.searchMin(pieces, 40)
		if certified && gmin < 0 {
			t.Fatalf("(r=%d,a=%d,b=%d): certified but sampled G = %g < 0", j.sz.R, j.sz.A, j.sz.B, gmin)
		}
		if !certified {
			t.Fatalf("(r=%d,a=%d,b=%d): not certified", j.sz.R, j.sz.A, j.sz.B)
		}
	}
}

// Unmodified certificates pass; every negative control makes its expected check fail.
func TestNegativeControls(t *testing.T) {
	jobs := loadJobs(t, 3)
	for _, j := range jobs {
		base := runJob(j, 200000, 90)
		if !base.AllOK() {
			t.Fatalf("(r=%d,a=%d,b=%d) unmodified certificate fails: %s", j.sz.R, j.sz.A, j.sz.B, failText(&base))
		}
		for _, ct := range controls() {
			res := runControl(ct, j, 200000, 90)
			if !res.matched {
				t.Errorf("(r=%d,a=%d,b=%d) control %q: expected %s to fail, got %v",
					j.sz.R, j.sz.A, j.sz.B, ct.name, ct.expect, res.got)
			} else {
				t.Logf("(r=%d,a=%d,b=%d) control %q -> %s", j.sz.R, j.sz.A, j.sz.B, ct.name, res.detail)
			}
		}
	}
}

// The P enumeration covers exactly the premises: brute-force over a larger range agrees.
func TestPEnumerationRange(t *testing.T) {
	for _, j := range loadJobs(t, 5) {
		a, b, r := j.sz.A, j.sz.B, j.sz.R
		n := 0
		for sg := int64(0); sg <= 2*(a+b+r)+5; sg++ {
			for al := int64(0); al <= 2*r+10; al++ {
				for be := int64(0); be <= 2*r+10; be++ {
					if al <= r+3 && be <= r+3 && sg <= a+b+r &&
						(!(0 < al) || b-3+2*al <= sg) && (!(0 < be) || a-3+2*be <= sg) &&
						(sg != 0 || (al == 0 && be == 0)) {
						n++
					}
				}
			}
		}
		if got := CheckP(j.cert, j.sz).NPoints; got != n {
			t.Fatalf("P enumerates %d points, brute force %d", got, n)
		}
	}
}
