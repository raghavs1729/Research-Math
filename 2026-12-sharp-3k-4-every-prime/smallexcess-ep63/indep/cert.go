package main

// Transcription of `AdaptiveCert` and of the definitions `fourier`, `phys`, `physBound`,
// `objective` from lean/LowDensity/LargePrime/Adaptive.lean.  All arithmetic is exact
// (math/big.Rat).  The code below follows the Lean text term by term; the Lean source is
// quoted in the comments.

import (
	"fmt"
	"math/big"
	"regexp"
)

// Cert holds the 17 real fields of `structure AdaptiveCert`, in declaration order.
type Cert struct {
	Ya, Yb, Yc, Z0, ZA, ZB, ZD, Ps, Px, Pz, S4, S2x2, S2z2, X4, Z4, X2z2, W *big.Rat
}

// FieldNames lists the Lean field names in declaration order.
var FieldNames = [17]string{"ya", "yb", "yc", "z0", "zA", "zB", "zD", "Ps", "Px", "Pz",
	"s4", "s2x2", "s2z2", "x4", "z4", "x2z2", "w"}

// Ptrs returns pointers to the 17 fields, in declaration order.
func (c *Cert) Ptrs() [17]**big.Rat {
	return [17]**big.Rat{&c.Ya, &c.Yb, &c.Yc, &c.Z0, &c.ZA, &c.ZB, &c.ZD, &c.Ps, &c.Px, &c.Pz,
		&c.S4, &c.S2x2, &c.S2z2, &c.X4, &c.Z4, &c.X2z2, &c.W}
}

// Get returns field i (declaration order).
func (c *Cert) Get(i int) *big.Rat { return *c.Ptrs()[i] }

// Clone returns a deep copy.
func (c *Cert) Clone() *Cert {
	d := &Cert{}
	src := c.Ptrs()
	dst := d.Ptrs()
	for i := range src {
		*dst[i] = new(big.Rat).Set(*src[i])
	}
	return d
}

// ---------------------------------------------------------------------------------------------
// small exact-arithmetic helpers (all allocate fresh values; inputs are never modified)

func q(n int64) *big.Rat { return new(big.Rat).SetInt64(n) }

func qf(n, d int64) *big.Rat { return big.NewRat(n, d) }

func add(xs ...*big.Rat) *big.Rat {
	s := new(big.Rat)
	for _, x := range xs {
		s.Add(s, x)
	}
	return s
}

func sub(a, b *big.Rat) *big.Rat { return new(big.Rat).Sub(a, b) }

func mul(xs ...*big.Rat) *big.Rat {
	p := q(1)
	for _, x := range xs {
		p.Mul(p, x)
	}
	return p
}

func neg(a *big.Rat) *big.Rat { return new(big.Rat).Neg(a) }

func pow(x *big.Rat, n int) *big.Rat {
	p := q(1)
	for i := 0; i < n; i++ {
		p.Mul(p, x)
	}
	return p
}

func maxQ(a, b *big.Rat) *big.Rat {
	if a.Cmp(b) >= 0 {
		return new(big.Rat).Set(a)
	}
	return new(big.Rat).Set(b)
}

func minQ(a, b *big.Rat) *big.Rat {
	if a.Cmp(b) <= 0 {
		return new(big.Rat).Set(a)
	}
	return new(big.Rat).Set(b)
}

func absQ(a *big.Rat) *big.Rat { return new(big.Rat).Abs(a) }

// negPart returns min(a, 0).
func negPart(a *big.Rat) *big.Rat { return minQ(a, q(0)) }

// ---------------------------------------------------------------------------------------------
// Lean definitions

// Fourier transcribes
//
//	def fourier (θ : AdaptiveCert) (s x z w : ℝ) : ℝ :=
//	  θ.Ps * s ^ 2 + θ.Px * x ^ 2 + θ.Pz * z ^ 2 + θ.s4 * s ^ 4 + θ.s2x2 * s ^ 2 * x ^ 2
//	    + θ.s2z2 * s ^ 2 * z ^ 2 + θ.x4 * x ^ 4 + θ.z4 * z ^ 4 + θ.x2z2 * x ^ 2 * z ^ 2 + θ.w * w
func (c *Cert) Fourier(s, x, z, w *big.Rat) *big.Rat {
	return add(
		mul(c.Ps, pow(s, 2)), mul(c.Px, pow(x, 2)), mul(c.Pz, pow(z, 2)), mul(c.S4, pow(s, 4)),
		mul(c.S2x2, pow(s, 2), pow(x, 2)),
		mul(c.S2z2, pow(s, 2), pow(z, 2)), mul(c.X4, pow(x, 4)), mul(c.Z4, pow(z, 4)),
		mul(c.X2z2, pow(x, 2), pow(z, 2)), mul(c.W, w))
}

// Phys transcribes
//
//	def phys (θ : AdaptiveCert) (σ α β : ℝ) : ℝ :=
//	  θ.s4 * σ ^ 2 + θ.s2x2 * σ * α + θ.s2z2 * σ * β + θ.x4 * α ^ 2 + θ.z4 * β ^ 2 + θ.x2z2 * α * β
func (c *Cert) Phys(sg, al, be *big.Rat) *big.Rat {
	return add(
		mul(c.S4, pow(sg, 2)), mul(c.S2x2, sg, al), mul(c.S2z2, sg, be), mul(c.X4, pow(al, 2)),
		mul(c.Z4, pow(be, 2)), mul(c.X2z2, al, be))
}

// PhysBound transcribes
//
//	def physBound (θ : AdaptiveCert) (σ α β iS iA iB : ℝ) : ℝ :=
//	  θ.ya * α + θ.yb * β + θ.yc * σ + θ.z0 + θ.zA * (iS - 4 * iA) + θ.zB * (iS - 4 * iB)
//	    + θ.zD * (iS - 4 * max iA iB)
func (c *Cert) PhysBound(sg, al, be, iS, iA, iB *big.Rat) *big.Rat {
	return add(
		mul(c.Ya, al), mul(c.Yb, be), mul(c.Yc, sg), c.Z0,
		mul(c.ZA, sub(iS, mul(q(4), iA))), mul(c.ZB, sub(iS, mul(q(4), iB))),
		mul(c.ZD, sub(iS, mul(q(4), maxQ(iA, iB)))))
}

// Objective transcribes
//
//	def objective (θ : AdaptiveCert) (a b r p : ℝ) : ℝ :=
//	  θ.Ps * (p * (a + b + r) - (a + b + r) ^ 2) + θ.Px * (p * a - a ^ 2) + θ.Pz * (p * b - b ^ 2)
//	    + p * (θ.phys (a + b + r) a b + θ.ya * (a ^ 2 - a) + θ.yb * (b ^ 2 - b)
//	        + θ.yc * ((a + b + r) ^ 2 - (a + b + r)) + θ.z0 * (p - 1)
//	        + (θ.zA + θ.zB + θ.zD) * (3 * (b - a + r) + 3))
//	    - (θ.s4 * (a + b + r) ^ 4 + θ.s2x2 * (a + b + r) ^ 2 * a ^ 2 + θ.s2z2 * (a + b + r) ^ 2 * b ^ 2
//	        + θ.x4 * a ^ 4 + θ.z4 * b ^ 4 + θ.x2z2 * a ^ 2 * b ^ 2)
//	    + θ.w * (p * a * b - a * b * (a + b + r))
func (c *Cert) Objective(a, b, r, p *big.Rat) *big.Rat {
	s := add(a, b, r) // a + b + r
	t1 := mul(c.Ps, sub(mul(p, s), pow(s, 2)))
	t2 := mul(c.Px, sub(mul(p, a), pow(a, 2)))
	t3 := mul(c.Pz, sub(mul(p, b), pow(b, 2)))
	inner := add(
		c.Phys(s, a, b),
		mul(c.Ya, sub(pow(a, 2), a)),
		mul(c.Yb, sub(pow(b, 2), b)),
		mul(c.Yc, sub(pow(s, 2), s)),
		mul(c.Z0, sub(p, q(1))),
		mul(add(c.ZA, c.ZB, c.ZD), add(mul(q(3), add(sub(b, a), r)), q(3))))
	t4 := mul(p, inner)
	t5 := add(
		mul(c.S4, pow(s, 4)), mul(c.S2x2, pow(s, 2), pow(a, 2)), mul(c.S2z2, pow(s, 2), pow(b, 2)),
		mul(c.X4, pow(a, 4)), mul(c.Z4, pow(b, 4)), mul(c.X2z2, pow(a, 2), pow(b, 2)))
	t6 := mul(c.W, sub(mul(p, a, b), mul(a, b, s)))
	return add(t1, t2, t3, t4, neg(t5), t6)
}

// ---------------------------------------------------------------------------------------------
// parsing and scaling

var fracRE = regexp.MustCompile(`^-?[0-9]+(/[0-9]+)?$`)

// parseFrac parses "n" or "n/d" exactly (decimal or exponent notation is rejected).
func parseFrac(s string) (*big.Rat, error) {
	if !fracRE.MatchString(s) {
		return nil, fmt.Errorf("not an exact fraction: %q", s)
	}
	v, ok := new(big.Rat).SetString(s)
	if !ok {
		return nil, fmt.Errorf("bad fraction: %q", s)
	}
	return v, nil
}

// scaleExp gives the power of R in SCL, in field order:
// SCL = (R, R, R, R², R², R², R², R², R², R², 1, 1, 1, 1, 1, 1, R).
var scaleExp = [17]int{1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 1}

// CertFromScaled builds θ_i = SCL_i · θ'_i with R = r + 3.
func CertFromScaled(theta []string, r int64) (*Cert, error) {
	if len(theta) != 17 {
		return nil, fmt.Errorf("theta has %d entries, want 17", len(theta))
	}
	R := q(r + 3)
	c := &Cert{}
	ps := c.Ptrs()
	for i, str := range theta {
		v, err := parseFrac(str)
		if err != nil {
			return nil, fmt.Errorf("theta[%d] (%s): %v", i, FieldNames[i], err)
		}
		*ps[i] = mul(v, pow(R, scaleExp[i]))
	}
	return c, nil
}
