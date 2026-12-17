package main

// Tensor-product Bernstein expansion of a trivariate polynomial on a box.
//
// For a polynomial p of degree ≤ n in each variable and a box Π[l_v, h_v], p is written as
//
//	p(x) = Σ_{I,J,K} b_{IJK} B^n_I(t_1) B^n_J(t_2) B^n_K(t_3),   t_v = (x_v - l_v)/(h_v - l_v),
//
// where the B^n_I are the Bernstein basis polynomials of degree n.  They are ≥ 0 on [0,1] and sum
// to 1, so min_{IJK} b_{IJK} ≤ p(x) for every x in the box (range enclosure).  For a monomial the
// coefficients are products of univariate ones, and the univariate coefficient of t^i on [l, h]
// is its blossom (polar form) evaluated at (h × I, l × (n − I)):
//
//	β^n_i[I] = (1 / C(n,i)) Σ_k C(I,k) C(n−I, i−k) h^k l^(i−k).
//
// Exact version: every box endpoint is a dyadic rational L/2^e (all endpoints of one axis share e),
// and β^n_i[I] = Ñ_i[I] / (M_n 2^{n e}) with M_n = lcm_i C(n,i) and the integer
//
//	Ñ_i[I] = (M_n / C(n,i)) · Σ_k C(I,k) C(n−I, i−k) H^k L^(i−k) · 2^{(n−i) e}.
//
// With the polynomial's coefficients written c_m = C_m / D (D > 0 a common denominator),
// b_{IJK} = (Σ_m C_m Ñ^s_{i_m}[I] Ñ^x_{j_m}[J] Ñ^z_{k_m}[K]) / (D M_n^3 2^{n(e_s+e_x+e_z)}),
// whose denominator is positive, so the sign of b_{IJK} is the sign of an exact integer.

import (
	"math"
	"math/big"
)

var binom [9][9]int64

func init() {
	for n := 0; n < 9; n++ {
		binom[n][0] = 1
		for k := 1; k <= n; k++ {
			binom[n][k] = binom[n-1][k-1]
			if k <= n-1 {
				binom[n][k] += binom[n-1][k]
			}
		}
	}
}

func lcmBinomRow(n int) int64 {
	m := int64(1)
	for i := 0; i <= n; i++ {
		m = lcm64(m, binom[n][i])
	}
	return m
}

func gcd64(a, b int64) int64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func lcm64(a, b int64) int64 { return a / gcd64(a, b) * b }

// iAxis is the interval [L/2^e, H/2^e] with integers 0 ≤ L ≤ H.
type iAxis struct {
	L, H *big.Int
	e    uint
}

func (a iAxis) lo() *big.Rat { return new(big.Rat).SetFrac(a.L, new(big.Int).Lsh(big.NewInt(1), a.e)) }
func (a iAxis) hi() *big.Rat { return new(big.Rat).SetFrac(a.H, new(big.Int).Lsh(big.NewInt(1), a.e)) }
func (a iAxis) mid() *big.Rat {
	m := new(big.Int).Add(a.L, a.H)
	return new(big.Rat).SetFrac(m, new(big.Int).Lsh(big.NewInt(1), a.e+1))
}

func bigToFloat(x *big.Int, e uint) float64 {
	f, _ := new(big.Float).SetInt(x).Float64()
	return math.Ldexp(f, -int(e))
}

func (a iAxis) lof() float64 { return bigToFloat(a.L, a.e) }
func (a iAxis) hif() float64 { return bigToFloat(a.H, a.e) }

// split bisects the interval: [L, H]/2^e -> [2L, L+H]/2^{e+1} and [L+H, 2H]/2^{e+1}.
func (a iAxis) split() (iAxis, iAxis) {
	m := new(big.Int).Add(a.L, a.H)
	return iAxis{new(big.Int).Lsh(a.L, 1), m, a.e + 1},
		iAxis{new(big.Int).Set(m), new(big.Int).Lsh(a.H, 1), a.e + 1}
}

// squared returns the image interval under x -> x^2 (monotone on x ≥ 0).
func (a iAxis) squared() iAxis {
	return iAxis{new(big.Int).Mul(a.L, a.L), new(big.Int).Mul(a.H, a.H), 2 * a.e}
}

// bernAxisInt returns Ñ[i][I], i, I = 0..n, for the axis a (see the header comment).
func bernAxisInt(a iAxis, n int, M int64) [][]*big.Int {
	Lp := make([]*big.Int, n+1)
	Hp := make([]*big.Int, n+1)
	Lp[0], Hp[0] = big.NewInt(1), big.NewInt(1)
	for k := 1; k <= n; k++ {
		Lp[k] = new(big.Int).Mul(Lp[k-1], a.L)
		Hp[k] = new(big.Int).Mul(Hp[k-1], a.H)
	}
	N := make([][]*big.Int, n+1)
	t := new(big.Int)
	for i := 0; i <= n; i++ {
		N[i] = make([]*big.Int, n+1)
		for I := 0; I <= n; I++ {
			sum := new(big.Int)
			for k := 0; k <= i; k++ {
				if k > I || i-k > n-I {
					continue
				}
				t.Mul(Hp[k], Lp[i-k])
				t.Mul(t, big.NewInt(binom[I][k]*binom[n-I][i-k]))
				sum.Add(sum, t)
			}
			sum.Mul(sum, big.NewInt(M/binom[n][i]))
			sum.Lsh(sum, uint(n-i)*a.e)
			N[i][I] = sum
		}
	}
	return N
}

// bernAxisFloat is the floating-point analogue: β^n_i[I] on [l, h].
func bernAxisFloat(l, h float64, n int) [][]float64 {
	N := make([][]float64, n+1)
	for i := 0; i <= n; i++ {
		N[i] = make([]float64, n+1)
		for I := 0; I <= n; I++ {
			sum := 0.0
			for k := 0; k <= i; k++ {
				if k > I || i-k > n-I {
					continue
				}
				sum += float64(binom[I][k]*binom[n-I][i-k]) * math.Pow(h, float64(k)) * math.Pow(l, float64(i-k))
			}
			N[i][I] = sum / float64(binom[n][i])
		}
	}
	return N
}

// ---------------------------------------------------------------------------------------------

type mono struct {
	e [3]int
	c *big.Rat
}

// poly3 is a trivariate polynomial, expanded in Bernstein form of degree n per variable.
type poly3 struct {
	n    int
	M    int64
	mons []mono
	ci   []*big.Int // C_m = c_m · D
	cf   []float64
}

func newPoly3(n int, mons []mono) *poly3 {
	p := &poly3{n: n, M: lcmBinomRow(n)}
	D := big.NewInt(1)
	for _, m := range mons {
		if m.c.Sign() == 0 {
			continue
		}
		for v := 0; v < 3; v++ {
			if m.e[v] > n {
				panic("degree exceeds Bernstein degree")
			}
		}
		p.mons = append(p.mons, m)
		g := new(big.Int).GCD(nil, nil, D, m.c.Denom())
		D.Mul(D, new(big.Int).Quo(m.c.Denom(), g))
	}
	for _, m := range p.mons {
		C := new(big.Int).Mul(m.c.Num(), new(big.Int).Quo(D, m.c.Denom()))
		p.ci = append(p.ci, C)
		f, _ := m.c.Float64()
		p.cf = append(p.cf, f)
	}
	return p
}

// evalRat evaluates the polynomial exactly.
func (p *poly3) evalRat(x [3]*big.Rat) *big.Rat {
	s := new(big.Rat)
	for _, m := range p.mons {
		s.Add(s, mul(m.c, pow(x[0], m.e[0]), pow(x[1], m.e[1]), pow(x[2], m.e[2])))
	}
	return s
}

func (p *poly3) evalFloat(x [3]float64) float64 {
	s := 0.0
	for m, mo := range p.mons {
		s += p.cf[m] * math.Pow(x[0], float64(mo.e[0])) * math.Pow(x[1], float64(mo.e[1])) * math.Pow(x[2], float64(mo.e[2]))
	}
	return s
}

// floatMin returns the minimum floating-point Bernstein coefficient on the box Π[l_v, h_v] and
// a magnitude scale (Σ_m |c_m| Π h_v^{e_v}) for tolerances.  Used only to steer the search.
func (p *poly3) floatMin(l, h [3]float64) (float64, float64) {
	n := p.n
	var B [3][][]float64
	for v := 0; v < 3; v++ {
		B[v] = bernAxisFloat(l[v], h[v], n)
	}
	scale := 0.0
	for m, mo := range p.mons {
		scale += math.Abs(p.cf[m]) * math.Pow(h[0], float64(mo.e[0])) * math.Pow(h[1], float64(mo.e[1])) * math.Pow(h[2], float64(mo.e[2]))
	}
	min := math.Inf(1)
	for I := 0; I <= n; I++ {
		for J := 0; J <= n; J++ {
			for K := 0; K <= n; K++ {
				v := 0.0
				for m, mo := range p.mons {
					v += p.cf[m] * B[0][mo.e[0]][I] * B[1][mo.e[1]][J] * B[2][mo.e[2]][K]
				}
				if v < min {
					min = v
				}
			}
		}
	}
	return min, scale
}

// exactNonneg reports whether every Bernstein coefficient on the box is ≥ 0 (exact).
func (p *poly3) exactNonneg(ax [3]iAxis) bool {
	n := p.n
	var N [3][][]*big.Int
	for v := 0; v < 3; v++ {
		N[v] = bernAxisInt(ax[v], n, p.M)
	}
	// group monomials by their power of the first variable: Q_i[J][K]
	Q := make(map[int][][]*big.Int)
	t := new(big.Int)
	for m, mo := range p.mons {
		i := mo.e[0]
		if Q[i] == nil {
			Q[i] = make([][]*big.Int, n+1)
			for J := range Q[i] {
				Q[i][J] = make([]*big.Int, n+1)
				for K := range Q[i][J] {
					Q[i][J][K] = new(big.Int)
				}
			}
		}
		for J := 0; J <= n; J++ {
			for K := 0; K <= n; K++ {
				t.Mul(N[1][mo.e[1]][J], N[2][mo.e[2]][K])
				t.Mul(t, p.ci[m])
				Q[i][J][K].Add(Q[i][J][K], t)
			}
		}
	}
	v := new(big.Int)
	for I := 0; I <= n; I++ {
		for J := 0; J <= n; J++ {
			for K := 0; K <= n; K++ {
				v.SetInt64(0)
				for i, Qi := range Q {
					t.Mul(N[0][i][I], Qi[J][K])
					v.Add(v, t)
				}
				if v.Sign() < 0 {
					return false
				}
			}
		}
	}
	return true
}

// bernCoeffRat returns all Bernstein coefficients as exact rationals (used by the tests only).
func (p *poly3) bernCoeffRat(lo, hi [3]*big.Rat) [][][]*big.Rat {
	n := p.n
	var B [3][][]*big.Rat
	for v := 0; v < 3; v++ {
		B[v] = make([][]*big.Rat, n+1)
		for i := 0; i <= n; i++ {
			B[v][i] = make([]*big.Rat, n+1)
			for I := 0; I <= n; I++ {
				s := new(big.Rat)
				for k := 0; k <= i; k++ {
					if k > I || i-k > n-I {
						continue
					}
					s.Add(s, mul(q(binom[I][k]*binom[n-I][i-k]), pow(hi[v], k), pow(lo[v], i-k)))
				}
				B[v][i][I] = s.Quo(s, q(binom[n][i]))
			}
		}
	}
	out := make([][][]*big.Rat, n+1)
	for I := 0; I <= n; I++ {
		out[I] = make([][]*big.Rat, n+1)
		for J := 0; J <= n; J++ {
			out[I][J] = make([]*big.Rat, n+1)
			for K := 0; K <= n; K++ {
				s := new(big.Rat)
				for _, mo := range p.mons {
					s.Add(s, mul(mo.c, B[0][mo.e[0]][I], B[1][mo.e[1]][J], B[2][mo.e[2]][K]))
				}
				out[I][J][K] = s
			}
		}
	}
	return out
}
