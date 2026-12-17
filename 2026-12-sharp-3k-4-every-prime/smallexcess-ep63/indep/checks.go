package main

import (
	"fmt"
	"math/big"
)

// Size is one (r, a, b) instance: A.card = a, B.card = b, trioR A B C = r,
// (A + B).card = a + b + r.
type Size struct{ R, A, B int64 }

// ---------------------------------------------------------------------------------------------
// (Z)  hz0 hzA hzB hzD : 0 ≤ θ.z0, 0 ≤ θ.zA, 0 ≤ θ.zB, 0 ≤ θ.zD

func CheckZ(c *Cert) (bool, string) {
	for _, f := range []struct {
		n string
		v *big.Rat
	}{{"z0", c.Z0}, {"zA", c.ZA}, {"zB", c.ZB}, {"zD", c.ZD}} {
		if f.v.Sign() < 0 {
			return false, fmt.Sprintf("%s = %s < 0", f.n, f.v.RatString())
		}
	}
	return true, ""
}

// ---------------------------------------------------------------------------------------------
// (O)  objective(θ; a, b, r, p) < 0 at p = 63R/4 and at p = 230R  (R = r + 3)

func OPoints(sz Size) []*big.Rat {
	R := sz.R + 3
	return []*big.Rat{qf(63*R, 4), q(230 * R)}
}

func CheckO(c *Cert, sz Size) (bool, []*big.Rat, string) {
	a, b, r := q(sz.A), q(sz.B), q(sz.R)
	var vals []*big.Rat
	ok := true
	msg := ""
	for _, p := range OPoints(sz) {
		v := c.Objective(a, b, r, p)
		vals = append(vals, v)
		if v.Sign() >= 0 {
			ok = false
			msg += fmt.Sprintf("objective(p=%s) = %s >= 0; ", p.RatString(), v.FloatString(6))
		}
	}
	return ok, vals, msg
}

// ---------------------------------------------------------------------------------------------
// (P)  the hypothesis hP of Extremal.adaptive_bound:
//
//	∀ σ α β : ℕ, (α : ℤ) ≤ trioR A B C + 3 → (β : ℤ) ≤ trioR A B C + 3 →
//	  σ ≤ (A + B).card → (0 < α → (B.card : ℤ) - 3 + 2 * α ≤ σ) →
//	  (0 < β → (A.card : ℤ) - 3 + 2 * β ≤ σ) → (σ = 0 → α = 0 ∧ β = 0) →
//	  θ.phys σ α β ≤ θ.physBound σ α β (if 0 < σ then 1 else 0) (if 0 < α then 1 else 0)
//	    (if 0 < β then 1 else 0)
//
// with A.card = a, B.card = b, trioR = r, (A + B).card = a + b + r.  The premises bound
// σ ≤ a + b + r and α, β ≤ r + 3, so the quantifier ranges over a finite set, which is
// enumerated completely.

type PResult struct {
	OK       bool
	NPoints  int      // number of (σ, α, β) satisfying all premises
	MinSlack *big.Rat // min over those points of physBound - phys
	Where    [3]int64 // a point attaining MinSlack
	Fail     string
}

func ind(b bool) *big.Rat {
	if b {
		return q(1)
	}
	return q(0)
}

func CheckP(c *Cert, sz Size) PResult {
	a, b, r := sz.A, sz.B, sz.R
	res := PResult{OK: true}
	// natural-number ranges: σ ∈ [0, a+b+r], α, β ∈ [0, r+3]
	for sg := int64(0); sg <= a+b+r; sg++ {
		for al := int64(0); al <= r+3; al++ {
			for be := int64(0); be <= r+3; be++ {
				// premises, verbatim
				if !(al <= r+3) || !(be <= r+3) || !(sg <= a+b+r) {
					continue
				}
				if 0 < al && !(b-3+2*al <= sg) {
					continue
				}
				if 0 < be && !(a-3+2*be <= sg) {
					continue
				}
				if sg == 0 && !(al == 0 && be == 0) {
					continue
				}
				res.NPoints++
				S, A, B := q(sg), q(al), q(be)
				lhs := c.Phys(S, A, B)
				rhs := c.PhysBound(S, A, B, ind(0 < sg), ind(0 < al), ind(0 < be))
				slack := sub(rhs, lhs)
				if res.MinSlack == nil || slack.Cmp(res.MinSlack) < 0 {
					res.MinSlack = slack
					res.Where = [3]int64{sg, al, be}
				}
				if slack.Sign() < 0 && res.OK {
					res.OK = false
					res.Fail = fmt.Sprintf("phys > physBound at (σ,α,β)=(%d,%d,%d): slack %s",
						sg, al, be, slack.FloatString(6))
				}
			}
		}
	}
	return res
}
