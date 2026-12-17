package main

import (
	"fmt"
	"math/big"
	"strings"
)

// A negative control perturbs a certificate and names the check that should then fail.
// For "guaranteed" controls the failure is implied by the data alone (a short argument is given);
// the other controls are the requested sensitivity probes, which make the hypothesis false for a
// typical certificate but not necessarily for every one.
type control struct {
	name       string
	expect     string // one of "Z", "O", "P", "F"
	guaranteed func(c *Cert, sz Size) bool
	apply      func(c *Cert, sz Size)
}

func never(*Cert, Size) bool  { return false }
func always(*Cert, Size) bool { return true }

func controls() []control {
	R := func(sz Size) *big.Rat { return q(sz.R + 3) }
	return []control{
		{"Ps lowered by 10%", "F", never, func(c *Cert, sz Size) { c.Ps = mul(c.Ps, qf(9, 10)) }},
		{"w scaled by 1.2", "F", never, func(c *Cert, sz Size) { c.W = mul(c.W, qf(6, 5)) }},
		{"ya raised by 0.1*R", "O", never, func(c *Cert, sz Size) { c.Ya = add(c.Ya, mul(qf(1, 10), R(sz))) }},
		{"yc lowered by 0.1*R", "P", never, func(c *Cert, sz Size) { c.Yc = sub(c.Yc, mul(qf(1, 10), R(sz))) }},
		// z0 < 0 violates hz0 directly
		{"z0 set to -1/1000", "Z", always, func(c *Cert, sz Size) { c.Z0 = qf(-1, 1000) }},
		// fourier(0, x, 0, 0) = Px x² + x4 x⁴ < 0 for small x > 0
		{"Px set to -1/1000", "F", always, func(c *Cert, sz Size) { c.Px = qf(-1, 1000) }},
		// fourier(0, 1, 1, 0) = Px + Pz + x4 + z4 + x2z2 = -1/10
		{"x2z2 := -(x4+z4+Px+Pz)-1/10", "F", func(c *Cert, sz Size) bool { return sz.A >= 1 && sz.B >= 1 },
			func(c *Cert, sz Size) { c.X2z2 = sub(neg(add(c.X4, c.Z4, c.Px, c.Pz)), qf(1, 10)) }},
		// |w| := Ps + M with M = x4+z4+x2z2+1 > 0 gives w² ≥ 4 Ps M; at s = |w| t²/(2 Ps), x = z = t
		// the t⁴ coefficient of G is x4+z4+x2z2 − w²/(4Ps) ≤ −1, and with Px = Pz = 0 the remaining
		// terms are O(t⁶), so G < 0 for small t: the near-origin region must be rejected
		{"|w| past AM-GM threshold", "F", func(c *Cert, sz Size) bool {
			return c.Px.Sign() == 0 && c.Pz.Sign() == 0 && c.Ps.Sign() > 0 && add(c.X4, c.Z4, c.X2z2, q(1)).Sign() > 0
		}, func(c *Cert, sz Size) { c.W = neg(add(c.Ps, c.X4, c.Z4, c.X2z2, q(1))) }},
	}
}

type ctlResult struct {
	ctl     control
	sz      Size
	got     map[string]bool // check -> passed
	detail  string
	matched bool
	must    bool
	sampled float64 // float-sampled min of G over the domain (for an F control that did not fail)
}

func runControl(ct control, j Job, maxBoxes, maxDepth int) ctlResult {
	c := j.cert.Clone()
	ct.apply(c, j.sz)
	o := runJob(Job{idx: j.idx, ln: j.ln, sz: j.sz, cert: c}, maxBoxes, maxDepth)
	got := map[string]bool{"Z": o.Z, "O": o.O, "P": o.P.OK, "F": o.F.OK}
	res := ctlResult{ctl: ct, sz: j.sz, got: got, detail: failText(&o), matched: !got[ct.expect],
		must: ct.guaranteed(j.cert, j.sz)}
	if ct.expect == "F" && got["F"] {
		f, pieces, _ := newFctx(c, j.sz, maxBoxes, maxDepth)
		_, res.sampled = f.searchMin(pieces, 60)
	}
	return res
}

// runNegControls applies every control to n certificates spread evenly over the file; returns an
// exit code (0 iff every unmodified certificate passes and every control makes its expected check
// fail).
func runNegControls(jobs []Job, n, maxBoxes, maxDepth int) int {
	if n > len(jobs) {
		n = len(jobs)
	}
	bad, undetected := 0, 0
	fmt.Printf("# negative controls on %d ok lines spread over the file\n", n)
	var pick []Job
	for i := 0; i < n; i++ {
		pick = append(pick, jobs[i*len(jobs)/n])
	}
	for _, j := range pick {
		base := runJob(j, maxBoxes, maxDepth)
		fmt.Printf("(r=%d,a=%d,b=%d) unmodified: Z %s O %s P %s F %s\n", j.sz.R, j.sz.A, j.sz.B,
			pf(base.Z), pf(base.O), pf(base.P.OK), pf(base.F.OK))
		if !base.AllOK() {
			bad++
		}
		for _, ct := range controls() {
			res := runControl(ct, j, maxBoxes, maxDepth)
			status := "control OK (expected check fails)"
			if !res.matched {
				if res.must {
					status = "GUARANTEED CONTROL NOT DETECTED"
					bad++
				} else {
					status = "not detected: the perturbed certificate still satisfies this hypothesis"
					if res.ctl.expect == "F" {
						status += fmt.Sprintf(" (independent float search: min G over the domain away from the origin ≈ %.6g)", res.sampled)
					}
					undetected++
				}
			}
			kind := "probe"
			if res.must {
				kind = "guaranteed"
			}
			var gs []string
			for _, k := range []string{"Z", "O", "P", "F"} {
				gs = append(gs, k+" "+pf(res.got[k]))
			}
			fmt.Printf("   %-28s [%-10s] expect %s fails -> %s : %s\n", ct.name, kind, ct.expect, strings.Join(gs, " "), status)
			if res.detail != "" {
				fmt.Printf("        %s\n", res.detail)
			}
		}
	}
	fmt.Printf("# %d probe controls left the hypothesis true for that certificate (not an error)\n", undetected)
	if bad > 0 {
		fmt.Printf("# %d guaranteed controls not detected or unmodified certificates failing: ERROR\n", bad)
		return 1
	}
	fmt.Println("# every guaranteed control was detected and every unmodified certificate passed")
	return 0
}
