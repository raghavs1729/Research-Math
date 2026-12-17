package main

// Independent exact checker for the adaptive-certificate list.
//
// usage:  go run . [flags] ../results/pass2.jsonl
//
// For every line with "ok": true it checks, exactly (math/big), the hypotheses
// hz0 hzA hzB hzD (Z), the objective sign (O), hP (P) and hF (F) of
// Extremal.adaptive_bound in lean/LowDensity/LargePrime/Adaptive.lean, for the
// certificate θ_i = SCL_i · θ'_i.

import (
	"bufio"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"sort"
	"strings"
	"sync"
	"time"
)

type Line struct {
	R     *int64   `json:"r"`
	A     *int64   `json:"a"`
	B     *int64   `json:"b"`
	OK    *bool    `json:"ok"`
	Theta []string `json:"theta"`
}

type Job struct {
	idx  int
	ln   int // 1-based line number
	sz   Size
	cert *Cert
}

type Outcome struct {
	job   Job
	Z, O  bool
	P     PResult
	F     FResult
	Zmsg  string
	Omsg  string
	Ovals []string
	secs  float64
	pSecs float64
	fSecs float64
}

func (o *Outcome) AllOK() bool { return o.Z && o.O && o.P.OK && o.F.OK }

func pf(b bool) string {
	if b {
		return "pass"
	}
	return "FAIL"
}

func runJob(j Job, maxBoxes, maxDepth int) Outcome {
	t0 := time.Now()
	o := Outcome{job: j}
	o.Z, o.Zmsg = CheckZ(j.cert)
	okO, vals, msg := CheckO(j.cert, j.sz)
	o.O, o.Omsg = okO, msg
	for _, v := range vals {
		o.Ovals = append(o.Ovals, v.FloatString(4))
	}
	t1 := time.Now()
	o.P = CheckP(j.cert, j.sz)
	t2 := time.Now()
	o.F = CheckF(j.cert, j.sz, maxBoxes, maxDepth)
	o.pSecs = t2.Sub(t1).Seconds()
	o.fSecs = time.Since(t2).Seconds()
	o.secs = time.Since(t0).Seconds()
	return o
}

var nUnparsed int

func readJobs(path string) ([]Job, int, int, error) {
	fh, err := os.Open(path)
	if err != nil {
		return nil, 0, 0, err
	}
	defer fh.Close()
	sc := bufio.NewScanner(fh)
	sc.Buffer(make([]byte, 1<<20), 1<<26)
	var jobs []Job
	nLines, nNotOK := 0, 0
	ln := 0
	for sc.Scan() {
		ln++
		txt := strings.TrimSpace(sc.Text())
		if txt == "" {
			continue
		}
		var l Line
		if err := json.Unmarshal([]byte(txt), &l); err != nil {
			fmt.Fprintf(os.Stderr, "warning: line %d not parseable (file still being written?): %v\n", ln, err)
			nUnparsed++
			continue
		}
		if l.R == nil || l.A == nil || l.B == nil || l.OK == nil {
			fmt.Fprintf(os.Stderr, "warning: line %d lacks r/a/b/ok; skipped\n", ln)
			nUnparsed++
			continue
		}
		nLines++
		if !*l.OK {
			nNotOK++
			continue
		}
		c, err := CertFromScaled(l.Theta, *l.R)
		if err != nil {
			return nil, 0, 0, fmt.Errorf("line %d: %v", ln, err)
		}
		jobs = append(jobs, Job{idx: len(jobs), ln: ln, sz: Size{*l.R, *l.A, *l.B}, cert: c})
	}
	return jobs, nLines, nNotOK, sc.Err()
}

func main() {
	workers := flag.Int("workers", 4, "parallel workers")
	maxBoxes := flag.Int("maxboxes", 400000, "box budget per piece for (F)")
	maxDepth := flag.Int("maxdepth", 90, "maximum number of bisections of a box for (F)")
	neg := flag.Int("neg", 0, "run the negative controls on N ok lines spread evenly over the file, instead of the normal check")
	verbose := flag.Bool("v", false, "print (F) details per size")
	flag.Parse()
	if flag.NArg() != 1 {
		fmt.Fprintln(os.Stderr, "usage: go run . [flags] ../results/pass2.jsonl")
		os.Exit(2)
	}
	jobs, nLines, nNotOK, err := readJobs(flag.Arg(0))
	if err != nil {
		fmt.Fprintln(os.Stderr, "error:", err)
		os.Exit(1)
	}
	if *neg > 0 {
		os.Exit(runNegControls(jobs, *neg, *maxBoxes, *maxDepth))
	}
	fmt.Printf("# %s: %d lines parsed, %d with ok=true (checked), %d with ok=false (skipped), %d unparseable (skipped)\n",
		flag.Arg(0), nLines, len(jobs), nNotOK, nUnparsed)
	fmt.Printf("# %-3s %-3s %-3s  %-4s %-4s %-4s %-4s  %7s  %s\n", "r", "a", "b", "Z", "O", "P", "F", "sec", "details")

	start := time.Now()
	out := make([]Outcome, len(jobs))
	done := make([]bool, len(jobs))
	var mu sync.Mutex
	next := 0
	ch := make(chan Job)
	var wg sync.WaitGroup
	for w := 0; w < *workers; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for j := range ch {
				o := runJob(j, *maxBoxes, *maxDepth)
				mu.Lock()
				out[j.idx] = o
				done[j.idx] = true
				for next < len(jobs) && done[next] {
					printOutcome(&out[next], *verbose)
					next++
				}
				mu.Unlock()
			}
		}()
	}
	for _, j := range jobs {
		ch <- j
	}
	close(ch)
	wg.Wait()

	// summary per r
	type agg struct {
		n, z, o, p, f, all int
		secs, maxSecs      float64
		fails              []string
	}
	byR := map[int64]*agg{}
	for i := range out {
		o := &out[i]
		a := byR[o.job.sz.R]
		if a == nil {
			a = &agg{}
			byR[o.job.sz.R] = a
		}
		a.n++
		if o.Z {
			a.z++
		}
		if o.O {
			a.o++
		}
		if o.P.OK {
			a.p++
		}
		if o.F.OK {
			a.f++
		}
		if o.AllOK() {
			a.all++
		} else {
			a.fails = append(a.fails, fmt.Sprintf("(r=%d,a=%d,b=%d) %s", o.job.sz.R, o.job.sz.A, o.job.sz.B, failText(o)))
		}
		a.secs += o.secs
		if o.secs > a.maxSecs {
			a.maxSecs = o.secs
		}
	}
	var rs []int64
	for r := range byR {
		rs = append(rs, r)
	}
	sort.Slice(rs, func(i, j int) bool { return rs[i] < rs[j] })
	fmt.Println("#")
	fmt.Println("# summary per r (counts of ok=true lines passing each check)")
	total, totalAll := 0, 0
	for _, r := range rs {
		a := byR[r]
		total += a.n
		totalAll += a.all
		fmt.Printf("# r=%d: checked %d  Z %d  O %d  P %d  F %d  all-pass %d  fail %d  (cpu %.1fs, mean %.2fs, max %.2fs per size)\n",
			r, a.n, a.z, a.o, a.p, a.f, a.all, a.n-a.all, a.secs, a.secs/float64(a.n), a.maxSecs)
		for _, s := range a.fails {
			fmt.Printf("#   FAIL %s\n", s)
		}
	}
	fmt.Printf("# total: %d checked, %d all-pass, %d with a failing item; %d ok=false lines not checked; wall %.1fs\n",
		total, totalAll, total-totalAll, nNotOK, time.Since(start).Seconds())
	if totalAll != total || nUnparsed > 0 {
		os.Exit(1)
	}
}

func failText(o *Outcome) string {
	var s []string
	if !o.Z {
		s = append(s, "Z: "+o.Zmsg)
	}
	if !o.O {
		s = append(s, "O: "+o.Omsg)
	}
	if !o.P.OK {
		s = append(s, "P: "+o.P.Fail)
	}
	if !o.F.OK {
		s = append(s, "F: "+o.F.Fail)
	}
	return strings.Join(s, " | ")
}

func printOutcome(o *Outcome, verbose bool) {
	sz := o.job.sz
	ms := "-"
	if o.P.MinSlack != nil {
		ms = o.P.MinSlack.FloatString(4)
	}
	leaves := 0
	boxes := 0
	for _, p := range o.F.Pieces {
		leaves += p.LeafG + p.LeafH + p.LeafL + p.LeafS
		boxes += p.Boxes
	}
	fmt.Printf("  %-3d %-3d %-3d  %-4s %-4s %-4s %-4s  %7.2f  O=[%s] Pmin=%s(%d pts, %.2fs) F(%d boxes, %d leaves, %.2fs)\n",
		sz.R, sz.A, sz.B, pf(o.Z), pf(o.O), pf(o.P.OK), pf(o.F.OK), o.secs,
		strings.Join(o.Ovals, ","), ms, o.P.NPoints, o.pSecs, boxes, leaves, o.fSecs)
	if verbose {
		for _, p := range o.F.Pieces {
			fmt.Printf("        F piece %s: boxes %d pruned %d leaves G %d H %d L %d S %d maxdepth %d\n",
				p.Name, p.Boxes, p.Pruned, p.LeafG, p.LeafH, p.LeafL, p.LeafS, p.MaxDepth)
		}
		for _, v := range o.F.Variants {
			fmt.Printf("        AM-GM variant: %s\n", v)
		}
	}
	if !o.AllOK() {
		fmt.Printf("        FAIL (line %d): %s\n", o.job.ln, failText(o))
	}
}
