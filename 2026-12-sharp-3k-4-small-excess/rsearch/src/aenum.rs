//! Enumeration of the sets A allowed by the A-only consequences of Q.
//!
//! A is built element by element in increasing order 0 = x_1 < ... < x_a <= p-2
//! (item 5: 0 is in A and -1 = p-1 is not, so 0 starts a run and runs never wrap).
//! Pruning rules on a partial set X ⊆ A (all monotone: they only use quantities
//! that can only grow when X grows, compared with bounds valid for the final A):
//!  * runs: the number of runs of X so far is <= runs_A(1) <= r+2 (item 5);
//!  * overlaps: ov_X(t) <= ov_A(t) <= min(r+2, ov_A(1)) = min(r+2, a - runs_A(1))
//!    <= min(r+2, a - runs so far) for t != 0 (items 4 and 5);
//!  * for each admissible size b, `BPar::partial_ok` (items 4, 8 and the
//!    representation-energy bound; see params.rs).  A size b is dropped once it fails.
//!  * special positions: if every element z that creates no coincidence of
//!    differences (no t in ±(z - X) with ov_X(t) > 0, and 2z not in X+X) leads to a
//!    state failing the tests above, only the other ("special") z are tried.  For a
//!    non-special z the new overlap histogram is the old one plus 2s overlaps equal
//!    to 1, whatever z is, so one test decides all of them.
//! On a complete A the exact test `BPar::full_ok` is applied.
use crate::params::{Par, NJ};

#[derive(Default, Clone, Debug)]
pub struct AStats {
    /// nodes by size of X (index 0 unused)
    pub by_level: [u64; 12],
    /// child evaluations by size of the child
    pub evals: [u64; 12],
    pub nodes: u64,
    pub leaves: u64,
    pub passed: u64,
}

pub struct AEnum<'p> {
    pub(crate) par: &'p Par,
    pub(crate) p: usize,
    pub(crate) a: usize,
    pub(crate) r: usize,
    pub(crate) inv2: usize,
    /// apply the energy-type rules (partial_ok, full_ok, special positions)
    pub(crate) energy: bool,
    pub xs: Vec<usize>,
    /// cnt[t] = ov_X(t)
    pub cnt: Vec<u8>,
    /// hist[v] = #{t != 0 : cnt[t] = v}, v >= 1
    pub hist: [u32; NJ],
    /// number of runs of X
    pub k: usize,
    /// the t != 0 with cnt[t] > 0, in order of appearance (a stack)
    pub(crate) dlist: Vec<usize>,
    /// only sets whose run at 0 is a longest run (enough for the least member of
    /// each symmetry orbit, see canon::longest_run_at_zero)
    pub(crate) longest: bool,
    /// runlen[i] = length of the run of xs ending at xs[i] (so far)
    pub(crate) runlen: Vec<usize>,
    /// scratch buffers for the special positions, one per depth
    pub(crate) spbuf: Vec<Vec<usize>>,
    pub st: AStats,
}

impl<'p> AEnum<'p> {
    pub fn new(par: &'p Par, energy: bool, longest: bool) -> AEnum<'p> {
        let p = par.p;
        AEnum {
            par,
            p,
            a: par.a,
            r: par.r,
            inv2: (p + 1) / 2,
            energy,
            xs: vec![0],
            cnt: vec![0; p],
            hist: [0; NJ],
            k: 1,
            dlist: Vec::new(),
            longest,
            runlen: vec![1],
            spbuf: vec![Vec::new(); par.a + 1],
            st: AStats::default(),
        }
    }

    /// Calls f(self, mask) for every complete A passing the A-only tests; bit i of
    /// mask is set when size par.bs[i] is still possible.
    pub fn run<F: FnMut(&AEnum, u32)>(&mut self, f: &mut F) {
        let nb = self.par.bs.len();
        if nb == 0 || self.a < 1 {
            return;
        }
        let m = (self.r + 2).min(self.a - 1);
        let mask = self.mask_ok((1u32 << nb) - 1, 1, m);
        if mask != 0 {
            self.dfs(mask, f);
        }
    }

    fn inc(&mut self, t: usize) {
        let c = self.cnt[t] as usize;
        if c == 0 {
            self.dlist.push(t);
        } else {
            self.hist[c] -= 1;
        }
        self.hist[c + 1] += 1;
        self.cnt[t] = (c + 1) as u8;
    }

    fn dec(&mut self, t: usize) {
        let c = self.cnt[t] as usize;
        self.hist[c] -= 1;
        if c == 1 {
            let u = self.dlist.pop();
            debug_assert_eq!(u, Some(t));
        } else {
            self.hist[c - 1] += 1;
        }
        self.cnt[t] = (c - 1) as u8;
    }

    fn push(&mut self, z: usize) {
        let last = *self.xs.last().unwrap();
        for i in 0..self.xs.len() {
            let t = z - self.xs[i];
            self.inc(t);
            self.inc(self.p - t);
        }
        if z != last + 1 {
            self.k += 1;
            self.runlen.push(1);
        } else {
            let l = *self.runlen.last().unwrap();
            self.runlen.push(l + 1);
        }
        self.xs.push(z);
    }

    fn pop(&mut self) {
        let z = self.xs.pop().unwrap();
        self.runlen.pop();
        let last = *self.xs.last().unwrap();
        for i in (0..self.xs.len()).rev() {
            let t = z - self.xs[i];
            self.dec(self.p - t);
            self.dec(t);
        }
        if z != last + 1 {
            self.k -= 1;
        }
    }

    fn maxcnt(&self) -> usize {
        (1..NJ).rev().find(|&v| self.hist[v] > 0).unwrap_or(0)
    }

    /// Sizes b (bits of mask) still possible for a partial set of size s whose
    /// final overlaps are <= m.
    fn mask_ok(&self, mask: u32, s: usize, m: usize) -> u32 {
        if !self.energy {
            return mask;
        }
        let mut out = 0;
        for (i, bp) in self.par.bs.iter().enumerate() {
            if mask >> i & 1 == 1 && bp.partial_ok(&self.hist, s, self.a, m) {
                out |= 1 << i;
            }
        }
        out
    }

    fn dfs<F: FnMut(&AEnum, u32)>(&mut self, mask: u32, f: &mut F) {
        self.st.nodes += 1;
        let s = self.xs.len();
        self.st.by_level[s.min(11)] += 1;
        if s == self.a {
            self.leaf(mask, f);
            return;
        }
        let last = *self.xs.last().unwrap();
        // room for the a-s-1 further elements below p-1
        let zmax = self.p - 2 - (self.a - s - 1);
        if last + 1 > zmax {
            return;
        }
        self.child(last + 1, mask, f);
        if last + 2 > zmax || self.k + 1 > self.r + 2 {
            return;
        }
        if !self.energy {
            for z in last + 2..=zmax {
                self.child(z, mask, f);
            }
            return;
        }
        // a non-special z gives the same overlap histogram for every z, hence the
        // same size mask `gm` (0: no non-special z can lead to a solution)
        let gm = self.generic_mask(mask);
        let mut sp = std::mem::take(&mut self.spbuf[s]);
        self.special(last + 2, zmax, &mut sp);
        if gm != 0 {
            let mut idx = 0;
            for z in last + 2..=zmax {
                if idx < sp.len() && sp[idx] == z {
                    idx += 1;
                    self.child(z, mask, f);
                } else {
                    self.child_generic(z, gm, f);
                }
            }
        } else {
            for &z in &sp {
                self.child(z, mask, f);
            }
        }
        self.spbuf[s] = sp;
    }

    fn child<F: FnMut(&AEnum, u32)>(&mut self, z: usize, mask: u32, f: &mut F) {
        self.push(z);
        self.st.evals[self.xs.len().min(11)] += 1;
        let m = (self.r + 2).min(self.a - self.k);
        if self.maxcnt() <= m && self.run_ok() && self.prefix_canonical() {
            if self.xs.len() == self.a {
                // complete A: the exact test full_ok implies the partial one
                self.st.nodes += 1;
                self.st.by_level[self.a.min(11)] += 1;
                self.leaf(mask, f);
            } else {
                let nm = self.mask_ok(mask, self.xs.len(), m);
                if nm != 0 {
                    self.dfs(nm, f);
                }
            }
        }
        self.pop();
    }

    /// Sizes still possible after a non-special z >= last+2 (a new run, 2s new
    /// overlaps equal to 1).
    fn generic_mask(&mut self, mask: u32) -> u32 {
        let s = self.xs.len();
        let m = (self.r + 2).min(self.a - (self.k + 1));
        let add = 2 * s as u32;
        self.hist[1] += add;
        let gm = if self.maxcnt() <= m { self.mask_ok(mask, s + 1, m) } else { 0 };
        self.hist[1] -= add;
        gm
    }

    /// A non-special z: the state is the one tested by generic_mask (a new run of
    /// length 1 never violates the longest-run rule).
    fn child_generic<F: FnMut(&AEnum, u32)>(&mut self, z: usize, gm: u32, f: &mut F) {
        self.push(z);
        self.st.evals[self.xs.len().min(11)] += 1;
        if !self.prefix_canonical() {
        } else if self.xs.len() == self.a {
            self.st.nodes += 1;
            self.st.by_level[self.a.min(11)] += 1;
            self.leaf(gm, f);
        } else {
            self.dfs(gm, f);
        }
        self.pop();
    }

    fn leaf<F: FnMut(&AEnum, u32)>(&mut self, mask: u32, f: &mut F) {
        self.st.leaves += 1;
        let nd = self.dlist.len();
        let mut m2 = 0u32;
        for (i, bp) in self.par.bs.iter().enumerate() {
            if mask >> i & 1 == 1 && (!self.energy || bp.full_ok(&self.hist, nd, self.p)) {
                m2 |= 1 << i;
            }
        }
        if m2 != 0 {
            self.st.passed += 1;
            f(self, m2);
        }
    }
}
