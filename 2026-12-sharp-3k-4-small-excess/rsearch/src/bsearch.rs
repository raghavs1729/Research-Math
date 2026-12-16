//! Search for every B completing a given A to a pair satisfying Q.
//!
//! B contains 0 (item 5) and is connected under steps in A - A (item 9), so it
//! is grown from {0} by adding elements x + d (x in the current set, d in
//! (A-A) \ {0}).  Include/exclude branching: at a node with current set X and
//! forbidden set F (elements excluded in this branch) the candidates y_1, y_2, ..
//! are tried in turn, the i-th child being X + y_i with y_1..y_{i-1} forbidden; a
//! B ⊇ X avoiding F either is X or contains a first candidate, so every B is
//! reached exactly once.  Each node keeps the set of sizes b for which some B ⊇ X
//! of size b may satisfy Q; a size excluded at X stays excluded below X.  Tests
//! (each a consequence of Q for every B ⊇ X of size b):
//!  * closure (item 2, sat_B): if A + y ⊆ A + X then A + y ⊆ S, so y ∈ B; such y
//!    are added at once, and the branch dies if one of them is forbidden;
//!  * |X| <= b and |A + X| <= |S| = a + b + r;
//!  * cover: B has runs_B(1) <= K runs and S has runs_S(1) = runs_C(1) <= K runs
//!    (item 7), so X lies in K intervals of total length <= b and A + X in K
//!    intervals of total length <= a + b + r (cover.rs);
//!  * caps on ov_X, the energy bound and, for b = a, item 10 (bbound.rs).
//! Every X whose size is a surviving b is tested with the complete `q_check`.
use crate::bbound::BBound;
use crate::cover::{cover_bits, cover_list};
use crate::params::{Par, NJ};
use crate::qcheck::q_check;

#[derive(Clone, Copy, Debug)]
pub struct BOpts {
    pub closure: bool,
    pub cover: bool,
    pub ovcap: bool,
    pub sq: bool,
    pub energy: bool,
    pub rep2: bool,
    /// search only B with -1 not in B (0 starts a run); `search` then adds all
    /// translates B - y (y in B), which satisfy Q as well (canon.rs)
    pub runstart: bool,
}

#[derive(Default, Clone, Debug)]
pub struct BStats {
    pub searches: u64,
    pub nodes: u64,
    pub checks: u64,
    /// nodes by |X|
    pub by_size: [u64; 16],
    /// candidates scanned / pre-checked / viable
    pub cand: [u64; 3],
    /// children killed by: closure conflict, cheap tests, cover, energy
    pub kill: [u64; 4],
    /// candidates killed in the pre-check by: sizes and covers, caps and energy
    pub pkill: [u64; 2],
}

pub struct BSearch<'p> {
    pub(crate) par: &'p Par,
    pub(crate) p: usize,
    pub(crate) a: usize,
    pub(crate) r: usize,
    pub(crate) opts: BOpts,
    pub(crate) al: Vec<usize>,
    pub(crate) cnta: Vec<u8>,
    /// K = runs_A(1) - 1 + max(0, R - ov_A(1))
    pub(crate) kk: usize,
    /// bounds of the sizes allowed for this A (ascending b)
    pub(crate) bb: Vec<BBound>,
    /// sum_{t != 0} ov_A(t)^2
    pub(crate) eaq: i64,
    pub(crate) xs: Vec<usize>,
    pub(crate) inx: Vec<bool>,
    pub(crate) rep: Vec<u8>,
    pub(crate) sbits: Vec<u64>,
    pub(crate) ssize: usize,
    pub(crate) ovx: Vec<u8>,
    /// sum_{t != 0} ov_X(t)^2
    pub(crate) sq: i64,
    pub(crate) forb: Vec<bool>,
    pub(crate) mark: Vec<u32>,
    pub(crate) stamp: u32,
    /// nsa[y] = number of new sums of y (see bstate.rs)
    pub(crate) nsa: Vec<u8>,
    pub(crate) pend: Vec<usize>,
    pub(crate) gbuf: Vec<usize>,
    /// vm[y]: sizes for which the candidate y is viable at the current node
    pub(crate) vm: Vec<u32>,
    pub found: Vec<Vec<usize>>,
    pub st: BStats,
}

impl<'p> BSearch<'p> {
    pub fn new(par: &'p Par, opts: BOpts) -> BSearch<'p> {
        let p = par.p;
        BSearch {
            par, p, a: par.a, r: par.r, opts,
            al: Vec::new(), cnta: Vec::new(), kk: 0, bb: Vec::new(), eaq: 0,
            xs: Vec::new(), inx: vec![false; p], rep: vec![0; p], sbits: vec![0; (p + 63) / 64],
            ssize: 0, ovx: vec![0; p], sq: 0, forb: vec![false; p], mark: vec![0; p],
            stamp: 0, nsa: vec![par.a as u8; p], pend: Vec::new(), gbuf: Vec::new(), vm: vec![0; p], found: Vec::new(), st: BStats::default(),
        }
    }

    /// Finds (into self.found, sorted) every B with Q(A, B), for A sorted with
    /// overlaps cnta, k runs, and allowed sizes `mask` (bits index par.bs).
    pub fn search(&mut self, av: &[usize], cnta: &[u8], k: usize, mask: u32) {
        let p = self.p;
        self.st.searches += 1;
        self.found.clear();
        self.al = av.to_vec();
        self.cnta = cnta.to_vec();
        let rr = (self.r + 3) as i64;
        self.kk = (k as i64 - 1 + (rr - cnta[1] as i64).max(0)) as usize;
        let mut nv = [0i64; NJ];
        for t in 1..p {
            nv[cnta[t] as usize] += 1;
        }
        self.eaq = (1..p).map(|t| (cnta[t] as i64).pow(2)).sum();
        self.bb = (0..self.par.bs.len())
            .filter(|&i| mask >> i & 1 == 1)
            .map(|i| BBound::new(&self.par.bs[i], nv, self.eaq))
            .collect();
        let mut aa = vec![false; p];
        for &x in av {
            for &y in av {
                aa[(x + y) % p] = true;
            }
        }
        let naa = aa.iter().filter(|&&v| v).count();
        let (a, r, rr) = (self.a, self.r, self.r + 3);
        for b in self.bb.iter_mut() {
            b.rep2 = a >= rr + 1 || b.b >= rr + 2 || (a == rr && b.b == rr + 1 && naa > a + b.b + r);
        }
        self.sq = 0;
        if self.opts.runstart {
            self.forb[p - 1] = true;
        }
        self.add(0);
        let full = (1u32 << self.bb.len()) - 1;
        if self.closure(self.top(full)) {
            let m = self.admissible(full);
            if m != 0 {
                self.node(m);
            }
        }
        while !self.xs.is_empty() {
            self.remove_last();
        }
        if self.opts.runstart {
            self.forb[p - 1] = false;
            let mut all: Vec<Vec<usize>> = Vec::new();
            for bv in &self.found {
                for &y0 in bv {
                    let mut t: Vec<usize> = bv.iter().map(|&y| (y + p - y0) % p).collect();
                    t.sort_unstable();
                    all.push(t);
                }
            }
            all.sort();
            all.dedup();
            self.found = all;
        }
    }

    /// The sizes of `mask` still possible for the current X.
    fn admissible(&mut self, mask: u32) -> u32 {
        let n = self.xs.len();
        let ar = self.a + self.r;
        let mut breq = n.max(self.ssize.saturating_sub(ar));
        let mut out = 0u32;
        for (i, b) in self.bb.iter().enumerate() {
            if mask >> i & 1 == 1
                && b.b >= breq
                && (!self.opts.ovcap || b.nviol == 0)
                && (!self.opts.sq || !b.sq || self.sq <= self.eaq)
            {
                out |= 1 << i;
            }
        }
        if out == 0 {
            self.st.kill[1] += 1;
            return 0;
        }
        if self.opts.cover {
            breq = breq.max(cover_list(self.p, &self.xs, self.kk, &mut self.gbuf));
            let cs = cover_bits(self.p, &self.sbits, self.ssize, self.kk, &mut self.gbuf);
            breq = breq.max(cs.saturating_sub(ar));
        }
        let mut out2 = out;
        for (i, b) in self.bb.iter().enumerate() {
            if out >> i & 1 == 1 && b.b < breq {
                out &= !(1 << i);
            }
        }
        if out == 0 {
            self.st.kill[2] += 1;
        }
        for (i, b) in self.bb.iter().enumerate() {
            if out >> i & 1 == 1 && self.opts.energy && !b.energy_ok() {
                out &= !(1 << i);
            }
        }
        if out == 0 && out2 != 0 {
            self.st.kill[3] += 1;
        }
        out2 = out;
        out2
    }

    fn node(&mut self, mask: u32) {
        self.st.nodes += 1;
        let n = self.xs.len();
        self.st.by_size[n.min(15)] += 1;
        let at_size = (0..self.bb.len()).any(|i| mask >> i & 1 == 1 && self.bb[i].b == n);
        if at_size && self.ssize == self.a + n + self.r {
            self.st.checks += 1;
            let mut bv = self.xs.clone();
            bv.sort_unstable();
            if q_check(self.p, self.r, &self.al, &bv).is_ok() {
                self.found.push(bv);
            }
        }
        let top = self.top(mask);
        if n >= top {
            return;
        }
        let budget = self.a + top + self.r;
        let cands = self.candidates();
        let ss = self.ssize;
        let mut xsorted = self.xs.clone();
        xsorted.sort_unstable();
        let mut ssorted = Vec::with_capacity(self.ssize);
        for w in 0..self.sbits.len() {
            let mut bits = self.sbits[w];
            while bits != 0 {
                ssorted.push(w * 64 + bits.trailing_zeros() as usize);
                bits &= bits - 1;
            }
        }
        let mut viable: Vec<(usize, usize, u32)> = Vec::new();
        let mut forbidden: Vec<usize> = Vec::new();
        self.st.cand[0] += cands.len() as u64;
        for &(ns, y) in &cands {
            if ss + ns <= budget {
                self.st.cand[1] += 1;
            }
            let m = if ss + ns <= budget { self.child_mask(y, ns, mask, &xsorted, &ssorted) } else { 0 };
            if m != 0 {
                self.st.cand[2] += 1;
            }
            if m != 0 {
                viable.push((ns, y, m));
                self.vm[y] = m;
            } else {
                self.forb[y] = true;
                forbidden.push(y);
            }
        }
        let mask2 = self.rep2_mask(mask);
        for &(_, y, _) in &viable {
            self.vm[y] = 0;
        }
        if mask2 != 0 {
            let top2 = self.top(mask2);
            viable.sort_unstable_by(|x, y| y.cmp(x));
            for &(_, y, m) in &viable {
                if m & mask2 != 0 {
                    self.add(y);
                    let cs = self.closure(top2);
                    if !cs {
                        self.st.kill[0] += 1;
                    }
                    if cs {
                        let mm = self.admissible(mask2);
                        if mm != 0 {
                            self.node(mm);
                        }
                    }
                    while self.xs.len() > n {
                        self.remove_last();
                    }
                }
                self.forb[y] = true;
                forbidden.push(y);
            }
        }
        for &y in &forbidden {
            self.forb[y] = false;
        }
    }
}
