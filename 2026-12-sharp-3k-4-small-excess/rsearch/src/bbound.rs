//! Per-size bounds maintained along the B-search (one `BBound` per size b still
//! allowed for the current A).  With j_t = ov_A(t) and x_t = ov_B(t) for the
//! final B ⊇ X of size b (t != 0), Q implies:
//!  * x_t <= hcap[j_t] = min(cap_b, hi_b[j_t])                      (items 4, 8b)
//!  * x_t >= lo_b[j_t] (j_t >= 1) and x_t >= ov_X(t)               (8a, X ⊆ B)
//!  * sum_t x_t = b(b-1) and sum_t j_t x_t >= need_b                (energy, params.rs)
//!  * if b = a: sum x_t^2 <= sum j_t^2 =: E (item 10), hence
//!    sum (x_t - j_t)^2 = sum x^2 - 2 sum j x + sum j^2 <= 2 (E - need_b), and so
//!    sum_t (ov_X(t) - j_t)_+^2 <= 2 (E - need_b).
//! The energy test maximises sum j x over the box [max(lo, ov_X), hcap] with
//! sum x = b(b-1): start from the lower ends and spend the rest on the largest j.
//! Everything depends only on X (not on the order of insertions), and the
//! updates below are exact inverses, so the state is restored on backtracking.
use crate::params::{BPar, NJ};

#[derive(Clone, Debug)]
pub struct BBound {
    pub b: usize,
    pub sq: bool,
    /// every sum of S has at least two representations (set by the B-search)
    pub rep2: bool,
    need: i64,
    w: i64,
    hcap: [i64; NJ],
    lo: [i64; NJ],
    /// nv[v] = #{t != 0 : ov_A(t) = v}
    nv: [i64; NJ],
    /// s[v] = sum over those t of max(lo[v], ov_X(t))
    s: [i64; NJ],
    /// #{t : ov_X(t) > hcap[ov_A(t)]}
    pub nviol: i64,
    ex2: i64,
    ex2max: i64,
}

impl BBound {
    pub fn new(bp: &BPar, nv: [i64; NJ], e2a: i64) -> BBound {
        let mut hcap = [0i64; NJ];
        let mut s = [0i64; NJ];
        for v in 0..NJ {
            hcap[v] = bp.cap_b.min(bp.hi[v]);
            s[v] = nv[v] * bp.lo[v];
        }
        BBound {
            b: bp.b,
            sq: bp.sq,
            rep2: false,
            need: bp.need,
            w: bp.w,
            hcap,
            lo: bp.lo,
            nv,
            s,
            nviol: 0,
            ex2: 0,
            ex2max: 2 * (e2a - bp.need),
        }
    }

    /// ov_X(t) goes from x to x+1, where j = ov_A(t).
    #[inline]
    pub fn inc(&mut self, j: usize, x: i64) {
        if x == self.hcap[j] {
            self.nviol += 1;
        }
        if x >= self.lo[j] {
            self.s[j] += 1;
        }
        if self.sq && x >= j as i64 {
            self.ex2 += 2 * (x - j as i64) + 1;
        }
    }

    /// ov_X(t) goes from x to x-1, where j = ov_A(t).
    #[inline]
    pub fn dec(&mut self, j: usize, x: i64) {
        if x - 1 == self.hcap[j] {
            self.nviol -= 1;
        }
        if x - 1 >= self.lo[j] {
            self.s[j] -= 1;
        }
        if self.sq && x - 1 >= j as i64 {
            self.ex2 -= 2 * (x - 1 - j as i64) + 1;
        }
    }

    /// Energy test and, if b = a, the item-10 excess test.
    pub fn energy_ok(&self) -> bool {
        if self.sq && self.ex2 > self.ex2max {
            return false;
        }
        let used: i64 = self.s.iter().sum();
        let mut budget = self.w - used;
        if budget < 0 {
            return false;
        }
        let mut g: i64 = (1..NJ).map(|v| v as i64 * self.s[v]).sum();
        for v in (1..NJ).rev() {
            let room = (self.nv[v] * self.hcap[v] - self.s[v]).max(0);
            let take = room.min(budget);
            g += v as i64 * take;
            budget -= take;
        }
        budget <= (self.nv[0] * self.hcap[0] - self.s[0]).max(0) && g >= self.need
    }
}
