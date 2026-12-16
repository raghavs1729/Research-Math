//! State updates of the B-search: insertion and removal of elements of X
//! (overlaps of X, the sumset A + X with multiplicities, the per-size bounds),
//! closure and candidate enumeration.  Removal is the exact inverse of insertion.
//!
//! nsa[y] = |(A + y) \ (A + X)| for every y.  y is adjacent to X (y - x in A - A
//! for some x in X) iff A + y meets A + X iff nsa[y] < a, and y belongs to the
//! closure {y : A + y ⊆ A + X} iff nsa[y] = 0; elements whose nsa drops to 0 are
//! queued in `pend`.
use crate::bsearch::BSearch;

impl<'p> BSearch<'p> {
    pub(crate) fn top(&self, mask: u32) -> usize {
        self.bb[31 - mask.leading_zeros() as usize].b
    }

    pub(crate) fn ovinc(&mut self, t: usize) {
        let x = self.ovx[t] as i64;
        self.ovx[t] += 1;
        self.sq += 2 * x + 1;
        let j = self.cnta[t] as usize;
        for b in self.bb.iter_mut() {
            b.inc(j, x);
        }
    }

    pub(crate) fn ovdec(&mut self, t: usize) {
        let x = self.ovx[t] as i64;
        let j = self.cnta[t] as usize;
        for b in self.bb.iter_mut() {
            b.dec(j, x);
        }
        self.ovx[t] -= 1;
        self.sq -= 2 * x - 1;
    }

    pub(crate) fn add(&mut self, y: usize) {
        let p = self.p;
        for i in 0..self.xs.len() {
            let t = (y + p - self.xs[i]) % p;
            self.ovinc(t);
            self.ovinc(p - t);
        }
        self.xs.push(y);
        self.inx[y] = true;
        for i in 0..self.al.len() {
            let z = (self.al[i] + y) % p;
            if self.rep[z] == 0 {
                self.sbits[z >> 6] |= 1u64 << (z & 63);
                self.ssize += 1;
                for j in 0..self.al.len() {
                    let w = (z + p - self.al[j]) % p;
                    self.nsa[w] -= 1;
                    if self.nsa[w] == 0 && !self.inx[w] {
                        self.pend.push(w);
                    }
                }
            }
            self.rep[z] += 1;
        }
    }

    pub(crate) fn remove_last(&mut self) {
        let p = self.p;
        let y = self.xs.pop().unwrap();
        self.inx[y] = false;
        for i in 0..self.al.len() {
            let z = (self.al[i] + y) % p;
            self.rep[z] -= 1;
            if self.rep[z] == 0 {
                self.sbits[z >> 6] &= !(1u64 << (z & 63));
                self.ssize -= 1;
                for j in 0..self.al.len() {
                    self.nsa[(z + p - self.al[j]) % p] += 1;
                }
            }
        }
        for i in (0..self.xs.len()).rev() {
            let t = (y + p - self.xs[i]) % p;
            self.ovdec(p - t);
            self.ovdec(t);
        }
    }

    /// Adds the forced elements (item 2); false if one is forbidden or |X| > top.
    pub(crate) fn closure(&mut self, top: usize) -> bool {
        if !self.opts.closure {
            self.pend.clear();
            return self.xs.len() <= top;
        }
        while let Some(w) = self.pend.pop() {
            if self.inx[w] || self.nsa[w] != 0 {
                continue;
            }
            if self.forb[w] || self.xs.len() >= top {
                self.pend.clear();
                return false;
            }
            self.add(w);
        }
        self.xs.len() <= top
    }

    /// The neighbours of X that are neither in X nor forbidden, with nsa.
    pub(crate) fn candidates(&mut self) -> Vec<(usize, usize)> {
        let p = self.p;
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.mark.iter_mut().for_each(|m| *m = 0);
            self.stamp = 1;
        }
        let st = self.stamp;
        let mut v = Vec::new();
        for w in 0..self.sbits.len() {
            let mut bits = self.sbits[w];
            while bits != 0 {
                let z = w * 64 + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                for j in 0..self.al.len() {
                    let y = (z + p - self.al[j]) % p;
                    if self.inx[y] || self.mark[y] == st {
                        continue;
                    }
                    self.mark[y] = st;
                    if !self.forb[y] {
                        v.push((self.nsa[y] as usize, y));
                    }
                }
            }
        }
        v
    }
}
