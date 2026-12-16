//! Complete test of the predicate Q r A B (all eleven items of FP.lean) for one
//! pair, from scratch, and the test of Solved r A B C.  Used on every pair the
//! B-search proposes; independent of the incremental data of the search.
use crate::params::thr;

fn ov_all(p: usize, inx: &[bool], xs: &[usize]) -> Vec<usize> {
    // ov[t] = #{x in X : x - t in X}
    let mut ov = vec![0usize; p];
    for &x in xs {
        for &y in xs {
            if x != y {
                ov[(x + p - y) % p] += 1;
            }
        }
    }
    ov[0] = xs.len();
    let _ = inx;
    ov
}

fn member(p: usize, xs: &[usize]) -> Vec<bool> {
    let mut m = vec![false; p];
    for &x in xs {
        m[x % p] = true;
    }
    m
}

/// X = Y + t for some t (sets given sorted, as membership arrays for X).
fn is_translate(p: usize, xv: &[usize], inx: &[bool], yv: &[usize]) -> bool {
    if xv.len() != yv.len() || xv.is_empty() {
        return xv.len() == yv.len();
    }
    (0..p).any(|t| yv.iter().all(|&y| inx[(y + t) % p]))
}

/// delta(r; X, Y, Z) of Statement.lean (r >= 0 here).
fn delta(p: usize, r: usize, x: (&[usize], &[bool]), y: (&[usize], &[bool]), z: (&[usize], &[bool])) -> usize {
    let first = is_translate(p, x.0, x.1, y.0) || is_translate(p, x.0, x.1, z.0);
    let second = r >= 2 && y.0.len() == r + 4 && z.0.len() == r + 4 && is_translate(p, y.0, y.1, z.0);
    (first || second) as usize
}

/// Ok(()) if Q r A B holds, else the first failing item.  av, bv sorted residues.
pub fn q_check(p: usize, r: usize, av: &[usize], bv: &[usize]) -> Result<(), &'static str> {
    let (a, b) = (av.len(), bv.len());
    let rr = r + 3;
    if a < rr || a > b || a > 2 * r + 4 || b > 2 * r + 5 {
        return Err("1:sizes");
    }
    if p >= thr(r, a, b) {
        return Err("1:p_lt");
    }
    let ina = member(p, av);
    let inb = member(p, bv);
    let mut ins = vec![false; p];
    let mut rep = vec![0usize; p];
    for &x in av {
        for &y in bv {
            let z = (x + y) % p;
            ins[z] = true;
            rep[z] += 1;
        }
    }
    let ssz = ins.iter().filter(|&&v| v).count();
    if ssz != a + b + r {
        return Err("1:card_sum");
    }
    let c = p - ssz;
    if b > c {
        return Err("1:size_bc");
    }
    if !ina[0] || ina[p - 1] || !inb[0] {
        return Err("5:normalisation");
    }
    let ova = ov_all(p, &ina, av);
    let ovb = ov_all(p, &inb, bv);
    let runs_a = a - ova[1];
    if runs_a > r + 2 {
        return Err("5:runs_A");
    }
    for t in 1..p {
        if ova[t] > ova[1] {
            return Err("5:ov_max");
        }
        if ova[t] > r + 2 {
            return Err("4:cap_A");
        }
        if ovb[t] > r + 3 || (a == b && ovb[t] > r + 2) {
            return Err("4:cap_B");
        }
    }
    // item 8 (integers)
    let (ai, bi, ri) = (a as i64, b as i64, rr as i64);
    let e = if a == b { 0 } else { 1 };
    for t in 1..p {
        let (j, x) = (ova[t] as i64, ovb[t] as i64);
        if j >= 1 && x < j + bi - ai + 1 - (ri - j).max(0) {
            return Err("8:couple_AB");
        }
        if x >= 1 && j < x + ai - bi + 1 - (ri - x).max(e) {
            return Err("8:couple_BA");
        }
    }
    // item 2: saturation (the inclusions A ⊆ {..}, B ⊆ {..} are automatic)
    for y in 0..p {
        if av.iter().all(|&x| ins[(x + y) % p]) != inb[y] {
            return Err("2:sat_B");
        }
    }
    for x in 0..p {
        if bv.iter().all(|&y| ins[(x + y) % p]) != ina[x] {
            return Err("2:sat_A");
        }
    }
    // item 6
    if a >= r + 4 || b >= r + 5 {
        if (0..p).any(|z| ins[z] && rep[z] < 2) {
            return Err("6:rep_two");
        }
    }
    // item 7: C = -(G \ S); runs X 1 = #{x in X : x+1 not in X}
    let cv: Vec<usize> = (0..p).filter(|&z| !ins[(p - z) % p]).collect();
    let inc = member(p, &cv);
    let kk = runs_a as i64 - 1 + (ri - ova[1] as i64).max(0);
    let runs_b = bv.iter().filter(|&&y| !inb[(y + 1) % p]).count() as i64;
    let runs_c = cv.iter().filter(|&&z| !inc[(z + 1) % p]).count() as i64;
    if runs_b > kk || runs_c > kk {
        return Err("7:runs_BC");
    }
    // item 9: connectivity of B under steps in A - A
    let mut diff = vec![false; p];
    for &x in av {
        for &y in av {
            diff[(x + p - y) % p] = true;
        }
    }
    let mut seen = vec![false; p];
    let mut stack = vec![bv[0]];
    seen[bv[0]] = true;
    let mut nseen = 1;
    while let Some(u) = stack.pop() {
        for &v in bv {
            if !seen[v] && diff[(u + p - v) % p] {
                seen[v] = true;
                nseen += 1;
                stack.push(v);
            }
        }
    }
    if nseen != b {
        return Err("9:conn");
    }
    // item 10
    if a == b {
        let sa: usize = (1..p).map(|t| ova[t] * ova[t]).sum();
        let sb: usize = (1..p).map(|t| ovb[t] * ovb[t]).sum();
        if sb > sa {
            return Err("10:sq_label");
        }
    }
    // item 11
    if a == rr && b == rr + 1 {
        for &x in av {
            for &y in bv {
                if rep[(x + y) % p] <= 1 {
                    let rest: Vec<usize> = bv.iter().copied().filter(|&u| u != y).collect();
                    let inr = member(p, &rest);
                    if !is_translate(p, &rest, &inr, av) {
                        return Err("11:boundary");
                    }
                }
            }
        }
    }
    // item 3: admissibility; trioR = p - a - b - c = r here, Avoids is automatic
    let (sa, sb, sc) = ((av, &ina[..]), (bv, &inb[..]), (&cv[..], &inc[..]));
    if a < rr + delta(p, r, sa, sb, sc) || b < rr + delta(p, r, sb, sa, sc) || c < rr + delta(p, r, sc, sa, sb) {
        return Err("3:adm");
    }
    Ok(())
}

/// Length of the shortest progression of difference d (dinv = 1/d) containing xs.
fn ap_len(p: usize, dinv: usize, xs: &[usize], mark: &mut [bool]) -> usize {
    for m in mark.iter_mut() {
        *m = false;
    }
    for &x in xs {
        mark[x * dinv % p] = true;
    }
    let (mut first, mut prev, mut maxgap) = (usize::MAX, 0, 0);
    for u in 0..p {
        if mark[u] {
            if first == usize::MAX {
                first = u;
            } else {
                maxgap = maxgap.max(u - prev);
            }
            prev = u;
        }
    }
    maxgap = maxgap.max(first + p - prev);
    p - maxgap + 1
}

pub fn inverse(p: usize, d: usize) -> usize {
    (1..p).find(|&e| d * e % p == 1).unwrap()
}

/// Solved r A B C with C = -(G \ (A+B)): some d != 0 puts each X in a progression
/// of difference d with at most |X| + r + 1 terms.
pub fn solved(p: usize, r: usize, av: &[usize], bv: &[usize]) -> bool {
    let mut ins = vec![false; p];
    for &x in av {
        for &y in bv {
            ins[(x + y) % p] = true;
        }
    }
    let cv: Vec<usize> = (0..p).filter(|&z| !ins[(p - z) % p]).collect();
    let mut mark = vec![false; p];
    for d in 1..p {
        let di = inverse(p, d);
        if ap_len(p, di, av, &mut mark) <= av.len() + r + 1
            && ap_len(p, di, bv, &mut mark) <= bv.len() + r + 1
            && ap_len(p, di, &cv, &mut mark) <= cv.len() + r + 1
        {
            return true;
        }
    }
    false
}
