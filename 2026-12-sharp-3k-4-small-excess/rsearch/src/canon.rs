//! Symmetries of Q and Solved used by the search, and canonical forms.
//!
//! Q(A,B) and Solved are invariant under
//!   (A, B) -> (e A - x0, e B - y0),  e = ±1,  x0 a run start of eA,  y0 in eB.
//! (Translating A or B alone translates S = A+B and C = -(G \ S); every item of Q
//! is translation invariant except the normalisation 0 ∈ A, -1 ∉ A, 0 ∈ B, which
//! is exactly what the choice of x0, y0 restores.  Negation maps ov_X(t) to
//! ov_X(-t), keeps run counts in step 1, keeps translates, and maps C to -C;
//! items 4-8 and 10 range over all t != 0, so they are unchanged.)
//! The search runs the B-search only for the least A of each orbit
//! {e A - x0} and counts each B found once per member of the orbit.

/// e*X - x0 (mod p), sorted.
fn image(p: usize, xs: &[usize], neg: bool, x0: usize) -> Vec<usize> {
    let mut v: Vec<usize> = xs
        .iter()
        .map(|&x| {
            let y = if neg { (p - x) % p } else { x };
            (y + p - x0) % p
        })
        .collect();
    v.sort_unstable();
    v
}

/// Run starts of e*X (elements y with y-1 not in e*X).
fn run_starts(p: usize, xs: &[usize], neg: bool) -> Vec<usize> {
    let ex: Vec<usize> = xs.iter().map(|&x| if neg { (p - x) % p } else { x }).collect();
    ex.iter().copied().filter(|&y| !ex.contains(&((y + p - 1) % p))).collect()
}

/// The orbit {e A - x0} of a normalised A (sorted), deduplicated, with the sign e
/// (true = -1) of one representation of each member; and whether A is its least
/// member.
pub fn a_orbit(p: usize, av: &[usize]) -> (bool, Vec<(bool, Vec<usize>)>) {
    let mut orb: Vec<(bool, Vec<usize>)> = Vec::new();
    for &neg in &[false, true] {
        for x0 in run_starts(p, av, neg) {
            let im = image(p, av, neg, x0);
            if !orb.iter().any(|(_, w)| *w == im) {
                orb.push((neg, im));
            }
        }
    }
    let least = orb.iter().all(|(_, w)| w.as_slice() >= av);
    (least, orb)
}

/// Necessary condition for `a_orbit(p, av).0` (av sorted, normalised): the run
/// starting at 0 is a longest run (a translate e A - x0 starting with a longer run
/// 0, 1, .., L-1 is lexicographically smaller; -A has the same run lengths).
pub fn longest_run_at_zero(p: usize, av: &[usize]) -> bool {
    let n = av.len();
    let mut l0 = 1;
    while l0 < n && av[l0] == l0 {
        l0 += 1;
    }
    let mut cur = 1;
    for i in 1..n {
        cur = if av[i] == av[i - 1] + 1 { cur + 1 } else { 1 };
        if cur > l0 {
            return false;
        }
    }
    let _ = p;
    true
}

/// e*B (mod p), sorted.
pub fn signed(p: usize, bv: &[usize], neg: bool) -> Vec<usize> {
    image(p, bv, neg, 0)
}

/// Canonical form of a pair, identical to canon.py: the least (A', B') with
/// A' = eA - x0 (x0 a run start of eA) and B' = eB - y0 (y0 in eB).
pub fn pair_canon(p: usize, av: &[usize], bv: &[usize]) -> (Vec<usize>, Vec<usize>) {
    let mut best: Option<(Vec<usize>, Vec<usize>)> = None;
    for &neg in &[false, true] {
        let eb = signed(p, bv, neg);
        let bb = eb.iter().map(|&y0| image(p, &eb, false, y0)).min().unwrap();
        for x0 in run_starts(p, av, neg) {
            let cand = (image(p, av, neg, x0), bb.clone());
            if best.as_ref().map_or(true, |b| cand < *b) {
                best = Some(cand);
            }
        }
    }
    best.unwrap()
}

pub fn fmt_set(v: &[usize]) -> String {
    v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}

/// A dump line `Q p r a b A=.. B=..`.
pub fn q_line(p: usize, r: usize, av: &[usize], bv: &[usize]) -> String {
    format!("Q {} {} {} {} A={} B={}", p, r, av.len(), bv.len(), fmt_set(av), fmt_set(bv))
}
