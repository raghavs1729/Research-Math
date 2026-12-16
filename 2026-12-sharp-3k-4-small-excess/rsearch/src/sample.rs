//! Validation by random near-miss pairs at one (r, p): every sampled pair that
//! the slow checker (naive.rs) accepts must be among the pairs the search found,
//! and no found pair may be rejected.  Generators: symmetry images of found pairs
//! (must be found), perturbations of found pairs, random unions of intervals, and
//! B grown greedily (small sumset) along A - A from a random A.
use crate::job::{run_job, JobOpts};
use crate::naive;
use crate::params::pmax;
use std::collections::{BTreeMap, HashSet};

pub fn parse_q_line(line: &str) -> Option<(usize, usize, Vec<usize>, Vec<usize>)> {
    let parts: Vec<&str> = line.split_whitespace().collect();
    if parts.len() < 7 || parts[0] != "Q" {
        return None;
    }
    let set = |s: &str| s.split(',').map(|x| x.parse().ok()).collect::<Option<Vec<usize>>>();
    let av = set(parts[5].strip_prefix("A=")?)?;
    let bv = set(parts[6].strip_prefix("B=")?)?;
    Some((parts[1].parse().ok()?, parts[2].parse().ok()?, av, bv))
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

type Pair = (Vec<usize>, Vec<usize>);

/// Translate A to a random run start and B to a random element (sorted, distinct).
fn normalise(p: usize, av: &[usize], bv: &[usize], g: &mut Rng) -> Option<Pair> {
    let mut a: Vec<usize> = av.iter().map(|x| x % p).collect();
    let mut b: Vec<usize> = bv.iter().map(|x| x % p).collect();
    a.sort_unstable();
    a.dedup();
    b.sort_unstable();
    b.dedup();
    let starts: Vec<usize> = a.iter().copied().filter(|&x| !a.contains(&((x + p - 1) % p))).collect();
    if starts.is_empty() || b.is_empty() {
        return None;
    }
    let (x0, y0) = (starts[g.below(starts.len())], b[g.below(b.len())]);
    let mut a2: Vec<usize> = a.iter().map(|&x| (x + p - x0) % p).collect();
    let mut b2: Vec<usize> = b.iter().map(|&y| (y + p - y0) % p).collect();
    a2.sort_unstable();
    b2.sort_unstable();
    Some((a2, b2))
}

fn intervals(p: usize, total: usize, k: usize, g: &mut Rng) -> Vec<usize> {
    let mut v = Vec::new();
    let k = k.max(1).min(total);
    for i in 0..k {
        let len = if i + 1 == k { total - v.len() } else { 1 + g.below(total - v.len() - (k - i - 1)) };
        let start = g.below(p);
        v.extend((0..len).map(|j| (start + j) % p));
    }
    v
}

/// B grown from {0} along A - A, each step taking a random element among those
/// adding the fewest new sums.
fn greedy_b(p: usize, av: &[usize], b: usize, g: &mut Rng) -> Vec<usize> {
    let mut bs = vec![0usize];
    let diffs: Vec<usize> = av.iter().flat_map(|&x| av.iter().map(move |&y| (x + p - y) % p)).collect();
    while bs.len() < b {
        let sum: HashSet<usize> = av.iter().flat_map(|&x| bs.iter().map(move |&y| (x + y) % p)).collect();
        let mut best = (usize::MAX, Vec::new());
        for &y in &bs {
            for &d in &diffs {
                let z = (y + d) % p;
                if bs.contains(&z) {
                    continue;
                }
                let ns = av.iter().filter(|&&x| !sum.contains(&((x + z) % p))).count() + g.below(2);
                if ns < best.0 {
                    best = (ns, vec![z]);
                } else if ns == best.0 {
                    best.1.push(z);
                }
            }
        }
        if best.1.is_empty() {
            break;
        }
        bs.push(best.1[g.below(best.1.len())]);
    }
    bs
}

fn candidate(p: usize, r: usize, kind: usize, base: &[Pair], g: &mut Rng) -> Option<Pair> {
    let a = r + 3 + g.below(r + 2);
    let pick = |g: &mut Rng| base[g.below(base.len())].clone();
    match kind {
        // symmetry image of a found pair
        0 if !base.is_empty() => {
            let (av, bv) = pick(g);
            if g.below(2) == 1 {
                let na: Vec<usize> = av.iter().map(|&x| (p - x) % p).collect();
                let nb: Vec<usize> = bv.iter().map(|&y| (p - y) % p).collect();
                normalise(p, &na, &nb, g)
            } else {
                normalise(p, &av, &bv, g)
            }
        }
        // perturbation of a found pair
        1 if !base.is_empty() => {
            let (mut av, mut bv) = pick(g);
            let lam = 1 + g.below(p - 1);
            match g.below(6) {
                0 => { let i = g.below(bv.len()); bv[i] = g.below(p); }
                1 => { let i = g.below(av.len()); av[i] = g.below(p); }
                2 => { let i = g.below(bv.len()); bv[i] = (bv[i] + p + g.below(5) - 2) % p; }
                3 => { let i = g.below(av.len()); av[i] = (av[i] + p + g.below(5) - 2) % p; }
                4 => { if g.below(2) == 0 { bv.push(g.below(p)); } else if bv.len() > 1 { bv.remove(g.below(bv.len())); } }
                _ => { av = av.iter().map(|&x| x * lam % p).collect(); bv = bv.iter().map(|&y| y * lam % p).collect(); }
            }
            normalise(p, &av, &bv, g)
        }
        // random unions of intervals
        2 => {
            let bb = a + g.below(2 * r + 6 - a);
            let av = intervals(p, a, 1 + g.below(r + 2), g);
            let bv = intervals(p, bb, 1 + g.below(2 * r + 3), g);
            normalise(p, &av, &bv, g)
        }
        // A: a found A or random intervals; B grown greedily
        _ => {
            let av0 = if !base.is_empty() && g.below(2) == 0 { pick(g).0 } else { intervals(p, a, 1 + g.below(r + 2), g) };
            let (av, _) = normalise(p, &av0, &[0], g)?;
            let bb = av.len() + g.below(2 * r + 6 - av.len());
            let mut bv = greedy_b(p, &av, bb, g);
            bv.sort_unstable();
            Some((av, bv))
        }
    }
}

pub fn run(r: usize, p: usize, n: usize, seed: u64, o: JobOpts) {
    let mut o2 = o;
    o2.dump = true;
    let mut found: HashSet<Pair> = HashSet::new();
    for a in r + 3..=2 * r + 4 {
        if p < pmax(r, a) {
            found.extend(run_job(r, a, p, o2).pair_list);
        }
    }
    let base: Vec<Pair> = found.iter().cloned().collect();
    let mut g = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let mut hist: BTreeMap<&'static str, usize> = BTreeMap::new();
    let (mut tested, mut qtrue, mut bad) = (0usize, 0usize, 0usize);
    let mut per_kind = [0usize; 4];
    for i in 0..n {
        let kind = i % 4;
        let Some((av, bv)) = candidate(p, r, kind, &base, &mut g) else { continue };
        tested += 1;
        per_kind[kind] += 1;
        let f = naive::q_fails(p, r, &av, &bv);
        let infound = found.contains(&(av.clone(), bv.clone()));
        if f.is_empty() {
            qtrue += 1;
        } else {
            *hist.entry(f[0]).or_insert(0) += 1;
        }
        if f.is_empty() != infound || (kind == 0 && !infound) {
            bad += 1;
            println!("DISAGREE kind={} naive_fails={:?} found={} A={:?} B={:?}", kind, f, infound, av, bv);
        }
    }
    println!(
        "# sample r={} p={}: found pairs {}, tested {} (per generator {:?}), naive-Q true {}, disagreements {}",
        r, p, found.len(), tested, per_kind, qtrue, bad
    );
    println!("# first failing item among rejected samples: {:?}", hist);
}
