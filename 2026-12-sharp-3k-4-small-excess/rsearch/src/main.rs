//! Exhaustive verifier of the finite propositions FP r (r = 0..3) of
//! lowdensity/LowDensity/SmallExcess/FP.lean.
//!
//! usage:
//!   rsearch job R A P [flags]     one job; prints UNSOLVED/dump lines and a summary line J ...
//!   rsearch dump R P [flags]      all |A| at prime P, Q lines `Q p r a b A=.. B=..`
//!   rsearch naive < dump          re-check Q lines with the slow checker (naive.rs)
//!   rsearch sample R P N SEED     random near-miss pairs: slow checker vs the search
//!   rsearch full [--rs 0,1,2,3] [--threads 2] [--out results]   resumable full run
//!   rsearch selftest              table check against FP.lean
//! flags: --dump --naive --no-energy --no-sym --no-closure --no-cover --no-ovcap --no-sq
//!        --no-benergy --no-rep2 --no-runstart
mod aenum;
mod aprune;
mod bbound;
mod bsearch;
mod bprune;
mod bstate;
mod canon;
mod cover;
mod cputime;
mod driver;
mod job;
mod naive;
mod params;
mod qcheck;
mod sample;

use job::{run_job, JobOpts, JobRes};
use std::io::BufRead;

fn usage() -> ! {
    eprintln!("see the header of src/main.rs for usage");
    std::process::exit(2)
}

/// Positional arguments, job options, and named values (--rs, --threads, --out).
fn parse(args: &[String]) -> (Vec<String>, JobOpts, Vec<(String, String)>) {
    let mut o = JobOpts::standard();
    let mut pos = Vec::new();
    let mut named = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--dump" => o.dump = true,
            "--naive" => o.naive = true,
            "--no-energy" => o.energy = false,
            "--no-sym" => o.sym = false,
            "--no-closure" => o.bopts.closure = false,
            "--no-cover" => o.bopts.cover = false,
            "--no-ovcap" => o.bopts.ovcap = false,
            "--no-sq" => o.bopts.sq = false,
            "--no-benergy" => o.bopts.energy = false,
            "--no-rep2" => o.bopts.rep2 = false,
            "--no-runstart" => o.bopts.runstart = false,
            "--rs" | "--threads" | "--out" => {
                named.push((args[i].clone(), args.get(i + 1).cloned().unwrap_or_else(|| usage())));
                i += 1;
            }
            s if s.starts_with("--") => usage(),
            s => pos.push(s.to_string()),
        }
        i += 1;
    }
    (pos, o, named)
}

fn num(s: Option<&String>) -> usize {
    s.and_then(|v| v.parse().ok()).unwrap_or_else(|| usage())
}

pub fn summary(r: usize, a: usize, p: usize, res: &JobRes, cpu: f64) -> String {
    format!(
        "{} {} {} {} {} {} {} {} {} {} {} {} {} {:.3}",
        r, a, p, res.pairs, res.classes, res.unsolved, res.a_nodes, res.a_passed, res.a_searched,
        res.b_nodes, res.b_checks, res.naive_checked, res.naive_bad, cpu
    )
}

pub const SUMMARY_HEADER: &str =
    "r a p pairs classes unsolved a_nodes a_passed a_searched b_nodes b_checks naive_checked naive_bad cpu_s";

fn job_cmd(r: usize, a: usize, p: usize, o: JobOpts) -> JobRes {
    let t0 = cputime::thread_cpu();
    let res = run_job(r, a, p, o);
    let cpu = cputime::thread_cpu() - t0;
    for l in &res.lines {
        println!("{}", l);
    }
    println!("# J {}", summary(r, a, p, &res, cpu));
    res
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (pos, o, named) = parse(&args);
    match pos.first().map(|s| s.as_str()) {
        Some("job") => {
            let (r, a, p) = (num(pos.get(1)), num(pos.get(2)), num(pos.get(3)));
            println!("# {}", SUMMARY_HEADER);
            job_cmd(r, a, p, o);
        }
        Some("dump") => {
            let (r, p) = (num(pos.get(1)), num(pos.get(2)));
            let mut o = o;
            o.dump = true;
            println!("# {}", SUMMARY_HEADER);
            for a in r + 3..=2 * r + 4 {
                if p < params::pmax(r, a) {
                    job_cmd(r, a, p, o);
                }
            }
        }
        Some("naive") => {
            let (mut n, mut bad) = (0, 0);
            for line in std::io::stdin().lock().lines() {
                let line = line.unwrap();
                let Some((p, r, av, bv)) = sample::parse_q_line(&line) else { continue };
                n += 1;
                let f = naive::q_fails(p, r, &av, &bv);
                let s = naive::solved_pair(p, r, &av, &bv);
                if !f.is_empty() || !s {
                    bad += 1;
                    println!("NAIVE {} fails={:?} solved={}", line, f, s);
                }
            }
            println!("# naive: {} lines checked, {} not (Q and Solved)", n, bad);
        }
        Some("sample") => {
            let (r, p, n, seed) = (num(pos.get(1)), num(pos.get(2)), num(pos.get(3)), num(pos.get(4)));
            sample::run(r, p, n, seed as u64, o);
        }
        Some("full") => driver::full(&named, o),
        Some("selftest") => driver::selftest(),
        Some("onea") => driver::one_a(num(pos.get(1)), num(pos.get(2)), pos.get(3).unwrap_or_else(|| usage()), o),
        _ => usage(),
    }
}
