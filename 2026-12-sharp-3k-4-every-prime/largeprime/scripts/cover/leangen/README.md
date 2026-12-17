# Lean generators for Theorem E (EFFECTIVE.md §9)

These scripts turn the exact certificates in `largeprime/cover/cells.json` into the Lean files
`lean/LowDensity/LargePrime/Cells/C0.lean … C42.lean` and `LargePrime/T63Eff.lean`.
Python 3 with `fractions` only. Paths are resolved relative to the folder `largeprime/`. The Python checks in this directory are only
planning aids. Every fact is proved again in Lean, by the kernel.

Pipeline (run inside this directory):

1. `python3 gen_all_a.py` writes `A/C{i}A.lean` for every cell. These are the facts that need no
   Bernstein check:
   - the `CellCert` definition;
   - the physical condition (`genphys.py`, `glue_phys.py`, `gen_cell_phys.py`, using the QP
     certificates of `../qp/`);
   - the inner Fourier facts with piecewise κ (`gen_inner.py`);
   - F1′ (`Fin0`), `hs1z` and the Z/W conditions (`gen_misc.py`).

   This takes about 10 minutes for all cells.
2. `python3 gen_full.py <outdir>` writes `<outdir>/C{i}.lean`. Each file is the A part plus:
   - the Bernstein facts Fz, FB, FA1–FA3, O1 and O2 (`bernfacts.py` builds the polynomials; `gen_bern.py`
     and `bernplan.py` emit them);
   - the assembly `cell{i}_false`.

   Each 3-variable fact is proved with `BernZ.coverSlice … = true := by decide +kernel`. The
   subdivision is cut into slices of at most 48 Bernstein boxes each, which bounds the kernel memory
   per declaration. Each 2-variable fact is proved with `BernZ.cover2`.

   Two objective facts are not positive on the whole cell box: cell 6 (O2, N = 230) and cell 29
   (O1, N = 63/4). The objective is only needed on the cell ∩ Ω, and each fails only outside Ω.
   They are proved by an (λ, μ) quadtree (`obj_quadtree`):
   - each leaf box is either Bernstein-positive, or disjoint from Ω (closed by `linarith` from
     μ ≤ 2λ, λ ≤ μ, μ ≤ 3);
   - cell 6 has 8 positive leaves and cell 29 has 26.

   This step takes about 5 minutes.
3. `python3 gen_t63eff.py <file>` writes `T63Eff.lean`. It contains:
   - Theorem E (`Extremal.theoremE`), by a `le_total` case split on the grid breakpoints of the
     cover (11 λ-breakpoints and 11 μ-breakpoints, 100 elementary rectangles: 59 sent to cells,
     41 empty in Ω);
   - the corollaries `trio_T63_eff` and `conjecture12_T63_eff`.

   Each rectangle goes to a cell whose certificate box contains rectangle ∩ Ω. The check tests the
   vertices of the clipped polygon.

Build: in `lean/`, `lake build LowDensity.LargePrime.Cells.C{i}` for every i, then
`lake build LowDensity.LargePrime.T63Eff`.
- Each cell file takes 2–6 minutes and up to about 6 GB of memory (`set_option Elab.async false`).
- Two at a time fit in 16 GB.
