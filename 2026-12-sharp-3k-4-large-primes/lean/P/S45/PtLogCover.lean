import P.S45.PtSubCover

/-!
# S45/PtLogCover — `PtLog` (hypothesis `HLog`) reduced to the chart conormals

`ptLog_of_cover`: on an open `V` with a chart cover, `PtLog T e V Kp` follows from the same statement for the one
field of chart conormals `N q = nuPt G T (tt q) (vv q) e` (every family of normal forms equals it on `V`,
`ChartCover.nu_eq`). The remaining statement is `lem:w2-log`: `(d ν_i)(h) = 0` for `h ∈ K_y ∩ ker ν_i`.
-/

open Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

/-- **`PtLog` from its form for the chart conormals** -/
theorem ptLog_of_cover {G : FocalChart m₁ m₂ m₃} {e : Fin 3 → Idx m₁ m₂ m₃} (he : ∀ i, listOf (e i) = i)
    {V : Set (ZX m₁ m₂ m₃ → ℂ)} (hV : IsOpen V)
    {Kp : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)} (C : ChartCover G T e V Kp)
    (hL : ∀ p ∈ V, ∀ (a : Idx m₁ m₂ m₃) (i : Fin 3), ∀ h ∈ Kp p,
      nvecC (nuPt G T (C.tt p) (C.vv p) e) h i = 0 →
      ∑ c, pdx a (fun q => nuPt G T (C.tt q) (C.vv q) e i c) p * h c = 0) : PtLog T e V Kp := by
  intro νf _ hνf p hp a i h hh hν0
  have hνeq : ∀ q ∈ V, νf q = nuPt G T (C.tt q) (C.vv q) e := fun q hq => C.nu_eq he hνf hq
  rw [hνeq p hp] at hν0
  rw [← hL p hp a i h hh hν0]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hev : (fun q => νf q i c) =ᶠ[𝓝 p] fun q => nuPt G T (C.tt q) (C.vv q) e i c :=
    Filter.mem_of_superset (hV.mem_nhds hp) fun q hq => by
      show νf q i c = _
      rw [hνeq q hq]
  rw [pdx, pdx, hev.fderiv_eq]

end S45

end Circle
