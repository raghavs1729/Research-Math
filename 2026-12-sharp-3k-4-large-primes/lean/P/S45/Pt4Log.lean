import P.S45.Pt4LogAn
import P.S45.Pt4Kill
import P.S45.Pt2Cover

/-!
# S45/Pt4Log — `PtLog` (hypothesis `HLog`) on the chart (block the local chart, item 2)

Paper: `w2-a7.tex` l.436–441 (proof of `lem:w2-log`). `ptLog_of_chart`: on every open `V ⊆ C.U` with `hK`,
`PtLog T e V Kp`, if the chart points carry `PtFacts` and `HessPt` (the pointwise conclusion of
`S3.generic_package`, `hessPt_generic`) and `tt` is a function of `z` (`htz`, as in `ptSub_of_chart`).
Pieces: `hL_of_kill` (`Pt4LogAn`, analytic), `d2G_kill` (`Pt4Kill`), `ptLog_of_cover`.
-/

open Matrix

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- **`PtLog` from the chart** -/
theorem ptLog_of_chart {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hn : S3.Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hsep : S3.Sep G)
    {e : Fin 3 → Idx m₁ m₂ m₃} (he : ∀ i, listOf (e i) = i) {ED : EigenData T} {Δ : Set (Fin ED.n)}
    {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (C : ChartOpen T G e ED Δ Φ)
    (hΦ : ∀ t v, Φ t v → ∃ ρ, PtFacts G T t v ρ) (hΦH : ∀ t v, Φ t v → HessPt G T t v)
    (htz : ∀ p ∈ C.U, ∀ q ∈ C.U, p none = q none → C.tt p = C.tt q)
    {V : Set (ZX m₁ m₂ m₃ → ℂ)} (hVo : IsOpen V) (hV : V ⊆ C.U)
    {Kp : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hK : ∀ p ∈ V, Kp p = (LinearMap.ker (T.Lt (C.tt p) (G.y (C.tt p) (C.vv p))).mulVecLin).map (scl T (C.tt p))) :
    PtLog T e V Kp := by
  refine ptLog_of_cover he hVo (C.toCover hΦ hV hK) fun p hp a i h hh hν0 => ?_
  have hpU := hV hp
  show ∑ c, pdx a (fun q => nuPt G T (C.tt q) (C.vv q) e i c) p * h c = 0
  have hν0' : nvecC (nuPt G T (C.tt p) (C.vv p) e) h i = 0 := hν0
  rw [nvecC_nuPt, div_eq_zero_iff] at hν0'
  have hν := hν0'.resolve_right (C.hc p hpU i)
  have hkK : scl T (-C.tt p) h ∈ G.Kker T (C.tt p) (C.vv p) := by
    rw [hK p hp] at hh
    obtain ⟨k, hk, rfl⟩ := hh
    rw [scl_neg_scl]
    exact LinearMap.mem_ker.1 hk
  exact hL_of_kill hG C.isOpen C.dtt C.dvv C.hPt htz e hpU (C.hc p hpU) a i h hν
    (fun w hw => d2G_kill hn hG hsep (C.hPt p hpU) (hΦH _ _ (C.hΦ p hpU)) i hkK hν hw)

end S45

end Circle
