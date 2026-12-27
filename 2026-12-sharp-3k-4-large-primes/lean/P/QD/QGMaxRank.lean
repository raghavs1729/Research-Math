import P.S3.Charts3Max
import P.QD.QGTangency
import P.S45.AlgBranchGauss

/-!
# QD/QGMaxRank — `QuarterMaxRank` (B3.9 (b), maximal rank on `{f_l = 0}`) at the quarter, and `QuarterTangency`
without hypotheses

Main case: `S3.maxRankOn_proof` (`P/S3/Charts3Max.lean`, copied unchanged).
Its proof uses the matched minimum only through `MM.T`, nonempty lists and the unitary bound (via
`focalProduct_proof`, `generic_package_T`, `hU MM`), so it runs over a trio (`S3.maxRankOn_proof_trio`, script
substitution as in `QGChart`/`QGTangency`). Library facts: `S45.AlgBranch.holFDeriv`, `S45.AlgBranch.gaussLinearFibre`
(files `AlgBranchHol.lean`, `AlgBranchGauss.lean` copied unchanged): proved, so
`QuarterTangencyQ` (= `QC2.QuarterTangency`) holds outright (`QD.quarterTangency`).
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3

variable {m₁ m₂ m₃ : ℕ}

set_option maxHeartbeats 1600000 in
/-- **B3.9m `MaxRankOn`** for the projected equations of every §3 datum -/
theorem maxRankOn_proof_trio (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃) (S3 : S3Data T) (hb4 : bDs T = bEs T)
    (l : Fin 3) : MaxRankOn T (S3.f l) := by
  have hn := hn3
  set G := S3.G
  have hG := S3.hG
  have hprod : FocalProduct G := focalProduct_proof_trio T hUT hn3 S3.Rsp hb4.le G hG
  obtain ⟨c, hc, hpkT⟩ := generic_package_T_trio hHol T hUT hn3 hb4
  obtain ⟨hv₀, hε, hρ, -, -, -, δL, hδL, hloc⟩ := hG
  set ρ' := min (G.ρ / 2) (δL / 2)
  have hρ' : 0 < ρ' := lt_min (by linarith) (by linarith)
  obtain ⟨x, hx, hxv⟩ : ∃ x, MvPolynomial.eval x c ≠ 0 ∧ ‖projE' x - G.v₀‖ < ρ' := by
    have hd := dense_eval_ne_zero hc
    have ho : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < ρ'} :=
      isOpen_lt (continuous_projE'.sub continuous_const).norm continuous_const
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ ho ⟨G.v₀, by
      show ‖projE' G.v₀ - G.v₀‖ < ρ'
      rw [projE'_of_mem hv₀, sub_self, norm_zero]; exact hρ'⟩
    exact ⟨x, hx', hx⟩
  set v₁ := projE' x
  have hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  have hx1 : ‖v₁ - G.v₀‖ < G.ρ / 2 := lt_of_lt_of_le hxv (min_le_left _ _)
  have hx2 : ‖v₁ - G.v₀‖ < δL / 2 := lt_of_lt_of_le hxv (min_le_right _ _)
  have hlocR : ∀ t y', 0 < ‖t‖ → ‖t‖ < G.ε → ‖y' - v₁‖ < δL / 2 → (T.Lt t y').rank ≤ twoK T →
      ∃ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), ‖v - G.v₀‖ < G.ρ ∧ y' = G.y t v := by
    intro t y' ht0 ht hy hr
    refine hloc t y' ht0 ht ?_ hr
    calc ‖y' - G.v₀‖ = ‖(y' - v₁) + (v₁ - G.v₀)‖ := by congr 1; abel
      _ ≤ ‖y' - v₁‖ + ‖v₁ - G.v₀‖ := norm_add_le _ _
      _ < δL := by linarith
  set δs := min G.ε (min (G.ρ / 4) (δL / 2))
  have hδs : 0 < δs := lt_min hε (lt_min (by linarith) (by linarith))
  have hok : StarOK G v₁ δs := ⟨hv₁, hδs, min_le_left _ _, by
    have : δs ≤ G.ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith⟩
  have hδR : δs ≤ δL / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set H := G.star v₁ δs
  have hH : IsFocalChart T S3.Rsp H := isFocalChart_star hn S3.hG hprod hv₁ hlocR hok hδR
  have hsepH : Sep H := sep_star G v₁ δs
  obtain ⟨δ₀, hδ₀, hpk⟩ := hpkT S3.Rsp H hH hsepH x hx (by
    show ‖projE' x - v₁‖ < δs
    rw [sub_self, norm_zero]; exact hδs)
  have hvanG : ∀ t v, (H.sub v₁ δ₀).Pt t v → Fev T t (S3.f l) (H.y t v) = 0 := by
    intro t v hsp
    have hPt := (hpk t v hsp).1
    have hptH : (Complex.exp t, fun a => Complex.exp (t * (T.startOf a : ℂ)) * H.y t v a) ∈
        H.graphPoints T := ⟨t, v, hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2, rfl⟩
    exact ((S3.hf l).1.2 (S3.f l) (S3.hf l).1.1).2 dvd_rfl _ (hok.graphPoints_sub hprod hptH)
  exact maxRankOn_local hHol hGauss hn hUT hH hsepH hv₁ hδ₀ hpk l (S3.hf l).1.1 hvanG

end S3

namespace Circle.QD

/-- **`QuarterMaxRank`** (proved) -/
theorem quarterMaxRank_of (hHol : _root_.S3.HolFDeriv) (hGauss : _root_.S3.GaussLinearFibre) : QuarterMaxRank :=
  fun QM SD l => _root_.S3.maxRankOn_proof_trio hHol hGauss QM.T (QA.quarterUnitaryRankBound QM)
    (quarter_nonempty3 QM) SD (QA.quarter_bD_eq_bE_proved QA.quarterUnitaryRankBound QM) l

/-- **`QuarterTangency`, proved** (body `QuarterTangencyQ`, verbatim) -/
theorem quarterTangency : QuarterTangencyQ :=
  quarterTangency_of S45.AlgBranch.holFDeriv S45.AlgBranch.gaussLinearFibre
    (quarterMaxRank_of S45.AlgBranch.holFDeriv S45.AlgBranch.gaussLinearFibre)

end Circle.QD
