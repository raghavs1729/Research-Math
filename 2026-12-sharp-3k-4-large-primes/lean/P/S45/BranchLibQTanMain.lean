import P.S45.BranchLibQBase
import P.S45.BranchLibQTanLocal2
import P.Circle.S45Statements

/-!
# B3.9(b) `tangency` in the assembler's form

`tangencyB39_proof`: the assembler's field `tangency` (`S5c.TangencyB39 MM S3`, B58Parts.lean on
; the statement below is its definition unfolded) for every §3 datum `S3`, from
* named hypotheses of other blocks in their exact forms: `UnitaryRankBound`, `StripTheorem`, claim (4) as
  `bDs MM.T = bEs MM.T` (B3.6 form), claim (1)'s first conjunct `twoR MM.T = twoK MM.T + 2`
  (`Circle.claim1`, proved on the assembler branch as `claim1_proof`);
* library facts: `HolFDeriv` (holomorphic functions have holomorphic derivatives) and `GaussLinearFibre` (linear
  fibres of the Gauss map).
Statement finding: `tangency` has neither claim (4) nor claim (1) among its hypotheses; the source
(w2-a6.tex Lemma `w2-tangency`) assumes `b_D ≤ b_E` (and uses `r = k + 1`, claim (1), in the dimension count of the
kernel at the points `y + w`).
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ}

set_option maxHeartbeats 1600000 in
/-- **B3.9(b), the assembler's field `tangency`** -/
theorem tangencyB39_proof (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hU : True)
    (hstrip : StripTheorem) (MM : TrioN m₁ m₂ m₃) (S3 : S3Data MM.T) (hb4 : bDs MM.T = bEs MM.T)
    (hc1 : twoR MM.T = twoK MM.T + 2) :
    ∀ (l : Fin 3) (z : ℂ), z ≠ 0 → ∀ x : Idx m₁ m₂ m₃ → ℂ, evalZX (z, x) (S3.f l) = 0 →
      (contract (MM.T.tauZ z) x).rank = twoR MM.T → ∀ h : Idx m₁ m₂ m₃ → ℂ,
        contract (MM.T.tauZ z) x *ᵥ h = 0 →
        ∑ a ∈ Finset.univ.filter (fun a => listOf a = l),
          evalZX (z, x) (MvPolynomial.pderiv (some a) (S3.f l)) * h a = 0 := by
  intro l
  show TangencyAt MM.T (S3.f l) l
  have hn := nonempty3_of_MM MM
  set G := S3.G
  have hG := S3.hG
  have hprod : FocalProduct G := focalProduct_proof hU MM S3.Rsp hb4.le G hG
  obtain ⟨c, hc, hpkT⟩ := generic_package_T hHol hU hstrip MM hb4
  obtain ⟨hv₀, hε, hρ, -, -, -, δL, hδL, hloc⟩ := hG
  -- a generic base point close to `v₀`
  set ρ' := min (G.ρ / 2) (δL / 2)
  have hρ' : 0 < ρ' := lt_min (by linarith) (by linarith)
  obtain ⟨x, hx, hxv⟩ : ∃ x, MvPolynomial.eval x c ≠ 0 ∧ ‖projE' x - G.v₀‖ < ρ' := by
    have hd := dense_eval_ne_zero hc
    have hcont : Continuous (fun x : Idx m₁ m₂ m₃ → ℂ => projE' x) := by
      have : (fun x : Idx m₁ m₂ m₃ → ℂ => projE' x) = fun x => projZ ℂ *ᵥ x := funext projE'_eq_projZ
      rw [this]; exact continuous_const.matrix_mulVec continuous_id
    have ho : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < ρ'} :=
      isOpen_lt (hcont.sub continuous_const).norm continuous_const
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ ho ⟨G.v₀, by
      show ‖projE' G.v₀ - G.v₀‖ < ρ'
      rw [projE'_of_mem hv₀, sub_self, norm_zero]; exact hρ'⟩
    exact ⟨x, hx', hx⟩
  set v₁ := projE' x
  have hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  have hx1 : ‖v₁ - G.v₀‖ < G.ρ / 2 := lt_of_lt_of_le hxv (min_le_left _ _)
  have hx2 : ‖v₁ - G.v₀‖ < δL / 2 := lt_of_lt_of_le hxv (min_le_right _ _)
  have hlocR : ∀ t y', 0 < ‖t‖ → ‖t‖ < G.ε → ‖y' - v₁‖ < δL / 2 → (MM.T.Lt t y').rank ≤ twoK MM.T →
      ∃ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), ‖v - G.v₀‖ < G.ρ ∧ y' = G.y t v := by
    intro t y' ht0 ht hy hr
    refine hloc t y' ht0 ht ?_ hr
    calc ‖y' - G.v₀‖ = ‖(y' - v₁) + (v₁ - G.v₀)‖ := by congr 1; abel
      _ ≤ ‖y' - v₁‖ + ‖v₁ - G.v₀‖ := norm_add_le _ _
      _ < δL := by linarith
  -- the modified chart
  set δs := min G.ε (min (G.ρ / 4) (δL / 2))
  have hδs : 0 < δs := lt_min hε (lt_min (by linarith) (by linarith))
  have hok : StarOK G v₁ δs := ⟨hv₁, hδs, min_le_left _ _, by
    have : δs ≤ G.ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith⟩
  have hδR : δs ≤ δL / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set H := G.star_Q v₁ δs
  have hH : IsFocalChart MM.T S3.Rsp H := isFocalChart_star hn S3.hG hprod hv₁ hlocR hok hδR
  have hsepH : Sep H := sep_star G v₁ δs
  obtain ⟨δ₀, hδ₀, hpk⟩ := hpkT S3.Rsp H hH hsepH x hx (by
    show ‖projE' x - v₁‖ < δs
    rw [sub_self, norm_zero]; exact hδs)
  -- the projected equation vanishes on the graph
  have hvanG : ∀ t v, (H.sub_Q v₁ δ₀).Pt t v → Fev MM.T t (S3.f l) (H.y t v) = 0 := by
    intro t v hsp
    have hPt := (hpk t v hsp).1
    have hptH : (Complex.exp t, fun a => Complex.exp (t * (MM.T.startOf a : ℂ)) * H.y t v a) ∈
        H.graphPoints MM.T := ⟨t, v, hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2, rfl⟩
    exact ((S3.hf l).1.2 (S3.f l) (S3.hf l).1.1).2 dvd_rfl _ (hok.graphPoints_sub hprod hptH)
  exact tangencyAt_local hHol hGauss hn hc1 hH hsepH hv₁ hδ₀ hpk l (S3.hf l).1.1 (S3.hf l).2.1 hvanG

end S3Q
