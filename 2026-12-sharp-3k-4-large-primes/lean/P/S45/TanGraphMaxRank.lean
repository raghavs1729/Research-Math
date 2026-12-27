import P.S45.TanGraphPtAdaptNd
import P.S3.RankBound
import P.S3.TangencyField

/-!
# S45/TanGraphMaxRank — the kernel at `x = Z_t (y + w)` is `H₀ ⊕ ℂ w` (w2-a7.tex l.198–206)

**Statement finding.** `TG.MaxRankGen MM S3` (TanGraphPtAdapt.lean) asks for the kernel at every chart point, with no
hypothesis. The source (w2-a7.tex l.198–206, "The kernel and the joint operators at `x`") uses eq. (w2-detrho),
`τ = t θ + ρ det(ν, ν, ν)` with `θ(K, K, D) = 0`, which the repository has at the chart points with `S3.NondegPt`
(`S3.goodPt_data`, product structure `ChartSepC`), and the maximal rank `2r = 2k + 2` (claim (1)). The proved form is
`MaxRankGenNd MM S3`: the same statement at the nondegenerate chart points, from `twoR = twoK + 2` and
`ChartSepC S3.G`. This is what the adapter needs on the open set of `chartLifts_nd`.

Proof. `cR` is a minor of size `twoR` of the polynomial model `omegaP`, nonzero as a polynomial; where it does not
vanish, `rank L_t(y + w) ≥ twoR` (`exists_rank_poly`). `H₀ ⊕ ℂ w ⊆ ker L_t(y + w)`: `τ(y, h₀, ·) = τ(y, w, ·) = 0`
(`h₀, w ∈ K`), `τ(w, w, ·) = 0`, and `τ(w, h₀, p) = τ(p, w, h₀) = ρ det(ν p, ν w, ν h₀) = 0` (`ν h₀ = 0`). Dimensions:
`dim H₀ ≥ dim K − 3 = |D| − 2k − 3`, `w ∉ H₀`, `dim ker L_t(y + w) ≤ |D| − 2r = |D| − 2k − 2`.
-/

open MvPolynomial Matrix Module Circle Fuchs S3

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

/-- **the corrected side fact (w2-a7.tex l.198–206)**: at the nondegenerate chart points, off a nonzero
polynomial, the kernel at `Z_t (y + w)` is `H₀ ⊕ ℂ w` -/
def MaxRankGenNd (MM : MatchedMinimum m₁ m₂ m₃) (D : S3Data MM.T) : Prop :=
  ∃ cR : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cR ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), D.G.Pt t v → NondegPt MM.T D.G t v → w ∈ D.G.Kker MM.T t v →
      (∀ i, D.G.nu t v w i ≠ 0) →
      MvPolynomial.eval (ptZX (Complex.exp t, zt MM.T t (D.G.y t v + w))) cR ≠ 0 →
      ∀ h, MM.T.Lt t (D.G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ D.G.H0 MM.T t v, ∃ c : ℂ, h = h₀ + c • w

/-- the uncorrected form implies the corrected one -/
theorem maxRankGenNd_of {MM : MatchedMinimum m₁ m₂ m₃} {D : S3Data MM.T} (h : MaxRankGen MM D) :
    MaxRankGenNd MM D := by
  obtain ⟨cR, hcR, H⟩ := h
  exact ⟨cR, hcR, fun t v w hpt _ hw hν hc => H t v w hpt hw hν hc⟩

/-- a nonzero polynomial off which `L_t(x)` has the generic rank -/
theorem exists_rank_poly (T : Trio m₁ m₂ m₃) :
    ∃ cR : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cR ≠ 0 ∧ ∀ (t : ℂ) (x : Idx m₁ m₂ m₃ → ℂ),
      MvPolynomial.eval (ptZX (Complex.exp t, zt T t x)) cR ≠ 0 → twoR T ≤ (T.Lt t x).rank := by
  classical
  set PK := (omegaP T).map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) with hPK
  have hrk : PK.rank = twoR T := by
    rw [hPK, map_omegaP, rank_smul_ne_zero (zpow_ne_zero _ genPt_none_ne_zero)]; rfl
  obtain ⟨r, c, hrc⟩ := Circle.GenRank.exists_submatrix_det_ne_zero PK
  revert r c hrc
  rw [hrk]
  intro r c hrc
  refine ⟨((omegaP T).submatrix r c).det, fun h0 => hrc ?_, fun t x hne => ?_⟩
  · have : (PK.submatrix r c).det =
        algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) ((omegaP T).submatrix r c).det := by
      rw [RingHom.map_det]; rfl
    rw [this, h0, map_zero]
  · have hz : Complex.exp t ≠ 0 := Complex.exp_ne_zero t
    have hev : MvPolynomial.eval (ptZX (Complex.exp t, zt T t x)) ((omegaP T).submatrix r c).det =
        (Complex.exp t ^ Dexp T) ^ twoR T *
          ((contract (T.tauZ (Complex.exp t)) (zt T t x)).submatrix r c).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply,
        show ((omegaP T).submatrix r c).map (MvPolynomial.eval (ptZX (Complex.exp t, zt T t x))) =
          ((omegaP T).map (MvPolynomial.eval (fun o => Option.elim o (Complex.exp t) (zt T t x)))).submatrix r c
          from rfl,
        map_eval_omegaP T hz, show (Complex.exp t ^ Dexp T •
            contract (T.tauZ (Complex.exp t)) (zt T t x)).submatrix r c =
          Complex.exp t ^ Dexp T • (contract (T.tauZ (Complex.exp t)) (zt T t x)).submatrix r c from rfl,
        det_smul, Fintype.card_fin]
    rw [hev] at hne
    have h1 := Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ r c (right_ne_zero_of_mul hne)
    rw [Lt_eq_conj, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_shift T t),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_shift T t)]
    exact h1

/-- **`MaxRankGenNd`** from claim (1) and the product structure of the chart -/
theorem maxRankGenNd_proof (MM : MatchedMinimum m₁ m₂ m₃) (D : S3Data MM.T)
    (hc1 : twoR MM.T = twoK MM.T + 2) (hsep : ChartSepC D.G) : MaxRankGenNd MM D := by
  classical
  obtain ⟨cR, hcR, HR⟩ := exists_rank_poly MM.T
  refine ⟨cR, hcR, fun t v w hpt hnd hw hν hc => ?_⟩
  have hn := nonempty3_of_MM MM
  obtain ⟨hh, -, -, -, hrel⟩ := goodPt_data hn D.hG hsep hpt hnd
  have hA := alt3_tauExp MM.T t
  -- the inclusion
  have hincl : ∀ h₀ ∈ D.G.H0 MM.T t v, ∀ c : ℂ,
      tri (MM.T.tauExp t) (D.G.y t v + w) (h₀ + c • w) = 0 := by
    intro h₀ hh₀ c
    have hy0 : tri (MM.T.tauExp t) (D.G.y t v) h₀ = 0 := (mem_Kker_iff _ _ _ _ _).1 hh₀.1
    have hyw : tri (MM.T.tauExp t) (D.G.y t v) w = 0 := (mem_Kker_iff _ _ _ _ _).1 hw
    have hww : tri (MM.T.tauExp t) w w = 0 := LinearMap.ext fun p => by
      have := hA.h12 w w p
      rw [LinearMap.zero_apply]
      linear_combination (1 / 2 : ℂ) * this
    have hwh : tri (MM.T.tauExp t) w h₀ = 0 := LinearMap.ext fun p => by
      have h1 : tri (MM.T.tauExp t) w h₀ p = tri (MM.T.tauExp t) p w h₀ := by
        rw [hA.h12 w p h₀, hA.h23 w h₀ p, neg_neg]
      have hν0 : D.G.nu t v h₀ = 0 := hh₀.2
      rw [h1, ← tau3_eq_tri, hrel p w hw h₀ hh₀.1, hν0, LinearMap.zero_apply]
      simp [FocalChart.det3, det_fin_three]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hy0, hyw, hwh, hww]
    simp
  intro h
  rw [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker, mem_ker_iff]
  constructor
  · intro hk
    -- the spaces
    set Kx := LinearMap.ker (MM.T.Lt t (D.G.y t v + w)).mulVecLin with hKx
    set K := LinearMap.ker (MM.T.Lt t (D.G.y t v)).mulVecLin with hK
    set νL : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
      IsLinearMap.mk' (D.G.nu t v) ⟨fun a b => nu_add D.G t v a b, fun c a => nu_smul D.G t v c a⟩ with hνL
    set H := K ⊓ LinearMap.ker νL with hH
    set S := H ⊔ Submodule.span ℂ {w} with hS
    have hH0 : ∀ h₀ ∈ H, h₀ ∈ D.G.H0 MM.T t v := fun h₀ hh₀ => by
      refine ⟨?_, ?_⟩
      · have := LinearMap.mem_ker.1 hh₀.1
        rwa [Matrix.mulVecLin_apply] at this
      · exact LinearMap.mem_ker.1 hh₀.2
    have hSK : S ≤ Kx := by
      intro g hg
      obtain ⟨h₀, hh₀, z, hz, rfl⟩ := Submodule.mem_sup.1 hg
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      exact (mem_ker_iff _ _ _ _).2 (hincl h₀ (hH0 h₀ hh₀) c)
    have hwS : w ∈ S := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    have hwH : w ∉ H := fun hwH => hν 0 (by
      have : D.G.nu t v w = 0 := LinearMap.mem_ker.1 hwH.2
      rw [this]; rfl)
    have hlt : H < S := lt_of_le_of_ne le_sup_left fun e => hwH (e ▸ hwS)
    have d1 := Submodule.finrank_lt_finrank_of_lt hlt
    have d2 := Submodule.finrank_sup_add_finrank_inf_eq K (LinearMap.ker νL)
    have d3 := LinearMap.finrank_range_add_finrank_ker νL
    have d4 : finrank ℂ (LinearMap.range νL) ≤ 3 := by
      have := Submodule.finrank_le (LinearMap.range νL)
      rwa [Module.finrank_fin_fun] at this
    have d5 : finrank ℂ ↥(K ⊔ LinearMap.ker νL) ≤ Fintype.card (Idx m₁ m₂ m₃) := by
      have := Submodule.finrank_le (K ⊔ LinearMap.ker νL)
      rwa [Module.finrank_fintype_fun_eq_card] at this
    rw [Module.finrank_fintype_fun_eq_card] at d3
    have d6 : finrank ℂ K + (MM.T.Lt t (D.G.y t v)).rank = Fintype.card (Idx m₁ m₂ m₃) :=
      finrank_ker_Lt (T := MM.T) t (D.G.y t v)
    rw [pt_rank D.hG hpt] at d6
    have d7 : finrank ℂ Kx + (MM.T.Lt t (D.G.y t v + w)).rank = Fintype.card (Idx m₁ m₂ m₃) :=
      finrank_ker_Lt (T := MM.T) t (D.G.y t v + w)
    have d2' : finrank ℂ ↥(K ⊔ LinearMap.ker νL) + finrank ℂ H =
        finrank ℂ K + finrank ℂ (LinearMap.ker νL) := d2
    have d8 := HR t (D.G.y t v + w) hc
    have hle : finrank ℂ Kx ≤ finrank ℂ S := by
      rw [hc1] at d8
      omega
    have hEq : S = Kx := Submodule.eq_of_le_of_finrank_le hSK hle
    have hk' : h ∈ S := by rw [hEq]; exact (mem_ker_iff _ _ _ _).2 hk
    obtain ⟨h₀, hh₀, z, hz, rfl⟩ := Submodule.mem_sup.1 hk'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨h₀, hH0 h₀ hh₀, c, rfl⟩
  · rintro ⟨h₀, hh₀, c, rfl⟩
    exact hincl h₀ hh₀ c

end TG

end S45

end Circle
