import P.S45.BranchLibQBase
import P.S45.BranchLibQChartSecond3

/-!
# B3.6 on generic sub-charts: `NondegPt` and `BEGood` near a generic base point

`local_gram`: the first half of `local_normal` (FocalProductProof.lean), without the residue step: near `(0, v₁)`,
`v₁` generic for the eliminated block and for `b_E`, the responses at `y` of a combination of second forms with
directions in one zero-sum list each have a nonsingular `b_E × b_E` Gram matrix on vectors of `H₀`.
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃)

/-- **the `b_E` Gram matrix near a generic base point** (first half of `local_normal`) -/
theorem local_gram {J : Finset (Idx m₁ m₂ m₃)}
    (hJ : AvoidsRep hn J) (hcard : J.card = twoK T) {v₁ : Idx m₁ m₂ m₃ → ℂ}
    (hA₁ : (blkA J (Nm T hn 0 v₁ 0)).det ≠ 0) {M : ℕ} (l : Fin M → Fin 3)
    (P Q : Fin M → Idx m₁ m₂ m₃ → ℂ) (coef : Fin M → ℂ) (r c : Fin (bEs T) → NRi hn)
    (hP : ∀ a, P a ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧ P a ∈ onList (l a))
    (hQ : ∀ a, Q a ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧ Q a ∈ onList (l a))
    (hmin : ((Claim4.gMat (ctE hn (T.Sexp (F := ℂ)) v₁) (jNR hn hJ) (jNR hn hJ) coef
          (fun a => ctE hn (T.Sexp (F := ℂ)) (P a))
          (fun a => ctE hn (T.Sexp (F := ℂ)) (Q a))).submatrix r c).det ≠ 0)
    {p : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ}
    (hp : ∀ᶠ z in 𝓝 ((0 : ℂ), v₁), DifferentiableAt ℂ p z)
    (hr : ∀ᶠ z in 𝓝 ((0 : ℂ), v₁), z.1 ≠ 0 → z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (T.Lt z.1 (z.2 + z.1 • eOf (p z))).rank = twoK T) :
    ∀ᶠ z in 𝓝 ((0 : ℂ), v₁), z.1 ≠ 0 → z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      ∃ (D : NormalData (tri (T.tauExp z.1)) (z.2 + z.1 • eOf (p z)) (uz T hn J p z))
        (g g' : Fin (bEs T) → Idx m₁ m₂ m₃ → ℂ) (ρ ρ' : Fin M → Fin (bEs T) → Idx m₁ m₂ m₃ → ℂ),
        (∀ i, tri (T.tauExp z.1) (z.2 + z.1 • eOf (p z)) (g i) = 0 ∧
          nrm (tri (T.tauExp z.1)) (uz T hn J p z) (g i) = 0) ∧
        (∀ i, tri (T.tauExp z.1) (z.2 + z.1 • eOf (p z)) (g' i) = 0 ∧
          nrm (tri (T.tauExp z.1)) (uz T hn J p z) (g' i) = 0) ∧
        (∀ a i, tri (T.tauExp z.1) (z.2 + z.1 • eOf (p z)) (ρ a i) = tri (T.tauExp z.1) (P a) (g i)) ∧
        (∀ a i, tri (T.tauExp z.1) (z.2 + z.1 • eOf (p z)) (ρ' a i) = tri (T.tauExp z.1) (Q a) (g' i)) ∧
        (Matrix.of fun i j => ∑ a, coef a * tri (T.tauExp z.1) (z.2 + z.1 • eOf (p z)) (ρ a i) (ρ' a j)).det ≠ 0 := by
  classical
  set z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) := ((0 : ℂ), v₁)
  have hpc : ContinuousAt p z₀ := hp.self_of_nhds.continuousAt
  have hpair : ContinuousAt (fun z => (z, p z)) z₀ := continuousAt_id.prodMk hpc
  set Δ := ((Mt T hn z₀ (p z₀)).submatrix (jv J) (jv J)).det with hΔdef
  have hΔ : Δ ≠ 0 := by rw [hΔdef, Mt_zero_sub T hn hJ]; exact hA₁
  -- continuity
  have cMt : ∀ i j, ContinuousAt (fun z => Mt T hn z (p z) i j) z₀ := fun i j =>
    ContinuousAt.comp (g := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => Mt T hn x.1 x.2 i j)
      (f := fun z => (z, p z)) (contDiff_Mt T hn 0 i j).continuous.continuousAt hpair
  have cdet : ContinuousAt (fun z => ((Mt T hn z (p z)).submatrix (jv J) (jv J)).det) z₀ := by
    have h : ContinuousAt (fun z => (Mt T hn z (p z)).submatrix (jv J) (jv J)) z₀ :=
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => cMt _ _
    exact (Continuous.matrix_det continuous_id).continuousAt.comp h
  have ckv : ∀ e, ContinuousAt (fun z => kv T hn J z (p z) e) z₀ := fun e =>
    ContinuousAt.comp (g := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => kv T hn J x.1 x.2 e)
      (f := fun z => (z, p z)) (contDiffAt_kv T hn J 0 e _).continuousAt hpair
  have cu : ∀ l, ContinuousAt (fun z => uz T hn J p z l) z₀ := fun l => ckv _
  have cfst : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => z.1) z₀ := continuousAt_fst
  have cvol : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      tri (T.tauExp z.1) (uz T hn J p z 0) (uz T hn J p z 1) (uz T hn J p z 2)) z₀ :=
    continuousAt_tri T cfst (cu 0) (cu 1) (cu 2)
  have cnrm : ∀ {x : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}, ContinuousAt x z₀ → ∀ m,
      ContinuousAt (fun z => nrm (tri (T.tauExp z.1)) (uz T hn J p z) (x z) m) z₀ := by
    intro x hx m
    fin_cases m
    · exact continuousAt_tri T cfst hx (cu 1) (cu 2)
    · exact continuousAt_tri T cfst hx (cu 2) (cu 0)
    · exact continuousAt_tri T cfst hx (cu 0) (cu 1)
  -- values at the centre
  have hu0 : ∀ l, us (uz T hn J p z₀ l) = Δ • Pi.single l 1 := us_uz T hn hJ p z₀
  have hvol0 : tri (T.tauExp z₀.1) (uz T hn J p z₀ 0) (uz T hn J p z₀ 1) (uz T hn J p z₀ 2) ≠ 0 := by
    show tri (T.tauExp 0) _ _ _ ≠ 0
    rw [tauExp_zero, tri_Jform_eq hn, hu0, hu0, hu0]
    simpa [det3] using hΔ
  have hnrm0 : ∀ x, nrm (tri (T.tauExp z₀.1)) (uz T hn J p z₀) x = (Δ * Δ) • us x := fun x =>
    nrm_J T hn hu0 x
  have c3 : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      det3 (nrm (tri (T.tauExp z.1)) (uz T hn J p z) (eVec 0)) (nrm (tri (T.tauExp z.1)) (uz T hn J p z) (eVec 1))
        (nrm (tri (T.tauExp z.1)) (uz T hn J p z) (eVec 2))) z₀ := by
    have h := fun m k => cnrm (x := fun _ => (eVec m : Idx m₁ m₂ m₃ → ℂ)) continuousAt_const k
    simp only [det3]
    exact (((h 0 0).mul (((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1)))).add
      ((h 0 1).mul (((h 1 2).mul (h 2 0)).sub ((h 1 0).mul (h 2 2))))).add
      ((h 0 2).mul (((h 1 0).mul (h 2 1)).sub ((h 1 1).mul (h 2 0))))
  have h30 : det3 (nrm (tri (T.tauExp z₀.1)) (uz T hn J p z₀) (eVec 0))
      (nrm (tri (T.tauExp z₀.1)) (uz T hn J p z₀) (eVec 1))
      (nrm (tri (T.tauExp z₀.1)) (uz T hn J p z₀) (eVec 2)) ≠ 0 := by
    rw [hnrm0, hnrm0, hnrm0, us_eVec hn, us_eVec hn, us_eVec hn]
    simpa [det3] using hΔ
  -- the Gram matrix
  set GM : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun z =>
    Claim4.gMat (Mt T hn z (p z)) (jv J) (jv J) coef (fun a => Pt T hn z.1 (P a)) (fun a => Pt T hn z.1 (Q a))
  set Gr : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Matrix (Fin (bEs T)) (Fin (bEs T)) ℂ := fun z =>
    Matrix.of fun i j => gam T hn J p (r i).1 z ⬝ᵥ (GM z *ᵥ gam T hn J p (c j).1 z)
  have cGM : ∀ i j, ContinuousAt (fun z => GM z i j) z₀ := fun i j => by
    have h := contDiffAt_gMat (N := 0) (X := (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ))
      (f := fun x => Mt T hn x.1 x.2) (Φ := fun a x => Pt T hn x.1.1 (P a)) (Ψ := fun a x => Pt T hn x.1.1 (Q a))
      (x := (z₀, p z₀)) (fun i j => (contDiff_Mt T hn 0 i j).contDiffAt)
      (fun a i j => ((contDiff_Pt T hn 0 (P a) i j).comp (contDiff_fst.comp contDiff_fst)).contDiffAt)
      (fun a i j => ((contDiff_Pt T hn 0 (Q a) i j).comp (contDiff_fst.comp contDiff_fst)).contDiffAt)
      (jv J) (jv J) coef i j
    exact ContinuousAt.comp (f := fun z => (z, p z)) h.continuousAt hpair
  have cgam : ∀ a i, ContinuousAt (fun z => gam T hn J p a z i) z₀ := fun a i => by
    simp only [gam, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact continuousAt_const.sub (tendsto_finsetSum _ fun m _ =>
      ((cvol.inv₀ hvol0).mul (cnrm (ckv _) m)).mul continuousAt_const)
  have cGr : ContinuousAt (fun z => (Gr z).det) z₀ := by
    have h : ContinuousAt Gr z₀ := by
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      simp only [Gr, Matrix.of_apply, dotProduct, mulVec]
      exact tendsto_finsetSum _ fun a _ => (cgam _ a).mul
        (tendsto_finsetSum _ fun b _ => (cGM a b).mul (cgam _ b))
    exact (Continuous.matrix_det continuous_id).continuousAt.comp h
  have hGr0 : (Gr z₀).det ≠ 0 := by
    have hg : ∀ a : NRi hn, gam T hn J p a.1 z₀ = Pi.single a.1 1 := by
      intro a
      have h0 : us (kv T hn J z₀ (p z₀) (Pi.single a.1 1)) = 0 := by
        rw [us_kv T hn hJ]
        have : (fun l => (Pi.single a.1 1 : Idx m₁ m₂ m₃ → ℂ) (rep hn l)) = 0 := funext fun l =>
          Pi.single_eq_of_ne (fun h => a.2 (by rw [← h]; exact isRep_rep hn l)) _
        rw [this, smul_zero]
      rw [gam, hnrm0, h0]
      simp
    have e : Gr z₀ = (Claim4.gMat (ctE hn (T.Sexp (F := ℂ)) v₁) (jNR hn hJ) (jNR hn hJ) coef
          (fun a => ctE hn (T.Sexp (F := ℂ)) (P a))
          (fun a => ctE hn (T.Sexp (F := ℂ)) (Q a))).submatrix r c := by
      have hsub := gMat_submatrix (Subtype.val : NRi hn → Idx m₁ m₂ m₃) (Mt T hn z₀ (p z₀)) (jNR hn hJ)
        (jNR hn hJ) coef (fun a => Pt T hn z₀.1 (P a)) (fun a => Pt T hn z₀.1 (Q a))
      have e1 : (Mt T hn z₀ (p z₀)).submatrix Subtype.val Subtype.val = ctE hn (T.Sexp (F := ℂ)) v₁ := by
        ext i j
        have h1 : Mt T hn z₀ (p z₀) = Nm T hn 0 v₁ 0 + Xad hn (p z₀) := by
          rw [Mt, adapted_M]
          show Nm T hn 0 v₁ ((0 : ℂ) • p z₀) + _ = _
          rw [zero_smul]
        have h2 : Xad hn (p z₀) i.1 j.1 = 0 := by simp [Xad, i.2]
        rw [submatrix_apply, h1, Matrix.add_apply, h2, add_zero, Nm_zero, ctE, gE_eq_Bm]
        simp [Matrix.mul_apply, transpose_apply]
      have e2 : ∀ R : Idx m₁ m₂ m₃ → ℂ, (Pt T hn z₀.1 R).submatrix Subtype.val Subtype.val =
          ctE hn (T.Sexp (F := ℂ)) R := fun R => by
        ext i j
        show Pt T hn 0 R i.1 j.1 = _
        rw [Pt, tau1_zero, ctE, gE_eq_Bm]
        simp [Matrix.mul_apply, transpose_apply]
      simp only [e1, e2] at hsub
      rw [← hsub]
      ext i j
      show gam T hn J p (r i).1 z₀ ⬝ᵥ (GM z₀ *ᵥ gam T hn J p (c j).1 z₀) = GM z₀ (r i).1 (c j).1
      rw [hg, hg, mulVec_single_one, single_one_dotProduct]
      rfl
    rw [e]; exact hmin
  -- the good neighbourhood
  have hδev : ∀ᶠ z in 𝓝 z₀, ((Mt T hn z (p z)).submatrix (jv J) (jv J)).det ≠ 0 := cdet.eventually_ne hΔ
  filter_upwards [hp, hδev, (hr.and hδev).eventually_nhds, cvol.eventually_ne hvol0, c3.eventually_ne h30,
    cGr.eventually_ne hGr0] with z hpz hδz hrz hvolz h3z hGrz ht hz
  have hrz' : ∀ᶠ z' in 𝓝 z, z'.1 ≠ 0 → z'.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (T.Lt z'.1 (z'.2 + z'.1 • eOf (p z'))).rank = J.card ∧
        ((Mt T hn z' (p z')).submatrix (jv J) (jv J)).det ≠ 0 :=
    hrz.mono fun z' h h1 h2 => ⟨(h.1 h1 h2).trans hcard.symm, h.2⟩
  obtain ⟨D, htan⟩ := normalData_at T hn hz ht hpz hδz hrz' hvolz h3z
  have hrank : (T.Lt z.1 (z.2 + z.1 • eOf (p z))).rank = J.card := (hrz'.self_of_nhds ht hz).1
  have hrkM := rank_Mt T hn hz ht hrank
  set y := z.2 + z.1 • eOf (p z)
  have hA := alt3_tauExp T z.1
  -- the vectors of `H₀`
  have hgH : ∀ a, tri (T.tauExp z.1) y (kv T hn J z (p z) (gam T hn J p a z)) = 0 ∧
      nrm (tri (T.tauExp z.1)) (uz T hn J p z) (kv T hn J z (p z) (gam T hn J p a z)) = 0 := fun a =>
    ⟨kv_ker T hn hz ht hrank hδz _, by rw [kv_gam T hn D, D.nrm_sub_nu]⟩
  -- block responses
  have hφ : ∀ (R : Idx m₁ m₂ m₃ → ℂ), R ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ∀ a v,
      Mt T hn z (p z) *ᵥ v = 0 →
      (Claim4.blkK (Mt T hn z (p z)) (jv J) (jv J) *ᵥ gam T hn J p a z) ⬝ᵥ (Pt T hn z.1 R *ᵥ v) = 0 := by
    intro R hR a v hv
    have hvK : tri (T.tauExp z.1) y (Bm hn *ᵥ v) = 0 := by
      refine LinearMap.ext fun b => ?_
      obtain ⟨b, rfl⟩ := Bm_surj hn b
      rw [hA.h23, tri_y T hn hz, hv]; simp
    have h1 := D.kill (hgH a).1 (hgH a).2 hvK R
    rw [hA.cyc R, kv, tri_dir T hn z.1 hR] at h1
    exact (mul_eq_zero.1 h1).resolve_left ht
  have hresp : ∀ (R : Idx m₁ m₂ m₃ → ℂ), R ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ∀ a,
      tri (T.tauExp z.1) y (Bm hn *ᵥ bResp (Mt T hn z (p z)) (jv J) (jv J) (Pt T hn z.1 R)
        (Claim4.blkK (Mt T hn z (p z)) (jv J) (jv J) *ᵥ gam T hn J p a z)) =
      tri (T.tauExp z.1) R (kv T hn J z (p z) (gam T hn J p a z)) := by
    intro R hR a
    refine LinearMap.ext fun b => ?_
    obtain ⟨b, rfl⟩ := Bm_surj hn b
    rw [tri_y T hn hz, bResp_spec hδz hrkM (hφ R hR a), kv, tri_dir T hn z.1 hR]
  have hGram : (Matrix.of fun i j => ∑ a, coef a * tri (T.tauExp z.1) y
      (Bm hn *ᵥ bResp (Mt T hn z (p z)) (jv J) (jv J) (Pt T hn z.1 (P a))
        (Claim4.blkK (Mt T hn z (p z)) (jv J) (jv J) *ᵥ gam T hn J p (r i).1 z))
      (Bm hn *ᵥ bResp (Mt T hn z (p z)) (jv J) (jv J) (Pt T hn z.1 (Q a))
        (Claim4.blkK (Mt T hn z (p z)) (jv J) (jv J) *ᵥ gam T hn J p (c j).1 z))).det ≠ 0 := by
    have e : (Matrix.of fun i j => ∑ a, coef a * tri (T.tauExp z.1) y
        (Bm hn *ᵥ bResp (Mt T hn z (p z)) (jv J) (jv J) (Pt T hn z.1 (P a))
          (Claim4.blkK (Mt T hn z (p z)) (jv J) (jv J) *ᵥ gam T hn J p (r i).1 z))
        (Bm hn *ᵥ bResp (Mt T hn z (p z)) (jv J) (jv J) (Pt T hn z.1 (Q a))
          (Claim4.blkK (Mt T hn z (p z)) (jv J) (jv J) *ᵥ gam T hn J p (c j).1 z))) =
        (z.1 * ((Mt T hn z (p z)).submatrix (jv J) (jv J)).det⁻¹) • Gr z := by
      ext i j
      have hMalt : (Mt T hn z (p z))ᵀ = -Mt T hn z (p z) := by
        ext a b
        have h1 := tri_y T hn hz (p z) (Pi.single b 1) (Pi.single a 1)
        have h2 := tri_y T hn hz (p z) (Pi.single a 1) (Pi.single b 1)
        rw [hA.h23, h2, mulVec_single_one, single_one_dotProduct, mulVec_single_one, single_one_dotProduct,
          ← mul_neg] at h1
        exact (mul_left_cancel₀ ht h1).symm
      have h := gMat_resp hδz hrkM hMalt coef (fun a => Pt T hn z.1 (P a)) (fun a => Pt T hn z.1 (Q a))
        (gam T hn J p (r i).1 z) (gam T hn J p (c j).1 z) (fun a v hv => hφ (Q a) (hQ a).1 _ v hv)
      rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
      show _ = z.1 * (((Mt T hn z (p z)).submatrix (jv J) (jv J)).det⁻¹ *
        (gam T hn J p (r i).1 z ⬝ᵥ (GM z *ᵥ gam T hn J p (c j).1 z)))
      rw [← h, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [tri_y T hn hz]; ring
    rw [e, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero ht (inv_ne_zero hδz))) hGrz
  exact ⟨D, fun i => kv T hn J z (p z) (gam T hn J p (r i).1 z), fun i => kv T hn J z (p z) (gam T hn J p (c i).1 z),
    fun a i => Bm hn *ᵥ bResp (Mt T hn z (p z)) (jv J) (jv J) (Pt T hn z.1 (P a))
        (Claim4.blkK (Mt T hn z (p z)) (jv J) (jv J) *ᵥ gam T hn J p (r i).1 z),
    fun a i => Bm hn *ᵥ bResp (Mt T hn z (p z)) (jv J) (jv J) (Pt T hn z.1 (Q a))
        (Claim4.blkK (Mt T hn z (p z)) (jv J) (jv J) *ᵥ gam T hn J p (c i).1 z),
    fun i => hgH _, fun i => hgH _, fun a i => hresp (P a) (hP a).1 _, fun a i => hresp (Q a) (hQ a).1 _, hGram⟩

variable {T}

include hn in
/-- `BEGood` from the Gram data of `local_gram` at a good point -/
theorem begood_of_gram {G : FocalChart m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} (hG : IsFocalChart T Rsp G)
    (hsep : Sep G) {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hpt : G.Pt t v) (Qg : GoodPt G T t v) {u' : Fin 3 → Idx m₁ m₂ m₃ → ℂ}
    (D' : NormalData (tri (T.tauExp t)) (G.y t v) u') {M : ℕ} (l : Fin M → Fin 3)
    (P Q : Fin M → Idx m₁ m₂ m₃ → ℂ) (hP : ∀ a, P a ∈ (onList (l a) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hQ : ∀ a, Q a ∈ (onList (l a) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (coef : Fin M → ℂ)
    (g g' : Fin (bEs T) → Idx m₁ m₂ m₃ → ℂ) (ρ ρ' : Fin M → Fin (bEs T) → Idx m₁ m₂ m₃ → ℂ)
    (hg : ∀ i, tri (T.tauExp t) (G.y t v) (g i) = 0 ∧ nrm (tri (T.tauExp t)) u' (g i) = 0)
    (hg' : ∀ i, tri (T.tauExp t) (G.y t v) (g' i) = 0 ∧ nrm (tri (T.tauExp t)) u' (g' i) = 0)
    (hρ : ∀ a i, tri (T.tauExp t) (G.y t v) (ρ a i) = tri (T.tauExp t) (P a) (g i))
    (hρ' : ∀ a i, tri (T.tauExp t) (G.y t v) (ρ' a i) = tri (T.tauExp t) (Q a) (g' i))
    (hdet : (Matrix.of fun i j => ∑ a, coef a * tri (T.tauExp t) (G.y t v) (ρ a i) (ρ' a j)).det ≠ 0) :
    BEGood G T t v Qg.ρ₀ := by
  have hp := differentiableAt_p hG (pt_mem_box G hpt)
  obtain ⟨-, hD'⟩ := chart_normalData hn hG hpt D'.ker D'.vol
  have hν : ∀ d, nrm (tri (T.tauExp t)) u' d = 0 → G.nu t v d = 0 := fun d hd =>
    (mem_Ttan_iff hn hsep Qg.ht hp hpt.2.2.1 d).2 ((hD' d).1 hd)
  have hθ : ∀ (pp gg r : Idx m₁ m₂ m₃ → ℂ), G.nu t v gg = 0 →
      tri (T.tauExp t) (G.y t v) r = tri (T.tauExp t) pp gg →
      ∀ z, G.ωth T t v Qg.ρ₀ (-r) z = G.theta T t v Qg.ρ₀ gg pp z := by
    intro pp gg r hgg hr z
    rw [Qg.ωth_eq, theta_eq, hgg, map_neg, LinearMap.neg_apply, hr, (alt3_tauExp T t).h12]
    simp [det3]
    try ring
  refine ⟨M, l, P, Q, coef, g, g', fun a i => -ρ a i, fun a i => -ρ' a i, hP, hQ,
    fun i => ⟨(mem_Kker_iff G T t v _).2 (hg i).1, hν _ (hg i).2⟩,
    fun i => ⟨(mem_Kker_iff G T t v _).2 (hg' i).1, hν _ (hg' i).2⟩,
    fun a i z => hθ _ _ _ (hν _ (hg i).2) (hρ a i) z, fun a i z => hθ _ _ _ (hν _ (hg' i).2) (hρ' a i) z, ?_⟩
  have e : (Matrix.of fun i j => ∑ a, coef a * G.ωth T t v Qg.ρ₀ (-ρ a i) (-ρ' a j)) =
      t⁻¹ • Matrix.of fun i j => ∑ a, coef a * tri (T.tauExp t) (G.y t v) (ρ a i) (ρ' a j) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Qg.ωth_eq, map_neg, LinearMap.neg_apply, neg_neg,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero Qg.ht)) hdet

set_option maxHeartbeats 1000000 in
/-- **B3.6, corrected**: the original statement verbatim at every chart point of a sub-chart at a generic base point -/
theorem secondForms_identity_generic (hU : True) (hstrip : StripTheorem)
    (MM : TrioN m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    (hb4 : bDs MM.T = bEs MM.T) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, (∀ t v, (G.sub_Q (projE' x) δ).Pt t v → G.Pt t v) ∧
      ∀ (ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ), (G.sub_Q (projE' x) δ).Pt t v →
      (∀ p, ∀ h ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v, ∀ l ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v,
        tau3 MM.T t p h l = ρ t v * FocalChart.det3 ((G.sub_Q (projE' x) δ).nu t v p)
          ((G.sub_Q (projE' x) δ).nu t v h) ((G.sub_Q (projE' x) δ).nu t v l)) →
      ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v) ∧
        (∀ j, (G.sub_Q (projE' x) δ).nu t v (vs j) = Pi.single j 1) ∧
        ∀ (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
          (∀ j, (G.sub_Q (projE' x) δ).Represents MM.T t v (ρ t v) (vs j) (A j)) →
          ∀ (i : Fin 3) (p q : Idx m₁ m₂ m₃ → ℂ), p ∈ onList i → q ∈ onList i → ∀ j k,
            (G.sub_Q (projE' x) δ).ωth MM.T t v (ρ t v) (A j p) (A k q) =
              -(G.sub_Q (projE' x) δ).ωth MM.T t v (ρ t v) (A k p) (A j q) := by
  have hn := nonempty3_of_MM MM
  obtain ⟨J, c₁, hJ, hcard, hc₁, hc₁A⟩ := generic_block MM.T hn
  obtain ⟨f, hf, hfA⟩ := exists_bE_minor hn MM.T hJ hcard hc₁ hc₁A
  refine ⟨c₁ * f, mul_ne_zero hc₁ hf, fun x hx hxρ => ?_⟩
  rw [MvPolynomial.eval_mul] at hx
  have hA₁ := hc₁A x (left_ne_zero_of_mul hx)
  obtain ⟨N, l, P, Q, coef, r, c, hP, hQ, hmin⟩ := hfA x (right_ne_zero_of_mul hx)
  set z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) := ((0 : ℂ), projE' x)
  have hz₀ : z₀ ∈ box G := (mem_box_iff G z₀).2 ⟨by show ‖(0 : ℂ)‖ < G.ε; simpa using hG.2.1, hxρ⟩
  have hboxev : ∀ᶠ z in 𝓝 z₀, z ∈ box G := (isOpen_box G).mem_nhds hz₀
  have hpev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (pu G) z := hboxev.mono fun z hz => differentiableAt_pu hG hz
  have hrev : ∀ᶠ z in 𝓝 z₀, z.1 ≠ 0 → z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (MM.T.Lt z.1 (z.2 + z.1 • eOf (pu G z))).rank = twoK MM.T :=
    hboxev.mono fun z hz ht hv => pt_rank hG (pt_of_box G hz ht hv)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((local_nondeg hn hG hJ hcard hxρ hA₁).and
    (local_gram MM.T hn hJ hcard hA₁ l P Q coef r c hP hQ hmin hpev hrev))
  refine ⟨δ, hδ, fun t v hpt => ((hball (FocalChart.sub_dist_Q hpt)).1 (norm_pos_iff.1 hpt.1) hpt.2.2.1).1,
    fun ρ t v hpt hρ => ?_⟩
  have hz := hball (FocalChart.sub_dist_Q hpt)
  obtain ⟨hpt', -, hUK, hvol, -⟩ := hz.1 (norm_pos_iff.1 hpt.1) hpt.2.2.1
  have hnd : NondegPt MM.T G t v :=
    ⟨uz MM.T hn J (pu G) (t, v), fun l => (mem_Kker_iff _ _ _ _ _).2 (hUK l), by rw [tau3_eq_tri]; exact hvol⟩
  obtain ⟨Qg⟩ := exists_goodPt hn hG hsep hpt' hnd
  obtain ⟨D', g, g', ρ₁, ρ₁', hg, hg', hρ₁, hρ₁', hdet⟩ := hz.2 (norm_pos_iff.1 hpt.1) hpt.2.2.1
  have hbE := begood_of_gram hn hG hsep hpt' Qg D' l P Q (fun a => (hP a).2) (fun a => (hQ a).2) coef g g' ρ₁ ρ₁'
    hg hg' hρ₁ hρ₁' hdet
  have hρeq : ρ t v = Qg.ρ₀ := Qg.rho_eq hρ
  rw [← hρeq] at hbE
  exact secondForms_identity_good hU hstrip MM Rsp G hG hsep hb4 ρ t v hpt' hρ hnd hbE

end S3Q
