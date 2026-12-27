import P.Claim4.O2Extra
import P.Claim4.EvalKernel2

/-!
# `count`, part 1: the evaluation step at a run root (abstract)

In the setting of `minor_dvd_extra` (pencil `(T − ξ)(N₁ + δ M₁)` over `ℂ(T)` with an adapted basis `D`, principal block
`c` nonsingular at `ξ`, constant rank), **if `γ = β`** (the source's `b_D = g`): every polynomial vector `Y` in the right
kernel of `𝓛_*` (for the grid pencil: every section, `Adapted.mulVec_lstar_eq_zero_iff`) evaluates at `ξ` into the
kernel of `NB(N₁(ξ), M₁(ξ))` in block coordinates (`kernel_at_root`): `𝒫 = (T − ξ)^q c` with `c(ξ)` the minors of
`d₁(ξ)^{-5} NB(N₁(ξ), M₁(ξ))`, of rank `m + γ = q` (`rank_NB_eq`), and `Claim4.eval_kernel_right`.
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Claim4

local notation "Kt" => FractionRing ℂ[X]

local notation "φ" => algebraMap ℂ[X] (FractionRing ℂ[X])

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem kernel_at_root (N₁ M₁ : Matrix ι ι ℂ[X]) (ξ : ℂ) (hN₁ : N₁ᵀ = -N₁) {M₀ M : Matrix ι ι Kt}
    (D : Adapted M₀ M) (hM₀ : M₀ = ((X - C ξ) • N₁).map φ) (hM : M = ((X - C ξ) • M₁).map φ)
    {m : ℕ} (c : Fin m → ι) (hc : Function.Injective c) (hdet : ((N₁.submatrix c c).map (eval ξ)).det ≠ 0)
    (hrank : M₀.rank ≤ m)
    (hγ : (ΓB ((N₁.submatrix (blockEquiv c hc) (blockEquiv c hc)).map (eval ξ))
        ((M₁.submatrix (blockEquiv c hc) (blockEquiv c hc)).map (eval ξ))).rank = D.Γ.rank)
    (P : (Fin (D.r + D.Γ.rank) → ι) → (Fin (D.r + D.Γ.rank) → ι) → ℂ[X])
    (hP : ∀ I J, φ (P I J) = (D.lstar.submatrix I J).det)
    (Y : ι → ℂ[X]) (hY : D.lstar *ᵥ (fun i => φ (Y i)) = 0) :
    NB ((N₁.submatrix (blockEquiv c hc) (blockEquiv c hc)).map (eval ξ))
        ((M₁.submatrix (blockEquiv c hc) (blockEquiv c hc)).map (eval ξ)) *ᵥ
      (fun a => (Y (blockEquiv c hc a)).eval ξ) = 0 := by
  classical
  set σ := blockEquiv c hc
  set N₁' := N₁.submatrix σ σ
  set M₁' := M₁.submatrix σ σ
  set d₁ := dB N₁'
  have hd₁ : d₁.eval ξ ≠ 0 := by
    have e : d₁.eval ξ = ((N₁.submatrix c c).map (eval ξ)).det := by
      rw [show d₁ = (N₁.submatrix c c).det by simp only [d₁, dB, N₁', σ, toBlocks₁₁_blockEquiv],
        ← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
    rw [e]; exact hdet
  set Bξ := NB (N₁'.map (eval ξ)) (M₁'.map (eval ξ))
  have hBξ : Bξ = (NB N₁' M₁').map (eval ξ) := by
    simp only [Bξ]; rw [← Polynomial.coe_evalRingHom, NB_map]
  -- `D.r = m`
  have hm : D.r = m := by
    rw [← D.r_eq_rank]
    refine le_antisymm hrank ?_
    have hdK : (M₀.submatrix c c).det ≠ 0 := by
      have e1 : M₀.submatrix c c = (((X - C ξ) • N₁).submatrix c c).map φ := by rw [hM₀]; rfl
      rw [e1, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ?_
      rw [show ((X - C ξ) • N₁).submatrix c c = (X - C ξ) • N₁.submatrix c c from rfl, det_smul]
      refine mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero ξ)) fun h0 => hdet ?_
      rw [← Polynomial.coe_evalRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    exact CirclePlan.Poly.le_rank_of_det_submatrix_ne_zero _ c c hdK
  -- the rank of `Bξ`
  have hrkB : Bξ.rank = (D.r + D.Γ.rank) := by
    rw [rank_NB_eq _ _ (by rw [show dB (N₁'.map (eval ξ)) = d₁.eval ξ by
      rw [← Polynomial.coe_evalRingHom, dB_map]]; exact hd₁), hγ, hm]
  -- reindexing to `Fin n`
  set e := Fintype.equivFin ι
  set L := D.lstar.submatrix e.symm e.symm
  have hLrank : L.rank = (D.r + D.Γ.rank) := by
    rw [show L = Matrix.reindex e e D.lstar from rfl, Matrix.rank_reindex, D.rank_lstar]
  set P' : (Fin (D.r + D.Γ.rank) → Fin (Fintype.card ι)) → (Fin (D.r + D.Γ.rank) → Fin (Fintype.card ι)) → ℂ[X] :=
    fun I J => P (e.symm ∘ I) (e.symm ∘ J)
  have hP' : ∀ I J, φ (P' I J) = (L.submatrix I J).det := fun I J => hP _ _
  set τ := σ.symm.toFun ∘ e.symm
  set detN : (Fin (D.r + D.Γ.rank) → Fin (Fintype.card ι)) → (Fin (D.r + D.Γ.rank) → Fin (Fintype.card ι)) → ℂ[X] :=
    fun I J => ((NB N₁' M₁').submatrix (τ ∘ I) (τ ∘ J)).det
  have hid : ∀ I J, P' I J * d₁ ^ (5 * (D.r + D.Γ.rank)) = (X - C ξ) ^ (D.r + D.Γ.rank) * detN I J := fun I J =>
    minor_identity_extra N₁ M₁ ξ hN₁ D hM₀ hM c hc hdet hrank rfl (P (e.symm ∘ I) (e.symm ∘ J))
      (e.symm ∘ I) (e.symm ∘ J) (hP _ _)
  have hcop : IsCoprime ((X - C ξ) ^ (D.r + D.Γ.rank)) (d₁ ^ (5 * (D.r + D.Γ.rank))) := by
    refine IsCoprime.pow ((Polynomial.irreducible_X_sub_C ξ).coprime_iff_not_dvd.2 ?_)
    rw [Polynomial.dvd_iff_isRoot]; exact hd₁
  have hdvd : ∀ I J, d₁ ^ (5 * (D.r + D.Γ.rank)) ∣ detN I J := fun I J =>
    hcop.symm.dvd_of_dvd_mul_left ⟨P' I J, by rw [← hid I J, mul_comm]⟩
  choose cc hcc using hdvd
  have hd5 : d₁ ^ (5 * (D.r + D.Γ.rank)) ≠ 0 := pow_ne_zero _ (fun h => hd₁ (by rw [h, eval_zero]))
  have hPc : ∀ I J, P' I J = (X - C ξ) ^ (D.r + D.Γ.rank) * cc I J := by
    intro I J
    have := hid I J
    rw [hcc I J] at this
    exact mul_right_cancel₀ hd5 (by rw [this]; ring)
  set L₁ : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := ((d₁.eval ξ) ^ 5)⁻¹ • Bξ.submatrix τ τ
  have hL₁ : L₁.rank = (D.r + D.Γ.rank) := by
    rw [Claim4.rank_smul_of_isUnit (isUnit_iff_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hd₁))),
      show Bξ.submatrix τ τ = Matrix.reindex (σ.trans e) (σ.trans e) Bξ from rfl, Matrix.rank_reindex, hrkB]
  have hc₁ : ∀ I J, (cc I J).eval ξ = (L₁.submatrix I J).det := by
    intro I J
    have h1 := congrArg (Polynomial.eval ξ) (hcc I J)
    rw [eval_mul, eval_pow] at h1
    have h2 : (detN I J).eval ξ = ((Bξ.submatrix τ τ).submatrix I J).det := by
      rw [hBξ, ← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
    rw [show L₁.submatrix I J = ((d₁.eval ξ) ^ 5)⁻¹ • (Bξ.submatrix τ τ).submatrix I J from rfl, det_smul,
      Fintype.card_fin, ← h2, h1, inv_pow, ← pow_mul]
    field_simp
  have hY' : L *ᵥ (fun v => φ (Y (e.symm v))) = 0 := by
    funext i
    rw [Matrix.submatrix_mulVec_equiv]
    have h1 : ((fun v => φ (Y (e.symm v))) ∘ e.symm.symm) = fun i => φ (Y i) := by funext k; simp
    rw [h1, hY]; rfl
  have hk := eval_kernel_right L hLrank P' hP' ξ (D.r + D.Γ.rank) cc hPc L₁ hL₁ hc₁ (fun v => Y (e.symm v)) hY'
  -- back to block coordinates
  funext a
  have := congrFun hk (e (σ a))
  have hsc : L₁ *ᵥ (fun v => (Y (e.symm v)).eval ξ) = ((d₁.eval ξ) ^ 5)⁻¹ •
      ((Bξ.submatrix τ τ) *ᵥ (fun v => (Y (e.symm v)).eval ξ)) := by
    funext k; simp [L₁, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hsc] at this
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero,
    inv_eq_zero, pow_eq_zero_iff', hd₁, false_and, false_or] at this
  rw [show Bξ.submatrix τ τ = Bξ.submatrix (σ.trans e).symm (σ.trans e).symm from rfl,
    Matrix.submatrix_mulVec_equiv] at this
  have h2 : ((fun v => eval ξ (Y (e.symm v))) ∘ (σ.trans e).symm.symm) = fun a => eval ξ (Y (σ a)) := by
    funext k; simp
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
  rw [h2] at this
  simpa using this

end Claim4
