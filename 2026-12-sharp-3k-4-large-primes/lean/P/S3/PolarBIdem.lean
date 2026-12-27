import P.S3.PolarBLin

/-!
# S3/PolarBIdem — the reduced operator is idempotent of rank two (linear algebra)

Abstract form of the step "the induced map on the free quotient has image `N/ℂ(0,r)` and acts there as `g I`"
of the source (w2-a6.tex, proof of `lem:w2-polar`(b)), written on a nonsingular principal block `J` of `M`
(`M = M̄`, the reduction of `ω/s`):

* `U : 3 × D` the list sums, `Y : D × 3` with `U Y = 1` (in the application, `Y e_l = ∂_{t_l} k` for a kernel
  vector `k` of `M̄` with sums `r`);
* `W₀ = M Y U` (`W₀ = ι_{r e} J`, whose value on `z` depends only on `U z`);
* `M Y r = 0`, kernel vectors of `M` have sums in `F r`, and the rows `J` of `M` cut out its kernel.

Then `B₀ = M_{JJ}⁻¹ (W₀)_{JJ}` satisfies `B₀² = B₀` and `rank B₀ = 2` (`idem_B0`).
-/

open Matrix

noncomputable section

namespace S3.PB

variable {F : Type*} [Field F] {D : Type*} [Fintype D] [DecidableEq D]

/-- **`B₀ = M_{JJ}⁻¹ (M Y U)_{JJ}` is idempotent of rank two** -/
theorem idem_B0 (M : Matrix D D F) (U : Matrix (Fin 3) D F) (Y : Matrix D (Fin 3) F) (J : Finset D)
    (hN : IsUnit (M.submatrix (Subtype.val : J → D) Subtype.val).det)
    (hrow : ∀ z, M.submatrix (Subtype.val : J → D) id *ᵥ z = 0 → M *ᵥ z = 0)
    (r : Fin 3 → F) (hr : r ≠ 0) (hker : ∀ z, M *ᵥ z = 0 → ∃ c : F, U *ᵥ z = c • r)
    (hUY : U * Y = 1) (hYr : M *ᵥ (Y *ᵥ r) = 0) :
    let B0 := (M.submatrix (Subtype.val : J → D) Subtype.val)⁻¹ *
      (M * Y * U).submatrix (Subtype.val : J → D) Subtype.val
    B0 * B0 = B0 ∧ B0.rank = 2 := by
  intro B0
  set N := M.submatrix (Subtype.val : J → D) Subtype.val with hNdef
  set Mr := M.submatrix (Subtype.val : J → D) id with hMr
  -- extension by zero
  set E : Matrix D J F := (1 : Matrix D D F).submatrix id Subtype.val with hE
  have hsubE : ∀ X : Matrix D D F, X.submatrix (Subtype.val : J → D) Subtype.val =
      X.submatrix (Subtype.val : J → D) id * E := by
    intro X; ext a b
    simp [hE, Matrix.mul_apply, Matrix.one_apply]
  have hME : Mr * E = N := by rw [hMr, hNdef, hsubE]
  set Φ : Matrix J (Fin 3) F := N⁻¹ * Mr * Y with hΦ
  set Ψ : Matrix (Fin 3) J F := U * E with hΨ
  have hB0 : B0 = Φ * Ψ := by
    show N⁻¹ * (M * Y * U).submatrix Subtype.val Subtype.val = _
    have : (M * Y * U).submatrix (Subtype.val : J → D) Subtype.val = Mr * Y * U * E := by
      rw [hsubE]
      congr 1
    rw [this, hΦ, hΨ]
    simp only [Matrix.mul_assoc]
  have hNinv : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv _ hN
  -- the key identity `Ψ (N⁻¹ Mr z) = U z + λ r`
  have key : ∀ z, ∃ c : F, Ψ *ᵥ (N⁻¹ *ᵥ (Mr *ᵥ z)) = U *ᵥ z + c • r := by
    intro z
    set w := E *ᵥ (N⁻¹ *ᵥ (Mr *ᵥ z)) - z
    have hw : Mr *ᵥ w = 0 := by
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hME, ← Matrix.mul_assoc, hNinv, Matrix.one_mul,
        Matrix.one_mulVec, sub_self]
    obtain ⟨c, hc⟩ := hker w (hrow w hw)
    refine ⟨c, ?_⟩
    rw [← hc]
    simp only [w, Matrix.mulVec_sub, hΨ, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel
  have hΦr : Φ *ᵥ r = 0 := by
    have : Mr *ᵥ (Y *ᵥ r) = 0 := by
      have h := hYr
      ext a
      have := congrFun h a.1
      simpa [hMr, Matrix.mulVec, dotProduct] using this
    have e : Φ *ᵥ r = N⁻¹ *ᵥ (Mr *ᵥ (Y *ᵥ r)) := by rw [hΦ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [e, this, Matrix.mulVec_zero]
  -- `Ψ Φ c = c + λ r`
  have hΨΦ : ∀ c, ∃ l : F, Ψ *ᵥ (Φ *ᵥ c) = c + l • r := by
    intro c
    obtain ⟨l, hl⟩ := key (Y *ᵥ c)
    refine ⟨l, ?_⟩
    have e : Φ *ᵥ c = N⁻¹ *ᵥ (Mr *ᵥ (Y *ᵥ c)) := by rw [hΦ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [e, hl, Matrix.mulVec_mulVec, hUY, Matrix.one_mulVec]
  have hΦΨΦ : Φ * Ψ * Φ = Φ := by
    refine Matrix.toLin'.injective (LinearMap.ext fun c => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec c Φ (Ψ * Φ),
      ← Matrix.mulVec_mulVec c Ψ Φ]
    obtain ⟨l, hl⟩ := hΨΦ c
    rw [hl, Matrix.mulVec_add, Matrix.mulVec_smul, hΦr, smul_zero, add_zero]
  refine ⟨?_, ?_⟩
  · rw [hB0, show Φ * Ψ * (Φ * Ψ) = Φ * Ψ * Φ * Ψ by simp only [Matrix.mul_assoc], hΦΨΦ]
  · -- `rank B₀ = rank Φ = 3 − dim ker Φ = 2`
    have h1 : (Φ * Ψ).rank ≤ Φ.rank := Matrix.rank_mul_le_left _ _
    have h2 : Φ.rank ≤ (Φ * Ψ).rank := by
      conv_lhs => rw [← hΦΨΦ]
      exact Matrix.rank_mul_le_left _ _
    have hker' : LinearMap.ker Φ.mulVecLin = Submodule.span F {r} := by
      apply le_antisymm
      · intro c hc
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
        obtain ⟨l, hl⟩ := hΨΦ c
        rw [hc, Matrix.mulVec_zero, eq_comm, add_eq_zero_iff_eq_neg] at hl
        rw [hl, Submodule.mem_span_singleton]
        exact ⟨-l, by rw [neg_smul]⟩
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact hΦr
    have h3 := LinearMap.finrank_range_add_finrank_ker Φ.mulVecLin
    rw [hker', finrank_span_singleton hr, Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at h3
    rw [hB0]
    omega

end S3.PB
