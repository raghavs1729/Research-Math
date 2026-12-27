import P.QA.Rotate
import P.QA.Kappa
import P.QA.Forms

/-!
# QA/KappaKer — the kernels of `J ∘ C₁ ∘ g` (step K5 of `lem:w3-kappa`)

`J ∘ M` for block-diagonal `M = blk3 M₁ M₂ M₃` is the alternating extension of `f₁ f₂ f₃` with `f_i = 1ᵀ M_i`
(`QA.tri_J`); `h` lies in the left radical of `ι_x (J ∘ M)` iff `f(x) × f(h) = 0` (`QA.ker_J_iff`). With
`M_i = C₁ᵢ g_i` (`C₁` from the frame at `1`, `1ᵀ C₁ᵢ ∝ s_iᵀ`) and `g` running over `exp 𝔥 ⊆ G`, the covectors
`s_iᵀ g_i` run over the unit spheres (`QA.su_transitive_matrix`), blockwise as `thm:w3-blocks` allows
(`QA.blocks_algebra`); then `QA.eq_smul_of_forall_dual(_same)` give `h ∈ ℂ x` for generic `x`.
-/

open Matrix Circle Module CirclePlan.Poly Fuchs

noncomputable section

namespace QA

section homog

variable {m : ℕ}

/-- a covector as a dot product -/
theorem dual_eq_dot (φ : Dual ℂ (Fin m → ℂ)) (v : Fin m → ℂ) : φ v = (fun i => φ (Pi.single i 1)) ⬝ᵥ v := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [map_sum, dotProduct, mul_comm]

/-- a nonzero vector is a positive multiple of a conjugated unit vector -/
theorem exists_unit_of_ne {w : Fin m → ℂ} (hw : w ≠ 0) :
    ∃ (n : ℂ) (u : Fin m → ℂ), n ≠ 0 ∧ star u ⬝ᵥ u = 1 ∧ w = n • star u := by
  set s : ℝ := ∑ i, ‖w i‖ ^ 2
  have hs : 0 < s := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have : 0 < ‖w i‖ ^ 2 := by have := norm_pos_iff.mpr hi; positivity
    exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i))
  set n : ℂ := ((Real.sqrt s : ℝ) : ℂ)
  have hn : n ≠ 0 := by
    simp only [n, ne_eq, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.mpr hs).ne'
  refine ⟨n, n⁻¹ • star w, hn, ?_, ?_⟩
  · have hnn : star n = n := Complex.conj_ofReal _
    simp only [star_smul, star_star, smul_dotProduct, dotProduct_smul, smul_eq_mul, star_inv₀, hnn]
    have h2 : w ⬝ᵥ star w = n * n := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.mul_conj, n]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs.le]
      push_cast [Complex.normSq_eq_norm_sq, s]
      rfl
    rw [h2]; field_simp
  · funext i
    simp only [star_smul, star_star, Pi.smul_apply, smul_eq_mul, star_inv₀]
    have hnn : star n = n := Complex.conj_ofReal _
    rw [hnn]; field_simp

/-- bilinear identities on unit covectors extend to all covectors -/
theorem dual_pair_of_unit {m' : ℕ} {a h : Fin m → ℂ} {a' h' : Fin m' → ℂ}
    (H : ∀ (u : Fin m → ℂ) (u' : Fin m' → ℂ), star u ⬝ᵥ u = 1 → star u' ⬝ᵥ u' = 1 →
      (star u ⬝ᵥ a) * (star u' ⬝ᵥ h') = (star u' ⬝ᵥ a') * (star u ⬝ᵥ h)) :
    ∀ (φ : Dual ℂ (Fin m → ℂ)) (ψ : Dual ℂ (Fin m' → ℂ)), φ a * ψ h' = ψ a' * φ h := by
  intro φ ψ
  rw [dual_eq_dot φ, dual_eq_dot φ, dual_eq_dot ψ, dual_eq_dot ψ]
  set w := fun i => φ (Pi.single i 1)
  set w' := fun i => ψ (Pi.single i 1)
  by_cases hw : w = 0
  · simp [hw]
  by_cases hw' : w' = 0
  · simp [hw']
  obtain ⟨n, u, -, hu, e⟩ := exists_unit_of_ne hw
  obtain ⟨n', u', -, hu', e'⟩ := exists_unit_of_ne hw'
  rw [e, e']
  simp only [smul_dotProduct, smul_eq_mul]
  have := H u u' hu hu'
  linear_combination n * n' * this

/-- quadratic identities on unit covectors extend to all covectors -/
theorem dual_same_of_unit {a b u v : Fin m → ℂ}
    (H : ∀ w : Fin m → ℂ, star w ⬝ᵥ w = 1 → (star w ⬝ᵥ a) * (star w ⬝ᵥ v) = (star w ⬝ᵥ u) * (star w ⬝ᵥ b)) :
    ∀ φ : Dual ℂ (Fin m → ℂ), φ a * φ v = φ u * φ b := by
  intro φ
  rw [dual_eq_dot φ, dual_eq_dot φ, dual_eq_dot φ, dual_eq_dot φ]
  set w := fun i => φ (Pi.single i 1)
  by_cases hw : w = 0
  · simp [hw]
  obtain ⟨n, u', -, hu, e⟩ := exists_unit_of_ne hw
  rw [e]
  simp only [smul_dotProduct, smul_eq_mul]
  have := H u' hu
  linear_combination n * n * this

end homog

section pieces

variable {m₁ m₂ m₃ : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- rotations: every unit covector is `star s ⬝ (exp X ·)` for some `X ∈ su(m)` -/
theorem rot_unit {m : ℕ} (hm : 2 ≤ m) {s u : Fin m → ℂ} (hs : star s ⬝ᵥ s = 1) (hu : star u ⬝ᵥ u = 1) :
    ∃ X : suLie m, ∀ v, star s ⬝ᵥ (NormedSpace.exp (X : Matrix (Fin m) (Fin m) ℂ) *ᵥ v) = star u ⬝ᵥ v := by
  obtain ⟨h, hh, hsu⟩ := su_transitive_matrix hm hs hu
  have hg : star h ∈ Matrix.specialUnitaryGroup (Fin m) ℂ :=
    (star (⟨h, hh⟩ : Matrix.specialUnitaryGroup (Fin m) ℂ)).2
  obtain ⟨X, hX1, hX2, hX⟩ := CirclePlan.Poly.suExp (Fin m) (star h) hg
  refine ⟨⟨X, hX1, hX2⟩, fun v => ?_⟩
  change star s ⬝ᵥ (NormedSpace.exp X *ᵥ v) = _
  rw [hX, dotProduct_mulVec, ← hsu, star_mulVec, star_eq_conjTranspose]

/-- `1ᵀ C = c sᵀ` from `s ⬝ ξ = 0 → Σ (C ξ) = 0` -/
theorem sum_prop {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) {s : Fin m → ℂ} (hs : s ≠ 0)
    (h : ∀ ξ, s ⬝ᵥ ξ = 0 → ∑ i, (C *ᵥ ξ) i = 0) (hC : IsUnit C.det) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ ξ, ∑ i, (C *ᵥ ξ) i = c * (s ⬝ᵥ ξ) := by
  obtain ⟨φ₀, hφ₀⟩ := exists_dual_eq_one (K := ℂ) hs
  -- a vector `ξ₀` with `s ⬝ ξ₀ = 1`
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀ : Fin m → ℂ, s ⬝ᵥ ξ₀ = 1 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
    exact ⟨Pi.single i (s i)⁻¹, by simp [dotProduct_single, mul_inv_cancel₀ hi]⟩
  refine ⟨∑ i, (C *ᵥ ξ₀) i, ?_, fun ξ => ?_⟩
  · intro h0
    have hall : ∀ ξ, ∑ i, (C *ᵥ ξ) i = 0 := by
      intro ξ
      have h1 := h (ξ - (s ⬝ᵥ ξ) • ξ₀) (by rw [dotProduct_sub, dotProduct_smul, hξ₀, smul_eq_mul, mul_one, sub_self])
      rw [mulVec_sub, mulVec_smul] at h1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h0,
        mul_zero, sub_zero] at h1
      exact h1
    -- `1ᵀ C = 0` contradicts invertibility
    have h2 : (fun _ => (1 : ℂ)) ᵥ* C = 0 := by
      funext j
      have := hall (Pi.single j 1)
      simpa [mulVec, dotProduct, vecMul, Pi.single_apply] using this
    have h3 : (fun _ : Fin m => (1 : ℂ)) = 0 := by
      have := congrArg (fun w => w ᵥ* C⁻¹) h2
      simpa [vecMul_vecMul, mul_nonsing_inv _ hC] using this
    have := congrFun h3 ⟨0, by
      by_contra h0; push Not at h0; exact hs (funext fun i => absurd i.2 (by omega))⟩
    simp at this
  · have h1 := h (ξ - (s ⬝ᵥ ξ) • ξ₀) (by rw [dotProduct_sub, dotProduct_smul, hξ₀, smul_eq_mul, mul_one, sub_self])
    rw [mulVec_sub, mulVec_smul] at h1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    linear_combination h1

theorem contract_transform' (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (N : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    contract (Fuchs.transform τ N) x = Nᵀ * contract τ (N *ᵥ x) * N := by
  ext b c
  simp only [contract, Fuchs.transform, Matrix.mul_apply, transpose_apply, mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  rw [Fuchs.sum4_rev]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun a _ => by ring

theorem tri_transform (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ)
    (a b c : Idx m₁ m₂ m₃ → ℂ) : tri (Fuchs.transform τ M) a b c = tri τ (M *ᵥ a) (M *ᵥ b) (M *ᵥ c) := by
  rw [tri_apply, tri_apply, contract_transform', ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

/-- the left radical of `ι_x (J ∘ M)` in covector form -/
theorem cross_of_radical (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ)
    (hM : IsUnit M.det) (x hv : Idx m₁ m₂ m₃ → ℂ)
    (H : hv ᵥ* contract (Fuchs.transform Jform M) x = 0) : uvec (M *ᵥ x) ⨯₃ uvec (M *ᵥ hv) = 0 := by
  set f : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := uvec ∘ₗ M.mulVecLin
  have hf : Function.Surjective f := by
    intro w
    obtain ⟨d, hd⟩ := uvec_surjective (F := ℂ) h₁ h₂ h₃ w
    refine ⟨M⁻¹ *ᵥ d, ?_⟩
    simp only [f, LinearMap.coe_comp, Function.comp_apply, mulVecLin_apply, mulVec_mulVec,
      mul_nonsing_inv _ hM, one_mulVec, hd]
  have key := (ker_J_iff f hf x hv).mp (fun c => by
    have h1 : tri (Fuchs.transform Jform M) x hv c = 0 := by
      rw [tri_apply, dotProduct_mulVec, H, zero_dotProduct]
    rw [tri_transform, tri_J] at h1
    exact h1)
  exact key

/-- two lists varying independently -/
theorem pair_indep {m m' : ℕ} (hm : 2 ≤ m) (hm' : 2 ≤ m') {s : Fin m → ℂ} {s' : Fin m' → ℂ}
    (hs : star s ⬝ᵥ s = 1) (hs' : star s' ⬝ᵥ s' = 1) {a h : Fin m → ℂ} {a' h' : Fin m' → ℂ} (ha : a ≠ 0)
    (ha' : a' ≠ 0)
    (H : ∀ (X : suLie m) (X' : suLie m'),
      (star s ⬝ᵥ (NormedSpace.exp (X : Matrix (Fin m) (Fin m) ℂ) *ᵥ a)) *
        (star s' ⬝ᵥ (NormedSpace.exp (X' : Matrix (Fin m') (Fin m') ℂ) *ᵥ h')) =
      (star s' ⬝ᵥ (NormedSpace.exp (X' : Matrix (Fin m') (Fin m') ℂ) *ᵥ a')) *
        (star s ⬝ᵥ (NormedSpace.exp (X : Matrix (Fin m) (Fin m) ℂ) *ᵥ h))) :
    ∃ c : ℂ, h = c • a ∧ h' = c • a' := by
  refine eq_smul_of_forall_dual ha ha' (dual_pair_of_unit fun u u' hu hu' => ?_)
  obtain ⟨X, hX⟩ := rot_unit hm hs hu
  obtain ⟨X', hX'⟩ := rot_unit hm' hs' hu'
  have := H X X'
  rwa [hX, hX, hX', hX'] at this

theorem dot_conj {m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ} (hP : Pᴴ * P = 1) (s v : Fin m → ℂ) :
    star (P *ᵥ s) ⬝ᵥ (P *ᵥ v) = star s ⬝ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rw [hP, one_mulVec]

/-- two lists of one block, intertwined by `P` -/
theorem pair_twist {m : ℕ} (hm : 2 ≤ m) {s : Fin m → ℂ} (hs : star s ⬝ᵥ s = 1) {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : Pᴴ * P = 1) {a h a' h' : Fin m → ℂ} (hind : LinearIndependent ℂ ![a, Pᴴ *ᵥ a'])
    (H : ∀ X : suLie m,
      (star s ⬝ᵥ (NormedSpace.exp (X : Matrix (Fin m) (Fin m) ℂ) *ᵥ a)) *
        (star s ⬝ᵥ (NormedSpace.exp (X : Matrix (Fin m) (Fin m) ℂ) *ᵥ (Pᴴ *ᵥ h'))) =
      (star s ⬝ᵥ (NormedSpace.exp (X : Matrix (Fin m) (Fin m) ℂ) *ᵥ (Pᴴ *ᵥ a'))) *
        (star s ⬝ᵥ (NormedSpace.exp (X : Matrix (Fin m) (Fin m) ℂ) *ᵥ h))) :
    ∃ c : ℂ, h = c • a ∧ h' = c • a' := by
  obtain ⟨c, hc1, hc2⟩ := eq_smul_of_forall_dual_same hind
    (dual_same_of_unit (a := a) (b := Pᴴ *ᵥ a') (u := h) (v := Pᴴ *ᵥ h') fun u hu => by
      obtain ⟨X, hX⟩ := rot_unit hm hs hu
      have := H X
      rw [hX, hX, hX, hX] at this
      linear_combination this)
  refine ⟨c, hc1, ?_⟩
  have hPP : P * Pᴴ = 1 := mul_eq_one_comm.mp hP
  calc h' = P *ᵥ (Pᴴ *ᵥ h') := by rw [mulVec_mulVec, hPP, one_mulVec]
    _ = P *ᵥ (c • (Pᴴ *ᵥ a')) := by rw [hc2]
    _ = c • a' := by rw [mulVec_smul, mulVec_mulVec, hPP, one_mulVec]

theorem blk3_mulVec_sum (A : Matrix (Fin m₁) (Fin m₁) ℂ) (B : Matrix (Fin m₂) (Fin m₂) ℂ)
    (C : Matrix (Fin m₃) (Fin m₃) ℂ) (v : Idx m₁ m₂ m₃ → ℂ) :
    uvec (Fuchs.blk3 A B C *ᵥ v) 0 = ∑ i, (A *ᵥ fun j => v (Sum.inl j)) i ∧
    uvec (Fuchs.blk3 A B C *ᵥ v) 1 = ∑ i, (B *ᵥ fun j => v (Sum.inr (Sum.inl j))) i ∧
    uvec (Fuchs.blk3 A B C *ᵥ v) 2 = ∑ i, (C *ᵥ fun j => v (Sum.inr (Sum.inr j))) i := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [uvec_apply, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [listOf, Fuchs.blk3, mulVec, dotProduct, Fintype.sum_sum_type]

theorem det_blk3 (A : Matrix (Fin m₁) (Fin m₁) ℂ) (B : Matrix (Fin m₂) (Fin m₂) ℂ) (C : Matrix (Fin m₃) (Fin m₃) ℂ) :
    (Fuchs.blk3 A B C).det = A.det * (B.det * C.det) := by
  rw [Fuchs.blk3, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]

/-- the two pair conditions at one block-diagonal element -/
theorem pairs_cond (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) {CA : Matrix (Fin m₁) (Fin m₁) ℂ}
    {CB : Matrix (Fin m₂) (Fin m₂) ℂ} {CC : Matrix (Fin m₃) (Fin m₃) ℂ} {sA : Fin m₁ → ℂ} {sB : Fin m₂ → ℂ}
    {sC : Fin m₃ → ℂ} {cA cB cC : ℂ} (hcA : cA ≠ 0) (hcB : cB ≠ 0) (hcC : cC ≠ 0)
    (hA : ∀ ξ, ∑ i, (CA *ᵥ ξ) i = cA * (star sA ⬝ᵥ ξ)) (hB : ∀ ξ, ∑ i, (CB *ᵥ ξ) i = cB * (star sB ⬝ᵥ ξ))
    (hC : ∀ ξ, ∑ i, (CC *ᵥ ξ) i = cC * (star sC ⬝ᵥ ξ)) (hC1 : IsUnit (Fuchs.blk3 CA CB CC).det)
    (g₁ : Matrix (Fin m₁) (Fin m₁) ℂ) (g₂ : Matrix (Fin m₂) (Fin m₂) ℂ) (g₃ : Matrix (Fin m₃) (Fin m₃) ℂ)
    (hg : IsUnit (Fuchs.blk3 g₁ g₂ g₃).det) (x hv : Idx m₁ m₂ m₃ → ℂ)
    (H : hv ᵥ* contract (Fuchs.transform Jform (Fuchs.blk3 CA CB CC * Fuchs.blk3 g₁ g₂ g₃)) x = 0) :
    (star sA ⬝ᵥ (g₁ *ᵥ fun j => x (Sum.inl j))) * (star sB ⬝ᵥ (g₂ *ᵥ fun j => hv (Sum.inr (Sum.inl j)))) =
      (star sB ⬝ᵥ (g₂ *ᵥ fun j => x (Sum.inr (Sum.inl j)))) * (star sA ⬝ᵥ (g₁ *ᵥ fun j => hv (Sum.inl j))) ∧
    (star sA ⬝ᵥ (g₁ *ᵥ fun j => x (Sum.inl j))) * (star sC ⬝ᵥ (g₃ *ᵥ fun j => hv (Sum.inr (Sum.inr j)))) =
      (star sC ⬝ᵥ (g₃ *ᵥ fun j => x (Sum.inr (Sum.inr j)))) * (star sA ⬝ᵥ (g₁ *ᵥ fun j => hv (Sum.inl j))) := by
  have hM : IsUnit (Fuchs.blk3 CA CB CC * Fuchs.blk3 g₁ g₂ g₃).det := by
    rw [det_mul]; exact hC1.mul hg
  have key := cross_of_radical h₁ h₂ h₃ _ hM x hv H
  rw [Fuchs.blk3_mul] at key
  obtain ⟨x0, x1, x2⟩ := blk3_mulVec_sum (CA * g₁) (CB * g₂) (CC * g₃) x
  obtain ⟨v0, v1, v2⟩ := blk3_mulVec_sum (CA * g₁) (CB * g₂) (CC * g₃) hv
  have k2 := congrFun key 2
  have k1 := congrFun key 1
  simp only [cross_apply, Matrix.cons_val, Pi.zero_apply] at k2 k1
  simp only [← mulVec_mulVec, x0, x1, x2, v0, v1, v2, hA, hB, hC] at k2 k1
  constructor
  · have : cA * cB * ((star sA ⬝ᵥ (g₁ *ᵥ fun j => x (Sum.inl j))) *
        (star sB ⬝ᵥ (g₂ *ᵥ fun j => hv (Sum.inr (Sum.inl j)))) -
        (star sB ⬝ᵥ (g₂ *ᵥ fun j => x (Sum.inr (Sum.inl j)))) * (star sA ⬝ᵥ (g₁ *ᵥ fun j => hv (Sum.inl j)))) = 0 := by
      linear_combination k2
    have hc : cA * cB ≠ 0 := mul_ne_zero hcA hcB
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)
  · have : cA * cC * ((star sA ⬝ᵥ (g₁ *ᵥ fun j => x (Sum.inl j))) *
        (star sC ⬝ᵥ (g₃ *ᵥ fun j => hv (Sum.inr (Sum.inr j)))) -
        (star sC ⬝ᵥ (g₃ *ᵥ fun j => x (Sum.inr (Sum.inr j)))) * (star sA ⬝ᵥ (g₁ *ᵥ fun j => hv (Sum.inl j)))) = 0 := by
      linear_combination -k1
    have hc : cA * cC ≠ 0 := mul_ne_zero hcA hcC
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)

theorem unit_blk3_exp (X₁ : Matrix (Fin m₁) (Fin m₁) ℂ) (X₂ : Matrix (Fin m₂) (Fin m₂) ℂ)
    (X₃ : Matrix (Fin m₃) (Fin m₃) ℂ) :
    IsUnit (Fuchs.blk3 (NormedSpace.exp X₁) (NormedSpace.exp X₂) (NormedSpace.exp X₃)).det := by
  rw [det_blk3]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp X₁)).mul
    (((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp X₂)).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp X₃)))

/-- the final combination of two pair conclusions -/
theorem combine {x hv : Idx m₁ m₂ m₃ → ℂ} {c c' : ℂ} (hx : (fun j => x (Sum.inl j)) ≠ 0)
    (e1 : (fun j => hv (Sum.inl j)) = c • fun j => x (Sum.inl j))
    (e2 : (fun j => hv (Sum.inr (Sum.inl j))) = c • fun j => x (Sum.inr (Sum.inl j)))
    (e1' : (fun j => hv (Sum.inl j)) = c' • fun j => x (Sum.inl j))
    (e3 : (fun j => hv (Sum.inr (Sum.inr j))) = c' • fun j => x (Sum.inr (Sum.inr j))) : ∃ c : ℂ, hv = c • x := by
  have hcc : c = c' := by
    have : (c - c') • (fun j => x (Sum.inl j)) = 0 := by rw [sub_smul, ← e1, ← e1', sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hx)
  subst hcc
  refine ⟨c, funext fun u => ?_⟩
  rcases u with j | j | j
  · exact congrFun e1 j
  · exact congrFun e2 j
  · exact congrFun e3 j

end pieces

section main

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem indep_of_minor {m : ℕ} (hm : 2 ≤ m) {a b : Fin m → ℂ}
    (h : a ⟨0, by omega⟩ * b ⟨1, by omega⟩ - a ⟨1, by omega⟩ * b ⟨0, by omega⟩ ≠ 0) : LinearIndependent ℂ ![a, b] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e0 := congrFun hst ⟨0, by omega⟩
  have e1 := congrFun hst ⟨1, by omega⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e0 e1
  constructor
  · have : s * (a ⟨0, by omega⟩ * b ⟨1, by omega⟩ - a ⟨1, by omega⟩ * b ⟨0, by omega⟩) = 0 := by
      linear_combination b ⟨1, by omega⟩ * e0 - b ⟨0, by omega⟩ * e1
    exact (mul_eq_zero.mp this).resolve_right h
  · have : t * (a ⟨0, by omega⟩ * b ⟨1, by omega⟩ - a ⟨1, by omega⟩ * b ⟨0, by omega⟩) = 0 := by
      linear_combination a ⟨0, by omega⟩ * e1 - a ⟨1, by omega⟩ * e0
    exact (mul_eq_zero.mp this).resolve_right h

/-- the minor `det [x_i, Pᴴ x_j]` (first two coordinates) as a polynomial -/
def minorPoly {m : ℕ} (hm : 2 ≤ m) (e₁ e₂ : Fin m → Idx m₁ m₂ m₃) (P : Matrix (Fin m) (Fin m) ℂ) :
    MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  MvPolynomial.X (e₁ ⟨0, by omega⟩) * (∑ l, MvPolynomial.C (star (P l ⟨1, by omega⟩)) * MvPolynomial.X (e₂ l)) -
    MvPolynomial.X (e₁ ⟨1, by omega⟩) * (∑ l, MvPolynomial.C (star (P l ⟨0, by omega⟩)) * MvPolynomial.X (e₂ l))

theorem eval_minorPoly {m : ℕ} (hm : 2 ≤ m) (e₁ e₂ : Fin m → Idx m₁ m₂ m₃) (P : Matrix (Fin m) (Fin m) ℂ)
    (x : Idx m₁ m₂ m₃ → ℂ) : MvPolynomial.eval x (minorPoly hm e₁ e₂ P) =
      (x ∘ e₁) ⟨0, by omega⟩ * (Pᴴ *ᵥ (x ∘ e₂)) ⟨1, by omega⟩ -
        (x ∘ e₁) ⟨1, by omega⟩ * (Pᴴ *ᵥ (x ∘ e₂)) ⟨0, by omega⟩ := by
  simp [minorPoly, mulVec, dotProduct, conjTranspose_apply]

theorem ne_zero_of_coord {m : ℕ} {v : Fin m → ℂ} {i : Fin m} (h : v i ≠ 0) : v ≠ 0 := fun h0 => h (by simp [h0])

/-- **the kernels of `J ∘ C₁ ∘ g`, `g ∈ G`, meet in `ℂ x` for generic `x`** -/
theorem kernel_J_G (h : ListsOK T) {CA : Matrix (Fin m₁) (Fin m₁) ℂ} {CB : Matrix (Fin m₂) (Fin m₂) ℂ}
    {CC : Matrix (Fin m₃) (Fin m₃) ℂ} {cA cB cC : ℂ} (hcA : cA ≠ 0) (hcB : cB ≠ 0) (hcC : cC ≠ 0)
    (hA : ∀ ξ, ∑ i, (CA *ᵥ ξ) i = cA * (star (sv T.A.b T.A.e) ⬝ᵥ ξ))
    (hB : ∀ ξ, ∑ i, (CB *ᵥ ξ) i = cB * (star (sv T.B.b T.B.e) ⬝ᵥ ξ))
    (hC : ∀ ξ, ∑ i, (CC *ᵥ ξ) i = cC * (star (sv T.C.b T.C.e) ⬝ᵥ ξ)) (hC1 : IsUnit (Fuchs.blk3 CA CB CC).det) :
    ∃ F : MvPolynomial (Idx m₁ m₂ m₃) ℂ, F ≠ 0 ∧ ∀ x hv : Idx m₁ m₂ m₃ → ℂ, MvPolynomial.eval x F ≠ 0 →
      (∀ g ∈ closureUV (gU T) (gV T), hv ᵥ* contract (Fuchs.transform Jform (Fuchs.blk3 CA CB CC * g)) x = 0) →
      ∃ c : ℂ, hv = c • x := by
  obtain ⟨c₁, c₂, c₃⟩ := h.counts
  have hw₁ := star_sv_dot T.A (by omega)
  have hw₂ := star_sv_dot T.B (by omega)
  have hw₃ := star_sv_dot T.C (by omega)
  obtain ⟨o1, o2, o3⟩ := lieH_onto h
  have hstab : ∀ a b c, (a, (b, c)) ∈ lieH T → (AdR hw₁ a, (AdR hw₂ b, AdR hw₃ c)) ∈ lieH T := by
    intro a b c habc
    refine lieH_conj (gA := Rf _) (gB := Rf _) (gC := Rf _) (gA' := Rfi _) (gB' := Rfi _) (gC' := Rfi _) ?_
      (Rf_mul_Rfi_sv _ h.mA) (Rf_mul_Rfi_sv _ h.mB) (Rf_mul_Rfi_sv _ h.mC) habc rfl rfl rfl
    rw [Rf_sv _ h.mA, Rf_sv _ h.mB, Rf_sv _ h.mC]; exact jR_memG
  -- the pair conditions at elements of `exp 𝔥`
  have PC : ∀ x hv : Idx m₁ m₂ m₃ → ℂ,
      (∀ g ∈ closureUV (gU T) (gV T), hv ᵥ* contract (Fuchs.transform Jform (Fuchs.blk3 CA CB CC * g)) x = 0) →
      ∀ (X : suLie m₁) (Y : suLie m₂) (Z : suLie m₃), (X, (Y, Z)) ∈ lieH T → _ := fun x hv H X Y Z hm =>
    pairs_cond (by omega) (by omega) (by omega) hcA hcB hcC hA hB hC hC1 _ _ _
      (unit_blk3_exp (X : Matrix (Fin m₁) (Fin m₁) ℂ) (Y : Matrix (Fin m₂) (Fin m₂) ℂ) (Z : Matrix (Fin m₃) (Fin m₃) ℂ))
      x hv (H _ (exp_lieH hm))
  set a₀ : Idx m₁ m₂ m₃ := Sum.inl ⟨0, by omega⟩
  set b₀ : Idx m₁ m₂ m₃ := Sum.inr (Sum.inl ⟨0, by omega⟩)
  set d₀ : Idx m₁ m₂ m₃ := Sum.inr (Sum.inr ⟨0, by omega⟩)
  rcases blocks_algebra (by omega) (by omega) (by omega) hw₁ hw₂ hw₃ (lieH T) o1 o2 o3 hstab with
    hall | ⟨rfl, P, hP, hPw, hiff⟩ | ⟨rfl, P, hP, hPw, hiff⟩ | ⟨rfl, P, hP, hPw, hiff⟩ |
      ⟨rfl, rfl, P, Q, hP, hPw, hQ, hQw, hiff⟩
  · refine ⟨MvPolynomial.X a₀ * MvPolynomial.X b₀ * MvPolynomial.X d₀, fun h0 => ?_, fun x hv hF H => ?_⟩
    · have := congrArg (MvPolynomial.eval (fun _ => (1 : ℂ))) h0
      simp at this
    simp only [map_mul, MvPolynomial.eval_X, ne_eq, mul_eq_zero, not_or] at hF
    obtain ⟨⟨hxa, hxb⟩, hxd⟩ := hF
    obtain ⟨c, e1, e2⟩ := pair_indep (by omega) (by omega) hw₁ hw₂ (ne_zero_of_coord hxa) (ne_zero_of_coord hxb)
      fun X Y => (PC x hv H X Y 0 (hall X Y 0)).1
    obtain ⟨c', e1', e3⟩ := pair_indep (by omega) (by omega) hw₁ hw₃ (ne_zero_of_coord hxa) (ne_zero_of_coord hxd)
      fun X Z => (PC x hv H X 0 Z (hall X 0 Z)).2
    exact combine (ne_zero_of_coord hxa) e1 e2 e1' e3
  · -- `{1, 2}` a block
    have hm : 2 ≤ m₁ := by omega
    refine ⟨MvPolynomial.X a₀ * MvPolynomial.X d₀ * minorPoly hm Sum.inl (fun l => Sum.inr (Sum.inl l)) P,
      fun h0 => ?_, fun x hv hF H => ?_⟩
    · have := congrArg (MvPolynomial.eval (Sum.elim (Pi.single ⟨0, by omega⟩ 1)
        (Sum.elim (P *ᵥ Pi.single ⟨1, by omega⟩ 1) (Pi.single ⟨0, by omega⟩ 1)))) h0
      rw [map_mul, map_mul, eval_minorPoly] at this
      have e : (Pᴴ *ᵥ ((Sum.elim (Pi.single ⟨0, by omega⟩ 1) (Sum.elim (P *ᵥ Pi.single ⟨1, by omega⟩ 1)
          (Pi.single ⟨0, by omega⟩ 1)) : Idx m₁ m₁ m₃ → ℂ) ∘ fun l => Sum.inr (Sum.inl l))) =
          Pi.single (⟨1, by omega⟩ : Fin m₁) 1 := by
        change Pᴴ *ᵥ (P *ᵥ Pi.single ⟨1, by omega⟩ 1) = _
        rw [mulVec_mulVec, hP, one_mulVec]
      rw [e] at this
      simp [a₀, d₀, Pi.single_apply] at this
    rw [map_mul, map_mul, eval_minorPoly] at hF
    simp only [ne_eq, mul_eq_zero, not_or, MvPolynomial.eval_X] at hF
    obtain ⟨⟨hxa, hxd⟩, hmin⟩ := hF
    have hind := indep_of_minor hm hmin
    obtain ⟨c, e1, e2⟩ := pair_twist hm hw₁ hP hind fun X => by
      obtain ⟨Y, Z', hYZ⟩ := o1 X
      have hY := (hiff _ _ _).mp hYZ
      have k := (PC x hv H X Y Z' hYZ).1
      rw [hY, exp_conj_unitary hP, ← hPw, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        dot_conj hP, dot_conj hP] at k
      exact k
    obtain ⟨c', e1', e3⟩ := pair_indep hm (by omega) hw₁ hw₃ (ne_zero_of_coord hxa) (ne_zero_of_coord hxd)
      fun X Z => by
        obtain ⟨Y, Z', hYZ⟩ := o1 X
        have hY := (hiff _ _ _).mp hYZ
        exact (PC x hv H X Y Z ((hiff X Y Z).mpr hY)).2
    exact combine (ne_zero_of_coord hxa) e1 e2 e1' e3
  · -- `{1, 3}` a block
    have hm : 2 ≤ m₁ := by omega
    refine ⟨MvPolynomial.X a₀ * MvPolynomial.X b₀ * minorPoly hm Sum.inl (fun l => Sum.inr (Sum.inr l)) P,
      fun h0 => ?_, fun x hv hF H => ?_⟩
    · have := congrArg (MvPolynomial.eval (Sum.elim (Pi.single ⟨0, by omega⟩ 1)
        (Sum.elim (Pi.single ⟨0, by omega⟩ 1) (P *ᵥ Pi.single ⟨1, by omega⟩ 1)))) h0
      rw [map_mul, map_mul, eval_minorPoly] at this
      have e : (Pᴴ *ᵥ ((Sum.elim (Pi.single ⟨0, by omega⟩ 1) (Sum.elim (Pi.single ⟨0, by omega⟩ 1)
          (P *ᵥ Pi.single ⟨1, by omega⟩ 1)) : Idx m₁ m₂ m₁ → ℂ) ∘ fun l => Sum.inr (Sum.inr l))) =
          Pi.single (⟨1, by omega⟩ : Fin m₁) 1 := by
        change Pᴴ *ᵥ (P *ᵥ Pi.single ⟨1, by omega⟩ 1) = _
        rw [mulVec_mulVec, hP, one_mulVec]
      rw [e] at this
      simp [a₀, b₀, Pi.single_apply] at this
    rw [map_mul, map_mul, eval_minorPoly] at hF
    simp only [ne_eq, mul_eq_zero, not_or, MvPolynomial.eval_X] at hF
    obtain ⟨⟨hxa, hxb⟩, hmin⟩ := hF
    have hind := indep_of_minor hm hmin
    obtain ⟨c, e1, e2⟩ := pair_indep hm (by omega) hw₁ hw₂ (ne_zero_of_coord hxa) (ne_zero_of_coord hxb)
      fun X Y => by
        obtain ⟨Y', Z, hYZ⟩ := o1 X
        have hZ := (hiff _ _ _).mp hYZ
        exact (PC x hv H X Y Z ((hiff X Y Z).mpr hZ)).1
    obtain ⟨c', e1', e3⟩ := pair_twist hm hw₁ hP hind fun X => by
      obtain ⟨Y', Z, hYZ⟩ := o1 X
      have hZ := (hiff _ _ _).mp hYZ
      have k := (PC x hv H X Y' Z hYZ).2
      rw [hZ, exp_conj_unitary hP, ← hPw, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        dot_conj hP, dot_conj hP] at k
      exact k
    exact combine (ne_zero_of_coord hxa) e1 e2 e1' e3
  · -- `{2, 3}` a block
    refine ⟨MvPolynomial.X a₀ * MvPolynomial.X b₀ * MvPolynomial.X d₀, fun h0 => ?_, fun x hv hF H => ?_⟩
    · have := congrArg (MvPolynomial.eval (fun _ => (1 : ℂ))) h0
      simp at this
    simp only [map_mul, MvPolynomial.eval_X, ne_eq, mul_eq_zero, not_or] at hF
    obtain ⟨⟨hxa, hxb⟩, hxd⟩ := hF
    obtain ⟨c, e1, e2⟩ := pair_indep (by omega) (by omega) hw₁ hw₂ (ne_zero_of_coord hxa) (ne_zero_of_coord hxb)
      fun X Y => by
        obtain ⟨X', Z, hYZ⟩ := o2 Y
        have hZ := (hiff _ _ _).mp hYZ
        exact (PC x hv H X Y Z ((hiff X Y Z).mpr hZ)).1
    obtain ⟨c', e1', e3⟩ := pair_indep (by omega) (by omega) hw₁ hw₃ (ne_zero_of_coord hxa) (ne_zero_of_coord hxd)
      fun X Z => by
        obtain ⟨X', Y, hXY⟩ := o3 Z
        have hZ := (hiff _ _ _).mp hXY
        exact (PC x hv H X Y Z ((hiff X Y Z).mpr hZ)).2
    exact combine (ne_zero_of_coord hxa) e1 e2 e1' e3
  · -- one block of three lists
    have hm : 2 ≤ m₁ := by omega
    refine ⟨MvPolynomial.X a₀ * minorPoly hm Sum.inl (fun l => Sum.inr (Sum.inl l)) P *
      minorPoly hm Sum.inl (fun l => Sum.inr (Sum.inr l)) Q, fun h0 => ?_, fun x hv hF H => ?_⟩
    · have := congrArg (MvPolynomial.eval (Sum.elim (Pi.single ⟨0, by omega⟩ 1)
        (Sum.elim (P *ᵥ Pi.single ⟨1, by omega⟩ 1) (Q *ᵥ Pi.single ⟨1, by omega⟩ 1)))) h0
      rw [map_mul, map_mul, eval_minorPoly, eval_minorPoly] at this
      have e : (Pᴴ *ᵥ ((Sum.elim (Pi.single ⟨0, by omega⟩ 1) (Sum.elim (P *ᵥ Pi.single ⟨1, by omega⟩ 1)
          (Q *ᵥ Pi.single ⟨1, by omega⟩ 1)) : Idx m₁ m₁ m₁ → ℂ) ∘ fun l => Sum.inr (Sum.inl l))) =
          Pi.single (⟨1, by omega⟩ : Fin m₁) 1 := by
        change Pᴴ *ᵥ (P *ᵥ Pi.single ⟨1, by omega⟩ 1) = _
        rw [mulVec_mulVec, hP, one_mulVec]
      have e' : (Qᴴ *ᵥ ((Sum.elim (Pi.single ⟨0, by omega⟩ 1) (Sum.elim (P *ᵥ Pi.single ⟨1, by omega⟩ 1)
          (Q *ᵥ Pi.single ⟨1, by omega⟩ 1)) : Idx m₁ m₁ m₁ → ℂ) ∘ fun l => Sum.inr (Sum.inr l))) =
          Pi.single (⟨1, by omega⟩ : Fin m₁) 1 := by
        change Qᴴ *ᵥ (Q *ᵥ Pi.single ⟨1, by omega⟩ 1) = _
        rw [mulVec_mulVec, hQ, one_mulVec]
      rw [e, e'] at this
      simp [a₀, Pi.single_apply] at this
    rw [map_mul, map_mul, eval_minorPoly, eval_minorPoly] at hF
    simp only [ne_eq, mul_eq_zero, not_or, MvPolynomial.eval_X] at hF
    obtain ⟨⟨hxa, hminP⟩, hminQ⟩ := hF
    obtain ⟨c, e1, e2⟩ := pair_twist hm hw₁ hP (indep_of_minor hm hminP) fun X => by
      obtain ⟨Y, Z, hYZ⟩ := o1 X
      have hY := ((hiff _ _ _).mp hYZ).1
      have k := (PC x hv H X Y Z hYZ).1
      rw [hY, exp_conj_unitary hP, ← hPw, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        dot_conj hP, dot_conj hP] at k
      exact k
    obtain ⟨c', e1', e3⟩ := pair_twist hm hw₁ hQ (indep_of_minor hm hminQ) fun X => by
      obtain ⟨Y, Z, hYZ⟩ := o1 X
      have hZ := ((hiff _ _ _).mp hYZ).2
      have k := (PC x hv H X Y Z hYZ).2
      rw [hZ, exp_conj_unitary hQ, ← hQw, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        dot_conj hQ, dot_conj hQ] at k
      exact k
    exact combine (ne_zero_of_coord hxa) e1 e2 e1' e3

end main


end QA
