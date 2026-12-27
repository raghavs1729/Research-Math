import P.Claim4.GammaForm

/-!
# `Γ` of the Kronecker pencil: the sign decomposition (paper eq. (Gammasigns))

For `M₀` alternating with a nonsingular block `M₀[r, c]` of size `rank M₀`, alternating directions `A j`, `B j`
(`j < N`) such that `M₀` has maximal rank in each pencil `M₀ + s (X + Y)` (`X, Y` directions), and an adapted basis
`D` of the pencil `M₀ ⊗ I + δ Σ_j (A j ⊗ P_j + B j ⊗ Q_j)` on `ℂ^n ⊗ (ℂ²)^{⊗N}`:

`rank D.Γ = Σ_ε rank gMat(M₀, r, c, σ_ε, A, −B)` (`kron_rank_Γ`),

`σ_ε j = ±1` the sign of `[P_j, Q_j]` on `e_ε`; `gMat(…)` is (a nonzero multiple of) the combination
`Σ_j σ_ε j B'_{A_j, B_j}` of second forms (GForm.lean).

Proof: `rank Γ = rank 𝓚ᵀ 𝓜 𝓖 𝓜 𝓚` (GammaForm.lean) with `𝓖 = δ⁻¹ blkA ⊗ I`, `𝓚 = blkK ⊗ I`; expanding,
`𝓚ᵀ 𝓜 𝓖 𝓜 𝓚 = Σ_{x,y} s(x, y) ⊗ Xa_x Xa_y` with `s(x,y) = Kᵀ X_x Gi X_y K`; `s` is alternating in `(x, y)` by the
second-order vanishing of `core_pencil` (Commuting/Trilinear.lean), so only commutators survive, and
`[P_j, P_{j'}] = [Q_j, Q_{j'}] = 0`, `[P_j, Q_{j'}] = 0` (`j ≠ j'`), `[P_j, Q_j] = diag(σ_j)`; the result is block
diagonal in `ε`.
-/

open Matrix Module Kronecker CommutingOps

set_option linter.unusedSectionVars false

noncomputable section

namespace Claim4

open Circle

variable {K : Type*} [Field K]

/-! ### alternating matrices -/

section alt

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem dot_alt_self [CharZero K] {X : Matrix n n K} (hX : Xᵀ = -X) (u : n → K) : u ⬝ᵥ (X *ᵥ u) = 0 := by
  have h : u ⬝ᵥ (X *ᵥ u) = -(u ⬝ᵥ (X *ᵥ u)) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX, Matrix.neg_mulVec,
      dotProduct_comm, dotProduct_neg]
  have h2 : (2 : K) * (u ⬝ᵥ (X *ᵥ u)) = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

theorem dot_alt {X : Matrix n n K} (hX : Xᵀ = -X) (h z : n → K) : h ⬝ᵥ (X *ᵥ z) = -((X *ᵥ h) ⬝ᵥ z) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX, Matrix.neg_mulVec, neg_dotProduct]

theorem toLin₂_eq_zero_iff {X : Matrix n n K} (hX : Xᵀ = -X) (h : n → K) :
    Matrix.toLinearMap₂' K (S₁ := K) (S₂ := K) X h = 0 ↔ X *ᵥ h = 0 := by
  constructor
  · intro H
    funext v
    have h2 : (X *ᵥ h) ⬝ᵥ Pi.single v 1 = 0 := by
      have := LinearMap.congr_fun H (Pi.single v 1)
      rw [Matrix.toLinearMap₂'_apply', dot_alt hX] at this
      simpa using this
    simpa using h2
  · intro H
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLinearMap₂'_apply', dot_alt hX, H, zero_dotProduct, neg_zero, LinearMap.zero_apply]

variable [CharZero K]

/-- **second-order vanishing** for one direction: on `ker M₀`, `hᵀ X Gi X l = 0` (and `hᵀ X l = 0`) -/
theorem sec_self (M₀ X Gi : Matrix n n K) (hM₀ : M₀ᵀ = -M₀) (hX : Xᵀ = -X) (hGi : M₀ * Gi * M₀ = M₀)
    (hrange : ∀ φ : n → K, (∀ v, M₀ *ᵥ v = 0 → φ ⬝ᵥ v = 0) → ∃ w, M₀ *ᵥ w = φ)
    (hmax : ∀ s : K, (M₀ + s • X).rank ≤ M₀.rank) {h l : n → K} (hh : M₀ *ᵥ h = 0) (hl : M₀ *ᵥ l = 0) :
    h ⬝ᵥ (X *ᵥ l) = 0 ∧ h ⬝ᵥ ((X * Gi * X) *ᵥ l) = 0 := by
  set A0 := Matrix.toLinearMap₂' K (S₁ := K) (S₂ := K) M₀
  set A1 := Matrix.toLinearMap₂' K (S₁ := K) (S₂ := K) X
  have h0 : ∀ u, A0 u u = 0 := fun u => by rw [Matrix.toLinearMap₂'_apply']; exact dot_alt_self hM₀ u
  have h1 : ∀ u, A1 u u = 0 := fun u => by rw [Matrix.toLinearMap₂'_apply']; exact dot_alt_self hX u
  have hm : ∀ s : K, finrank K (LinearMap.range (A0 + s • A1)) ≤ finrank K (LinearMap.range A0) := by
    intro s
    have e : A0 + s • A1 = Matrix.toLinearMap₂' K (S₁ := K) (S₂ := K) (M₀ + s • X) := by
      rw [map_add, map_smul]
    rw [e, finrank_range_toLinearMap₂', finrank_range_toLinearMap₂']
    exact hmax s
  have hh' : A0 h = 0 := (toLin₂_eq_zero_iff hM₀ h).2 hh
  have hl' : A0 l = 0 := (toLin₂_eq_zero_iff hM₀ l).2 hl
  have first : ∀ {a b : n → K}, M₀ *ᵥ a = 0 → M₀ *ᵥ b = 0 → a ⬝ᵥ (X *ᵥ b) = 0 := fun ha hb => by
    have := (core_pencil h0 h1 hm ((toLin₂_eq_zero_iff hM₀ _).2 ha) ((toLin₂_eq_zero_iff hM₀ _).2 hb)).1
    rwa [Matrix.toLinearMap₂'_apply'] at this
  refine ⟨first hh hl, ?_⟩
  -- responses
  have resp : ∀ a, M₀ *ᵥ a = 0 → ∃ w, M₀ *ᵥ w = X *ᵥ a := fun a ha =>
    hrange _ fun v hv => by rw [← neg_neg ((X *ᵥ a) ⬝ᵥ v), ← dot_alt hX a v, first ha hv, neg_zero]
  obtain ⟨w, hw⟩ := resp h hh
  obtain ⟨w', hw'⟩ := resp l hl
  have hA0 : ∀ a : n → K, A0 w a = A1 h a := fun a => by
    rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', dot_alt hM₀, dot_alt hX, hw]
  have hA0' : ∀ a : n → K, A0 w' a = A1 l a := fun a => by
    rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', dot_alt hM₀, dot_alt hX, hw']
  have h2 := (core_pencil h0 h1 hm hh' hl').2 w w' (LinearMap.ext hA0) (LinearMap.ext hA0')
  rw [Matrix.toLinearMap₂'_apply'] at h2
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hw', dot_alt hX, ← hw, ← dot_alt hM₀ w,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hGi]
  exact h2

/-- **alternation in the directions** of the form `hᵀ X Gi Y l` on `ker M₀` -/
theorem sec_antisymm (M₀ X Y Gi : Matrix n n K) (hM₀ : M₀ᵀ = -M₀) (hX : Xᵀ = -X) (hY : Yᵀ = -Y)
    (hGi : M₀ * Gi * M₀ = M₀)
    (hrange : ∀ φ : n → K, (∀ v, M₀ *ᵥ v = 0 → φ ⬝ᵥ v = 0) → ∃ w, M₀ *ᵥ w = φ)
    (hmX : ∀ s : K, (M₀ + s • X).rank ≤ M₀.rank) (hmY : ∀ s : K, (M₀ + s • Y).rank ≤ M₀.rank)
    (hmXY : ∀ s : K, (M₀ + s • (X + Y)).rank ≤ M₀.rank) {h l : n → K} (hh : M₀ *ᵥ h = 0)
    (hl : M₀ *ᵥ l = 0) :
    h ⬝ᵥ ((X * Gi * Y) *ᵥ l) = -(h ⬝ᵥ ((Y * Gi * X) *ᵥ l)) := by
  have hXY : (X + Y)ᵀ = -(X + Y) := by rw [Matrix.transpose_add, hX, hY, neg_add]
  have e1 := (sec_self M₀ X Gi hM₀ hX hGi hrange hmX hh hl).2
  have e2 := (sec_self M₀ Y Gi hM₀ hY hGi hrange hmY hh hl).2
  have e3 := (sec_self M₀ (X + Y) Gi hM₀ hXY hGi hrange hmXY hh hl).2
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_mulVec, dotProduct_add] at e3
  linear_combination e3 - e1 - e2

end alt

/-! ### the auxiliary operators `P_j`, `Q_j` -/

section aux

variable {R : Type*} [CommRing R] {N : ℕ}

theorem secP_apply' (j : Fin N) (ε ε' : Aux N) :
    (secP j : Matrix (Aux N) (Aux N) R) ε ε' = if ε j = 0 ∧ ε' = Function.update ε j 1 then 1 else 0 := by
  simp only [secP]
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h1, h⟩
    refine ⟨h0, funext fun i => ?_⟩
    by_cases hi : i = j
    · subst hi; simp [h1]
    · rw [Function.update_of_ne hi]; exact (h i hi).symm
  · rintro ⟨h0, rfl⟩
    exact ⟨h0, by simp, fun i hi => by rw [Function.update_of_ne hi]⟩

theorem secQ_apply' (j : Fin N) (ε ε' : Aux N) :
    (secQ j : Matrix (Aux N) (Aux N) R) ε ε' = if ε j = 1 ∧ ε' = Function.update ε j 0 then 1 else 0 := by
  simp only [secQ, transpose_apply, secP]
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h1, h⟩
    refine ⟨h1, funext fun i => ?_⟩
    by_cases hi : i = j
    · subst hi; simp [h0]
    · rw [Function.update_of_ne hi]; exact h i hi
  · rintro ⟨h1, rfl⟩
    exact ⟨by simp, h1, fun i hi => by rw [Function.update_of_ne hi]⟩

/-- `Xa j a`: `P_j` for `a = 0`, `Q_j` for `a = 1` -/
def auxOp (x : Fin N × Fin 2) : Matrix (Aux N) (Aux N) R :=
  if x.2 = 0 then secP x.1 else secQ x.1

/-- `(Xa (j,a) * Y) ε ε'' = [ε j = a] Y (ε[j ↦ 1 − a]) ε''` -/
theorem auxOp_mul (x : Fin N × Fin 2) (Y : Matrix (Aux N) (Aux N) R) (ε ε'' : Aux N) :
    ((auxOp x : Matrix (Aux N) (Aux N) R) * Y) ε ε'' = if ε x.1 = x.2 then Y (Function.update ε x.1 (1 - x.2)) ε'' else 0 := by
  obtain ⟨j, a⟩ := x
  fin_cases a
  · simp only [auxOp, Fin.zero_eta, Fin.isValue, ↓reduceIte, Matrix.mul_apply, secP_apply', ite_mul,
      one_mul, zero_mul, sub_zero]
    by_cases h : ε j = 0
    · simp [h]
    · simp [h]
  · simp only [auxOp, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.mul_apply, secQ_apply',
      ite_mul, one_mul, zero_mul, sub_self]
    by_cases h : ε j = 1
    · simp [h]
    · simp [h]

theorem auxOp_apply (x : Fin N × Fin 2) (ε ε'' : Aux N) :
    (auxOp x : Matrix (Aux N) (Aux N) R) ε ε'' =
      if ε x.1 = x.2 ∧ ε'' = Function.update ε x.1 (1 - x.2) then 1 else 0 := by
  have := auxOp_mul (R := R) x 1 ε ε''
  rw [Matrix.mul_one] at this
  rw [this, Matrix.one_apply]
  by_cases h : ε x.1 = x.2
  · simp only [h, true_and, if_true]
    by_cases h' : ε'' = Function.update ε x.1 (1 - x.2)
    · simp [h']
    · simp only [h', if_false]; rw [if_neg (Ne.symm h')]
  · simp [h]

/-- the commutator of two auxiliary operators -/
theorem auxOp_mul_auxOp (x y : Fin N × Fin 2) (ε ε'' : Aux N) :
    ((auxOp x : Matrix (Aux N) (Aux N) R) * (auxOp y : Matrix (Aux N) (Aux N) R)) ε ε'' =
      if ε x.1 = x.2 ∧ Function.update ε x.1 (1 - x.2) y.1 = y.2 ∧
        ε'' = Function.update (Function.update ε x.1 (1 - x.2)) y.1 (1 - y.2) then 1 else 0 := by
  rw [auxOp_mul, auxOp_apply]
  by_cases h : ε x.1 = x.2 <;> simp [h]

theorem one_sub_one_sub (a : Fin 2) : (1 : Fin 2) - (1 - a) = a := by fin_cases a <;> rfl

theorem fin2_cases (t a : Fin 2) : t = a ∨ t = 1 - a := by fin_cases t <;> fin_cases a <;> simp

theorem auxOp_comm (x y : Fin N × Fin 2) :
    (auxOp x * auxOp y - auxOp y * auxOp x : Matrix (Aux N) (Aux N) R) =
      if x.1 = y.1 ∧ x.2 ≠ y.2 then
        Matrix.diagonal fun ε => (if ε x.1 = x.2 then 1 else 0) - (if ε x.1 = y.2 then 1 else 0)
      else 0 := by
  obtain ⟨j, a⟩ := x
  obtain ⟨j', b⟩ := y
  by_cases hxy : j = j' ∧ a ≠ b
  · rw [if_pos hxy]
    obtain ⟨rfl, hab⟩ := hxy
    have hb : b = 1 - a := by
      rcases fin2_cases b a with h | h
      · exact absurd h.symm hab
      · exact h
    subst hb
    refine Matrix.ext fun ε ε'' => ?_
    rw [Matrix.sub_apply, auxOp_mul_auxOp, auxOp_mul_auxOp, Matrix.diagonal_apply]
    simp only [Function.update_self, Function.update_idem, one_sub_one_sub, true_and]
    rcases fin2_cases (ε j) a with h | h
    · have hu : Function.update ε j a = ε := Function.update_eq_self_iff.2 h.symm
      have h' : ¬ ε j = 1 - a := by rw [h]; exact hab
      rw [hu]
      by_cases h3 : ε'' = ε
      · subst h3; simp [h, h']
      · simp [h, h', h3, Ne.symm h3, hab, Ne.symm hab]
    · have hu : Function.update ε j (1 - a) = ε := Function.update_eq_self_iff.2 h.symm
      have h' : ¬ ε j = a := by rw [h]; exact fun e => hab e.symm
      rw [hu]
      by_cases h3 : ε'' = ε
      · subst h3; simp [h, h']
      · simp [h, h', h3, Ne.symm h3, hab, Ne.symm hab]
  · rw [if_neg hxy]
    by_cases hj : j = j'
    · have hab : a = b := by by_contra h; exact hxy ⟨hj, h⟩
      subst hj; subst hab
      exact sub_self _
    · refine Matrix.ext fun ε ε'' => ?_
      rw [Matrix.sub_apply, auxOp_mul_auxOp, auxOp_mul_auxOp, Matrix.zero_apply]
      simp only [Function.update_of_ne (Ne.symm hj), Function.update_of_ne hj, Function.update_comm hj]
      rw [sub_eq_zero]
      congr 1
      exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩

end aux

/-! ### block diagonal matrices on `κ × Aux` -/

section blockdiag

variable {κ o : Type*} [Fintype κ] [DecidableEq κ] [Fintype o] [DecidableEq o]

theorem blockDiagonal_mulVec_apply (B : o → Matrix κ κ K) (v : κ × o → K) (i : κ) (e : o) :
    (Matrix.blockDiagonal B *ᵥ v) (i, e) = (B e *ᵥ fun i' => v (i', e)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_mul,
    zero_mul]
  rw [Finset.sum_comm]
  simp

theorem rank_blockDiagonal (B : o → Matrix κ κ K) :
    (Matrix.blockDiagonal B).rank = ∑ e, (B e).rank := by
  classical
  have hker : ∀ v : κ × o → K, Matrix.blockDiagonal B *ᵥ v = 0 ↔ ∀ e, B e *ᵥ (fun i => v (i, e)) = 0 := by
    intro v
    constructor
    · intro h e; funext i; rw [← blockDiagonal_mulVec_apply]; exact congrFun h (i, e)
    · intro h; funext ⟨i, e⟩; rw [blockDiagonal_mulVec_apply, h e]; rfl
  let f : LinearMap.ker (Matrix.blockDiagonal B).mulVecLin →ₗ[K] ((e : o) → LinearMap.ker (B e).mulVecLin) :=
    { toFun := fun v e => ⟨fun i => v.1 (i, e), by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        exact (hker v.1).1 (LinearMap.mem_ker.1 v.2) e⟩
      map_add' := fun v w => rfl
      map_smul' := fun t v => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro v w h
      apply Subtype.ext; funext ⟨i, e⟩
      exact congrArg (fun z => (z e : κ → K) i) h
    · intro y
      refine ⟨⟨fun p => (y p.2 : κ → K) p.1, ?_⟩, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact (hker _).2 fun e => LinearMap.mem_ker.1 (y e).2
  have e1 := LinearEquiv.finrank_eq (LinearEquiv.ofBijective f hf)
  rw [Module.finrank_pi_fintype] at e1
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.blockDiagonal B).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at h1
  have h2 : ∀ e, (B e).rank + finrank K (LinearMap.ker (B e).mulVecLin) = Fintype.card κ := fun e => by
    have := LinearMap.finrank_range_add_finrank_ker (B e).mulVecLin
    rwa [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at this
  have h3 : ∑ e, ((B e).rank + finrank K (LinearMap.ker (B e).mulVecLin)) = Fintype.card κ * Fintype.card o := by
    rw [Finset.sum_congr rfl fun e _ => h2 e, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [Finset.sum_add_distrib] at h3
  omega

end blockdiag

end Claim4
