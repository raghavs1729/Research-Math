import P.QA.Minors2

/-!
# QA/Minors3 — the two-level order count (BLUEPRINT-QUARTER Q9 step 2; quarter/unitary.md, the unitary test)

**Statement** (`X_pow_dvd_det_two_level`). Let `M = J + s S + O(s²)` be a `κ × κ` matrix over `L⟦s⟧` with
`rank J ≤ a` and `rank S ≤ b`. Then `s^{2κ − 2a − b}` divides `det M`. Applied to `s · (s⁻¹ J + S + O(s))` with
`a = 2`, `b = 2k`, `κ = 2k + 4`: every minor of order `2k + 4` of the contraction is bounded ("a nonzero term
uses at most 2 columns from `s⁻¹ J` and at most `2k` from `S`").

Proof: a constant basis adapted to `ker J ⊇ ker J ∩ ker S`; the columns in `ker J` are divisible by `s`, those in
`ker J ∩ ker S` by `s²`.
-/

open Matrix PowerSeries Module

noncomputable section

namespace QA

variable {L : Type*} [Field L]

/-- a basis adapted to a subspace, in any finite-dimensional space -/
theorem exists_adapted_gen {E : Type*} [AddCommGroup E] [Module L E] [FiniteDimensional L E]
    (K₀ : Submodule L E) :
    ∃ (c : ℕ) (b : Basis (Fin (finrank L K₀) ⊕ Fin c) L E), ∀ j, b (Sum.inl j) ∈ K₀ := by
  obtain ⟨C, hC⟩ := K₀.exists_isCompl
  let b₁ := Module.finBasis L K₀
  let b₂ := Module.finBasis L C
  let b := (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl K₀ C hC)
  refine ⟨finrank L C, b, fun j => ?_⟩
  simp only [b, Basis.map_apply, Basis.prod_apply, Sum.elim_inl, Function.comp_apply]
  simp [Submodule.coe_prodEquivOfIsCompl']

/-- a basis of `L^κ` adapted to two nested subspaces `V₂ ≤ V₁` -/
theorem exists_adapted_nested (κ : ℕ) {V₁ V₂ : Submodule L (Fin κ → L)} (h : V₂ ≤ V₁) :
    ∃ (Q : Matrix (Fin κ) (Fin κ) L) (S₁ S₂ : Finset (Fin κ)), IsUnit Q.det ∧ S₂ ⊆ S₁ ∧
      S₁.card = finrank L V₁ ∧ S₂.card = finrank L V₂ ∧
      (∀ j ∈ S₁, (fun i => Q i j) ∈ V₁) ∧ (∀ j ∈ S₂, (fun i => Q i j) ∈ V₂) := by
  classical
  -- inside `V₁`
  set K : Submodule L V₁ := V₂.comap V₁.subtype
  have hK : finrank L K = finrank L V₂ := (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  obtain ⟨c₁, b₁, hb₁⟩ := exists_adapted_gen K
  obtain ⟨C, hC⟩ := V₁.exists_isCompl
  let bC := Module.finBasis L C
  let bb := (b₁.prod bC).map (Submodule.prodEquivOfIsCompl V₁ C hC)
  have hbV₁ : ∀ i, bb (Sum.inl i) ∈ V₁ := fun i => by
    simp only [bb, Basis.map_apply, Basis.prod_apply, Sum.elim_inl, Function.comp_apply]
    simp [Submodule.coe_prodEquivOfIsCompl']
  have hbV₂ : ∀ k, bb (Sum.inl (Sum.inl k)) ∈ V₂ := fun k => by
    have := hb₁ k
    simp only [bb, Basis.map_apply, Basis.prod_apply, Sum.elim_inl, Function.comp_apply]
    simpa [Submodule.coe_prodEquivOfIsCompl', K] using this
  let ι := (Fin (finrank L K) ⊕ Fin c₁) ⊕ Fin (finrank L C)
  have hcard : Fintype.card ι = κ := by
    have := (Module.finrank_eq_card_basis bb).symm
    simp only [ι, Fintype.card_sum, Fintype.card_fin] at this ⊢
    simpa using this
  let e : Fin κ ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let Q : Matrix (Fin κ) (Fin κ) L := Matrix.of fun i j => bb (e j) i
  have hcard₁ : Fintype.card (Fin (finrank L K) ⊕ Fin c₁) = finrank L V₁ := by
    have := (Module.finrank_eq_card_basis b₁).symm
    simpa using this
  let ι₁ : (Fin (finrank L K) ⊕ Fin c₁) ↪ Fin κ := (Function.Embedding.inl).trans e.symm.toEmbedding
  let ι₂ : Fin (finrank L K) ↪ Fin κ := (Function.Embedding.inl).trans ι₁
  refine ⟨Q, Finset.univ.map ι₁, Finset.univ.map ι₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hli : LinearIndependent L fun j : Fin κ => Qᵀ j := by
      have : (fun j : Fin κ => Qᵀ j) = bb ∘ e := by
        funext j; ext i; simp [Q]
      rw [this]
      exact bb.linearIndependent.comp e e.injective
    have := (Matrix.linearIndependent_row_iff_isUnit (A := Qᵀ)).mp hli
    rwa [Matrix.isUnit_iff_isUnit_det, det_transpose] at this
  · intro j hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨Sum.inl k, Finset.mem_univ _, rfl⟩
  · rw [Finset.card_map, Finset.card_univ, hcard₁]
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hK]
  · intro j hj
    obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hj
    have hek : e j = Sum.inl k := by rw [← hk]; simp [ι₁]
    have : (fun i => Q i j) = bb (Sum.inl k) := by funext i; simp only [Q, Matrix.of_apply, hek]
    rw [this]; exact hbV₁ k
  · intro j hj
    obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hj
    have hek : e j = Sum.inl (Sum.inl k) := by rw [← hk]; simp [ι₂, ι₁]
    have : (fun i => Q i j) = bb (Sum.inl (Sum.inl k)) := by funext i; simp only [Q, Matrix.of_apply, hek]
    rw [this]; exact hbV₂ k

theorem coeff_mul_const_entry {κ : ℕ} (M : Matrix (Fin κ) (Fin κ) L⟦X⟧) (Q : Matrix (Fin κ) (Fin κ) L) (m : ℕ)
    (i j : Fin κ) : coeff m ((M * Q.map (C (R := L))) i j) = (M.map (coeff m) *ᵥ fun k => Q k j) i := by
  simp only [Matrix.mul_apply, map_sum, Matrix.map_apply, coeff_mul_C, mulVec, dotProduct]

/-- **the two-level order count** -/
theorem X_pow_dvd_det_two_level {κ a b : ℕ} (M : Matrix (Fin κ) (Fin κ) L⟦X⟧)
    (hJ : (M.map (coeff 0)).rank ≤ a) (hS : (M.map (coeff 1)).rank ≤ b) :
    (X : L⟦X⟧) ^ (2 * κ - 2 * a - b) ∣ M.det := by
  classical
  set J := M.map (coeff 0)
  set S := M.map (coeff 1)
  set V₁ := LinearMap.ker J.mulVecLin
  set V₂ := V₁ ⊓ LinearMap.ker S.mulVecLin
  have hd₁ : κ ≤ finrank L V₁ + a := by
    have h : finrank L (LinearMap.range J.mulVecLin) + finrank L V₁ = finrank L (Fin κ → L) :=
      LinearMap.finrank_range_add_finrank_ker _
    rw [finrank_range_mulVecLin, finrank_fin_fun] at h
    omega
  have hd₂ : finrank L V₁ ≤ finrank L V₂ + b := by
    have h1 : finrank L ↥(V₁ ⊔ LinearMap.ker S.mulVecLin) + finrank L V₂ =
        finrank L V₁ + finrank L (LinearMap.ker S.mulVecLin) :=
      Submodule.finrank_sup_add_finrank_inf_eq V₁ (LinearMap.ker S.mulVecLin)
    have h2 := Submodule.finrank_le (V₁ ⊔ LinearMap.ker S.mulVecLin)
    have h3 : finrank L (LinearMap.range S.mulVecLin) + finrank L (LinearMap.ker S.mulVecLin) =
        finrank L (Fin κ → L) := LinearMap.finrank_range_add_finrank_ker _
    rw [finrank_range_mulVecLin, finrank_fin_fun] at h3
    rw [finrank_fin_fun] at h2
    omega
  obtain ⟨Q, S₁, S₂, hQ, h21, hc₁, hc₂, hcol₁, hcol₂⟩ := exists_adapted_nested κ (inf_le_left : V₂ ≤ V₁)
  set e : Fin κ → ℕ := fun j => (if j ∈ S₁ then 1 else 0) + (if j ∈ S₂ then 1 else 0)
  set QX := Q.map (C (R := L))
  have hdiv : ∀ i j, (X : L⟦X⟧) ^ e j ∣ (M * QX) i j := by
    intro i j
    rw [X_pow_dvd_iff]
    intro m hm
    rw [coeff_mul_const_entry]
    rcases m with _ | _ | m
    · have hj : j ∈ S₁ := by
        by_contra hj
        have : j ∉ S₂ := fun h => hj (h21 h)
        simp [e, hj, this] at hm
      have := hcol₁ j hj
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
      exact congrFun this i
    · have hj : j ∈ S₂ := by
        by_contra hj
        by_cases h1 : j ∈ S₁ <;> simp [e, hj, h1] at hm
      have := (Submodule.mem_inf.mp (hcol₂ j hj)).2
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
      exact congrFun this i
    · exfalso
      by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp [e, h1, h2] at hm <;> omega
  set M'' : Matrix (Fin κ) (Fin κ) L⟦X⟧ := Matrix.of fun i j => Classical.choose (hdiv i j)
  have hM : M * QX = M'' * diagonal fun j => X ^ e j := by
    refine Matrix.ext fun i j => ?_
    rw [mul_diagonal]
    simp only [M'', of_apply]
    exact (Classical.choose_spec (hdiv i j)).trans (mul_comm _ _)
  have hsum : ∑ j, e j = S₁.card + S₂.card := by
    simp only [e, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    congr 1 <;> congr 1 <;> ext j <;> simp
  have hdet : M.det * QX.det = M''.det * X ^ (S₁.card + S₂.card) := by
    rw [← det_mul, hM, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum, hsum]
  have h1 : (X : L⟦X⟧) ^ (S₁.card + S₂.card) ∣ M.det * QX.det := by rw [hdet]; exact dvd_mul_left _ _
  have h2 := (isUnit_det_mapC hQ).dvd_mul_right.mp h1
  have hc₂' : S₂.card = finrank L V₂ := hc₂
  have hc₁' : S₁.card = finrank L V₁ := hc₁
  exact (pow_dvd_pow _ (by omega)).trans h2

/-- coefficients below the two-level order vanish -/
theorem coeff_det_eq_zero {κ a b n : ℕ} (M : Matrix (Fin κ) (Fin κ) L⟦X⟧)
    (hJ : (M.map (coeff 0)).rank ≤ a) (hS : (M.map (coeff 1)).rank ≤ b) (hn : n < 2 * κ - 2 * a - b) :
    coeff n M.det = 0 :=
  X_pow_dvd_iff.mp (X_pow_dvd_det_two_level M hJ hS) n hn

/-- **Q9 steps 2 and 4** (BLUEPRINT-QUARTER): for `κ = 2k + 4`, `M = s · (s⁻¹J + S + O(s))` with `rank S ≤ 2k`:
if `rank J ≤ 2` then `s^κ ∣ det M` (the minor of `s⁻¹J + S + O(s)` is bounded), and if `rank J ≤ 1` (singular
`J`-contraction) then its constant term, the coefficient of `s^κ` in `det M`, vanishes. -/
theorem quarter_minor_bounded {k : ℕ} (M : Matrix (Fin (2 * k + 4)) (Fin (2 * k + 4)) L⟦X⟧)
    (hS : (M.map (coeff 1)).rank ≤ 2 * k) :
    ((M.map (coeff 0)).rank ≤ 2 → (X : L⟦X⟧) ^ (2 * k + 4) ∣ M.det) ∧
    ((M.map (coeff 0)).rank ≤ 1 → coeff (2 * k + 4) M.det = 0) := by
  refine ⟨fun hJ => ?_, fun hJ => coeff_det_eq_zero M hJ hS (by omega)⟩
  have := X_pow_dvd_det_two_level M hJ hS
  rwa [show 2 * (2 * k + 4) - 2 * 2 - 2 * k = 2 * k + 4 by omega] at this

end QA
