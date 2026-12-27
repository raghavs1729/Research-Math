import P.QA.Minors

/-!
# QA/Minors2 — `lem:w3-minors`, second claim (w3second.tex l.241–256)

**Statement** (`minors_sym`). Let `Γ` be a symmetric `n × n` matrix over `L⟦s⟧` with constant term `Γ₀` of
rank `≤ ρ`, whose first-order term `Γ₁` vanishes on `ker Γ₀ × ker Γ₀`. Then for all constant `n × κ`
matrices `R, C` (for selection matrices, `Rᵀ Γ C` is a minor of order `κ`), `s^{2(κ−ρ)}` divides
`det (Rᵀ Γ C)`.

The source factors `Γ = 𝒰ᵀ diag(Γ_NN, Σ) 𝒰` and uses Cauchy–Binet. Here: in a constant basis adapted to
`ker Γ₀`, `Γ = Δ Γ'' Δ` with `Δ = diag(s on ker Γ₀, 1 elsewhere)`; then `Rᵀ Γ C = Yᵀ Γ'' Z` where the
constant terms of `Y, Z` have rank `≤ ρ`, and each of `Y, Z` gives a factor `s^{κ−ρ}` (`X_pow_dvd_det_bilin`).
-/

open Matrix PowerSeries Module

noncomputable section

namespace QA

variable {L : Type*} [Field L]

/-- a constant invertible matrix whose columns indexed by `S` lie in `K₀`, with `|S| = dim K₀` -/
theorem exists_adapted_matrix (κ : ℕ) (K₀ : Submodule L (Fin κ → L)) :
    ∃ (Q : Matrix (Fin κ) (Fin κ) L) (S : Finset (Fin κ)), IsUnit Q.det ∧ S.card = finrank L K₀ ∧
      ∀ j ∈ S, (fun i => Q i j) ∈ K₀ := by
  classical
  obtain ⟨c, b, hb⟩ := exists_adapted κ K₀
  have hcard : Fintype.card (Fin (finrank L K₀) ⊕ Fin c) = κ := by
    have := (Module.finrank_eq_card_basis b).symm
    simpa using this
  let e : Fin κ ≃ (Fin (finrank L K₀) ⊕ Fin c) := (Fintype.equivFinOfCardEq hcard).symm
  let Q : Matrix (Fin κ) (Fin κ) L := Matrix.of fun i j => b (e j) i
  refine ⟨Q, Finset.univ.filter fun j => (e j).isLeft, ?_, ?_, ?_⟩
  · have hli : LinearIndependent L fun j : Fin κ => Qᵀ j := by
      have : (fun j : Fin κ => Qᵀ j) = b ∘ e := by
        funext j; ext i; simp [Q]
      rw [this]
      exact b.linearIndependent.comp e e.injective
    have := (Matrix.linearIndependent_row_iff_isUnit (A := Qᵀ)).mp hli
    rwa [Matrix.isUnit_iff_isUnit_det, det_transpose] at this
  · have : (Finset.univ.filter fun j => (e j).isLeft) =
        (Finset.univ.filter fun j : Fin (finrank L K₀) ⊕ Fin c => j.isLeft).map e.symm.toEmbedding := by
      ext j; simp
    rw [this, Finset.card_map]
    have h2 : (Finset.univ.filter fun j : Fin (finrank L K₀) ⊕ Fin c => j.isLeft) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext j; cases j <;> simp
    rw [h2, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro j hj
    have hj' : (e j).isLeft := (Finset.mem_filter.mp hj).2
    obtain ⟨k, hk⟩ : ∃ k, e j = Sum.inl k := by
      cases h : e j with
      | inl k => exact ⟨k, rfl⟩
      | inr k => rw [h] at hj'; simp at hj'
    have : (fun i => Q i j) = b (Sum.inl k) := by funext i; simp [Q, hk]
    rw [this]; exact hb k

/-- columns indexed by `S` with zero constant term factor through `diag(s on S, 1 elsewhere)` -/
theorem eq_mul_diagonal_X {m κ : ℕ} (Y : Matrix (Fin m) (Fin κ) L⟦X⟧) (S : Finset (Fin κ))
    (h : ∀ i, ∀ j ∈ S, constantCoeff (Y i j) = 0) :
    ∃ Y' : Matrix (Fin m) (Fin κ) L⟦X⟧, Y = Y' * diagonal (fun j => if j ∈ S then X else 1) := by
  classical
  have hd : ∀ i j, j ∈ S → (X : L⟦X⟧) ∣ Y i j := fun i j hj => X_dvd_iff.mpr (h i j hj)
  refine ⟨Matrix.of fun i j => if hj : j ∈ S then Classical.choose (hd i j hj) else Y i j, ?_⟩
  refine Matrix.ext fun i j => ?_
  rw [mul_diagonal]
  simp only [of_apply]
  split_ifs with hj
  · rw [mul_comm]; exact Classical.choose_spec (hd i j hj)
  · rw [mul_one]

theorem det_diag_X {κ : ℕ} (S : Finset (Fin κ)) :
    (diagonal (fun j => if j ∈ S then (X : L⟦X⟧) else 1)).det = X ^ S.card := by
  classical
  rw [det_diagonal, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- a matrix whose constant term has rank `≤ ρ` loses `κ − ρ` factors `s` after a constant change of basis -/
theorem exists_factor {m κ ρ : ℕ} (Y : Matrix (Fin m) (Fin κ) L⟦X⟧)
    (hρ : (Y.map (constantCoeff (R := L))).rank ≤ ρ) :
    ∃ (Q : Matrix (Fin κ) (Fin κ) L) (Y' : Matrix (Fin m) (Fin κ) L⟦X⟧) (S : Finset (Fin κ)),
      IsUnit Q.det ∧ κ - ρ ≤ S.card ∧
      Y * Q.map (C (R := L)) = Y' * diagonal (fun j => if j ∈ S then X else 1) := by
  classical
  set Y₀ := Y.map (constantCoeff (R := L))
  set K₀ := LinearMap.ker Y₀.mulVecLin
  have hd : κ - ρ ≤ finrank L K₀ := by
    have h : finrank L (LinearMap.range Y₀.mulVecLin) + finrank L K₀ = finrank L (Fin κ → L) :=
      LinearMap.finrank_range_add_finrank_ker _
    rw [finrank_range_mulVecLin, finrank_fin_fun] at h
    omega
  obtain ⟨Q, S, hQ, hS, hcol⟩ := exists_adapted_matrix κ K₀
  obtain ⟨Y', hY'⟩ := eq_mul_diagonal_X (Y * Q.map (C (R := L))) S (fun i j hj => by
    have hker : Y₀ *ᵥ (fun i => Q i j) = 0 := hcol j hj
    have := congrFun hker i
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply, constantCoeff_C]
    simpa [mulVec, dotProduct, Y₀] using this)
  exact ⟨Q, Y', S, hQ, hS ▸ hd, hY'⟩

theorem isUnit_det_mapC {κ : ℕ} {Q : Matrix (Fin κ) (Fin κ) L} (hQ : IsUnit Q.det) :
    IsUnit (Q.map (C (R := L))).det := by
  have h := hQ.map (C (R := L)); rwa [RingHom.map_det] at h

/-- **the two-sided bound**: `Yᵀ G Z` with constant terms of `Y, Z` of rank `≤ ρ` -/
theorem X_pow_dvd_det_bilin {n κ ρ : ℕ} (G : Matrix (Fin n) (Fin n) L⟦X⟧)
    (Y Z : Matrix (Fin n) (Fin κ) L⟦X⟧)
    (hY : (Y.map (constantCoeff (R := L))).rank ≤ ρ) (hZ : (Z.map (constantCoeff (R := L))).rank ≤ ρ) :
    (X : L⟦X⟧) ^ (2 * (κ - ρ)) ∣ (Yᵀ * G * Z).det := by
  obtain ⟨Q₁, Y', S₁, hQ₁, hS₁, h₁⟩ := exists_factor Y hY
  obtain ⟨Q₂, Z', S₂, hQ₂, hS₂, h₂⟩ := exists_factor Z hZ
  have e1 : ((Y * Q₁.map (C (R := L)))ᵀ * G * (Z * Q₂.map (C (R := L)))).det =
      (Q₁.map (C (R := L))).det * (Yᵀ * G * Z).det * (Q₂.map (C (R := L))).det := by
    rw [transpose_mul]
    have : (Q₁.map (C (R := L)))ᵀ * Yᵀ * G * (Z * Q₂.map (C (R := L))) =
        (Q₁.map (C (R := L)))ᵀ * (Yᵀ * G * Z) * Q₂.map (C (R := L)) := by simp only [Matrix.mul_assoc]
    rw [this, det_mul, det_mul, det_transpose]
  have e2 : ((Y * Q₁.map (C (R := L)))ᵀ * G * (Z * Q₂.map (C (R := L)))).det =
      X ^ (S₁.card + S₂.card) * (Y'ᵀ * G * Z').det := by
    rw [h₁, h₂, transpose_mul]
    have : (diagonal (fun j => if j ∈ S₁ then (X : L⟦X⟧) else 1))ᵀ * Y'ᵀ * G *
        (Z' * diagonal (fun j => if j ∈ S₂ then X else 1)) =
        (diagonal (fun j => if j ∈ S₁ then (X : L⟦X⟧) else 1))ᵀ * (Y'ᵀ * G * Z') *
          diagonal (fun j => if j ∈ S₂ then X else 1) := by simp only [Matrix.mul_assoc]
    rw [this, det_mul, det_mul, det_transpose, det_diag_X, det_diag_X]; ring
  have hdvd : (X : L⟦X⟧) ^ (S₁.card + S₂.card) ∣
      (Q₁.map (C (R := L))).det * ((Yᵀ * G * Z).det * (Q₂.map (C (R := L))).det) := by
    rw [← mul_assoc, ← e1, e2]; exact dvd_mul_right _ _
  have h3 := ((isUnit_det_mapC hQ₁).dvd_mul_left).mp hdvd
  have h4 := ((isUnit_det_mapC hQ₂).dvd_mul_right).mp h3
  exact (pow_dvd_pow _ (by omega)).trans h4

/-- entries of `Pᵀ Γ P` for constant `P` -/
theorem coeff_congr_entry {n : ℕ} (Γ : Matrix (Fin n) (Fin n) L⟦X⟧) (P : Matrix (Fin n) (Fin n) L)
    (m : ℕ) (i j : Fin n) :
    coeff m (((P.map (C (R := L)))ᵀ * Γ * P.map (C (R := L))) i j) =
      (fun k => P k i) ⬝ᵥ (Γ.map (coeff m) *ᵥ fun l => P l j) := by
  simp only [Matrix.mul_apply, transpose_apply, Matrix.map_apply, map_sum, coeff_mul_C, coeff_C_mul,
    dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- **`lem:w3-minors`, second claim** -/
theorem minors_sym {n κ ρ : ℕ} (Γ : Matrix (Fin n) (Fin n) L⟦X⟧) (hsym : Γᵀ = Γ)
    (hρ : (Γ.map (constantCoeff (R := L))).rank ≤ ρ)
    (h1 : ∀ u v, Γ.map (constantCoeff (R := L)) *ᵥ u = 0 → Γ.map (constantCoeff (R := L)) *ᵥ v = 0 →
      u ⬝ᵥ (Γ.map (coeff 1) *ᵥ v) = 0)
    (R C' : Matrix (Fin n) (Fin κ) L) :
    (X : L⟦X⟧) ^ (2 * (κ - ρ)) ∣ ((R.map (C (R := L)))ᵀ * Γ * C'.map (C (R := L))).det := by
  classical
  set Γ₀ := Γ.map (constantCoeff (R := L))
  have hΓ₀ : Γ.map (coeff 0) = Γ₀ := by
    ext i j; simp [Γ₀]
  have hsym₀ : Γ₀ᵀ = Γ₀ := by rw [← transpose_map, hsym]
  set K₀ := LinearMap.ker Γ₀.mulVecLin
  have hrk : Γ₀.rank + finrank L K₀ = n := by
    have h : finrank L (LinearMap.range Γ₀.mulVecLin) + finrank L K₀ = finrank L (Fin n → L) :=
      LinearMap.finrank_range_add_finrank_ker _
    rwa [finrank_range_mulVecLin, finrank_fin_fun] at h
  obtain ⟨P, S, hP, hS, hcol⟩ := exists_adapted_matrix n K₀
  have hcol' : ∀ j ∈ S, Γ₀ *ᵥ (fun l => P l j) = 0 := fun j hj => hcol j hj
  set PX := P.map (C (R := L))
  set Γ' := PXᵀ * Γ * PX
  set e : Fin n → ℕ := fun i => if i ∈ S then 1 else 0
  have hdiv : ∀ i j, (X : L⟦X⟧) ^ (e i + e j) ∣ Γ' i j := by
    intro i j
    rw [X_pow_dvd_iff]
    intro m hm
    rw [coeff_congr_entry]
    rcases m with _ | _ | m
    · rw [hΓ₀]
      by_cases hj : j ∈ S
      · rw [hcol' j hj, dotProduct_zero]
      · have hi : i ∈ S := by by_contra hi; simp [e, hi, hj] at hm
        rw [dotProduct_mulVec, ← mulVec_transpose, hsym₀, hcol' i hi, zero_dotProduct]
    · have hi : i ∈ S := by by_contra hi; by_cases hj : j ∈ S <;> simp [e, hi, hj] at hm
      have hj : j ∈ S := by by_contra hj; simp [e, hi, hj] at hm
      exact h1 _ _ (hcol' i hi) (hcol' j hj)
    · exfalso; by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [e, hi, hj] at hm
  set Γ'' : Matrix (Fin n) (Fin n) L⟦X⟧ := Matrix.of fun i j => Classical.choose (hdiv i j)
  set Δ : Matrix (Fin n) (Fin n) L⟦X⟧ := diagonal fun i => X ^ e i
  have hΓ' : Γ' = Δ * Γ'' * Δ := by
    refine Matrix.ext fun i j => ?_
    rw [mul_diagonal, diagonal_mul]
    simp only [Γ'', of_apply]
    exact (Classical.choose_spec (hdiv i j)).trans (by ring)
  -- undo the change of basis
  obtain ⟨Pi, hPi⟩ : ∃ Pi : Matrix (Fin n) (Fin n) L, P * Pi = 1 :=
    ⟨P⁻¹, Matrix.mul_nonsing_inv P hP⟩
  set PiX := Pi.map (C (R := L))
  have hPX : PX * PiX = 1 := by
    simp only [PX, PiX]; rw [← Matrix.map_mul, hPi, Matrix.map_one _ (map_zero _) (map_one _)]
  have hΓ : Γ = PiXᵀ * Γ' * PiX := by
    simp only [Γ']
    have : PiXᵀ * (PXᵀ * Γ * PX) * PiX = (PX * PiX)ᵀ * Γ * (PX * PiX) := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [this, hPX, transpose_one, Matrix.one_mul, Matrix.mul_one]
  set Y := Δ * (Pi * R).map (C (R := L))
  set Z := Δ * (Pi * C').map (C (R := L))
  have hmain : (R.map (C (R := L)))ᵀ * Γ * C'.map (C (R := L)) = Yᵀ * Γ'' * Z := by
    rw [hΓ, hΓ']
    simp only [Y, Z, PiX, transpose_mul, Matrix.map_mul, Δ, diagonal_transpose, Matrix.mul_assoc]
  -- the constant terms of `Y, Z` have rank `≤ ρ`
  have hΔ₀ : Δ.map (constantCoeff (R := L)) = diagonal fun i => if i ∈ S then 0 else 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ S <;> simp [Δ, e, hi]
    · simp [Δ, hij]
  have hrank : ∀ T : Matrix (Fin n) (Fin κ) L,
      ((Δ * T.map (C (R := L))).map (constantCoeff (R := L))).rank ≤ ρ := by
    intro T
    have : (Δ * T.map (C (R := L))).map (constantCoeff (R := L)) =
        (diagonal fun i => if i ∈ S then (0 : L) else 1) * T := by
      rw [Matrix.map_mul, hΔ₀, Matrix.map_map]
      congr 1
    rw [this]
    refine (rank_mul_le_left _ _).trans ?_
    rw [rank_diagonal]
    have hc : Fintype.card {i // (if i ∈ S then (0 : L) else 1) ≠ 0} = n - S.card := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun i => (if i ∈ S then (0 : L) else 1) ≠ 0) = Sᶜ := by
        ext i; by_cases hi : i ∈ S <;> simp [hi]
      rw [this, Finset.card_compl, Fintype.card_fin]
    rw [hc]; omega
  rw [hmain]
  exact X_pow_dvd_det_bilin Γ'' Y Z (hrank _) (hrank _)

/-- **the order count of `prop:w3-bounded`** (w3second.tex l.287–297). For a symmetric `Γ` over `L⟦s⟧` with
constant term of rank `≤ ρ` (in the use `ρ = b_E ν`, minors of order `κ = b_D ν`), every minor `det (Rᵀ Γ C)` of
order `κ` is divisible by `s^{2ν}` in each of the two cases of the source: `κ ≥ ρ + 2ν` (`b_D ≥ b_E + 2`, first
claim of `lem:w3-minors`), or `κ ≥ ρ + ν` and `Γ₁` vanishes on `ker Γ₀ × ker Γ₀` (`b_D = b_E + 1`, second claim).
This compensates the pole of order `2ν` of `det(𝒜)^ν`. -/
theorem minors_order_two_nu {n κ ρ ν : ℕ} (Γ : Matrix (Fin n) (Fin n) L⟦X⟧) (hsym : Γᵀ = Γ)
    (hρ : (Γ.map (constantCoeff (R := L))).rank ≤ ρ) (R C' : Matrix (Fin n) (Fin κ) L)
    (hcase : ρ + 2 * ν ≤ κ ∨ (ρ + ν ≤ κ ∧ ∀ u v, Γ.map (constantCoeff (R := L)) *ᵥ u = 0 →
      Γ.map (constantCoeff (R := L)) *ᵥ v = 0 → u ⬝ᵥ (Γ.map (coeff 1) *ᵥ v) = 0)) :
    (X : L⟦X⟧) ^ (2 * ν) ∣ ((R.map (C (R := L)))ᵀ * Γ * C'.map (C (R := L))).det := by
  rcases hcase with h | ⟨h, h1⟩
  · have hr : (((R.map (C (R := L)))ᵀ * Γ * C'.map (C (R := L))).map (constantCoeff (R := L))).rank ≤ ρ := by
      have e : ((R.map (C (R := L)))ᵀ * Γ * C'.map (C (R := L))).map (constantCoeff (R := L)) =
          Rᵀ * Γ.map (constantCoeff (R := L)) * C' := by
        rw [Matrix.map_mul, Matrix.map_mul, transpose_map, Matrix.map_map, Matrix.map_map]
        congr 2
      rw [e]
      exact ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans hρ
    exact (pow_dvd_pow _ (by omega)).trans (X_pow_dvd_det _ hr)
  · exact (pow_dvd_pow _ (by omega)).trans (minors_sym Γ hsym hρ h1 R C')

/-- the two cases cover `b_D > b_E` -/
theorem bD_cases {bD bE ν : ℕ} (h : bE < bD) :
    bE * ν + 2 * ν ≤ bD * ν ∨ (bE * ν + ν ≤ bD * ν ∧ bD = bE + 1) := by
  rcases Nat.lt_or_ge (bE + 1) bD with h' | h'
  · left; nlinarith
  · right; have : bD = bE + 1 := by omega
    subst this; constructor <;> [nlinarith; rfl]

end QA
