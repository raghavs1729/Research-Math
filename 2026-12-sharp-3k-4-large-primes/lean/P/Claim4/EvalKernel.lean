import P.Claim4.DegreeCount

/-!
# Polynomial kernel vectors evaluate into the kernel of the limit (paper Prop. gbE, abstractly)

Setting of DegreeCount.lean: `L` over `F(T)` of rank `q` with equal left and right kernels, `𝒫` the array of its
order-`q` minors (polynomials). Suppose at a point `ξ` every entry is `(T − ξ)^e c_{I,J}` and the values `c(ξ)` are
the order-`q` minors of a matrix `L₁` over `F` of rank `q` (source: `C_ξ`, the array of Lemma leadminor for
`\tilde𝓛_1`, of rank `q` with left kernel `ker Γ(0)`). Then for every polynomial vector `Y` with `Yᵀ L = 0`,
`Y(ξ)ᵀ L₁ = 0` (`eval_kernel`).

Proof: `L = U C Uᵀ`, `𝒫_{I,J} = det U_I · m · det U_J` (ColBasis.lean); the minors of `U` have no common zero, so
comparing orders at `ξ` gives `m = (T − ξ)^e m'` with `m'(ξ) ≠ 0`, hence the minors of `L₁` are
`m'(ξ) det U(ξ)_I det U(ξ)_J`; proportional maximal minors give equal column spaces (`col_le_of_minors`), so the
column space of `L₁` is that of `U(ξ)`, and `Uᵀ Y = 0` evaluates to `U(ξ)ᵀ Y(ξ) = 0`. This replaces the
contraction argument of Lemma plucker (c).
-/

open Polynomial Matrix Module

noncomputable section

namespace Claim4

variable {F : Type*} [Field F]

local notation "Rt" => FractionRing F[X]

local notation "φ" => algebraMap F[X] (FractionRing F[X])

theorem det_updateRow_one {k : Type*} [Field k] {q : ℕ} (a : Fin q) (w : Fin q → k) :
    ((1 : Matrix (Fin q) (Fin q) k).updateRow a w).det = w a := by
  have hw : w = ∑ b, w b • (1 : Matrix (Fin q) (Fin q) k) b := by
    funext c; simp [Matrix.one_apply]
  conv_lhs => rw [hw]
  rw [det_updateRow_sum, det_one, smul_eq_mul, mul_one]

/-- **proportional maximal minors give the same column space** -/
theorem col_le_of_minors {k : Type*} [Field k] {n q : ℕ} (A B : Matrix (Fin n) (Fin q) k) (lam : k)
    (hlam : lam ≠ 0) (hA : LinearIndependent k A.col)
    (h : ∀ I : Fin q → Fin n, (B.submatrix I id).det = lam * (A.submatrix I id).det) :
    ∃ G : Matrix (Fin q) (Fin q) k, B = A * G := by
  classical
  obtain ⟨I₀, -, hI₀⟩ := PolyBasis.exists_det_submatrix_ne_zero A hA
  set A₀ := A.submatrix I₀ id
  set B₀ := B.submatrix I₀ id
  have hB₀ : B₀.det ≠ 0 := by rw [show B₀.det = _ from h I₀]; exact mul_ne_zero hlam hI₀
  have hA₀u : IsUnit A₀.det := isUnit_iff_ne_zero.2 hI₀
  have hB₀u : IsUnit B₀.det := isUnit_iff_ne_zero.2 hB₀
  set A' := A * A₀⁻¹
  set B' := B * B₀⁻¹
  have hsub : ∀ (M : Matrix (Fin n) (Fin q) k) (N : Matrix (Fin q) (Fin q) k) (I : Fin q → Fin n),
      (M * N).submatrix I id = M.submatrix I id * N := fun M N I => by ext a b; simp [Matrix.mul_apply]
  have hA'₀ : A'.submatrix I₀ id = 1 := by rw [hsub, Matrix.mul_nonsing_inv _ hA₀u]
  have hB'₀ : B'.submatrix I₀ id = 1 := by rw [hsub, Matrix.mul_nonsing_inv _ hB₀u]
  have hminor : ∀ I, (B'.submatrix I id).det = (A'.submatrix I id).det := by
    intro I
    rw [hsub, hsub, det_mul, det_mul, h I, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv,
      show B₀.det = lam * A₀.det from h I₀]
    simp only [Ring.inverse_eq_inv']
    field_simp
  have hupd : ∀ (M : Matrix (Fin n) (Fin q) k) (a : Fin q) (r : Fin n),
      M.submatrix (Function.update I₀ a r) id = (M.submatrix I₀ id).updateRow a (M r) := by
    intro M a r
    ext b c
    by_cases hb : b = a
    · subst hb; simp
    · simp [Function.update_of_ne hb, Matrix.updateRow_ne hb]
  have hAB : A' = B' := by
    ext r a
    have e1 := hminor (Function.update I₀ a r)
    rw [hupd, hupd, hA'₀, hB'₀, det_updateRow_one, det_updateRow_one] at e1
    exact e1.symm
  refine ⟨A₀⁻¹ * B₀, ?_⟩
  calc B = B' * B₀ := by simp only [B', Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB₀u, Matrix.mul_one]
    _ = A * (A₀⁻¹ * B₀) := by rw [← hAB, Matrix.mul_assoc]

/-- columns are independent when some maximal minor is nonzero -/
theorem linIndep_of_minor {k : Type*} [Field k] {n q : ℕ} (A : Matrix (Fin n) (Fin q) k) (I : Fin q → Fin n)
    (hI : (A.submatrix I id).det ≠ 0) : LinearIndependent k A.col := by
  rw [Fintype.linearIndependent_iff]
  intro r hr
  have h0 : A.submatrix I id *ᵥ r = 0 := by
    funext a
    have := congrFun hr (I a)
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col_apply, mul_comm] using this
  have := Matrix.eq_zero_of_mulVec_eq_zero hI h0
  exact fun i => congrFun this i

/-- a matrix of rank `q` has `q` independent columns -/
theorem exists_indep_cols {k : Type*} [Field k] {n m q : ℕ} (A : Matrix (Fin n) (Fin m) k) (hA : A.rank = q) :
    ∃ J : Fin q → Fin m, LinearIndependent k (A.submatrix id J).col ∧
      Submodule.span k (Set.range (A.submatrix id J).col) = Submodule.span k (Set.range A.col) := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' k A.col
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = q := by
    rw [← hA, ← Matrix.finrank_span_range_col, ← hsp, finrank_span_eq_card hli]
  let e : Fin q ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_, ?_⟩
  · have : (A.submatrix id (a ∘ e)).col = (A.col ∘ a) ∘ e := by funext j i; rfl
    rw [this]; exact hli.comp e e.injective
  · rw [← hsp]
    congr 1
    ext v; constructor
    · rintro ⟨j, rfl⟩; exact ⟨e j, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨e.symm i, by funext v; simp [Matrix.col_apply]⟩

/-- **evaluation into the kernel of the limit** -/
theorem eval_kernel {n q : ℕ} (L : Matrix (Fin n) (Fin n) Rt) (hrank : L.rank = q)
    (hker : ∀ y, y ᵥ* L = 0 ↔ L *ᵥ y = 0)
    (P : (Fin q → Fin n) → (Fin q → Fin n) → F[X]) (hP : ∀ I J, φ (P I J) = (L.submatrix I J).det)
    (ξ : F) (e : ℕ) (c : (Fin q → Fin n) → (Fin q → Fin n) → F[X])
    (hc : ∀ I J, P I J = (X - C ξ) ^ e * c I J) (L₁ : Matrix (Fin n) (Fin n) F) (hL₁ : L₁.rank = q)
    (hc₁ : ∀ I J, (c I J).eval ξ = (L₁.submatrix I J).det)
    (Y : Fin n → F[X]) (hY : (fun v => φ (Y v)) ᵥ* L = 0) :
    (fun v => (Y v).eval ξ) ᵥ* L₁ = 0 := by
  classical
  have hinj := IsFractionRing.injective F[X] Rt
  obtain ⟨U, Cm, hindU, hC, hLC, hcopU, hkerU⟩ := exists_colBasis L q hrank hker
  set p : (Fin q → Fin n) → F[X] := fun I => (U.submatrix I id).det
  have hpφ : ∀ I, ((U.map φ).submatrix I id).det = φ (p I) := fun I => by
    simp only [p, RingHom.map_det]; rfl
  -- `det C` is a polynomial `m`
  have hPm : ∀ I J, φ (P I J) = φ (p I) * Cm.det * φ (p J) := fun I J => by
    rw [hP, hLC, minor_eq, hpφ, hpφ]
  obtain ⟨I₀, hI₀⟩ : ∃ I₀, (p I₀).eval ξ ≠ 0 := by
    by_contra hall
    push_neg at hall
    have := hcopU (X - C ξ) fun I => dvd_iff_isRoot.2 (hall I)
    exact (Polynomial.not_isUnit_X_sub_C ξ) this
  have hpI₀ : p I₀ ≠ 0 := fun h => hI₀ (by rw [h, eval_zero])
  -- `m := P I₀ I₀ / p I₀²`
  obtain ⟨m, hm⟩ : ∃ m : F[X], φ m = Cm.det := by
    obtain ⟨a, ha⟩ := exists_sum_eq_one p hcopU
    refine ⟨∑ I, ∑ J, a I * a J * P I J, ?_⟩
    have h0 : ∑ I, ∑ J, a I * a J * (p I * p J) = 1 := by
      calc ∑ I, ∑ J, a I * a J * (p I * p J) = (∑ I, a I * p I) * (∑ J, a J * p J) := by
            rw [Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
        _ = 1 := by rw [ha, one_mul]
    have h1' : ∑ I, ∑ J, φ (a I) * φ (a J) * (φ (p I) * φ (p J)) = 1 := by
      have := congrArg φ h0; simpa only [map_sum, map_mul, map_one] using this
    simp only [map_sum, map_mul, hPm]
    calc ∑ I, ∑ J, φ (a I) * φ (a J) * (φ (p I) * Cm.det * φ (p J))
        = Cm.det * ∑ I, ∑ J, φ (a I) * φ (a J) * (φ (p I) * φ (p J)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => by ring
      _ = Cm.det := by rw [h1', mul_one]
  have hPpoly : ∀ I J, P I J = p I * m * p J := fun I J => hinj (by rw [hPm, map_mul, map_mul, hm])
  have hm0 : m ≠ 0 := fun h => hC (by rw [← hm, h, map_zero])
  -- a nonzero minor of `L₁`
  obtain ⟨J₁, hJ₁ind, hJ₁sp⟩ := exists_indep_cols L₁ hL₁
  obtain ⟨I₁, -, hI₁⟩ := PolyBasis.exists_det_submatrix_ne_zero (L₁.submatrix id J₁) hJ₁ind
  have hcI₁ : (c I₁ J₁).eval ξ ≠ 0 := by rw [hc₁]; exact hI₁
  -- the order of `m` at `ξ` is `e`
  obtain ⟨k, m', hmk, hm'⟩ : ∃ (k : ℕ) (m' : F[X]), m = (X - C ξ) ^ k * m' ∧ m'.eval ξ ≠ 0 := by
    refine ⟨m.rootMultiplicity ξ, m /ₘ (X - C ξ) ^ m.rootMultiplicity ξ, ?_, ?_⟩
    · exact (pow_mul_divByMonic_rootMultiplicity_eq m ξ).symm
    · exact eval_divByMonic_pow_rootMultiplicity_ne_zero ξ hm0
  have hXne : ∀ j : ℕ, (X - C ξ : F[X]) ^ j ≠ 0 := fun j => pow_ne_zero _ (X_sub_C_ne_zero ξ)
  have hke : k = e := by
    rcases lt_trichotomy k e with hlt | heq | hgt
    · exfalso
      have h1 := hc I₀ I₀
      rw [hPpoly, hmk, show e = k + (e - k) by omega, pow_add] at h1
      have h2 : p I₀ * m' * p I₀ = (X - C ξ) ^ (e - k) * c I₀ I₀ := by
        apply mul_left_cancel₀ (hXne k); linear_combination h1
      have h3 := congrArg (eval ξ) h2
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self] at h3
      rw [zero_pow (by omega), zero_mul] at h3
      exact mul_ne_zero (mul_ne_zero hI₀ hm') hI₀ h3
    · exact heq
    · exfalso
      have h1 := hc I₁ J₁
      rw [hPpoly, hmk, show k = e + (k - e) by omega, pow_add] at h1
      have h2 : (X - C ξ) ^ (k - e) * (p I₁ * m' * p J₁) = c I₁ J₁ := by
        apply mul_left_cancel₀ (hXne e); linear_combination h1
      have h3 := congrArg (eval ξ) h2
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self] at h3
      rw [zero_pow (by omega), zero_mul] at h3
      exact hcI₁ h3.symm
  subst hke
  have hcp : ∀ I J, c I J = p I * m' * p J := by
    intro I J
    apply mul_left_cancel₀ (hXne k)
    rw [← hc, hPpoly, hmk]; ring
  -- the column spaces of `L₁` and `U(ξ)` agree
  set Uξ := U.map (eval ξ)
  have hUξ : ∀ I, (Uξ.submatrix I id).det = (p I).eval ξ := fun I => by
    have := RingHom.map_det (evalRingHom ξ) (U.submatrix I id)
    rw [coe_evalRingHom] at this
    rw [this]; rfl
  have hUind : LinearIndependent F Uξ.col :=
    linIndep_of_minor Uξ I₀ (by rw [hUξ]; exact hI₀)
  set B := L₁.submatrix id J₁
  have hpJ₁ : (p J₁).eval ξ ≠ 0 := by
    intro h0; apply hcI₁; rw [hcp, eval_mul, h0, mul_zero]
  obtain ⟨G, hG⟩ := col_le_of_minors Uξ B (m'.eval ξ * (p J₁).eval ξ) (mul_ne_zero hm' hpJ₁) hUind
    (fun I => by
      show (L₁.submatrix I J₁).det = _
      rw [← hc₁, hcp, eval_mul, eval_mul, hUξ]; ring)
  -- `U(ξ)ᵀ Y(ξ) = 0`
  have hUY : Uᵀ *ᵥ Y = 0 := by
    have h1 := (hkerU _).1 hY
    rw [← Matrix.transpose_map, map_mulVec_poly] at h1
    funext i; exact hinj ((congrFun h1 i).trans (map_zero φ).symm)
  have hUYξ : ∀ j, (fun v => (Y v).eval ξ) ⬝ᵥ Uξ.col j = 0 := by
    intro j
    have := congrArg (evalRingHom ξ) (congrFun hUY j)
    simpa [Matrix.mulVec, dotProduct, map_sum, Uξ, Matrix.col_apply, mul_comm] using this
  have hBcol : ∀ j, B.col j ∈ Submodule.span F (Set.range Uξ.col) := by
    intro j
    have : B.col j = ∑ i, G i j • Uξ.col i := by
      rw [hG]; funext v; simp [Matrix.mul_apply, Finset.sum_apply, Matrix.col_apply, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hL : (fun v => (Y v).eval ξ) ᵥ* L₁ = fun j => (fun v => (Y v).eval ξ) ⬝ᵥ L₁.col j := by
    funext j; simp [Matrix.vecMul, dotProduct, Matrix.col_apply]
  rw [hL]
  funext j
  have hmem : L₁.col j ∈ Submodule.span F (Set.range Uξ.col) := by
    have h1 : L₁.col j ∈ Submodule.span F (Set.range B.col) := by
      rw [hJ₁sp]; exact Submodule.subset_span ⟨j, rfl⟩
    exact (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hBcol i)) h1
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hmem
  rw [← ha, dotProduct_sum]
  simp only [dotProduct_smul, hUYξ, smul_zero, Finset.sum_const_zero, Pi.zero_apply]

end Claim4
