import P.S45.AlgBranchCore

/-!
# S45/BranchLibGen — an algebraic model of finitely many algebraic functions (library)

`A = ℂ[X_σ]`, `K = Frac A`, `L / K` algebraic, `f₁, …, f_k ∈ L`. `Model f` collects: `θ ∈ L` with monic minimal
polynomial `m` over `A`; `d f_i = G_i(θ)`; `m' W ≡ a (mod m)`; `e θ = Q(X, f)`, with `d, a, e ∈ A` nonzero.
`exists_model`: a model exists. `Model.eval_rel`: at a point `q` with `d(q) ≠ 0` and a root `t` of `m_q`, every
polynomial relation between the coordinates and the `f_i` holds for `q` and `G_i(q, t) / d(q)`.
-/

open MvPolynomial Topology

noncomputable section

namespace Circle

namespace S45

namespace BranchLib

open AlgBranch

variable {σ : Type*}

variable {K L : Type*} [Field K] [Algebra (MvPolynomial σ ℂ) K] [IsFractionRing (MvPolynomial σ ℂ) K]
  [Field L] [Algebra (MvPolynomial σ ℂ) L] [Algebra K L] [IsScalarTower (MvPolynomial σ ℂ) K L]

/-- `AlgBranch.exists_generator` with the additional information `θ ∈ K(f)` (same proof) -/
theorem exists_generator_mem [Algebra.IsAlgebraic K L] {k : ℕ} (f : Fin k → L) :
    ∃ θ : L, IsIntegral (MvPolynomial σ ℂ) θ ∧ θ ∈ IntermediateField.adjoin K (Set.range f) ∧ ∃ d : MvPolynomial σ ℂ, d ≠ 0 ∧
      ∃ G : Fin k → Polynomial (MvPolynomial σ ℂ),
        ∀ i, algebraMap (MvPolynomial σ ℂ) L d * f i = Polynomial.aeval θ (G i) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial σ ℂ) K)
  have hfin : FiniteDimensional K (IntermediateField.adjoin K (Set.range f)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K (IntermediateField.adjoin K (Set.range f))
  have hαi : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hg : ∀ i, ∃ g : Polynomial K, f i = Polynomial.aeval (α : L) g := fun i => by
    have h1 : (⟨f i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ :
        IntermediateField.adjoin K (Set.range f)) ∈ (IntermediateField.adjoin K {α}).toSubalgebra := by
      rw [hα]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at h1
    obtain ⟨g, hg⟩ := h1
    refine ⟨g, ?_⟩
    have h2 := congrArg (algebraMap (IntermediateField.adjoin K (Set.range f)) L) hg
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
    rw [← Polynomial.aeval_algebraMap_apply] at h2
    exact h2.symm
  choose g hg using hg
  have halg : IsAlgebraic (MvPolynomial σ ℂ) (α : L) :=
    (IsFractionRing.isAlgebraic_iff (MvPolynomial σ ℂ) K L).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨y, hy, hint⟩ := halg.exists_integral_multiple
  have hy' : algebraMap (MvPolynomial σ ℂ) K y ≠ 0 := fun h =>
    hy (IsFractionRing.injective _ K (h.trans (map_zero _).symm))
  refine ⟨y • (α : L), hint, ?_, ?_⟩
  · rw [← algebraMap_smul K y, Algebra.smul_def]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) α.2
  have key : ∀ i, ∃ d : MvPolynomial σ ℂ, d ≠ 0 ∧ ∃ G : Polynomial (MvPolynomial σ ℂ),
      algebraMap (MvPolynomial σ ℂ) L d * f i = Polynomial.aeval (y • (α : L)) G := fun i => by
    obtain ⟨b, hb, hb'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial σ ℂ))
      ((g i).comp (Polynomial.C (algebraMap (MvPolynomial σ ℂ) K y)⁻¹ * Polynomial.X))
    refine ⟨b, nonZeroDivisors.ne_zero hb, IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial σ ℂ))
      ((g i).comp (Polynomial.C (algebraMap (MvPolynomial σ ℂ) K y)⁻¹ * Polynomial.X)), ?_⟩
    rw [← Polynomial.aeval_map_algebraMap K, hb', hg i, ← algebraMap_smul K b, map_smul,
      Polynomial.aeval_comp, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
    congr 3
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← algebraMap_smul K y, Algebra.smul_def,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hy', map_one, one_mul]
  choose d hd G hG using key
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.2 fun i _ => hd i,
    fun i => Polynomial.C (∏ j ∈ Finset.univ.erase i, d j) * G i, fun i => ?_⟩
  rw [map_mul, ← hG, Polynomial.aeval_C, ← mul_assoc, ← map_mul,
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)]


/-- evaluation of polynomials at the coordinates and `f` -/
abbrev evL [Algebra ℂ L] {k : ℕ} (f : Fin k → L) : MvPolynomial (σ ⊕ Fin k) ℂ →ₐ[ℂ] L :=
  aeval (Sum.elim (fun o => algebraMap (MvPolynomial σ ℂ) L (X o)) f)

theorem evL_inl [Algebra ℂ L] [IsScalarTower ℂ (MvPolynomial σ ℂ) L] {k : ℕ} (f : Fin k → L)
    (a : MvPolynomial σ ℂ) : evL f (rename Sum.inl a) = algebraMap (MvPolynomial σ ℂ) L a := by
  rw [evL, aeval_rename]
  have : (aeval ((Sum.elim (fun o => algebraMap (MvPolynomial σ ℂ) L (X o)) f) ∘ Sum.inl) :
      MvPolynomial σ ℂ →ₐ[ℂ] L) = IsScalarTower.toAlgHom ℂ (MvPolynomial σ ℂ) L := by
    ext o; simp
  rw [this]; rfl

/-- an algebraic model of the family `f` -/
structure Model [Algebra ℂ L] {k : ℕ} (f : Fin k → L) where
  θ : L
  m : Polynomial (MvPolynomial σ ℂ)
  monic : m.Monic
  root : Polynomial.aeval θ m = 0
  dvd : ∀ g : Polynomial (MvPolynomial σ ℂ), Polynomial.aeval θ g = 0 → m ∣ g
  d : MvPolynomial σ ℂ
  d_ne : d ≠ 0
  G : Fin k → Polynomial (MvPolynomial σ ℂ)
  hG : ∀ i, algebraMap (MvPolynomial σ ℂ) L d * f i = Polynomial.aeval θ (G i)
  a : MvPolynomial σ ℂ
  a_ne : a ≠ 0
  W : Polynomial (MvPolynomial σ ℂ)
  sep : m ∣ m.derivative * W - Polynomial.C a
  e : MvPolynomial σ ℂ
  e_ne : e ≠ 0
  Q : MvPolynomial (σ ⊕ Fin k) ℂ
  hQ : algebraMap (MvPolynomial σ ℂ) L e * θ = evL f Q

/-- elements of `K(f)` lie in `A[f]` up to a denominator in `A` -/
theorem exists_mul_mem [Algebra.IsAlgebraic K L] [Algebra ℂ L] [IsScalarTower ℂ (MvPolynomial σ ℂ) L]
    {k : ℕ} (f : Fin k → L) {x : L} (hx : x ∈ IntermediateField.adjoin K (Set.range f)) :
    ∃ e : MvPolynomial σ ℂ, e ≠ 0 ∧ ∃ Q : MvPolynomial (σ ⊕ Fin k) ℂ, algebraMap (MvPolynomial σ ℂ) L e * x = evL f Q := by
  have hx' : x ∈ Algebra.adjoin K (Set.range f) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun y _ => Algebra.IsAlgebraic.isAlgebraic y]
    exact hx
  induction hx' using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨1, one_ne_zero, X (Sum.inr i), by simp⟩
  | algebraMap r =>
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ ℂ) r
    have hv0 := nonZeroDivisors.ne_zero hv
    have hv1 : algebraMap (MvPolynomial σ ℂ) L v ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial σ ℂ) K L]
      exact (map_ne_zero _).2 fun h => hv0 (IsFractionRing.injective _ K (h.trans (map_zero _).symm))
    refine ⟨v, hv0, rename Sum.inl u, ?_⟩
    rw [evL_inl, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      mul_div_cancel₀ _ hv1]
  | add y z hy hz h1 h2 =>
    obtain ⟨e₁, h₁, Q₁, q₁⟩ := h1 (IntermediateField.algebra_adjoin_le_adjoin K _ hy)
    obtain ⟨e₂, h₂, Q₂, q₂⟩ := h2 (IntermediateField.algebra_adjoin_le_adjoin K _ hz)
    refine ⟨e₁ * e₂, mul_ne_zero h₁ h₂, rename Sum.inl e₂ * Q₁ + rename Sum.inl e₁ * Q₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, evL_inl, evL_inl, ← q₁, ← q₂]; ring
  | mul y z hy hz h1 h2 =>
    obtain ⟨e₁, h₁, Q₁, q₁⟩ := h1 (IntermediateField.algebra_adjoin_le_adjoin K _ hy)
    obtain ⟨e₂, h₂, Q₂, q₂⟩ := h2 (IntermediateField.algebra_adjoin_le_adjoin K _ hz)
    refine ⟨e₁ * e₂, mul_ne_zero h₁ h₂, Q₁ * Q₂, ?_⟩
    rw [map_mul, map_mul, ← q₁, ← q₂]; ring

/-- **every finite family of algebraic elements has a model** -/
theorem exists_model [Algebra.IsAlgebraic K L] [Algebra ℂ L] [IsScalarTower ℂ (MvPolynomial σ ℂ) L]
    {k : ℕ} (f : Fin k → L) : Nonempty (Model (σ := σ) f) := by
  have htf : Module.IsTorsionFree (MvPolynomial σ ℂ) L := torsionFree (σ := σ) (L := L) K
  obtain ⟨θ, hθ, hθf, d, hd, G, hG⟩ := exists_generator_mem (σ := σ) (K := K) f
  obtain ⟨e, he, Q, hQ⟩ := exists_mul_mem (σ := σ) (K := K) f hθf
  set m := minpoly (MvPolynomial σ ℂ) θ
  let B := Algebra.adjoin (MvPolynomial σ ℂ) {θ}
  let β : B := ⟨Polynomial.aeval θ m.derivative, Polynomial.aeval_mem_adjoin_singleton _ _⟩
  have hβ : β ≠ 0 := fun h => derivative_ne hθ (congrArg Subtype.val h)
  have h1 : IsAlgebraic (MvPolynomial σ ℂ) (β : L) :=
    (IsFractionRing.isAlgebraic_iff (MvPolynomial σ ℂ) K L).2 (Algebra.IsAlgebraic.isAlgebraic _)
  have h2 : IsAlgebraic (MvPolynomial σ ℂ) β := (isAlgebraic_algebraMap_iff (A := L) Subtype.val_injective).1 h1
  obtain ⟨a, ha, w, hw⟩ := h2.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hβ)
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial σ ℂ), Polynomial.aeval θ W = (w : L) := by
    have : (w : L) ∈ Algebra.adjoin (MvPolynomial σ ℂ) {θ} := w.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at this
    exact this
  have hdvd : ∀ g : Polynomial (MvPolynomial σ ℂ), Polynomial.aeval θ g = 0 → m ∣ g := fun g hg =>
    minpoly.isIntegrallyClosed_dvd hθ hg
  have hsep : m ∣ m.derivative * W - Polynomial.C a := hdvd _ (by
    have h3 : algebraMap (MvPolynomial σ ℂ) L a = Polynomial.aeval θ m.derivative * (w : L) :=
      congrArg Subtype.val hw
    rw [map_sub, map_mul, hW, Polynomial.aeval_C, h3, sub_self])
  exact ⟨⟨θ, m, minpoly.monic hθ, minpoly.aeval _ _, hdvd, d, hd, G, hG, a, ha, W, hsep, e, he, Q, hQ⟩⟩

namespace Model

variable [Algebra ℂ L] {k : ℕ} {f : Fin k → L} (M : Model (σ := σ) f)

theorem eval_zero_of_aeval {g : Polynomial (MvPolynomial σ ℂ)} (hg : Polynomial.aeval M.θ g = 0) {q : σ → ℂ} {t : ℂ}
    (ht : M.m.eval₂ (eval q) t = 0) : g.eval₂ (eval q) t = 0 := by
  obtain ⟨h, rfl⟩ := M.dvd g hg
  rw [Polynomial.eval₂_mul, ht, zero_mul]

theorem simple {q : σ → ℂ} {t : ℂ} (ht : M.m.eval₂ (eval q) t = 0) (ha : eval q M.a ≠ 0) :
    M.m.derivative.eval₂ (eval q) t ≠ 0 := fun h => by
  obtain ⟨c, hc⟩ := M.sep
  have h1 := congrArg (Polynomial.eval₂ (eval q) t) hc
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C, ht, h] at h1
  exact ha (by simpa using h1)

theorem deriv_ne [Module.IsTorsionFree (MvPolynomial σ ℂ) L] : Polynomial.aeval M.θ M.m.derivative ≠ 0 := fun h => by
  obtain ⟨c, hc⟩ := M.sep
  have h1 := congrArg (Polynomial.aeval M.θ) hc
  rw [map_sub, map_mul, map_mul, h, M.root, Polynomial.aeval_C, zero_mul, zero_mul, zero_sub, neg_eq_zero] at h1
  exact M.a_ne (FaithfulSMul.algebraMap_injective _ L (h1.trans (map_zero _).symm))

/-- the value of `f i` at `(q, t)` -/
def F (q : σ → ℂ) (t : ℂ) (i : Fin k) : ℂ := (M.G i).eval₂ (eval q) t / eval q M.d

/-- clearing denominators in a polynomial expression in the coordinates and `f` -/
theorem clear [IsScalarTower ℂ (MvPolynomial σ ℂ) L] (P : MvPolynomial (σ ⊕ Fin k) ℂ) :
    ∃ (N : ℕ) (g : Polynomial (MvPolynomial σ ℂ)),
      algebraMap (MvPolynomial σ ℂ) L M.d ^ N * evL f P = Polynomial.aeval M.θ g ∧
      ∀ (q : σ → ℂ) (t : ℂ), eval q M.d ≠ 0 →
        eval q M.d ^ N * eval (Sum.elim q (M.F q t)) P = g.eval₂ (eval q) t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, Polynomial.C (C c), ?_, fun q t _ => by simp⟩
    rw [pow_zero, one_mul, Polynomial.aeval_C, evL, aeval_C, IsScalarTower.algebraMap_apply ℂ (MvPolynomial σ ℂ) L]
    rfl
  | add P₁ P₂ h1 h2 =>
    obtain ⟨N₁, g₁, a₁, b₁⟩ := h1
    obtain ⟨N₂, g₂, a₂, b₂⟩ := h2
    refine ⟨N₁ + N₂, Polynomial.C (M.d ^ N₂) * g₁ + Polynomial.C (M.d ^ N₁) * g₂, ?_, fun q t hq => ?_⟩
    · rw [map_add, map_add, map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, ← a₁, ← a₂, map_pow, map_pow]
      ring
    · rw [map_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_C, ← b₁ q t hq, ← b₂ q t hq, map_pow, map_pow]
      ring
  | mul_X P o h =>
    obtain ⟨N, g, a, b⟩ := h
    rcases o with o | i
    · refine ⟨N, g * Polynomial.C (X o), ?_, fun q t hq => ?_⟩
      · rw [map_mul, map_mul, ← a, Polynomial.aeval_C, evL, aeval_X, Sum.elim_inl]; ring
      · rw [map_mul, Polynomial.eval₂_mul, ← b q t hq, Polynomial.eval₂_C, eval_X, eval_X, Sum.elim_inl]; ring
    · refine ⟨N + 1, g * M.G i, ?_, fun q t hq => ?_⟩
      · rw [map_mul, map_mul, ← a, ← M.hG, evL, aeval_X, Sum.elim_inr]; ring
      · rw [map_mul, Polynomial.eval₂_mul, ← b q t hq, eval_X, Sum.elim_inr, F]
        field_simp
        ring

/-- **relations between the coordinates and `f` hold at every point of the model** -/
theorem eval_rel [IsScalarTower ℂ (MvPolynomial σ ℂ) L] {q : σ → ℂ} {t : ℂ} (ht : M.m.eval₂ (eval q) t = 0)
    (hd : eval q M.d ≠ 0) (P : MvPolynomial (σ ⊕ Fin k) ℂ) (hP : evL f P = 0) :
    eval (Sum.elim q (M.F q t)) P = 0 := by
  obtain ⟨N, g, h1, h2⟩ := M.clear P
  rw [hP, mul_zero] at h1
  have h3 := h2 q t hd
  rw [M.eval_zero_of_aeval h1.symm ht] at h3
  exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hd)

end Model

end BranchLib

end S45

end Circle
