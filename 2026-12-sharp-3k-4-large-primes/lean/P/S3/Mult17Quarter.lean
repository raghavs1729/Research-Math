import P.QC.QC2Orbit

/-!
# S3/Mult17Quarter — B3.17(b) at the level of a trio, and the adapter for `QC2.QuarterMultOne`

Port (to this Lean tree, `campaigns/dense-core/wall/lean`) of the proved algebra
(`lean-plan/lean/P/S3/Mult17Orbit.lean`, `Mult17Simple.lean`), stated for any trio `T`, any list polynomials `f`
(nonzero) and any `EigenData T` (no `MatchedMinimum`, no condition on `d`):
* `mult_eq_of_orbit`: the exponents of a product formula are constant on a Galois orbit (w2-a6.tex `lem:w2-focaleq`(c),
  last clause; `lem:w2-mstar`, first sentence);
* `prodFormula_bar`: the product formula extends from `H` to `H_K̄ = K̄·H`;
* `mult_eq_one_of_simple`: (V) `f_l = 0` on `H_K̄ ∩ ker λ_i` and (D) a simple zero there along some `w ∈ H_K̄` give
  `m_{l,i} = 1` (w2-a6.tex l.1017–1022, at the generic point).
Adapter: `quarterMultOne_of : QuarterSimpleZero → QC2.QuarterMultOne`, where `QuarterSimpleZero` is (V), (D) for the
polar eigenform `i₀` of the quarter (`prop:w2-planes`(b) through `prop:w3-orbit`(iv)): the geometric input, not proved.
-/

open MvPolynomial Circle

noncomputable section

namespace S3.M17Q

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-! ## avoiding finitely many hyperplanes (as in `Orbit15Galois`) -/

theorem bad_subsingleton {F M N : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [NoZeroSMulDivisors F N] (φ : M →ₗ[F] N) (h₀ h : M) (hφ : φ h₀ ≠ 0 ∨ φ h ≠ 0) :
    {c : F | φ (h₀ + c • h) = 0}.Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  simp only [Set.mem_setOf_eq, map_add, map_smul] at hc₁ hc₂
  have h12 : (c₁ - c₂) • φ h = 0 := by
    have e : (c₁ - c₂) • φ h = (φ h₀ + c₁ • φ h) - (φ h₀ + c₂ • φ h) := by rw [sub_smul]; abel
    rw [e, hc₁, hc₂, sub_zero]
  rcases smul_eq_zero.1 h12 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    rw [h, smul_zero, add_zero] at hc₁
    rcases hφ with h' | h'
    · exact h' hc₁
    · exact h' h

theorem bad_finite {F M N ι : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [NoZeroSMulDivisors F N] (φ : ι → M →ₗ[F] N) (S : Finset ι) (h₀ h : M)
    (hφ : ∀ i ∈ S, φ i h₀ ≠ 0 ∨ φ i h ≠ 0) :
    {c : F | ∃ i ∈ S, φ i (h₀ + c • h) = 0}.Finite := by
  have : {c : F | ∃ i ∈ S, φ i (h₀ + c • h) = 0} = ⋃ i ∈ S, {c : F | φ i (h₀ + c • h) = 0} := by
    ext c; simp
  rw [this]
  exact Set.Finite.biUnion S.finite_toSet fun i hi => (bad_subsingleton (φ i) h₀ h (hφ i hi)).finite

theorem exists_forall_ne_zero {F M N ι : Type*} [Field F] [Infinite F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] [NoZeroSMulDivisors F N] [DecidableEq ι] (H : Submodule F M)
    (φ : ι → M →ₗ[F] N) (S : Finset ι) (hφ : ∀ i ∈ S, ∃ h ∈ H, φ i h ≠ 0) :
    ∃ h ∈ H, ∀ i ∈ S, φ i h ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, H.zero_mem, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨h, hH, hS⟩ := ih fun i hi => hφ i (Finset.mem_insert_of_mem hi)
    obtain ⟨hj', hjH, hjne⟩ := hφ j (Finset.mem_insert_self _ _)
    have hfin := bad_finite φ (insert j S) h hj' (fun i hi => by
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact Or.inr hjne
      · exact Or.inl (hS i hi))
    obtain ⟨c, -, hc⟩ := (Set.infinite_univ.diff hfin).nonempty
    refine ⟨h + c • hj', H.add_mem hH (H.smul_mem _ hjH), fun i hi hz => hc ⟨i, hi, hz⟩⟩

/-! ## the forms -/

/-- `toBar` as a `K`-linear map -/
def toBarL : (Idx m₁ m₂ m₃ → K) →ₗ[K] (Idx m₁ m₂ m₃ → Kb) := (Algebra.linearMap K Kb).compLeft _

theorem toBarL_apply (h : Idx m₁ m₂ m₃ → K) : toBarL h = toBar h := rfl

/-- the generic point `x` -/
def xK : Idx m₁ m₂ m₃ → K := fun v => genPt (some v)

theorem lam_add_smul {T : Trio m₁ m₂ m₃} (ED : EigenData T) (u : Fin ED.n) (h₀ h : Idx m₁ m₂ m₃ → K) (c : K) :
    ED.lam u (toBar (h₀ + c • h)) = ED.lam u (toBar h₀) + algebraMap K Kb c * ED.lam u (toBar h) := by
  rw [← toBarL_apply, map_add, map_smul, (ED.lam u).map_add, ← algebraMap_smul Kb c (toBarL h),
    (ED.lam u).map_smul, smul_eq_mul, toBarL_apply, toBarL_apply]

theorem exists_sep {T : Trio m₁ m₂ m₃} (ED : EigenData T) :
    ∃ h₀ ∈ Hgen T, ∀ s t, s ≠ t → ED.lam s (toBar h₀) ≠ ED.lam t (toBar h₀) := by
  classical
  set S : Finset (Fin ED.n × Fin ED.n) := Finset.univ.filter fun p => p.1 ≠ p.2
  let φ : Fin ED.n × Fin ED.n → (Idx m₁ m₂ m₃ → K) →ₗ[K] Kb := fun p =>
    ((ED.lam p.1).restrictScalars K).comp toBarL - ((ED.lam p.2).restrictScalars K).comp toBarL
  obtain ⟨h, hH, hS⟩ := exists_forall_ne_zero (Hgen T) φ S
    (fun p hp => by
      obtain ⟨h, hh, hne⟩ := ED.distinct p.1 p.2 (Finset.mem_filter.1 hp).2
      exact ⟨h, hh, by simpa [φ, toBarL_apply, sub_eq_zero] using hne⟩)
  refine ⟨h, hH, fun s t hst he => hS (s, t) (by simp [S, hst]) ?_⟩
  simp [φ, toBarL_apply, he]

theorem rootMult_prod {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq R] (b : ι → R)
    (hb : Function.Injective b) (e : ι → ℕ) (i : ι) :
    (∏ j, (Polynomial.X - Polynomial.C (b j)) ^ e j).rootMultiplicity (b i) = e i := by
  classical
  have hne : (∏ j, (Polynomial.X - Polynomial.C (b j)) ^ e j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [← Polynomial.count_roots, Polynomial.roots_prod _ _ hne, Multiset.count_bind]
  simp only [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.count_nsmul, Multiset.count_singleton]
  show ∑ x, (e x * if b i = b x then 1 else 0) = e i
  simp only [hb.eq_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-! ## product formulas over a trio -/

/-- `f(z, h)` for `h` over `K` (the form of `ProdFormula`) -/
def evK (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (h : Idx m₁ m₂ m₃ → K) : K :=
  MvPolynomial.eval₂ (algebraMap ℂ K) (fun o => Option.elim o (genPt (none : ZX m₁ m₂ m₃)) h) f

/-- `f(z, x)` in `K̄` -/
def fBar (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Kb := algebraMap K Kb (algebraMap _ K f)

/-- a product formula for the list polynomials `f` -/
def ProdF (T : Trio m₁ m₂ m₃) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (ED : EigenData T)
    (mult : Fin 3 → Fin ED.n → ℕ) : Prop :=
  ∀ l, ∀ h ∈ Hgen T, algebraMap K Kb (evK (f l) h) = fBar (f l) * ∏ s, ED.lam s (toBar h) ^ mult l s

theorem fBar_ne_zero {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : f ≠ 0) : fBar f ≠ 0 := by
  rw [fBar]
  intro h
  rw [map_eq_zero_iff _ (algebraMap K Kb).injective,
    map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K)] at h
  exact hf h

/-- `ε ↦ f(z, h₀ + ε x)` over `K` -/
def linePoly (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (h₀ : Idx m₁ m₂ m₃ → K) : Polynomial K :=
  MvPolynomial.aeval (fun o => Option.elim o (Polynomial.C (genPt (none : ZX m₁ m₂ m₃)))
    (fun a => Polynomial.C (h₀ a) + Polynomial.X * Polynomial.C (xK a))) f

theorem linePoly_eval (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (h₀ : Idx m₁ m₂ m₃ → K) (ε : K) :
    (linePoly f h₀).eval ε = evK f (h₀ + ε • xK) := by
  have h := MvPolynomial.comp_aeval (R := ℂ) (fun o => Option.elim o (Polynomial.C (genPt (none : ZX m₁ m₂ m₃)))
    (fun a => Polynomial.C (h₀ a) + Polynomial.X * Polynomial.C (xK a))) ((Polynomial.aeval ε).restrictScalars ℂ)
  have := congrArg (fun φ => φ f) h
  simp only [AlgHom.comp_apply] at this
  rw [linePoly, ← Polynomial.coe_aeval_eq_eval, ← AlgHom.restrictScalars_apply ℂ, this, evK, ← MvPolynomial.aeval_def]
  congr 2
  funext o
  rcases o with _ | a
  · simp
  · simp only [AlgHom.restrictScalars_apply, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, Option.elim]

theorem rootMult_of_identity {n : ℕ} (P : Polynomial Kb) {c : Kb} (hc : c ≠ 0) (a : Fin n → Kb)
    (ha : Function.Injective a) (e : Fin n → ℕ)
    (h : ∀ ε : K, P.eval (algebraMap K Kb ε) = c * ∏ u, (a u + algebraMap K Kb ε) ^ e u) (i : Fin n) :
    P.rootMultiplicity (-a i) = e i := by
  classical
  set R : Polynomial Kb := Polynomial.C c * ∏ u, (Polynomial.X - Polynomial.C (-a u)) ^ e u
  have hPR : P = R := by
    refine Polynomial.eq_of_infinite_eval_eq P R ?_
    refine Set.Infinite.mono (s := Set.range (algebraMap K Kb)) ?_
      (Set.infinite_range_of_injective (algebraMap K Kb).injective)
    rintro _ ⟨ε, rfl⟩
    simp only [Set.mem_setOf_eq, R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, sub_neg_eq_add, h ε]
    congr 1
    exact Finset.prod_congr rfl fun u _ => by rw [add_comm]
  have hne : (∏ u, (Polynomial.X - Polynomial.C (-a u)) ^ e u) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [hPR, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.2 hc) hne),
    Polynomial.rootMultiplicity_C, zero_add]
  exact rootMult_prod (fun u => -a u) (fun u v huv => ha (neg_inj.1 huv)) e i

/-- **Galois constancy** of the exponents on an orbit -/
theorem mult_eq_of_orbit (T : Trio m₁ m₂ m₃) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : ∀ l, f l ≠ 0)
    (ED : EigenData T) (mult : Fin 3 → Fin ED.n → ℕ) (hprod : ProdF T f ED mult) (l : Fin 3) {s t : Fin ED.n}
    (σ : Kb ≃ₐ[K] Kb) (hσ : ∀ h ∈ Hgen T, ED.lam t (toBar h) = σ (ED.lam s (toBar h))) : mult l t = mult l s := by
  classical
  obtain ⟨h₀, hh₀, hsep⟩ := exists_sep ED
  have hx : (xK : Idx m₁ m₂ m₃ → K) ∈ Hgen T := S45.x_mem_Hgen' T
  set P : Polynomial Kb := (linePoly (f l) h₀).map (algebraMap K Kb)
  set c := fBar (f l)
  have hc : c ≠ 0 := fBar_ne_zero (hf l)
  have hP : ∀ ε : K, P.eval (algebraMap K Kb ε) = algebraMap K Kb ((linePoly (f l) h₀).eval ε) := fun ε => by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hval : ∀ ε : K, P.eval (algebraMap K Kb ε) =
      c * ∏ u, (ED.lam u (toBar h₀) + algebraMap K Kb ε) ^ mult l u := by
    intro ε
    rw [hP, linePoly_eval, hprod l _ ((Hgen T).add_mem hh₀ ((Hgen T).smul_mem ε hx))]
    refine congrArg _ (Finset.prod_congr rfl fun u _ => ?_)
    rw [lam_add_smul, show ED.lam u (toBar xK) = 1 from ED.at_x u, mul_one]
  have hval' : ∀ ε : K, P.eval (algebraMap K Kb ε) =
      c * ∏ u, (σ (ED.lam u (toBar h₀)) + algebraMap K Kb ε) ^ mult l u := by
    intro ε
    have e1 := congrArg σ (hval ε)
    rw [hP, AlgEquiv.commutes] at e1
    rw [hP, e1, map_mul, map_prod]
    have hcσ : σ c = c := by
      show σ (fBar (f l)) = fBar (f l)
      unfold fBar; exact AlgEquiv.commutes σ _
    rw [hcσ]
    refine congrArg _ (Finset.prod_congr rfl fun u _ => ?_)
    rw [map_pow, map_add, AlgEquiv.commutes]
  have hinj : Function.Injective fun u => ED.lam u (toBar h₀) := fun u v huv => by
    by_contra hne; exact hsep u v hne huv
  have hinj' : Function.Injective fun u => σ (ED.lam u (toBar h₀)) := σ.injective.comp hinj
  have e1 := rootMult_of_identity P hc _ hinj (mult l) hval t
  have e2 := rootMult_of_identity P hc _ hinj' (mult l) hval' s
  rw [← hσ h₀ hh₀] at e2
  rw [← e1, e2]

/-! ## the product formula on `H ⊗ K̄`, and multiplicity one from a simple zero -/

/-- `H ⊗ K̄` inside `K̄^D` -/
def HKb (T : Trio m₁ m₂ m₃) : Submodule Kb (Idx m₁ m₂ m₃ → Kb) :=
  Submodule.span Kb (toBar '' (Hgen T : Set (Idx m₁ m₂ m₃ → K)))

/-- `z` in `K̄` -/
def zB : Kb := algebraMap K Kb (genPt (none : ZX m₁ m₂ m₃))

/-- `f(z, g)` for `g` over `K̄` -/
def evalBar (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (g : Idx m₁ m₂ m₃ → Kb) : Kb :=
  MvPolynomial.aeval (fun o => Option.elim o zB g) f

theorem evalBar_toBar (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (h : Idx m₁ m₂ m₃ → K) :
    evalBar f (toBar h) = algebraMap K Kb (evK f h) := by
  rw [evK, ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_algebraMap_apply, evalBar]
  congr 2
  funext o
  rcases o with _ | a <;> rfl

/-- `ε ↦ f(z, y + εw)` over `K̄` -/
def lineBar (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (y w : Idx m₁ m₂ m₃ → Kb) : Polynomial Kb :=
  MvPolynomial.aeval (fun o => Option.elim o (Polynomial.C zB)
    (fun a => Polynomial.C (y a) + Polynomial.X * Polynomial.C (w a))) f

theorem lineBar_eval (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (y w : Idx m₁ m₂ m₃ → Kb) (ε : Kb) :
    (lineBar f y w).eval ε = evalBar f (y + ε • w) := by
  have h := MvPolynomial.comp_aeval (R := ℂ) (fun o => Option.elim o (Polynomial.C (zB (m₁ := m₁) (m₂ := m₂)
    (m₃ := m₃))) (fun a => Polynomial.C (y a) + Polynomial.X * Polynomial.C (w a)))
    ((Polynomial.aeval ε).restrictScalars ℂ)
  have := congrArg (fun φ => φ f) h
  simp only [AlgHom.comp_apply] at this
  rw [lineBar, ← Polynomial.coe_aeval_eq_eval, ← AlgHom.restrictScalars_apply ℂ, this, evalBar]
  congr 2
  funext o
  rcases o with _ | a
  · simp
  · simp only [AlgHom.restrictScalars_apply, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, Option.elim]

instance : Infinite Kb := Infinite.of_injective _ (algebraMap K Kb).injective

theorem toBar_mem_HKb {T : Trio m₁ m₂ m₃} {h : Idx m₁ m₂ m₃ → K} (hh : h ∈ Hgen T) : toBar h ∈ HKb T :=
  Submodule.subset_span ⟨h, hh, rfl⟩

theorem prodFormula_bar (T : Trio m₁ m₂ m₃) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (ED : EigenData T)
    (mult : Fin 3 → Fin ED.n → ℕ) (hprod : ProdF T f ED mult) (l : Fin 3)
    {g : Idx m₁ m₂ m₃ → Kb} (hg : g ∈ HKb T) :
    evalBar (f l) g = fBar (f l) * ∏ u, ED.lam u g ^ mult l u := by
  classical
  set H := Hgen T
  set r := Module.finrank K H
  let b := Module.finBasis K H
  let v : Fin r → Idx m₁ m₂ m₃ → Kb := fun i => toBar (b i : Idx m₁ m₂ m₃ → K)
  have hspan : HKb T ≤ Submodule.span Kb (Set.range v) := by
    rw [HKb, Submodule.span_le]
    rintro _ ⟨h, hh, rfl⟩
    have e2 : toBar h = ∑ i, algebraMap K Kb (b.repr ⟨h, hh⟩ i) • v i := by
      conv_lhs => rw [show h = ((⟨h, hh⟩ : H) : Idx m₁ m₂ m₃ → K) from rfl, ← b.sum_repr ⟨h, hh⟩]
      rw [Submodule.coe_sum, ← toBarL_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul, map_smul, toBarL_apply, algebraMap_smul]
    rw [e2]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Kb).1 (hspan hg)
  set Φ₁ : MvPolynomial (Fin r) Kb := MvPolynomial.aeval (fun o => Option.elim o (MvPolynomial.C zB)
    (fun a => ∑ i, MvPolynomial.X i * MvPolynomial.C (v i a))) (f l)
  set Φ₂ : MvPolynomial (Fin r) Kb := MvPolynomial.C (fBar (f l)) *
    ∏ u, (∑ i, MvPolynomial.C (ED.lam u (v i)) * MvPolynomial.X i) ^ mult l u
  have hΦ₁ : ∀ c : Fin r → Kb, MvPolynomial.eval c Φ₁ = evalBar (f l) (∑ i, c i • v i) := by
    intro c
    have h := MvPolynomial.comp_aeval (R := ℂ) (fun o => Option.elim o (MvPolynomial.C (zB (m₁ := m₁) (m₂ := m₂)
      (m₃ := m₃))) (fun a => ∑ i, MvPolynomial.X i * MvPolynomial.C (v i a)))
      ((MvPolynomial.aeval c : MvPolynomial (Fin r) Kb →ₐ[Kb] Kb).restrictScalars ℂ)
    have := congrArg (fun φ => φ (f l)) h
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
    show MvPolynomial.eval c (MvPolynomial.aeval (fun o => Option.elim o (MvPolynomial.C zB)
      (fun a => ∑ i, MvPolynomial.X i * MvPolynomial.C (v i a))) (f l)) = _
    rw [← MvPolynomial.coe_aeval_eq_eval]
    erw [this]
    rw [evalBar]
    congr 2
    funext o
    rcases o with _ | a
    · simp
    · simp [Finset.sum_apply]
  have hΦ₂ : ∀ c : Fin r → Kb, MvPolynomial.eval c Φ₂ =
      fBar (f l) * ∏ u, ED.lam u (∑ i, c i • v i) ^ mult l u := by
    intro c
    simp only [Φ₂, map_mul, MvPolynomial.eval_C, map_prod, map_pow, map_sum, MvPolynomial.eval_X, map_smul,
      smul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun u _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hΦ : Φ₁ = Φ₂ := by
    refine MvPolynomial.funext_set (fun _ => Set.range (algebraMap K Kb))
      (fun _ => Set.infinite_range_of_injective (algebraMap K Kb).injective) fun c hc => ?_
    choose k hk using fun i => hc i (Set.mem_univ i)
    have hsum : ∑ i, c i • v i = toBar (∑ i, k i • (b i : Idx m₁ m₂ m₃ → K)) := by
      rw [← toBarL_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, toBarL_apply, ← hk i, algebraMap_smul]
    have hmem : (∑ i, k i • (b i : Idx m₁ m₂ m₃ → K)) ∈ H :=
      H.sum_mem fun i _ => H.smul_mem _ (b i).2
    rw [hΦ₁, hΦ₂, hsum, evalBar_toBar, hprod l _ hmem]
  rw [← hΦ₁, hΦ, hΦ₂]

/-- **(V) and (D) give multiplicity one** -/
theorem mult_eq_one_of_simple (T : Trio m₁ m₂ m₃) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : ∀ l, f l ≠ 0)
    (ED : EigenData T) (mult : Fin 3 → Fin ED.n → ℕ) (hprod : ProdF T f ED mult) (l : Fin 3) (i : Fin ED.n)
    (hV : ∀ y ∈ HKb T, ED.lam i y = 0 → evalBar (f l) y = 0)
    (hD : ∃ y ∈ HKb T, ∃ w ∈ HKb T, ED.lam i y = 0 ∧ (lineBar (f l) y w).derivative.eval 0 ≠ 0) :
    mult l i = 1 := by
  classical
  have hc : fBar (f l) ≠ 0 := fBar_ne_zero (hf l)
  have hxB : toBar (xK : Idx m₁ m₂ m₃ → K) ∈ HKb T := toBar_mem_HKb (S45.x_mem_Hgen' T)
  have hlx : ∀ u, ED.lam u (toBar (xK : Idx m₁ m₂ m₃ → K)) = 1 := fun u => ED.at_x u
  have hge : 1 ≤ mult l i := by
    set W := HKb T ⊓ LinearMap.ker (ED.lam i)
    obtain ⟨y, hyW, hy⟩ := exists_forall_ne_zero W (fun u => ED.lam u) (Finset.univ.erase i) (by
      intro u hu
      have hne := Finset.ne_of_mem_erase hu
      by_contra hall
      push Not at hall
      obtain ⟨h, hh, hneq⟩ := ED.distinct u i hne
      apply hneq
      have hhB := toBar_mem_HKb hh
      set g := toBar h - ED.lam i (toBar h) • toBar (xK : Idx m₁ m₂ m₃ → K)
      have hgW : g ∈ W := ⟨(HKb T).sub_mem hhB ((HKb T).smul_mem _ hxB), by
        simp [g, LinearMap.mem_ker, map_sub, map_smul, hlx]⟩
      have := hall g hgW
      simp only [g, map_sub, map_smul, hlx, smul_eq_mul, mul_one, sub_eq_zero] at this
      exact this)
    have hf0 := hV y hyW.1 hyW.2
    rw [prodFormula_bar T f ED mult hprod l hyW.1] at hf0
    by_contra h0
    have h0' : mult l i = 0 := by omega
    refine mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun u _ => ?_) hf0
    by_cases hu : u = i
    · rw [hu, h0', pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ (hy u (Finset.mem_erase.2 ⟨hu, Finset.mem_univ _⟩))
  obtain ⟨y, hy, w, hw, hly, hder⟩ := hD
  set P := lineBar (f l) y w
  set R : Polynomial Kb := Polynomial.C (fBar (f l)) *
    ∏ u, (Polynomial.C (ED.lam u y) + Polynomial.X * Polynomial.C (ED.lam u w)) ^ mult l u
  have hPR : P = R := by
    refine Polynomial.funext fun ε => ?_
    rw [lineBar_eval, prodFormula_bar T f ED mult hprod l ((HKb T).add_mem hy ((HKb T).smul_mem _ hw))]
    simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, map_add, map_smul, smul_eq_mul]
  by_contra hne
  have h2 : 2 ≤ mult l i := by omega
  have hdvd : Polynomial.X ^ 2 ∣ R := by
    refine dvd_mul_of_dvd_right ?_ _
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    rw [hly, map_zero, zero_add, mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ h2) _
  obtain ⟨Q, hQ⟩ := hdvd
  apply hder
  rw [hPR, hQ, Polynomial.derivative_mul]
  simp

/-! ## the quarter adapter -/

/-- **named input (geometric part of `prop:w2-planes`(b) at the quarter, through `prop:w3-orbit`(iv))**: for the polar
eigenform `i₀` (`d = 1`, polar on `ℋ_𝒪`), (V) `H_K̄ ∩ ker λ_{i₀}` lies in the zero set of `f_l` and (D) `f_l` has a
simple zero there along some `w ∈ H_K̄` (w2-a6.tex l.1017–1022 at the generic point) -/
def QuarterSimpleZero : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ → ∀ l : Fin 3,
      (∀ y ∈ HKb QM.T, ED.lam i₀ y = 0 → evalBar (SD.f l) y = 0) ∧
      ∃ y ∈ HKb QM.T, ∃ w ∈ HKb QM.T, ED.lam i₀ y = 0 ∧ (lineBar (SD.f l) y w).derivative.eval 0 ≠ 0

/-- **adapter**: `QC2.QuarterMultOne` from `QuarterSimpleZero` (multiplicity one at `i₀`, then Galois constancy) -/
theorem quarterMultOne_of (h : QuarterSimpleZero) : QC2.QuarterMultOne := by
  intro m₁ m₂ m₃ QM SD ED hd i₀ hd1 hpol mult hprod l s hs
  have hf : ∀ l, SD.f l ≠ 0 := fun l => (SD.hf l).2.1.ne_zero
  have hprod' : ProdF QM.T SD.f ED mult := hprod
  obtain ⟨σ, hσ⟩ := (QC2.mem_galOrbit ED i₀ s).1 hs
  rw [mult_eq_of_orbit QM.T SD.f hf ED mult hprod' l σ hσ]
  obtain ⟨hV, hD⟩ := h QM SD ED hd i₀ hd1 hpol l
  exact mult_eq_one_of_simple QM.T SD.f hf ED mult hprod' l i₀ hV hD

end S3.M17Q
