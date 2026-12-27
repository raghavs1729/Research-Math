import P.S45.TangentB
import P.Circle.QActiveStatements
import P.S3.Mult17Spec

/-!
# QD/BQMult — `QuarterSimpleZero` bypassed: multiplicity one from the pointwise form (the circle route)

Theorem A does not prove its counterpart `GraphSimpleZero`; it replaces it by `S3.M17.GraphPointwise`
(`multOneDelta_of_pointwise`, the multiplicity argument `P/S3/Mult17Point.lean`). Here the same at the level of a trio (so for `QM.T`):
* first part: the trio-level algebra (`P/S3/Mult17Quarter.lean` everything before its
  `HKb` section), copied unchanged except the namespace (`exists_sep`, `ProdF`, `linePoly`, `mult_eq_of_orbit`, …);
* `linePoly_map_eq`, `mult_eq_e`, `exists_eval_ne_zero_of_open`: Mult17Point's lemmas with `MatchedMinimum` and
  `Orb.ProjEqProduct` replaced by a trio and `ProdF` (proofs copied, `polyBar ↦ fBar`);
* `PointwiseAt T f ED sℓ l`: the body of `GraphPointwise` at one index (separating `h₀ ∈ H`, open `U`, values `ℓv`,
  (i) `−ℓv(p)` a root of the specialized `minpoly_𝕂(−λ_{sℓ}(h₀))`, (ii) a simple root of the specialized line
  polynomial); `mult_one_of_pointwise : ProdF … → PointwiseAt … → mult l sℓ = 1`;
* `QuarterPointwiseP Pol` (named input, `Pol` = the polar condition, for the assembler `fun ED i => QC2.IsPolarOn ED
  (Hgen _) i`), `QuarterMultOneP Pol` (= `QC2.QuarterMultOne` with `Pol` and the orbit written out), and
  **`quarterMultOneP_of_pointwise : QuarterPointwiseP Pol → QuarterMultOneP Pol`**.
Adapter for the assembler (not compiled here: `P/QC/QC2Orbit.lean` is not in this tree):
`fun h QM SD ED hd i₀ hd1 hpol mult hprod l s hs => quarterMultOneP_of_pointwise _ h QM SD ED hd i₀ hd1 hpol mult
hprod l s ((QC2.mem_galOrbit ED i₀ s).1 hs)` (`QC2.ProdFormula` unfolds to `ProdF`, as in the adapter).
-/

open MvPolynomial Circle

noncomputable section

namespace Circle.BQM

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

/-! ## Mult17Point's argument over a trio -/

open Polynomial in
/-- a nonzero polynomial does not vanish on a nonempty open set (Mult17Point, copied) -/
theorem exists_eval_ne_zero_of_open {ι : Type*} [Fintype ι] (D : MvPolynomial ι ℂ) (hD : D ≠ 0)
    (U : Set (ι → ℂ)) (hU : IsOpen U) (hne : U.Nonempty) : ∃ p ∈ U, MvPolynomial.eval p D ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p₀ hp₀
  by_contra h
  push_neg at h
  apply hD
  have := MvPolynomial.funext_set (p := D) (q := 0) (fun i => Metric.ball (p₀ i) ε)
    (fun i => infinite_of_mem_nhds (p₀ i) (Metric.ball_mem_nhds _ hε)) (fun x hx => by
      rw [map_zero]
      refine h x (hball ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      exact fun i => hx i (Set.mem_univ i))
  exact this

open Polynomial in
/-- the line polynomial over `K̄` (Mult17Point's `linePoly_map_eq`, over a trio) -/
theorem linePoly_map_eq (T : Trio m₁ m₂ m₃) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (ED : EigenData T)
    (mult : Fin 3 → Fin ED.n → ℕ) (hprod : ProdF T f ED mult) (l : Fin 3)
    {h₀ : Idx m₁ m₂ m₃ → K} (hh₀ : h₀ ∈ Hgen T) :
    (linePoly (f l) h₀).map (algebraMap K Kb) =
      Polynomial.C (fBar (f l)) * ∏ u, (Polynomial.X - Polynomial.C (-(ED.lam u (toBar h₀)))) ^ mult l u := by
  have hx : (xK : Idx m₁ m₂ m₃ → K) ∈ Hgen T := S45.x_mem_Hgen' T
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine Set.Infinite.mono (s := Set.range (algebraMap K Kb)) ?_
    (Set.infinite_range_of_injective (algebraMap K Kb).injective)
  rintro _ ⟨ε, rfl⟩
  simp only [Set.mem_setOf_eq, Polynomial.eval_map, Polynomial.eval₂_at_apply, linePoly_eval,
    hprod l _ ((Hgen T).add_mem hh₀ ((Hgen T).smul_mem ε hx)), Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, sub_neg_eq_add]
  refine congrArg _ (Finset.prod_congr rfl fun u _ => ?_)
  rw [lam_add_smul, show ED.lam u (toBar xK) = 1 from ED.at_x u, mul_one, add_comm]

open Polynomial in
/-- **`m_{l,sℓ}` is the multiplicity of the minimal polynomial of `−λ_{sℓ}(h₀)` in `P`** (Mult17Point, over a trio) -/
theorem mult_eq_e (T : Trio m₁ m₂ m₃) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : ∀ l, f l ≠ 0)
    (ED : EigenData T) (mult : Fin 3 → Fin ED.n → ℕ) (hprod : ProdF T f ED mult) (l : Fin 3) (sℓ : Fin ED.n)
    {h₀ : Idx m₁ m₂ m₃ → K} (hh₀ : h₀ ∈ Hgen T)
    (hsep : ∀ s t, s ≠ t → ED.lam s (toBar h₀) ≠ ED.lam t (toBar h₀)) :
    ∃ (e : ℕ) (W : K[X]), linePoly (f l) h₀ = Polynomial.C 1 * minpoly K (-(ED.lam sℓ (toBar h₀))) ^ e * W ∧
      W ≠ 0 ∧ IsCoprime (minpoly K (-(ED.lam sℓ (toBar h₀)))) W ∧ mult l sℓ = e := by
  classical
  have hmap := linePoly_map_eq T f ED mult hprod l hh₀
  set μ : Kb := -(ED.lam sℓ (toBar h₀))
  set P := linePoly (f l) h₀
  have hint : IsIntegral K μ := Algebra.IsIntegral.isIntegral μ
  have hirr := minpoly.irreducible hint
  have hc : fBar (f l) ≠ 0 := fBar_ne_zero (hf l)
  have hprod0 : ∏ u, (Polynomial.X - Polynomial.C (-(ED.lam u (toBar h₀)))) ^ mult l u ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  have hP0 : P ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at hmap
    exact mul_ne_zero (Polynomial.C_ne_zero.2 hc) hprod0 hmap.symm
  have hF := finiteMultiplicity_of_degree_pos_of_monic (degree_pos_of_irreducible hirr) (minpoly.monic hint) hP0
  obtain ⟨W, hW, hndvd⟩ := hF.exists_eq_pow_mul_and_not_dvd
  have hcop : IsCoprime (minpoly K μ) W := (hirr.isCoprime_or_dvd W).resolve_right hndvd
  have hW0 : W ≠ 0 := by rintro rfl; rw [mul_zero] at hW; exact hP0 hW
  refine ⟨multiplicity (minpoly K μ) P, W, by rw [Polynomial.C_1, one_mul]; exact hW, hW0, hcop, ?_⟩
  have hinj : Function.Injective fun u => -(ED.lam u (toBar h₀)) := fun u v huv => by
    by_contra hne; exact hsep u v hne (neg_inj.1 huv)
  have e1 : (P.map (algebraMap K Kb)).rootMultiplicity μ = mult l sℓ := by
    rw [hmap, rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.2 hc) hprod0), Polynomial.rootMultiplicity_C, zero_add]
    exact rootMult_prod (fun u => -(ED.lam u (toBar h₀))) hinj (mult l) sℓ
  have hQm : (minpoly K μ).map (algebraMap K Kb) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hWm : W.map (algebraMap K Kb) ≠ 0 := Polynomial.map_ne_zero hW0
  have hsepQ : ((minpoly K μ).map (algebraMap K Kb)).Separable := (hirr.separable).map
  have hrootQ : ((minpoly K μ).map (algebraMap K Kb)).IsRoot μ := by
    rw [IsRoot, Polynomial.eval_map_algebraMap, minpoly.aeval]
  have hQ1 : ((minpoly K μ).map (algebraMap K Kb)).rootMultiplicity μ = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hsepQ μ) ((rootMultiplicity_pos hQm).2 hrootQ)
  have hW1 : (W.map (algebraMap K Kb)).rootMultiplicity μ = 0 := by
    apply rootMultiplicity_eq_zero
    intro hWr
    obtain ⟨a, b, hab⟩ := hcop.map (Polynomial.mapRingHom (algebraMap K Kb))
    have := congrArg (Polynomial.eval μ) hab
    simp only [Polynomial.coe_mapRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at this
    rw [hrootQ.eq_zero, hWr.eq_zero] at this
    simp at this
  have e2 : (P.map (algebraMap K Kb)).rootMultiplicity μ = multiplicity (minpoly K μ) P := by
    conv_lhs => rw [hW]
    rw [Polynomial.map_mul, Polynomial.map_pow,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hQm) hWm), hW1, add_zero,
      ← Polynomial.count_roots, Polynomial.roots_pow, Multiset.count_nsmul, Polynomial.count_roots, hQ1, mul_one]
  rw [← e1, e2]

/-- **the pointwise form at one index** (the body of `S3.M17.GraphPointwise`, over a trio): a separating `h₀ ∈ H`, a
nonempty open set `U` of points and values `ℓv(p)` with (i) `−ℓv(p)` a root of the specialization of
`minpoly_𝕂(−λ_{sℓ}(h₀))`, (ii) `−ℓv(p)` a simple root of `ε ↦ f_l(z, h₀(p) + εx)` -/
def PointwiseAt (T : Trio m₁ m₂ m₃) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (ED : EigenData T)
    (sℓ : Fin ED.n) (l : Fin 3) : Prop :=
  ∃ h₀ ∈ Hgen T, (∀ s t, s ≠ t → ED.lam s (toBar h₀) ≠ ED.lam t (toBar h₀)) ∧
    ∃ (U : Set (ZX m₁ m₂ m₃ → ℂ)) (ℓv : (ZX m₁ m₂ m₃ → ℂ) → ℂ), IsOpen U ∧ U.Nonempty ∧
      (∀ p ∈ U, ∀ Qp, S3.M17.PolyAt p (minpoly (Kzx m₁ m₂ m₃) (-(ED.lam sℓ (toBar h₀)))) Qp →
        Qp.IsRoot (-ℓv p)) ∧
      (∀ p ∈ U, ∀ Pp, S3.M17.PolyAt p (linePoly (f l) h₀) Pp → Pp.rootMultiplicity (-ℓv p) = 1)

/-- **multiplicity one from the pointwise form** (Mult17Point's `graphMultOne_of_pointwise`, at one index of a trio) -/
theorem mult_one_of_pointwise (T : Trio m₁ m₂ m₃) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : ∀ l, f l ≠ 0)
    (ED : EigenData T) (mult : Fin 3 → Fin ED.n → ℕ) (hprod : ProdF T f ED mult) (l : Fin 3) (sℓ : Fin ED.n)
    (h : PointwiseAt T f ED sℓ l) : mult l sℓ = 1 := by
  obtain ⟨h₀, hh₀, hsep, U, ℓv, hU, hUne, hi, hii⟩ := h
  obtain ⟨e, W, hP, hW0, hcop, he⟩ := mult_eq_e T f hf ED mult hprod l sℓ hh₀ hsep
  have hint : IsIntegral (Kzx m₁ m₂ m₃) (-(ED.lam sℓ (toBar h₀))) := Algebra.IsIntegral.isIntegral _
  obtain ⟨D, hD, hDp⟩ := S3.M17.specTransfer1 (σ := ZX m₁ m₂ m₃) _ _ W 1 e hP one_ne_zero (minpoly.ne_zero hint)
    hW0 ((minpoly.irreducible hint).separable) hcop
  obtain ⟨p, hpU, hpD⟩ := exists_eval_ne_zero_of_open D hD U hU hUne
  obtain ⟨Pp, Qp, hPp, hQp, -, hmult⟩ := hDp p hpD
  rw [he, ← hmult (-ℓv p) (hi p hpU Qp hQp), hii p hpU Pp hPp]

/-- **on the whole Galois orbit** -/
theorem mult_one_orbit (T : Trio m₁ m₂ m₃) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : ∀ l, f l ≠ 0)
    (ED : EigenData T) (mult : Fin 3 → Fin ED.n → ℕ) (hprod : ProdF T f ED mult) (l : Fin 3) (i₀ s : Fin ED.n)
    (h : PointwiseAt T f ED i₀ l) (hs : ∃ σ : Kb ≃ₐ[K] Kb, ∀ g ∈ Hgen T, ED.lam s (toBar g) = σ (ED.lam i₀ (toBar g))) :
    mult l s = 1 := by
  obtain ⟨σ, hσ⟩ := hs
  rw [mult_eq_of_orbit T f hf ED mult hprod l σ hσ]
  exact mult_one_of_pointwise T f hf ED mult hprod l i₀ h

/-! ## the quarter: named input and consumer with the polar condition as a parameter -/

/-- **named input** (the quarter counterpart of `S3.M17.GraphPointwise`, replacing `S3.M17Q.QuarterSimpleZero`): for the
polar eigenform `i₀` (`Pol`; for the assembler `QC2.IsPolarOn ED (Hgen QM.T)`) of eigen-data without padded indices,
the pointwise form on every list -/
def QuarterPointwiseP (Pol : ∀ {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T), Fin ED.n → Prop) : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → Pol ED i₀ → ∀ l : Fin 3, PointwiseAt QM.T SD.f ED i₀ l

/-- `QC2.QuarterMultOne` with the polar condition `Pol` and the orbit membership written out -/
def QuarterMultOneP (Pol : ∀ {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T), Fin ED.n → Prop) : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → Pol ED i₀ →
      ∀ mult, ProdF QM.T SD.f ED mult → ∀ l, ∀ s : Fin ED.n,
        (∃ σ : Kbar m₁ m₂ m₃ ≃ₐ[Kzx m₁ m₂ m₃] Kbar m₁ m₂ m₃,
          ∀ g ∈ Hgen QM.T, ED.lam s (toBar g) = σ (ED.lam i₀ (toBar g))) → mult l s = 1

/-- **`QuarterMultOneP` from `QuarterPointwiseP`** -/
theorem quarterMultOneP_of_pointwise (Pol : ∀ {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T), Fin ED.n → Prop)
    (h : QuarterPointwiseP Pol) : QuarterMultOneP Pol :=
  fun QM SD ED hd i₀ hd1 hpol mult hprod l s hs =>
    mult_one_orbit QM.T SD.f (fun l => (SD.hf l).2.1.ne_zero) ED mult hprod l i₀ s (h QM SD ED hd i₀ hd1 hpol l) hs

end Circle.BQM
