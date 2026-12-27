import P.S3.Mult17Orbit

/-!
# S3/Mult17Simple — B3.17(b): multiplicity one from a simple zero along `ker ℓ` (generic point)

Source: w2-a6.tex l.1017–1024 (proof of `prop:w2-planes`(b)): "Restrict `f_i` to `H` near `y ∈ H₀ ⊂ H`: `f_i(y_i) = 0`,
and the derivative along `w` is proportional to `ν_i(w) = b_i ≠ 0`; so the zero at `y` is simple. The hyperplane
`H₀ = ker ℓ` of `H` lies in the zero set … So `ℓ` occurs in `f_i|_H` with multiplicity exactly one."

Here these two sentences are the named input `GraphSimpleZero`, at the generic point (over `K̄`, `H_K̄ = K̄·H`; the
source reaches the generic point through the embedding of `K` into meromorphic germs, l.1003–1005):
* (V) `f_l(z, y) = 0` for every `y ∈ H_K̄` with `λ_{sℓ}(y) = 0`;
* (D) some `y ∈ H_K̄` with `λ_{sℓ}(y) = 0` and `w ∈ H_K̄` with `∂_ε f_l(z, y + εw)|_{ε=0} ≠ 0`.
Proved here: the product formula extends from `H` to `H_K̄` (`prodFormula_bar`, polynomial identity on `K^r`), and
(V) ⇒ `m ≥ 1` (a point of `ker λ_{sℓ}` off the other forms, which are not proportional to `λ_{sℓ}`), (D) ⇒ `m ≤ 1`
(`mult_eq_one_of_simple`). So `GraphSimpleZero ⇒ GraphMultOne` (`graphMultOne_of`), and `MultOneDelta` for the orbit
(`multOneDelta_of'`, the consumer form). Conversely `GraphMultOne` and the product formula give (V), (D): the input is
not stronger than the statement it replaces; it is the source's own geometric content.
-/

open Circle S3.O15

noncomputable section

namespace S3.M17

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- `H ⊗ K̄` inside `K̄^D` -/
def HKb (T : Trio m₁ m₂ m₃) : Submodule Kb (Idx m₁ m₂ m₃ → Kb) :=
  Submodule.span Kb (toBar '' (Hgen T : Set (Idx m₁ m₂ m₃ → K)))

/-- `z` in `K̄` -/
def zB : Kb := algebraMap K Kb (genPt (none : ZX m₁ m₂ m₃))

/-- `f(z, g)` for `g` over `K̄` -/
def evalBar (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (g : Idx m₁ m₂ m₃ → Kb) : Kb :=
  MvPolynomial.aeval (fun o => Option.elim o zB g) f

theorem evalBar_toBar (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (h : Idx m₁ m₂ m₃ → K) :
    evalBar f (toBar h) = algebraMap K Kb (evalAtVec f h) := by
  rw [evalAtVec, ← MvPolynomial.aeval_algebraMap_apply, evalBar]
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

/-- **the product formula on `H ⊗ K̄`** -/
theorem prodFormula_bar (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (mult : Fin 3 → Fin ED.n → ℕ) (hprod : Orb.ProjEqProduct MM S3 ED mult) (l : Fin 3)
    {g : Idx m₁ m₂ m₃ → Kb} (hg : g ∈ HKb MM.T) :
    evalBar (S3.f l) g = polyBar (S3.f l) * ∏ u, ED.lam u g ^ mult l u := by
  classical
  set H := Hgen MM.T
  set r := Module.finrank K H
  let b := Module.finBasis K H
  let v : Fin r → Idx m₁ m₂ m₃ → Kb := fun i => toBar (b i : Idx m₁ m₂ m₃ → K)
  have hspan : HKb MM.T ≤ Submodule.span Kb (Set.range v) := by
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
  -- the two sides as polynomials in the coordinates
  set Φ₁ : MvPolynomial (Fin r) Kb := MvPolynomial.aeval (fun o => Option.elim o (MvPolynomial.C zB)
    (fun a => ∑ i, MvPolynomial.X i * MvPolynomial.C (v i a))) (S3.f l)
  set Φ₂ : MvPolynomial (Fin r) Kb := MvPolynomial.C (polyBar (S3.f l)) *
    ∏ u, (∑ i, MvPolynomial.C (ED.lam u (v i)) * MvPolynomial.X i) ^ mult l u
  have hΦ₁ : ∀ c : Fin r → Kb, MvPolynomial.eval c Φ₁ = evalBar (S3.f l) (∑ i, c i • v i) := by
    intro c
    have h := MvPolynomial.comp_aeval (R := ℂ) (fun o => Option.elim o (MvPolynomial.C (zB (m₁ := m₁) (m₂ := m₂)
      (m₃ := m₃))) (fun a => ∑ i, MvPolynomial.X i * MvPolynomial.C (v i a)))
      ((MvPolynomial.aeval c : MvPolynomial (Fin r) Kb →ₐ[Kb] Kb).restrictScalars ℂ)
    have := congrArg (fun φ => φ (S3.f l)) h
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
    show MvPolynomial.eval c (MvPolynomial.aeval (fun o => Option.elim o (MvPolynomial.C zB)
      (fun a => ∑ i, MvPolynomial.X i * MvPolynomial.C (v i a))) (S3.f l)) = _
    rw [← MvPolynomial.coe_aeval_eq_eval]
    erw [this]
    rw [evalBar]
    congr 2
    funext o
    rcases o with _ | a
    · simp
    · simp [Finset.sum_apply]
  have hΦ₂ : ∀ c : Fin r → Kb, MvPolynomial.eval c Φ₂ =
      polyBar (S3.f l) * ∏ u, ED.lam u (∑ i, c i • v i) ^ mult l u := by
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
theorem mult_eq_one_of_simple (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (mult : Fin 3 → Fin ED.n → ℕ) (hprod : Orb.ProjEqProduct MM S3 ED mult) (l : Fin 3) (sℓ : Fin ED.n)
    (hV : ∀ y ∈ HKb MM.T, ED.lam sℓ y = 0 → evalBar (S3.f l) y = 0)
    (hD : ∃ y ∈ HKb MM.T, ∃ w ∈ HKb MM.T, ED.lam sℓ y = 0 ∧ (lineBar (S3.f l) y w).derivative.eval 0 ≠ 0) :
    mult l sℓ = 1 := by
  classical
  have hc : polyBar (S3.f l) ≠ 0 := polyBar_ne_zero (S3.hf l).2.1.ne_zero
  have hxB : toBar (xK : Idx m₁ m₂ m₃ → K) ∈ HKb MM.T := toBar_mem_HKb (S45.x_mem_Hgen' MM.T)
  have hlx : ∀ u, ED.lam u (toBar (xK : Idx m₁ m₂ m₃ → K)) = 1 := fun u => lamK_x ED u
  -- `m ≥ 1`
  have hge : 1 ≤ mult l sℓ := by
    set W := HKb MM.T ⊓ LinearMap.ker (ED.lam sℓ)
    obtain ⟨y, hyW, hy⟩ := exists_forall_ne_zero W (fun u => ED.lam u) (Finset.univ.erase sℓ) (by
      intro u hu
      have hne := Finset.ne_of_mem_erase hu
      by_contra hall
      push Not at hall
      apply hne
      apply eq_of_lam_eq ED
      intro h hh
      have hhB := toBar_mem_HKb hh
      set g := toBar h - ED.lam sℓ (toBar h) • toBar (xK : Idx m₁ m₂ m₃ → K)
      have hgW : g ∈ W := ⟨(HKb MM.T).sub_mem hhB ((HKb MM.T).smul_mem _ hxB), by
        simp [g, LinearMap.mem_ker, map_sub, map_smul, hlx]⟩
      have := hall g hgW
      simp only [g, map_sub, map_smul, hlx, smul_eq_mul, mul_one, sub_eq_zero] at this
      exact this)
    have hf := hV y hyW.1 hyW.2
    rw [prodFormula_bar MM S3 ED mult hprod l hyW.1] at hf
    by_contra h0
    have h0' : mult l sℓ = 0 := by omega
    refine mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun u _ => ?_) hf
    by_cases hu : u = sℓ
    · rw [hu, h0', pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ (hy u (Finset.mem_erase.2 ⟨hu, Finset.mem_univ _⟩))
  -- `m ≤ 1`
  obtain ⟨y, hy, w, hw, hly, hder⟩ := hD
  set P := lineBar (S3.f l) y w
  set R : Polynomial Kb := Polynomial.C (polyBar (S3.f l)) *
    ∏ u, (Polynomial.C (ED.lam u y) + Polynomial.X * Polynomial.C (ED.lam u w)) ^ mult l u
  have hPR : P = R := by
    refine Polynomial.funext fun ε => ?_
    rw [lineBar_eval, prodFormula_bar MM S3 ED mult hprod l ((HKb MM.T).add_mem hy ((HKb MM.T).smul_mem _ hw))]
    simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, map_add, map_smul, smul_eq_mul]
  by_contra hne
  have h2 : 2 ≤ mult l sℓ := by omega
  have hdvd : Polynomial.X ^ 2 ∣ R := by
    refine dvd_mul_of_dvd_right ?_ _
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ sℓ))
    rw [hly, map_zero, zero_add, mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ h2) _
  obtain ⟨Q, hQ⟩ := hdvd
  apply hder
  rw [hPR, hQ, Polynomial.derivative_mul]
  simp

/-- **named input (geometric part of B3.17(b), the source's two sentences at the generic point)**: for the graph
eigenform `sℓ`, (V) `H_K̄ ∩ ker λ_{sℓ}` lies in the zero set of `f_l`, and (D) `f_l` has a simple zero there along some
`w ∈ H_K̄` (w2-a6.tex l.1017–1022) -/
def GraphSimpleZero : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ → ∀ l : Fin 3,
      (∀ y ∈ HKb MM.T, ED.lam sℓ y = 0 → evalBar (S3.f l) y = 0) ∧
      ∃ y ∈ HKb MM.T, ∃ w ∈ HKb MM.T, ED.lam sℓ y = 0 ∧ (lineBar (S3.f l) y w).derivative.eval 0 ≠ 0

theorem graphMultOne_of (h : GraphSimpleZero) : GraphMultOne := by
  intro m₁ m₂ m₃ MM S3 ED hd sℓ hsℓ mult hprod l
  obtain ⟨hV, hD⟩ := h MM S3 ED hd sℓ hsℓ l
  exact mult_eq_one_of_simple MM S3 ED mult hprod l sℓ hV hD

/-- **B3.17(b)** in the consumer form of `S3.O15.activeOrbitInputD_of` (`hM`), from `GraphSimpleZero` -/
theorem multOneDelta_of' (h : GraphSimpleZero) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ → Orb.MultOneDelta MM S3 ED (orbitFinset ED sℓ) :=
  multOneDelta_of (graphMultOne_of h)

end S3.M17
