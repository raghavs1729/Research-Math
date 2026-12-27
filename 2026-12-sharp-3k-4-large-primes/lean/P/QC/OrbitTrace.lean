import P.QC.OrbitFrame
import P.Linalg.TensorFacts

/-!
# QC/OrbitTrace — the trace identity of `IsQuarterActive` from the product formula (Q26)

* `coeff_line`: for `f ∈ R[σ]`, the polynomial `t ↦ f(a + t b)` has constant term `f(a)` and linear
  coefficient `Σ_i ∂_i f(a) b_i`;
* `genX_mem_Hgen`: the tautological vector `x` lies in `H = ker ω(z,x)`;
* `trace_of_prod`: if `f(z, h) = f(z, x) ∏_s λ_s(h)^{m_s}` on `H` (`projEq_on_kernel` form), then
  `Σ_b ∂_b f · Y_b = f · Σ_s m_s λ_s(Y)` for every polynomial kernel field `Y` (differentiate at `x`);
* `isQuarterActive_of_prod`: `IsQuarterActive` from the orbit, `d = 1` on `Δ`, nonvanishing of `Δ` on `𝒰`,
  the product formula, and multiplicity one on `Δ` (the inputs `ProjEqInput`, `MultOneDelta` of the positive
  plane's orbit).
-/

open Polynomial Finset

noncomputable section

namespace Circle.QC

/-- **the line through `a` in direction `b`** -/
theorem coeff_line {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ] (f : MvPolynomial σ R)
    (a b : σ → R) :
    (MvPolynomial.eval₂ Polynomial.C (fun i => C (a i) + C (b i) * X) f).coeff 0 = MvPolynomial.eval a f ∧
    (MvPolynomial.eval₂ Polynomial.C (fun i => C (a i) + C (b i) * X) f).coeff 1 =
      ∑ i, MvPolynomial.eval a (MvPolynomial.pderiv i f) * b i := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [coeff_C]
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, coeff_add, map_add, hp.1, hq.1, hp.2, hq.2, add_mul,
      Finset.sum_add_distrib, and_self]
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.eval_X]
    set P := MvPolynomial.eval₂ Polynomial.C (fun i => C (a i) + C (b i) * X) p
    have h0 : (P * (C (a i) + C (b i) * X)).coeff 0 = P.coeff 0 * a i := by
      rw [mul_add, coeff_add, coeff_mul_C, ← mul_assoc, coeff_mul_X_zero, add_zero]
    have h1 : (P * (C (a i) + C (b i) * X)).coeff 1 = P.coeff 1 * a i + P.coeff 0 * b i := by
      rw [mul_add, coeff_add, coeff_mul_C, ← mul_assoc, coeff_mul_X, coeff_mul_C]
    refine ⟨by rw [h0, hp.1], ?_⟩
    rw [h1, hp.1, hp.2]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.pderiv_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm]
    congr 1
    · simp [Pi.single_apply, mul_comm]
    · exact Finset.sum_congr rfl fun j _ => by ring

variable {R' : Type*} [CommRing R']

variable {m₁ m₂ m₃ : ℕ}

/-- the tautological vector `x` -/
def genX : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun v => genPt (some v)

theorem genX_mem_Hgen (T : Trio m₁ m₂ m₃) : genX ∈ Hgen T := by
  show (omegaGen T).mulVecLin genX = 0
  rw [Matrix.mulVecLin_apply]
  funext v
  simp only [omegaGen, Matrix.mulVec, dotProduct, contract, Pi.zero_apply, Trio.tauZ]
  set τ := altExtend fun i j k => (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ (-(T.K i j k))
  set S := ∑ w, (∑ u, genPt (some u) * τ u v w) * genPt (some w)
  have h13 : ∀ u w, τ u v w = -τ w v u := fun u w => by
    simp only [τ]
    rw [altExtend_swap12 _ u v w, altExtend_swap23 _ v u w, altExtend_swap12 _ v w u]; ring
  have hS : S = -S := by
    simp only [S, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h13 a b]; ring
  have h2 : (2 : Kzx m₁ m₂ m₃) ≠ 0 := by
    rw [show (2 : Kzx m₁ m₂ m₃) = algebraMap ℂ (Kzx m₁ m₂ m₃) 2 from (map_ofNat _ 2).symm]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have : (2 : Kzx m₁ m₂ m₃) * S = 0 := by linear_combination hS
  exact (mul_eq_zero.1 this).resolve_left h2

theorem coeff1_mul (A B : R'[X]) : (A * B).coeff 1 = A.coeff 0 * B.coeff 1 + A.coeff 1 * B.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp

theorem coeff_prod_one_add {ι' : Type*} (s : Finset ι') (c : ι' → R') (m : ι' → ℕ) :
    (∏ i ∈ s, (1 + C (c i) * X) ^ m i).coeff 0 = 1 ∧
      (∏ i ∈ s, (1 + C (c i) * X) ^ m i).coeff 1 = ∑ i ∈ s, (m i : R') * c i := by
  classical
  have hpow : ∀ (a : R') (n : ℕ), ((1 + C a * X) ^ n).coeff 0 = 1 ∧ ((1 + C a * X) ^ n).coeff 1 = n * a := by
    intro a n
    induction n with
    | zero => simp [coeff_one]
    | succ n ih =>
      rw [pow_succ, coeff1_mul, mul_coeff_zero, ih.1, ih.2]
      refine ⟨by simp, ?_⟩
      simp [coeff_one, coeff_C, coeff_X]; push_cast; ring
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, coeff1_mul, mul_coeff_zero, ih.1, ih.2, (hpow _ _).1,
      (hpow _ _).2]
    exact ⟨by simp, by ring⟩

theorem gen_eval (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    MvPolynomial.eval₂ (algebraMap ℂ (Kzx m₁ m₂ m₃)) genPt p = algebraMap _ (Kzx m₁ m₂ m₃) p := by
  have := MvPolynomial.eval₂_comp_left (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃))
    MvPolynomial.C MvPolynomial.X p
  rw [MvPolynomial.eval₂_eta] at this
  rw [this, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  rfl

/-- the line `x + t Y` through the generic point, as a polynomial in `t` over `K̄` -/
def linePoly (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Yb : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) : (Kbar m₁ m₂ m₃)[X] :=
  MvPolynomial.eval₂ Polynomial.C
    (fun o => C (algebraMap _ (Kbar m₁ m₂ m₃) (genPt o : Kzx m₁ m₂ m₃)) +
      C (algebraMap _ (Kbar m₁ m₂ m₃) (Option.elim o (0 : Kzx m₁ m₂ m₃) Yb)) * X)
    (MvPolynomial.map (algebraMap ℂ (Kbar m₁ m₂ m₃)) f)

theorem linePoly_eval (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Yb : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)
    (c : Kzx m₁ m₂ m₃) :
    (linePoly f Yb).eval (algebraMap _ (Kbar m₁ m₂ m₃) c) =
      algebraMap _ (Kbar m₁ m₂ m₃) (MvPolynomial.eval₂ (algebraMap ℂ (Kzx m₁ m₂ m₃))
        (fun o => Option.elim o (genPt (none : ZX m₁ m₂ m₃)) (genX + c • Yb)) f) := by
  rw [linePoly, ← coe_evalRingHom, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map,
    MvPolynomial.eval₂_comp_left, ← IsScalarTower.algebraMap_eq]
  rw [show (evalRingHom (algebraMap _ (Kbar m₁ m₂ m₃) c)).comp Polynomial.C = RingHom.id _ by
    ext; simp, RingHom.id_comp]
  congr 1
  funext o
  cases o with
  | none => simp
  | some b =>
    simp only [Function.comp_apply, Option.elim, genX, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
      map_mul, coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X]
    ring

/-- **the trace identity from the product formula** -/
theorem trace_of_prod {T : Trio m₁ m₂ m₃} (ED : EigenData T) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (mult : Fin ED.n → ℕ)
    (hprod : ∀ h ∈ Hgen T, algebraMap _ (Kbar m₁ m₂ m₃)
          (MvPolynomial.eval₂ (algebraMap ℂ (Kzx m₁ m₂ m₃))
            (fun o => Option.elim o (genPt (none : ZX m₁ m₂ m₃)) h) f) =
        algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) f) * ∏ s, ED.lam s (toBar h) ^ mult s)
    (Yb : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) (hY : Yb ∈ Hgen T) :
    ∑ b, algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) (MvPolynomial.pderiv (some b) f)) *
        algebraMap _ (Kbar m₁ m₂ m₃) (Yb b) =
      algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) f) *
        ∑ s, (mult s : Kbar m₁ m₂ m₃) * ED.lam s (toBar Yb) := by
  set ι := algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)
  have hinj : Function.Injective ι := (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).injective
  set R : (Kbar m₁ m₂ m₃)[X] := C (ι (algebraMap _ (Kzx m₁ m₂ m₃) f)) *
    ∏ s, (1 + C (ED.lam s (toBar Yb)) * X) ^ mult s
  have hPR : linePoly f Yb = R := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono (s := Set.range ι)
    · rintro _ ⟨c, rfl⟩
      simp only [Set.mem_setOf_eq]
      rw [linePoly_eval, hprod _ (Submodule.add_mem _ (genX_mem_Hgen T) (Submodule.smul_mem _ c hY))]
      simp only [R, eval_mul, eval_C, eval_prod, eval_pow, eval_add, eval_one, eval_X]
      congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      have hx := ED.at_x s
      have : toBar (genX + c • Yb) = toBar (fun v => genPt (some v)) + ι c • toBar Yb := by
        funext a; simp [toBar, genX, ι, Algebra.smul_def]
      rw [this, map_add, map_smul, hx, smul_eq_mul, mul_comm]
    · haveI : Infinite (Kzx m₁ m₂ m₃) := Infinite.of_injective _ (algebraMap ℂ (Kzx m₁ m₂ m₃)).injective
      exact Set.infinite_range_of_injective hinj
  have hc1 := (coeff_line (MvPolynomial.map (algebraMap ℂ (Kbar m₁ m₂ m₃)) f)
    (fun o => ι (genPt o : Kzx m₁ m₂ m₃)) (fun o => ι (Option.elim o (0 : Kzx m₁ m₂ m₃) Yb))).2
  have hdef : linePoly f Yb = MvPolynomial.eval₂ Polynomial.C
      (fun o => C ((fun o => ι (genPt o : Kzx m₁ m₂ m₃)) o) + C ((fun o => ι (Option.elim o (0 : Kzx m₁ m₂ m₃) Yb)) o) * X)
      (MvPolynomial.map (algebraMap ℂ (Kbar m₁ m₂ m₃)) f) := rfl
  rw [← hdef, hPR] at hc1
  have hR1 := (coeff_prod_one_add Finset.univ (fun s => ED.lam s (toBar Yb)) mult).2
  rw [show R.coeff 1 = ι (algebraMap _ (Kzx m₁ m₂ m₃) f) * ∑ s, (mult s : Kbar m₁ m₂ m₃) *
      ED.lam s (toBar Yb) by rw [coeff_C_mul, hR1]] at hc1
  rw [Fintype.sum_option] at hc1
  simp only [Option.elim, map_zero, mul_zero, zero_add] at hc1
  rw [hc1]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, IsScalarTower.algebraMap_eq ℂ (Kzx m₁ m₂ m₃),
    ← gen_eval]
  exact MvPolynomial.eval₂_comp_left ι (algebraMap ℂ (Kzx m₁ m₂ m₃)) genPt _

theorem pderiv_onlyList {l : Fin 3} {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList l f)
    {a : Idx m₁ m₂ m₃} (ha : listOf a ≠ l) : MvPolynomial.pderiv (some a) f = 0 := by
  apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
  rw [MvPolynomial.mem_vars_iff_mem_support]
  rintro ⟨d, hd, hda⟩
  exact ha (hf d hd a (Finsupp.mem_support_iff.1 hda))

/-- **`IsQuarterActive` from the product formula with multiplicity one on `Δ`** -/
theorem isQuarterActive_of_prod (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) (horb : ED.IsOrbit ↑Δ) (hd : ∀ s ∈ Δ, ED.d s = 1)
    (hnz : ∀ s ∈ Δ, ∃ Y ∈ quarterU ED Δ, ED.lam s (toBar Y) ≠ 0)
    (mult : Fin 3 → Fin ED.n → ℕ)
    (hprod : ∀ l, ∀ h ∈ Hgen QM.T, algebraMap _ (Kbar m₁ m₂ m₃)
          (MvPolynomial.eval₂ (algebraMap ℂ (Kzx m₁ m₂ m₃))
            (fun o => Option.elim o (genPt (none : ZX m₁ m₂ m₃)) h) (S3.f l)) =
        algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) (S3.f l)) *
          ∏ s, ED.lam s (toBar h) ^ mult l s)
    (hmult : ∀ l, ∀ s ∈ Δ, mult l s = 1) :
    IsQuarterActive QM S3 ED Δ := by
  refine isQuarterActive_of QM S3 ED Δ horb hd hnz fun Y hY hU l => ?_
  set Yb : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)
  have htr := trace_of_prod ED (S3.f l) (mult l) (hprod l) Yb hY
  have honly : OnlyList l (S3.f l) := (S3.hf l).1.1
  rw [map_sum, map_sum]
  simp only [map_mul]
  rw [Finset.sum_filter]
  have hL : ∀ a, (if listOf a = l then
      algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) (MvPolynomial.pderiv (some a) (S3.f l))) *
        algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) else 0) =
      algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) (MvPolynomial.pderiv (some a) (S3.f l))) *
        algebraMap _ (Kbar m₁ m₂ m₃) (Yb a) := by
    intro a
    split_ifs with ha
    · rfl
    · rw [pderiv_onlyList honly ha]; simp
  rw [Finset.sum_congr rfl fun a _ => hL a, htr]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ Δ)]
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [hmult l s hs]; simp
  · intro s _ hs
    rw [lam_quarterU ED Δ hs hU, mul_zero]

end Circle.QC
