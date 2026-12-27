import P.S5.TangFinal
import P.S5.GermRank
import P.S5.PsiEven
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# S5/CylAlg — from one point of maximal rank on the cylinder to `CylinderRank'`

If `(z₀, x₀)`, `z₀ ≠ 0`, lies on `f = 0` and `ω(z₀, x₀)` has rank `2r`, then a `2r`-minor `m(z, x)` of
`z^{Kmax} ω` is nonzero there. Freeze the other two lists at their values in `x₀`:
`g₀(z, x_i) = m(z, x_i, x₀_{others})`; `f ∤ g₀` (as `g₀(z₀, x₀) ≠ 0 = f(z₀, x₀)`), so some
`x`-homogeneous component `g` of `g₀` is not divisible by `f`. Where `g(z, x) ≠ 0`, the polynomial
`λ ↦ g₀(z, λ x_i)` is nonzero, so `m(z, λ x_i, x₀') ≠ 0` for some `λ ≠ 0`, and by homogeneity of the
minor `m(z, x_i, λ⁻¹ x₀') ≠ 0`: rank `2r` with list `i` equal to `x_i`.
-/

open Polynomial Matrix Finset

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- `z^{Kmax} ω` evaluated -/
theorem omegaPoly_eval (T : Trio m₁ m₂ m₃) (z : ℂ) (hz : z ≠ 0) (x : Idx m₁ m₂ m₃ → ℂ) :
    (omegaPoly T).map (MvPolynomial.eval (fun o => Option.elim o z x)) =
      (z ^ (kMax T).toNat) • omegaAt T z x := by
  set Xf : Idx m₁ m₂ m₃ → ℂ[X] := fun a => C (x a)
  have hx : evalFamily Xf z = x := by funext a; simp [Xf, evalFamily]
  have h := omegaT_eval T 1 Xf z hz
  rw [hx, pow_one] at h
  rw [← h, omegaT, Matrix.map_map]
  congr 1
  funext p
  show MvPolynomial.eval _ p = Polynomial.eval z (MvPolynomial.aeval _ p)
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, Xf]

/-- a minor of `z^{Kmax} ω` as a polynomial in `(z, x)` -/
def minorZX (T : Trio m₁ m₂ m₃) {k : ℕ} (e : Fin k → Idx m₁ m₂ m₃) : MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
  ((omegaPoly T).submatrix e e).det

theorem evalZX_minorZX (T : Trio m₁ m₂ m₃) {k : ℕ} (e : Fin k → Idx m₁ m₂ m₃) (z : ℂ) (hz : z ≠ 0)
    (x : Idx m₁ m₂ m₃ → ℂ) :
    evalZX (z, x) (minorZX T e) = (z ^ (kMax T).toNat) ^ k * ((omegaAt T z x).submatrix e e).det := by
  rw [evalZX, minorZX, ← det_sub_map, omegaPoly_eval T z hz x, det_sub_smul]

theorem omegaAt_smul (T : Trio m₁ m₂ m₃) (z c : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    omegaAt T z (c • x) = c • omegaAt T z x := by
  ext v w
  simp only [omegaAt, contract, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- the weight `w(z) = 0`, `w(x_a) = 1` -/
def wX : ZX m₁ m₂ m₃ → ℕ := fun o => Option.elim o 0 (fun _ => 1)

theorem weight_wX (c : ZX m₁ m₂ m₃ →₀ ℕ) :
    Finsupp.weight (wX (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) c = ∑ a : Idx m₁ m₂ m₃, c (some a) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fintype.sum_option]
  simp [wX]

/-- evaluation of an `x`-homogeneous polynomial at a scaled point -/
theorem evalZX_smul_of_homog (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (d : ℕ)
    (hp : p.IsWeightedHomogeneous wX d) (z c : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    evalZX (z, c • x) p = c ^ d * evalZX (z, x) p := by
  classical
  rw [evalZX, evalZX, MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hw := hp (MvPolynomial.mem_support_iff.mp hb)
  rw [weight_wX] at hw
  rw [← hw, Fintype.prod_option, Fintype.prod_option]
  simp only [Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

/-- `OnlyList` is closed under the ring operations -/
theorem onlyList_mul {l : Fin 3} {p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hp : OnlyList l p)
    (hq : OnlyList l q) : OnlyList l (p * q) := by
  classical
  intro c hc a ha
  obtain ⟨c1, hc1, c2, hc2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hc)
  simp only [Finsupp.coe_add, Pi.add_apply] at ha
  by_cases h1 : c1 (some a) = 0
  · rw [h1, zero_add] at ha; exact hq c2 hc2 a ha
  · exact hp c1 hc1 a h1

theorem onlyList_add {l : Fin 3} {p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hp : OnlyList l p)
    (hq : OnlyList l q) : OnlyList l (p + q) := by
  classical
  intro c hc a ha
  rcases Finset.mem_union.mp (MvPolynomial.support_add hc) with h | h
  · exact hp c h a ha
  · exact hq c h a ha

theorem onlyList_C (l : Fin 3) (r : ℂ) : OnlyList l (MvPolynomial.C r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) := by
  classical
  intro c hc a ha
  rw [MvPolynomial.support_C] at hc
  split_ifs at hc
  · simp at hc
  · rw [Finset.mem_singleton.mp hc] at ha; exact absurd rfl ha

theorem onlyList_X (l : Fin 3) (o : ZX m₁ m₂ m₃) (ho : ∀ a, o = some a → listOf a = l) :
    OnlyList l (MvPolynomial.X o : MvPolynomial (ZX m₁ m₂ m₃) ℂ) := by
  classical
  intro c hc a ha
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hc
  subst hc
  rw [Finsupp.single_apply] at ha
  split_ifs at ha with h
  · exact ho a h.symm
  · exact absurd rfl ha

/-- freeze the variables off list `i` at `x₀` -/
def freezeV (i : Fin 3) (x₀ : Idx m₁ m₂ m₃ → ℂ) : ZX m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ
  | none => MvPolynomial.X none
  | some a => if listOf a = i then MvPolynomial.X (some a) else MvPolynomial.C (x₀ a)

/-- the point with list `i` from `x` and the others from `x₀` -/
def mixPt (i : Fin 3) (x₀ x : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  fun a => if listOf a = i then x a else x₀ a

theorem onlyList_freeze (i : Fin 3) (x₀ : Idx m₁ m₂ m₃ → ℂ) (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    OnlyList i (MvPolynomial.aeval (freezeV i x₀) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using onlyList_C i a
  | add p q hp hq => rw [map_add]; exact onlyList_add hp hq
  | mul_X p o hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    refine onlyList_mul hp ?_
    cases o with
    | none => exact onlyList_X i none (fun a h => by cases h)
    | some a =>
      simp only [freezeV]
      split_ifs with h
      · exact onlyList_X i _ (fun b hb => by cases hb; exact h)
      · exact onlyList_C i _

theorem evalZX_freeze (i : Fin 3) (x₀ : Idx m₁ m₂ m₃ → ℂ) (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    evalZX (z, x) (MvPolynomial.aeval (freezeV i x₀) p) = evalZX (z, mixPt i x₀ x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalZX]
  | add p q hp hq => simp only [evalZX, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p o hp =>
    simp only [evalZX, map_mul] at hp ⊢
    rw [hp, MvPolynomial.aeval_X]
    congr 1
    cases o with
    | none => simp [freezeV]
    | some a =>
      simp only [freezeV]
      split_ifs with h <;> simp [mixPt, h]

/-- **`CylinderRank'`'s conclusion from one point of maximal rank on `f = 0`** -/
theorem cylinder_of_point (T : Trio m₁ m₂ m₃) (i : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (z₀ : ℂ) (x₀ : Idx m₁ m₂ m₃ → ℂ) (hz₀ : z₀ ≠ 0) (hf₀ : evalZX (z₀, x₀) f = 0)
    (hr₀ : (omegaAt T z₀ x₀).rank = twoR T) :
    ∃ g : MvPolynomial (ZX m₁ m₂ m₃) ℂ, OnlyList i g ∧ HomogX g ∧ ¬ (f ∣ g) ∧
      ∀ (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ), z ≠ 0 → evalZX (z, x) g ≠ 0 →
        ∃ y : Idx m₁ m₂ m₃ → ℂ, (∀ a, listOf a = i → y a = x a) ∧ (omegaAt T z y).rank = twoR T := by
  classical
  obtain ⟨e, he⟩ := exists_minor_of_rank T z₀ x₀ hr₀
  set m := minorZX T e
  set g₀ := MvPolynomial.aeval (freezeV i x₀) m
  have hmix₀ : mixPt i x₀ x₀ = x₀ := by funext a; simp [mixPt]
  have hg₀ : evalZX (z₀, x₀) g₀ ≠ 0 := by
    rw [evalZX_freeze, hmix₀, evalZX_minorZX T e z₀ hz₀]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hz₀)) he
  have hfg₀ : ¬ f ∣ g₀ := by
    rintro ⟨q, hq⟩
    apply hg₀
    rw [hq, evalZX, map_mul, ← evalZX, hf₀, zero_mul]
  -- the homogeneous components
  set N := MvPolynomial.weightedTotalDegree wX g₀
  set comp : ℕ → MvPolynomial (ZX m₁ m₂ m₃) ℂ := fun d =>
    MvPolynomial.weightedHomogeneousComponent wX d g₀
  have hsum : g₀ = ∑ d ∈ range (N + 1), comp d := by
    conv_lhs => rw [← MvPolynomial.sum_weightedHomogeneousComponent wX g₀]
    refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hdN
    exact hd (MvPolynomial.weightedHomogeneousComponent_eq_zero d g₀ (by omega))
  obtain ⟨d, hd⟩ : ∃ d, ¬ f ∣ comp d := by
    by_contra hall
    push Not at hall
    exact hfg₀ (hsum ▸ Finset.dvd_sum fun d _ => hall d)
  have hdN : d ≤ N := by
    by_contra h
    apply hd
    rw [show comp d = 0 from MvPolynomial.weightedHomogeneousComponent_eq_zero d g₀ (by omega)]
    exact dvd_zero f
  refine ⟨comp d, ?_, ?_, hd, ?_⟩
  · intro c hc a ha
    have hc' := MvPolynomial.mem_support_iff.mp hc
    rw [MvPolynomial.coeff_weightedHomogeneousComponent] at hc'
    split_ifs at hc' with h
    · exact onlyList_freeze i x₀ m c (MvPolynomial.mem_support_iff.mpr hc') a ha
    · exact absurd rfl hc'
  · refine ⟨d, fun c hc => ?_⟩
    have := MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := wX) d g₀
      (MvPolynomial.mem_support_iff.mp hc)
    rwa [weight_wX] at this
  · intro z x hz hgz
    -- the polynomial `λ ↦ g₀(z, λ x)`
    set P : ℂ[X] := ∑ k ∈ range (N + 1), Polynomial.C (evalZX (z, x) (comp k)) * X ^ k
    have hP : ∀ c : ℂ, P.eval c = evalZX (z, c • x) g₀ := by
      intro c
      have e1 : evalZX (z, c • x) g₀ = ∑ k ∈ range (N + 1), evalZX (z, c • x) (comp k) := by
        conv_lhs => rw [hsum]
        exact map_sum (MvPolynomial.eval _) _ _
      rw [e1]
      simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [evalZX_smul_of_homog _ k
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k g₀)]
      ring
    have hP0 : P ≠ 0 := by
      intro h0
      have := congrArg (fun p => p.coeff d) h0
      simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
      rw [Finset.sum_eq_single d (fun k _ hk => by simp [Ne.symm hk])
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h)] at this
      simp at this
      exact hgz this
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 P.roots.toFinset)
    have hc0 : c ≠ 0 := fun h => hc (h ▸ Finset.mem_insert_self _ _)
    have hcP : P.eval c ≠ 0 := fun h =>
      hc (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr h)))
    rw [hP, evalZX_freeze, evalZX_minorZX T e z hz] at hcP
    have hdet := (mul_ne_zero_iff.mp hcP).2
    refine ⟨c⁻¹ • mixPt i x₀ (c • x), fun a ha => ?_, ?_⟩
    · simp [mixPt, ha, hc0]
    · refine rank_eq_of_minor T z hz _ e ?_
      rw [omegaAt_smul, det_sub_smul]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hc0)) hdet

end Circle.S5c
