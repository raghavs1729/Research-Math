import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# QA/Asym — asymptotic power series at a puncture

`Asym f a`: the function `f` on a punctured neighbourhood of `0` has the asymptotic power series `a`. The relation is
compatible with polynomials (`Asym.aeval`), determines `a` (`Asym.unique`), holds for the Taylor series of a function
analytic at `0` (`exists_asym`), and `X^q ∣ a` gives `f = O(s^q)` (`Asym.isBigO`). It transfers polynomial identities and
orders of vanishing between the form `s F_loc` of `lem:w3-expansion` and its formal expansion.
-/

open Filter Topology Asymptotics PowerSeries

noncomputable section

namespace QA

/-- `f` has the asymptotic series `a` at `0` -/
def Asym (f : ℂ → ℂ) (a : ℂ⟦X⟧) : Prop :=
  ∀ N : ℕ, (fun s => f s - (trunc N a).eval s) =O[𝓝[≠] 0] fun s : ℂ => s ^ N

theorem isBigO_pow_le {m n : ℕ} (h : m ≤ n) : (fun s : ℂ => s ^ n) =O[𝓝[≠] 0] fun s : ℂ => s ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : (fun s : ℂ => s ^ d) =O[𝓝[≠] 0] fun _ => (1 : ℂ) :=
    ((continuous_pow d).tendsto (0 : ℂ)).isBigO_one ℂ |>.mono nhdsWithin_le_nhds
  simpa [pow_add] using (isBigO_refl (fun s : ℂ => s ^ m) (𝓝[≠] 0)).mul h1

theorem isBigO_poly_one (p : Polynomial ℂ) : (fun s => p.eval s) =O[𝓝[≠] (0 : ℂ)] fun _ => (1 : ℂ) :=
  (p.continuous.tendsto (0 : ℂ)).isBigO_one ℂ |>.mono nhdsWithin_le_nhds

/-- a polynomial with no terms of degree `< N` is `O(s^N)` -/
theorem isBigO_poly {p : Polynomial ℂ} {N : ℕ} (h : ∀ i < N, p.coeff i = 0) :
    (fun s => p.eval s) =O[𝓝[≠] (0 : ℂ)] fun s => s ^ N := by
  obtain ⟨q, rfl⟩ := Polynomial.X_pow_dvd_iff.mpr h
  simpa using (isBigO_refl (fun s : ℂ => s ^ N) (𝓝[≠] 0)).mul (isBigO_poly_one q)

theorem Asym.isBigO_one {f : ℂ → ℂ} {a : ℂ⟦X⟧} (h : Asym f a) : f =O[𝓝[≠] 0] fun _ => (1 : ℂ) := by
  have := h 0
  simpa using this

theorem Asym.congr {f g : ℂ → ℂ} {a : ℂ⟦X⟧} (h : Asym f a) (hfg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), g s = f s) : Asym g a :=
  fun N => (h N).congr' (hfg.mono fun s hs => by simp only [hs]) EventuallyEq.rfl

theorem asym_const (c : ℂ) : Asym (fun _ => c) (C c) := fun N => by
  rcases N with _ | N
  · simpa using (isBigO_const_const c (one_ne_zero (α := ℂ)) (𝓝[≠] (0 : ℂ)))
  · rw [trunc_C]; simpa using isBigO_zero _ _

theorem asym_id : Asym (fun s => s) X := fun N => by
  rcases N with _ | _ | N
  · simpa using isBigO_poly_one Polynomial.X
  · have : trunc 1 (X : ℂ⟦X⟧) = 0 := by
      ext n; rw [coeff_trunc]; split_ifs with h
      · interval_cases n; simp
      · simp
    simpa [this] using isBigO_refl (fun s : ℂ => s) (𝓝[≠] 0)
  · rw [trunc_X]; simpa using isBigO_zero _ _

theorem Asym.add {f g : ℂ → ℂ} {a b : ℂ⟦X⟧} (hf : Asym f a) (hg : Asym g b) : Asym (fun s => f s + g s) (a + b) :=
  fun N => ((hf N).add (hg N)).congr_left fun s => by rw [map_add, Polynomial.eval_add]; ring

theorem Asym.mul {f g : ℂ → ℂ} {a b : ℂ⟦X⟧} (hf : Asym f a) (hg : Asym g b) : Asym (fun s => f s * g s) (a * b) := by
  intro N
  have h1 := hf.isBigO_one.mul (hg N)
  have h2 := (hf N).mul (isBigO_poly_one (trunc N b))
  have h3 : (fun s => (trunc N a * trunc N b - trunc N (a * b)).eval s) =O[𝓝[≠] (0 : ℂ)] fun s => s ^ N := by
    refine isBigO_poly fun i hi => ?_
    rw [Polynomial.coeff_sub, coeff_trunc, if_pos hi, Polynomial.coeff_mul, coeff_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := Finset.mem_antidiagonal.mp hx
    rw [coeff_trunc, coeff_trunc, if_pos (by omega), if_pos (by omega)]
  simp only [one_mul, mul_one] at h1 h2
  exact ((h1.add h2).add h3).congr_left fun s => by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]; ring

/-- **compatibility with polynomials** -/
theorem Asym.aeval {σ : Type*} {f : σ → ℂ → ℂ} {a : σ → ℂ⟦X⟧} (h : ∀ i, Asym (f i) (a i)) (p : MvPolynomial σ ℂ) :
    Asym (fun s => MvPolynomial.aeval (fun i => f i s) p) (MvPolynomial.aeval a p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using asym_const c
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (h i)

theorem asym_aeval3 {ι : Type*} (f : ι → ι → ι → ℂ → ℂ) (F : ι → ι → ι → ℂ⟦X⟧) (h : ∀ a b d, Asym (f a b d) (F a b d))
    (p : MvPolynomial (ι × ι × ι) ℂ) : Asym (fun s => MvPolynomial.aeval (fun i : ι × ι × ι => f i.1 i.2.1 i.2.2 s) p)
      (MvPolynomial.aeval (fun i : ι × ι × ι => F i.1 i.2.1 i.2.2) p) := by
  have h' : ∀ i : ι × ι × ι, Asym (f i.1 i.2.1 i.2.2) (F i.1 i.2.1 i.2.2) := fun i => h i.1 i.2.1 i.2.2
  exact Asym.aeval h' p

theorem asym_sum {ι : Type*} (t : Finset ι) {f : ι → ℂ → ℂ} {a : ι → ℂ⟦X⟧} (h : ∀ i, Asym (f i) (a i)) :
    Asym (fun s => ∑ i ∈ t, f i s) (∑ i ∈ t, a i) := by
  simpa using Asym.aeval h (∑ i ∈ t, MvPolynomial.X i)

/-- orders of vanishing -/
theorem Asym.isBigO {f : ℂ → ℂ} {a : ℂ⟦X⟧} (h : Asym f a) {q : ℕ} (hq : X ^ q ∣ a) :
    f =O[𝓝[≠] 0] fun s : ℂ => s ^ q := by
  have : trunc q a = 0 := by
    ext n; rw [coeff_trunc]; split_ifs with hn
    · simpa using X_pow_dvd_iff.mp hq n hn
    · simp
  simpa [this] using h q

theorem dvd_of_isBigO {f : ℂ → ℂ} {a : ℂ⟦X⟧} (h : Asym f a) {q : ℕ} (hf : f =O[𝓝[≠] 0] fun s : ℂ => s ^ q) :
    X ^ q ∣ a := by
  rw [X_pow_dvd_iff]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h1 := h (n + 1)
    have h2 : trunc (n + 1) a = Polynomial.C (coeff n a) * Polynomial.X ^ n := by
      ext i; rw [coeff_trunc, Polynomial.coeff_C_mul_X_pow]
      by_cases h4 : i = n
      · subst h4; simp
      · rw [if_neg h4]
        split_ifs with h3
        · exact ih i (by omega) (by omega)
        · rfl
    have h3 : (fun s : ℂ => coeff n a * s ^ n) =O[𝓝[≠] 0] fun s : ℂ => s ^ (n + 1) := by
      have := (hf.trans (isBigO_pow_le (show n + 1 ≤ q by omega))).sub h1
      exact this.congr_left fun s => by rw [h2]; simp
    by_contra hne
    have h4 : (fun s : ℂ => s ^ n) =O[𝓝[≠] 0] fun s : ℂ => s ^ (n + 1) :=
      (isBigO_const_mul_left_iff hne).mp h3
    have h5 : (fun s : ℂ => s ^ (n + 1)) =o[𝓝[≠] 0] fun s : ℂ => s ^ n :=
      (isLittleO_pow_pow (n.lt_succ_self)).mono nhdsWithin_le_nhds
    have h6 := h4.trans_isLittleO h5
    have h7 := isLittleO_irrefl' (f' := fun s : ℂ => s ^ n) (l := 𝓝[≠] (0 : ℂ)) (by
      refine (Eventually.frequently ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact norm_ne_zero_iff.mpr (pow_ne_zero n hs))
    exact h7 (by simpa using h6)

theorem Asym.sub {f g : ℂ → ℂ} {a b : ℂ⟦X⟧} (hf : Asym f a) (hg : Asym g b) : Asym (fun s => f s - g s) (a - b) :=
  fun N => ((hf N).sub (hg N)).congr_left fun s => by rw [map_sub, Polynomial.eval_sub]; ring

/-- **uniqueness** -/
theorem Asym.unique {f : ℂ → ℂ} {a b : ℂ⟦X⟧} (ha : Asym f a) (hb : Asym f b) : a = b := by
  rw [← sub_eq_zero]
  ext n
  have h := dvd_of_isBigO (ha.sub hb) (q := n + 1) (by simpa using isBigO_zero _ _)
  simpa using X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)

/-- division by a power of `s` -/
theorem Asym.div {f g : ℂ → ℂ} {b : ℂ⟦X⟧} {m : ℕ} (h : Asym g (X ^ m * b))
    (hfg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), g s = s ^ m * f s) : Asym f b := by
  intro N
  have h1 := h (m + N)
  have h2 : trunc (m + N) (X ^ m * b) = Polynomial.X ^ m * trunc N b := by
    ext n
    rw [coeff_trunc, coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', coeff_trunc]
    split_ifs <;> first | rfl | omega
  rw [h2] at h1
  rw [isBigO_iff] at h1 ⊢
  obtain ⟨K, hK⟩ := h1
  refine ⟨K, ?_⟩
  filter_upwards [hK, hfg, self_mem_nhdsWithin] with s h3 h4 h5
  have hs : 0 < ‖s‖ ^ m := pow_pos (norm_pos_iff.mpr h5) _
  rw [h4, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← mul_sub, norm_mul, norm_pow, norm_pow,
    pow_add, ← mul_assoc, mul_comm K, mul_assoc] at h3
  rw [norm_pow]
  exact le_of_mul_le_mul_left h3 hs

/-- the Taylor series of an analytic function -/
theorem exists_asym {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) : ∃ a, Asym g a := by
  obtain ⟨p, hp⟩ := hg
  refine ⟨PowerSeries.mk fun n => p.coeff n, fun N => ?_⟩
  have h := (hp.isBigO_sub_partialSum_pow N).mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [zero_add] at h
  refine (h.congr_left fun s => ?_).trans (isBigO_of_le _ fun s => by simp)
  congr 1
  have e : trunc N (PowerSeries.mk fun n => p.coeff n) =
      ∑ i ∈ Finset.range N, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    ext n
    rw [coeff_trunc, Polynomial.finsetSum_coeff]
    simp [Polynomial.coeff_C_mul_X_pow]
  rw [FormalMultilinearSeries.partialSum, e, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]; simp

end QA
