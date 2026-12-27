import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# M4 piece 3, part 2: the weights `λᵢ` of one list (B2.3c; QUARTER Q2 claim 1)

Source: geometry/unitarytest.md l.88–110; BLUEPRINT-QUARTER Q2.

One list: starts `x : Fin m → ℝ`, ends `y : Fin m → ℝ` in lifts to `ℝ`, interlacing
`x₀ < y₀ < x₁ < y₁ < ⋯ < x_{m−1} < y_{m−1} < x₀ + 1` (`Interlacing`; the last inequality is
stated as `yᵢ < xⱼ + 1` for all `i, j`, equivalent given the others), mass `a = ∑ (yᵢ − xᵢ)`,
`e(t) = exp(2πit)`, `αᵢ = e(xᵢ)`, `βᵢ = e(yᵢ)`.

* `ee_sub_ee`: `e(x) − e(y) = 2i · exp(πi(x+y)) · sin π(x − y)` (the "sine formula", l.101);
* `Interlacing.mass_pos`, `Interlacing.mass_lt_one`: `0 < a < 1`;
* `weight x y i = −∏ⱼ sin π(xᵢ − yⱼ) / (sin πa · ∏_{j≠i} sin π(xᵢ − xⱼ))` (l.104–106);
* `residue_eq_weight`: `(e(a) − 1) · λᵢ · αᵢ · ∏_{j≠i}(αᵢ − αⱼ) = −∏ⱼ (αᵢ − βⱼ)`;
* `Interlacing.weight_pos`: `λᵢ > 0` (l.108–109);
* `Interlacing.ee_injective`, `Interlacing.ee_mass_ne_one`.
-/

open Finset Real

namespace Fuchs

/-- `e(t) = exp(2πit)`. -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * t)

/-- Interlacing of the starts and ends of one list, in lifts to `ℝ`. -/
structure Interlacing {m : ℕ} (x y : Fin m → ℝ) : Prop where
  lt : ∀ i, x i < y i
  lt_next : ∀ i j, i < j → y i < x j
  wrap : ∀ i j, y i < x j + 1

/-- The mass of the list. -/
def mass {m : ℕ} (x y : Fin m → ℝ) : ℝ := ∑ j, (y j - x j)

/-- The weights `λᵢ` of unitarytest.md l.104–106. -/
noncomputable def weight {m : ℕ} (x y : Fin m → ℝ) (i : Fin m) : ℝ :=
  -(∏ j, Real.sin (π * (x i - y j))) /
    (Real.sin (π * mass x y) * ∏ j ∈ univ.erase i, Real.sin (π * (x i - x j)))

theorem ee_zero : ee 0 = 1 := by simp [ee]

theorem ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  rw [ee, ee, ee, ← Complex.exp_add]; congr 1; push_cast; ring

theorem ee_ne_zero (t : ℝ) : ee t ≠ 0 := Complex.exp_ne_zero _

theorem prod_ee {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ∏ i ∈ s, ee (f i) = ee (∑ i ∈ s, f i) := by
  simp only [ee, ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]

theorem ee_eq_ee_iff (s t : ℝ) : ee s = ee t ↔ ∃ n : ℤ, s = t + n := by
  rw [ee, ee, Complex.exp_eq_exp_iff_exists_int]
  have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : (2 * π * Complex.I) * (s : ℂ) = (2 * π * Complex.I) * ((t + n : ℝ) : ℂ) := by
      rw [hn]; push_cast; ring
    exact_mod_cast mul_left_cancel₀ hπ this
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- Sine formula: `e(x) − e(y) = 2i · exp(πi(x+y)) · sin π(x − y)`. -/
theorem ee_sub_ee (x y : ℝ) :
    ee x - ee y = 2 * Complex.I * Complex.exp (π * Complex.I * (x + y)) *
      (Real.sin (π * (x - y)) : ℂ) := by
  have h1 : Complex.exp (π * Complex.I * (x + y)) *
      Complex.exp (-((π * (x - y) : ℝ) : ℂ) * Complex.I) = ee y := by
    rw [← Complex.exp_add, ee]; congr 1; push_cast; ring
  have h2 : Complex.exp (π * Complex.I * (x + y)) *
      Complex.exp (((π * (x - y) : ℝ) : ℂ) * Complex.I) = ee x := by
    rw [← Complex.exp_add, ee]; congr 1; push_cast; ring
  rw [Complex.ofReal_sin, Complex.sin]
  linear_combination
    (Complex.exp (π * Complex.I * (x + y)) * Complex.exp (((π * (x - y) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (π * Complex.I * (x + y)) *
        Complex.exp (-((π * (x - y) : ℝ) : ℂ) * Complex.I)) * Complex.I_sq + h1 - h2

/-- `sin πz > 0` on `(0, 1)`. -/
theorem sin_pi_mul_pos {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : 0 < Real.sin (π * z) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

/-- `sin πz < 0` on `(−1, 0)`. -/
theorem sin_pi_mul_neg {z : ℝ} (h0 : z < 0) (h1 : -1 < z) : Real.sin (π * z) < 0 :=
  Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

variable {m : ℕ} {x y : Fin m → ℝ}

namespace Interlacing

theorem x_lt (h : Interlacing x y) {i j : Fin m} (hij : i < j) : x i < x j :=
  (h.lt i).trans (h.lt_next i j hij)

theorem x_le (h : Interlacing x y) {i j : Fin m} (hij : i ≤ j) : x i ≤ x j := by
  rcases hij.lt_or_eq with hij | rfl
  · exact (h.x_lt hij).le
  · rfl

theorem sub_y_lt_one (h : Interlacing x y) (i j : Fin m) : x i - y j < 1 := by
  linarith [h.lt i, h.wrap i j, h.lt j]

theorem neg_one_lt_sub_y (h : Interlacing x y) (i j : Fin m) : -1 < x i - y j := by
  linarith [h.wrap j i]

theorem sub_x_lt_one (h : Interlacing x y) (i j : Fin m) : x i - x j < 1 := by
  linarith [h.lt i, h.wrap i j]

theorem sin_sub_y_pos (h : Interlacing x y) {i j : Fin m} (hji : j < i) :
    0 < Real.sin (π * (x i - y j)) :=
  sin_pi_mul_pos (by linarith [h.lt_next j i hji]) (h.sub_y_lt_one i j)

theorem sin_sub_y_neg (h : Interlacing x y) {i j : Fin m} (hij : i ≤ j) :
    Real.sin (π * (x i - y j)) < 0 :=
  sin_pi_mul_neg (by linarith [h.x_le hij, h.lt j]) (h.neg_one_lt_sub_y i j)

theorem sin_sub_x_pos (h : Interlacing x y) {i j : Fin m} (hji : j < i) :
    0 < Real.sin (π * (x i - x j)) :=
  sin_pi_mul_pos (by linarith [h.x_lt hji]) (h.sub_x_lt_one i j)

theorem sin_sub_x_neg (h : Interlacing x y) {i j : Fin m} (hij : i < j) :
    Real.sin (π * (x i - x j)) < 0 :=
  sin_pi_mul_neg (by linarith [h.x_lt hij]) (by linarith [h.sub_x_lt_one j i])

theorem sin_sub_x_ne_zero (h : Interlacing x y) {i j : Fin m} (hij : j ≠ i) :
    Real.sin (π * (x i - x j)) ≠ 0 := by
  rcases lt_or_gt_of_ne hij with hji | hji
  · exact (h.sin_sub_x_pos hji).ne'
  · exact (h.sin_sub_x_neg hji).ne

theorem mass_pos (h : Interlacing x y) (hm : 0 < m) : 0 < mass x y :=
  Finset.sum_pos (fun i _ => sub_pos.mpr (h.lt i)) ⟨⟨0, hm⟩, mem_univ _⟩

theorem mass_lt_one (h : Interlacing x y) : mass x y < 1 := by
  cases m with
  | zero => simp [mass]
  | succ n =>
    -- the next start, cyclically: `x (i+1)`, and `x 0 + 1` after the last one
    set x' : Fin (n + 1) → ℝ := fun i => x (finRotate (n + 1) i) + if i = Fin.last n then 1 else 0
    have hy : ∀ i, y i < x' i := by
      intro i
      by_cases hi : i = Fin.last n
      · subst hi; simp only [x', finRotate_last, ite_true]; exact h.wrap _ _
      · simp only [x', hi, ite_false, add_zero]
        have hlt : i < Fin.last n := lt_of_le_of_ne (Fin.le_last i) hi
        have hrot : finRotate (n + 1) i = i + 1 := by
          rw [show i = ⟨i.val, by omega⟩ from rfl, finRotate_of_lt (by simpa [Fin.lt_def] using hlt)]
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (show i.val + 1 < n + 1 by
            simpa [Fin.lt_def] using Nat.succ_lt_succ (show i.val < n by simpa [Fin.lt_def] using hlt))]
        rw [hrot]
        exact h.lt_next _ _ (Fin.lt_add_one_iff.mpr hlt)
    have hsum : ∑ i, (x' i - x i) = 1 := by
      simp only [x', Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Equiv.sum_comp (finRotate (n + 1)) x, Finset.sum_ite_eq', mem_univ, ite_true]
      ring
    calc mass x y = ∑ i, (y i - x i) := rfl
      _ < ∑ i, (x' i - x i) :=
        Finset.sum_lt_sum_of_nonempty univ_nonempty fun i _ => by linarith [hy i]
      _ = 1 := hsum

theorem sin_mass_pos (h : Interlacing x y) (hm : 0 < m) : 0 < Real.sin (π * mass x y) :=
  sin_pi_mul_pos (h.mass_pos hm) h.mass_lt_one

theorem ee_injective (h : Interlacing x y) : Function.Injective fun i => ee (x i) := by
  intro i j hij
  obtain ⟨n, hn⟩ := (ee_eq_ee_iff _ _).mp hij
  have h1 := h.sub_x_lt_one i j
  have h2 := h.sub_x_lt_one j i
  have hn0 : n = 0 := by
    have : (n : ℝ) < 1 := by linarith
    have : (-1 : ℝ) < n := by linarith
    have : n < 1 := by exact_mod_cast ‹(n : ℝ) < 1›
    have : -1 < n := by exact_mod_cast ‹(-1 : ℝ) < n›
    omega
  subst hn0
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h.x_lt hlt; simp at hn; linarith
  · have := h.x_lt hlt; simp at hn; linarith

theorem ee_mass_ne_one (h : Interlacing x y) (hm : 0 < m) : ee (mass x y) ≠ 1 := by
  rw [← ee_zero]
  intro he
  obtain ⟨n, hn⟩ := (ee_eq_ee_iff _ _).mp he
  have h0 := h.mass_pos hm
  have h1 := h.mass_lt_one
  have : (0 : ℝ) < n := by simp at hn; linarith
  have : (n : ℝ) < 1 := by simp at hn; linarith
  have : 0 < n := by exact_mod_cast ‹(0 : ℝ) < n›
  have : n < 1 := by exact_mod_cast ‹(n : ℝ) < 1›
  omega

/-- `λᵢ > 0` (unitarytest.md l.108–109). -/
theorem weight_pos (h : Interlacing x y) (i : Fin m) : 0 < weight x y i := by
  have hm : 0 < m := Fin.pos i
  have hsplit : weight x y i = (-Real.sin (π * (x i - y i)) / Real.sin (π * mass x y)) *
      ∏ j ∈ univ.erase i, (Real.sin (π * (x i - y j)) / Real.sin (π * (x i - x j))) := by
    rw [weight, Finset.prod_div_distrib, ← Finset.mul_prod_erase univ _ (mem_univ i)]
    have := h.sin_mass_pos hm
    have : ∏ j ∈ univ.erase i, Real.sin (π * (x i - x j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => h.sin_sub_x_ne_zero (Finset.ne_of_mem_erase hj)
    field_simp
  rw [hsplit]
  refine mul_pos (div_pos (neg_pos.mpr (h.sin_sub_y_neg le_rfl)) (h.sin_mass_pos hm))
    (Finset.prod_pos fun j hj => ?_)
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hji | hji
  · exact div_pos (h.sin_sub_y_pos hji) (h.sin_sub_x_pos hji)
  · exact div_pos_of_neg_of_neg (h.sin_sub_y_neg hji.le) (h.sin_sub_x_neg hji)

end Interlacing

/-- The residue identity: `(e(a) − 1) λᵢ αᵢ ∏_{j≠i}(αᵢ − αⱼ) = −∏ⱼ (αᵢ − βⱼ)`. -/
theorem residue_eq_weight (h : Interlacing x y) (i : Fin m) :
    (ee (mass x y) - 1) * (weight x y i : ℂ) * ee (x i) *
        ∏ j ∈ univ.erase i, (ee (x i) - ee (x j)) = -∏ j, (ee (x i) - ee (y j)) := by
  have hm : 0 < m := Fin.pos i
  have hSa := (h.sin_mass_pos hm).ne'
  have hPs : ∏ j ∈ univ.erase i, Real.sin (π * (x i - x j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => h.sin_sub_x_ne_zero (Finset.ne_of_mem_erase hj)
  set E : ℝ → ℂ := fun t => Complex.exp (π * Complex.I * t)
  have hE : ∀ s t, E s * E t = E (s + t) := fun s t => by
    simp only [E, ← Complex.exp_add]; congr 1; push_cast; ring
  have hEprod : ∀ (s : Finset (Fin m)) (f : Fin m → ℝ), ∏ j ∈ s, E (f j) = E (∑ j ∈ s, f j) := by
    intro s f; simp only [E, ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  have hc : ee (mass x y) - 1 = 2 * Complex.I * E (mass x y) * (Real.sin (π * mass x y) : ℂ) := by
    rw [← ee_zero, ee_sub_ee]; simp [E]
  have hA : ∏ j ∈ univ.erase i, (ee (x i) - ee (x j)) =
      (2 * Complex.I) ^ (univ.erase i).card * E (∑ j ∈ univ.erase i, (x i + x j)) *
        ((∏ j ∈ univ.erase i, Real.sin (π * (x i - x j)) : ℝ) : ℂ) := by
    simp_rw [ee_sub_ee, Finset.prod_mul_distrib, Finset.prod_const, Complex.ofReal_prod]
    rw [← hEprod]; simp only [E, mul_pow, Complex.ofReal_add]
  have hB : ∏ j, (ee (x i) - ee (y j)) =
      (2 * Complex.I) ^ (univ : Finset (Fin m)).card * E (∑ j, (x i + y j)) *
        ((∏ j, Real.sin (π * (x i - y j)) : ℝ) : ℂ) := by
    simp_rw [ee_sub_ee, Finset.prod_mul_distrib, Finset.prod_const, Complex.ofReal_prod]
    rw [← hEprod]; simp only [E, mul_pow, Complex.ofReal_add]
  have hxi : ee (x i) = E (2 * x i) := by simp only [ee, E]; congr 1; push_cast; ring
  have hcard : (univ : Finset (Fin m)).card = (univ.erase i).card + 1 := by
    rw [Finset.card_erase_of_mem (mem_univ i)]; have := Finset.card_pos.mpr (univ_nonempty_iff.mpr ⟨i⟩); omega
  have hexp : E (mass x y) * E (2 * x i) * E (∑ j ∈ univ.erase i, (x i + x j)) =
      E (∑ j, (x i + y j)) := by
    rw [hE, hE]; congr 1
    have h1 := Finset.add_sum_erase univ (fun j => x i + x j) (mem_univ i)
    simp only [mass, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      card_univ] at h1 ⊢
    linarith
  have key : ∀ Sa T Ps : ℝ, Sa ≠ 0 → Ps ≠ 0 →
      2 * Complex.I * E (mass x y) * (Sa : ℂ) * ((-T / (Sa * Ps) : ℝ) : ℂ) * E (2 * x i) *
        ((2 * Complex.I) ^ (univ.erase i).card * E (∑ j ∈ univ.erase i, (x i + x j)) * (Ps : ℂ)) =
      -((2 * Complex.I) ^ (univ.erase i).card * (2 * Complex.I) * E (∑ j, (x i + y j)) * (T : ℂ)) := by
    intro Sa T Ps hSa hPs
    rw [← hexp]
    have : (Sa : ℂ) ≠ 0 := by exact_mod_cast hSa
    have : (Ps : ℂ) ≠ 0 := by exact_mod_cast hPs
    push_cast
    field_simp
  rw [hc, hA, hB, hxi, hcard, pow_succ, weight]
  exact key _ _ _ hSa hPs

end Fuchs
