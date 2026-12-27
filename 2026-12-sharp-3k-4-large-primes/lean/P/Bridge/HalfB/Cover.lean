import P.Bridge.Statement
import Mathlib.Algebra.Field.ZMod

/-!
# Block `HalfB`: Lemma w8b-cover, the integer core

w8b-s4.tex, Lemma w8b-cover (covers). A progression of difference `d` with at most `B ≈ p/2` terms
covers a set containing an interval `I` of about `p/5` consecutive integers; with the index function
`c` (`u = a + c(u) d`), `c(u + 1) − c(u) ≡ μ (mod p)` for `μ = d⁻¹`. Integer form:
* `mu_small`: if `0 < ν < p/2` (a representative of `μ`), the steps of `c` on `I` are `≡ ν`, and
  `c` varies by at most `B` on `I`, then `ν ≤ 2` (the steps are all `ν` when `ν < p/2 − γ`, and
  alternate between `ν` and `ν − p` otherwise, which spans too much).
* `mu_pm`: the same for either sign: `ν ∈ {±1, ±2}`.
* `index_eq`: if `c(w) − c(u₀) ≡ ε (f(w) − f(u₀))` and both sides are small, they are equal.
-/

namespace BridgePlan.HalfB.Cover

/-- `Δ ≡ ν (mod p)`, `|Δ| ≤ B < p`, `0 < ν < p`: `Δ = ν` or `Δ = ν − p`. -/
theorem step_cases {p ν Δ B : ℤ} (hν0 : 0 < ν) (hνp : ν < p) (hBp : B < p) (hd : p ∣ Δ - ν)
    (hΔ : |Δ| ≤ B) : Δ = ν ∨ Δ = ν - p := by
  obtain ⟨k, hk⟩ := hd
  rw [abs_le] at hΔ
  have hp : 0 < p := by omega
  rcases (show k ≤ -1 ∨ k = 0 ∨ 1 ≤ k by omega) with h | h | h
  · rcases (show k = -1 ∨ k ≤ -2 by omega) with h' | h'
    · right; subst h'; linarith
    · have : p * k ≤ p * (-2) := mul_le_mul_of_nonneg_left h' hp.le
      linarith
  · left; subst h; linarith
  · have : p * 1 ≤ p * k := mul_le_mul_of_nonneg_left h hp.le
    linarith

/-- **Lemma w8b-cover**, `μ` is small (positive representative). -/
theorem mu_small {p γ B ν i0 i1 : ℤ} (hp : 10000 ≤ p) (hodd : p % 2 = 1) (hγ : 0 ≤ γ)
    (hγp : 100 * γ ≤ p) (hB : 2 * B ≤ p + 2 * γ) (hν0 : 0 < ν) (hν : 2 * ν < p) (hI : p ≤ 5 * (i1 - i0))
    (c : ℤ → ℤ) (hstep : ∀ x, i0 ≤ x → x < i1 → p ∣ c (x + 1) - c x - ν)
    (hspan : ∀ x y, i0 ≤ x → x ≤ i1 → i0 ≤ y → y ≤ i1 → |c x - c y| ≤ B) : ν ≤ 2 := by
  have hBp : B < p := by omega
  have hst : ∀ x, i0 ≤ x → x < i1 → c (x + 1) - c x = ν ∨ c (x + 1) - c x = ν - p := fun x h1 h2 =>
    step_cases hν0 (by omega) hBp (hstep x h1 h2) (hspan _ _ (by omega) (by omega) h1 h2.le)
  by_cases hsm : 2 * ν < p - 2 * γ
  · -- all steps are `ν`
    have hall : ∀ x, i0 ≤ x → x < i1 → c (x + 1) - c x = ν := by
      intro x h1 h2
      rcases hst x h1 h2 with h | h
      · exact h
      · have := hspan (x + 1) x (by omega) (by omega) h1 h2.le
        rw [h, abs_le] at this; omega
    have hlin : ∀ k : ℕ, (k : ℤ) ≤ i1 - i0 → c (i0 + k) = c i0 + k * ν := by
      intro k
      induction k with
      | zero => intro; simp
      | succ k ih =>
        intro hk
        have := hall (i0 + k) (by omega) (by push_cast at hk; omega)
        push_cast
        rw [show i0 + (k + 1 : ℤ) = i0 + k + 1 by ring]
        have e := ih (by push_cast at hk; omega)
        linarith
    have e := hlin (i1 - i0).toNat (by rw [Int.toNat_of_nonneg (by omega)])
    rw [Int.toNat_of_nonneg (by omega), show i0 + (i1 - i0) = i1 by ring] at e
    have := hspan i1 i0 (by omega) le_rfl le_rfl (by omega)
    rw [e, show c i0 + (i1 - i0) * ν - c i0 = (i1 - i0) * ν by ring, abs_of_nonneg (mul_nonneg (by omega) hν0.le)] at this
    by_contra h3
    push Not at h3
    have : 3 * (i1 - i0) ≤ (i1 - i0) * ν := by nlinarith
    omega
  · -- the steps alternate
    push Not at hsm
    exfalso
    have halt : ∀ x, i0 ≤ x → x + 1 < i1 → c (x + 2) - c x = 2 * ν - p := by
      intro x h1 h2
      have a1 := hst x h1 (by omega)
      have a2 := hst (x + 1) (by omega) h2
      have sp := hspan (x + 2) x (by omega) (by omega) h1 (by omega)
      rw [abs_le] at sp
      rw [show x + 1 + 1 = x + 2 by ring] at a2
      rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> omega
    have hlin : ∀ k : ℕ, 2 * (k : ℤ) + 1 ≤ i1 - i0 →
        c (i0 + 2 * k) = c i0 + k * (2 * ν - p) ∧ c (i0 + 1 + 2 * k) = c (i0 + 1) + k * (2 * ν - p) := by
      intro k
      induction k with
      | zero => intro; simp
      | succ k ih =>
        intro hk
        obtain ⟨e1, e2⟩ := ih (by push_cast at hk; omega)
        have s1 := halt (i0 + 2 * k) (by omega) (by push_cast at hk; omega)
        have s2 := halt (i0 + 1 + 2 * k) (by omega) (by push_cast at hk; omega)
        push_cast
        rw [show i0 + 2 * ((k : ℤ) + 1) = i0 + 2 * k + 2 by ring,
          show i0 + 1 + 2 * ((k : ℤ) + 1) = i0 + 1 + 2 * k + 2 by ring]
        constructor <;> linarith
    set K : ℕ := ((i1 - i0 - 1) / 2).toNat with hK
    have hK1 : 2 * (K : ℤ) + 1 ≤ i1 - i0 := by
      rw [hK, Int.toNat_of_nonneg (by omega)]; omega
    have hK2 : p ≤ 10 * (K : ℤ) + 10 := by
      rw [hK, Int.toNat_of_nonneg (by omega)]; omega
    obtain ⟨e1, e2⟩ := hlin K hK1
    set δ := 2 * ν - p
    have hδ : δ ≠ 0 := by omega
    have hς := hst i0 le_rfl (by omega)
    have sp1 := hspan (i0 + 2 * K) (i0 + 1) (by omega) (by omega) (by omega) (by omega)
    have sp2 := hspan (i0 + 1 + 2 * K) i0 (by omega) (by omega) le_rfl (by omega)
    rw [e1] at sp1; rw [e2] at sp2
    rw [abs_le] at sp1 sp2
    have hKδ : (K : ℤ) ≤ |(K : ℤ) * δ| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ K)]
      have : 1 ≤ |δ| := Int.one_le_abs hδ
      nlinarith
    rcases abs_cases ((K : ℤ) * δ) with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rcases hς with h | h <;> omega

/-- **Lemma w8b-cover**: `μ ∈ {±1, ±2}`. -/
theorem mu_pm {p γ B ν i0 i1 : ℤ} (hp : 10000 ≤ p) (hodd : p % 2 = 1) (hγ : 0 ≤ γ)
    (hγp : 100 * γ ≤ p) (hB : 2 * B ≤ p + 2 * γ) (hν0 : ν ≠ 0) (hν : -p < 2 * ν ∧ 2 * ν < p)
    (hI : p ≤ 5 * (i1 - i0)) (c : ℤ → ℤ) (hstep : ∀ x, i0 ≤ x → x < i1 → p ∣ c (x + 1) - c x - ν)
    (hspan : ∀ x y, i0 ≤ x → x ≤ i1 → i0 ≤ y → y ≤ i1 → |c x - c y| ≤ B) :
    ν = 1 ∨ ν = -1 ∨ ν = 2 ∨ ν = -2 := by
  rcases lt_or_gt_of_ne hν0 with hneg | hpos
  · have := mu_small hp hodd hγ hγp hB (ν := -ν) (by omega) (by omega) hI (fun x => - c x)
      (fun x h1 h2 => by
        have := hstep x h1 h2
        rw [show -c (x + 1) - -c x - -ν = -(c (x + 1) - c x - ν) by ring]; exact dvd_neg.2 this)
      (fun x y h1 h2 h3 h4 => by
        rw [show -c x - -c y = -(c x - c y) by ring, abs_neg]; exact hspan x y h1 h2 h3 h4)
    omega
  · have := mu_small hp hodd hγ hγp hB hpos hν.2 hI c hstep hspan
    omega

/-- Two integers congruent mod `p` whose difference is less than `p` in absolute value are equal. -/
theorem eq_of_dvd_small {p x y : ℤ} (h : p ∣ x - y) (hs : |x - y| < p) : x = y := by
  obtain ⟨k, hk⟩ := h
  have hp : 0 < p := lt_of_le_of_lt (abs_nonneg _) hs
  rw [hk, abs_lt] at hs
  have : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : p * k ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
      linarith
    · exact h
    · have : p * 1 ≤ p * k := mul_le_mul_of_nonneg_left (by omega) hp.le
      linarith
  subst this; linarith

end BridgePlan.HalfB.Cover

namespace BridgePlan.HalfB.Cover

open Finset LowDensity

variable {p : ℕ}

/-- The index of an element in a covering progression, with the congruence of index differences. -/
theorem index_cong [Fact p.Prime] {d a : ZMod p} (hd : d ≠ 0) {n : ℕ} {U : Finset ℤ}
    (hsub : ∀ u ∈ U, ∃ i : ℕ, i < n ∧ (u : ZMod p) = a + (i : ZMod p) * d) :
    ∃ c : ℤ → ℤ, (∀ u ∈ U, 0 ≤ c u ∧ c u ≤ (n : ℤ) - 1) ∧
      ∀ u ∈ U, ∀ u' ∈ U, (((c u - c u' : ℤ)) : ZMod p) = ((u - u' : ℤ) : ZMod p) * d⁻¹ := by
  classical
  refine ⟨fun u => if h : u ∈ U then ((hsub u h).choose : ℤ) else 0, ?_, ?_⟩
  · intro u hu
    simp only [dif_pos hu]
    have := (hsub u hu).choose_spec.1
    constructor <;> omega
  · intro u hu u' hu'
    simp only [dif_pos hu, dif_pos hu']
    have e1 := (hsub u hu).choose_spec.2
    have e2 := (hsub u' hu').choose_spec.2
    set i := (hsub u hu).choose
    set i' := (hsub u' hu').choose
    have e : ((u - u' : ℤ) : ZMod p) = ((i : ZMod p) - i') * d := by push_cast; rw [e1, e2]; ring
    have hdd : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
    rw [e, mul_assoc, hdd, mul_one]
    push_cast; ring

/-- The representative of `μ ∈ ZMod p` in `(−p/2, p/2)`. -/
theorem rep_half [Fact p.Prime] (hp2 : p ≠ 2) (μ : ZMod p) :
    ∃ ν : ℤ, (ν : ZMod p) = μ ∧ -(p : ℤ) < 2 * ν ∧ 2 * ν < p := by
  have hodd : (p : ℤ) % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd' with h | ⟨k, hk⟩
    · exact absurd h hp2
    · omega
  have hv := ZMod.val_lt μ
  by_cases h : 2 * (μ.val : ℤ) < p
  · exact ⟨μ.val, by simp, by omega, h⟩
  · refine ⟨(μ.val : ℤ) - p, by simp, by omega, by omega⟩

/-- **Lemma w8b-cover**, `μ = d⁻¹ ∈ {±1, ±2}`: a set of integers containing `[0.02p, 0.23p]`, covered
by a progression of difference `d` with at most `L ≤ p/2 + γ` terms (`γ ≤ p/100`). -/
theorem cover_mu [Fact p.Prime] (hp : 10000 ≤ p) {γ L : ℤ} (hγ : 0 ≤ γ) (hγp : 100 * γ ≤ p)
    (hL : 2 * L ≤ p + 2 * γ) {U : Finset ℤ}
    (hUI : ∀ x : ℤ, 2 * (p : ℤ) ≤ 100 * x → 100 * x ≤ 23 * p → x ∈ U) {d : ZMod p} (hd : d ≠ 0)
    (hcov : CoveredBy d L (U.image (fun z : ℤ => (z : ZMod p)))) :
    ∃ ν : ℤ, (ν = 1 ∨ ν = -1 ∨ ν = 2 ∨ ν = -2) ∧ (ν : ZMod p) = d⁻¹ := by
  obtain ⟨a, n, hn, hs⟩ := hcov
  have hsub : ∀ u ∈ U, ∃ i : ℕ, i < n ∧ (u : ZMod p) = a + (i : ZMod p) * d := by
    intro u hu
    have := hs (mem_image.2 ⟨u, hu, rfl⟩)
    obtain ⟨i, hi, he⟩ := mem_image.1 this
    exact ⟨i, mem_range.1 hi, he.symm⟩
  obtain ⟨c, hc, hcong⟩ := index_cong hd hsub
  have hp2 : p ≠ 2 := by omega
  have hodd : (p : ℤ) % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd' with h | ⟨k, hk⟩
    · exact absurd h hp2
    · omega
  obtain ⟨ν, hνe, hν1, hν2⟩ := rep_half hp2 d⁻¹
  refine ⟨ν, ?_, hνe⟩
  have hν0 : ν ≠ 0 := by
    intro h
    have h0 : d⁻¹ = 0 := by rw [← hνe, h]; simp
    have := mul_inv_cancel₀ hd
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  set i0 : ℤ := (2 * p + 99) / 100
  set i1 : ℤ := 23 * p / 100
  have hi0 : 2 * (p : ℤ) ≤ 100 * i0 := by omega
  have hi1 : 100 * i1 ≤ 23 * p := by omega
  have hmem : ∀ x, i0 ≤ x → x ≤ i1 → x ∈ U := fun x h1 h2 => hUI x (by omega) (by omega)
  refine mu_pm (p := p) (γ := γ) (B := L - 1) (i0 := i0) (i1 := i1) (by exact_mod_cast hp) hodd hγ
    hγp (by omega) hν0 ⟨hν1, hν2⟩ (by omega) c (fun x h1 h2 => ?_) (fun x y h1 h2 h3 h4 => ?_)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := hcong (x + 1) (hmem _ (by omega) (by omega)) x (hmem _ h1 h2.le)
    push_cast at this ⊢
    rw [this, hνe]; ring
  · have a1 := hc x (hmem x h1 h2); have a2 := hc y (hmem y h3 h4)
    rw [abs_le]; constructor <;> omega

end BridgePlan.HalfB.Cover
