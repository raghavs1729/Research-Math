import P.Bridge.Finite.LQL3

/-!
# The two-singletons lemma (SPLIT, "The exceptional two singletons"): tools and `K + K = K`

`U = K ∪ {α}`, `V = K ∪ {β}`, `0 ∈ K`, `α + β` uniquely represented, `|U + V| = 2|K| + 1`,
`K + K ⊆ K ∪ {α, β}`. `indic_res`: if `K` lies in the subgroup of index `P` and `α`, `β`, `α + β`
do not, indicators give a height. `kneser_aper`: Kneser for an aperiodic sum (`|A + B| ≥ |A| + |B| − 1`).
`ts_closed`: the case `K + K = K` (`K` a subgroup).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Indicator heights. -/
theorem indic_res {K : Finset ℤ} {n P α β : ℤ} (hP : 0 < P) (hPn : P ∣ n) (h0K : (0 : ℤ) ∈ K)
    (hK : ∀ x ∈ K, x % P = 0) (hα : α % P ≠ 0) (hβ : β % P ≠ 0) (hγ : (α + β) % P ≠ 0) :
    ResHeight n (insert α K) (insert β K) := by
  classical
  have hmod : ∀ x, x % n % P = x % P := fun x => Int.emod_emod_of_dvd x hPn
  set a := α % P
  set b := β % P
  have hab : (a + b) % P = (α + β) % P := by rw [← Int.add_emod]
  let φ : ℤ → ℚ := fun r => if r = 0 then 0 else if r = (α + β) % P then 2 else 1
  let f : ℤ → ℚ := fun x => if x % P = 0 then 0 else 1
  have hb1 : b % P = b := Int.emod_emod_of_dvd _ (dvd_refl P)
  have ha1 : a % P = a := Int.emod_emod_of_dvd _ (dvd_refl P)
  have hne1 : b ≠ (α + β) % P := by
    intro e; apply hα
    have : (a + b) % P = (0 + b) % P := by rw [hab, ← e, zero_add, hb1]
    have := Int.ModEq.add_right_cancel' b this
    rw [Int.ModEq, ha1] at this; simpa using this
  have hne2 : a ≠ (α + β) % P := by
    intro e; apply hβ
    have : (a + b) % P = (a + 0) % P := by rw [hab, ← e, add_zero, ha1]
    have := Int.ModEq.add_left_cancel' a this
    rw [Int.ModEq, hb1] at this; simpa using this
  have key : ∀ x ∈ insert α K, ∀ y ∈ insert β K, f x + f y = φ ((x + y) % P) := by
    intro x hx y hy
    have cx : x % P = 0 ∨ x % P = a := by
      rcases mem_insert.1 hx with rfl | hx
      · right; rfl
      · left; exact hK x hx
    have cy : y % P = 0 ∨ y % P = b := by
      rcases mem_insert.1 hy with rfl | hy
      · right; rfl
      · left; exact hK y hy
    simp only [f, φ]
    rw [Int.add_emod]
    rcases cx with h1 | h1 <;> rcases cy with h2 | h2 <;> rw [h1, h2]
    · simp
    · rw [zero_add, hb1]; simp [hβ, hne1]
    · rw [add_zero, ha1]; simp [hα, hne2]
    · rw [hab]; simp [hα, hβ, hγ]; norm_num
  refine ⟨f, f, fun x hx x' hx' y hy y' hy' e => ?_, Or.inl ⟨α, mem_insert_self _ _, 0,
    mem_insert_of_mem h0K, by
      show (if α % P = 0 then (0 : ℚ) else 1) ≠ if (0 : ℤ) % P = 0 then 0 else 1
      rw [if_neg hα]; simp⟩⟩
  rw [key x hx y hy, key x' hx' y' hy', ← hmod (x + y), e, hmod]

/-- Kneser for an aperiodic sum. -/
theorem kneser_aper (hK : KneserRes) {A B : Finset ℤ} {n : ℤ} (hn : 0 < n)
    (hA : ∀ x ∈ A, 0 ≤ x ∧ x < n) (hB : ∀ y ∈ B, 0 ≤ y ∧ y < n) (hA0 : A.Nonempty)
    (hB0 : B.Nonempty) (hap : ∀ g, 0 < g → g < n → ∃ s ∈ resid (A + B) n, (s + g) % n ∉ resid (A + B) n) :
    (A.card : ℤ) + B.card ≤ (resid (A + B) n).card + 1 := by
  obtain ⟨hk, hk0, hkn, -, hkcl, hkK⟩ := hK n A B hn hA0 hB0 hA hB
  change ∀ z ∈ resid (A + B) n, (z + n / hk) % n ∈ resid (A + B) n at hkcl
  change (A.card : ℤ) + B.card ≤ (resid (A + B) n).card + hk at hkK
  by_contra hc
  have hk2 : 2 ≤ hk := by omega
  obtain ⟨K, hKe⟩ := hkn
  have hKpos : 0 < K := by
    rcases lt_trichotomy K 0 with h' | h' | h'
    · nlinarith
    · rw [h', mul_zero] at hKe; omega
    · exact h'
  have hnK : n / hk = K := by rw [hKe]; exact Int.mul_ediv_cancel_left _ (by omega)
  rw [hnK] at hkcl
  obtain ⟨s, hs, hs'⟩ := hap K hKpos (by rw [hKe]; nlinarith)
  exact hs' (hkcl s hs)

/-- **Two singletons, `K + K ⊆ K`.** -/
theorem ts_closed {K : Finset ℤ} {n α β : ℤ} (hn : 0 < n) (hKb : ∀ x ∈ K, 0 ≤ x ∧ x < n)
    (h0K : (0 : ℤ) ∈ K) (hαK : α ∉ K) (hβK : β ∉ K) (hαb : 0 ≤ α ∧ α < n) (hβb : 0 ≤ β ∧ β < n)
    (huq : UniqRep n (insert α K) (insert β K) α β)
    (hKK : ∀ x ∈ K, ∀ y ∈ K, (x + y) % n ∈ K) : ResHeight n (insert α K) (insert β K) := by
  have hγ0 : ∀ z ∈ K, (α + β) % n ≠ z := by
    intro z hz e
    have := huq z (mem_insert_of_mem hz) 0 (mem_insert_of_mem h0K)
      (by rw [add_zero, Int.emod_eq_of_lt (hKb z hz).1 (hKb z hz).2, e])
    exact hαK (this.1 ▸ hz)
  by_cases hK1 : ∀ x ∈ K, x = 0
  · refine indic_res hn (dvd_refl n) h0K (fun x hx => by rw [hK1 x hx]; simp) ?_ ?_ ?_
    · rw [Int.emod_eq_of_lt hαb.1 hαb.2]; intro e; exact hαK (e ▸ h0K)
    · rw [Int.emod_eq_of_lt hβb.1 hβb.2]; intro e; exact hβK (e ▸ h0K)
    · exact hγ0 0 h0K
  push Not at hK1
  obtain ⟨x0, hx0, hx00⟩ := hK1
  have hx0b := hKb x0 hx0
  obtain ⟨P, hP0, hPn', hPn, hPcl, hmin⟩ := min_period hn hKb
    ⟨x0, by omega, hx0b.2, fun z hz => hKK z hz x0 hx0⟩
  have hKm : ∀ x ∈ K, x % P = 0 := fun x hx =>
    Int.emod_eq_zero_of_dvd (period_mult hn hKb hP0 hPcl hmin (fun z hz => hKK z hz x hx))
  have hin : ∀ z, 0 ≤ z → z < n → z % P = 0 → z ∈ K := fun z h0 h1 hz =>
    closed_class hn hP0 hPn hKb hPcl h0K h0 h1 (by rw [hz]; simp)
  refine indic_res hP0 hPn h0K hKm ?_ ?_ ?_
  · intro e; exact hαK (hin α hαb.1 hαb.2 e)
  · intro e; exact hβK (hin β hβb.1 hβb.2 e)
  · intro e
    have := hin ((α + β) % n) (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn)
      (by rw [Int.emod_emod_of_dvd _ hPn]; exact e)
    exact hγ0 _ this rfl

end BridgePlan.Finite
