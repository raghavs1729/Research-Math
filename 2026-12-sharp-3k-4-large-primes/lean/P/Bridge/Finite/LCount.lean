import P.Bridge.Finite.Common

/-!
# Counting representatives in residue classes; Prop Q of w4b (statement)

For a finite `T ⊆ ℤ` and `n > 0`: `|T| ≥ |D| + |Λ| + |S₃| + β`, where `D` is the set of residues of
`T`, `Λ ⊆ D` a set of residues with at least two representatives each, `S₃ ⊆ Λ` residues with at least
three, and `β = Σ_{s ∈ D ∖ Λ} (n_s − 1)` (`betaR`). `PropQHyp` is Proposition `prop:w4b-Q`
(integer form), a named hypothesis until proved.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

/-- Representatives of the residue `s` in `T`. -/
def fib (T : Finset ℤ) (n s : ℤ) : Finset ℤ := T.filter (fun t => t % n = s)

/-- `β = Σ_{s ∈ D ∖ Λ} (n_s − 1)`. -/
def betaR (T : Finset ℤ) (n : ℤ) (Λ : Finset ℤ) : ℤ :=
  ((T.filter (fun t => t % n ∉ Λ)).card : ℤ) - ((resid T n \ Λ).card : ℤ)

theorem mem_resid {X : Finset ℤ} {n s : ℤ} : s ∈ resid X n ↔ ∃ x ∈ X, x % n = s := by
  simp [resid]

theorem resid_bd {X : Finset ℤ} {n s : ℤ} (hn : 0 < n) (hs : s ∈ resid X n) : 0 ≤ s ∧ s < n := by
  obtain ⟨x, -, rfl⟩ := mem_resid.1 hs
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn⟩

theorem resid_add (A B : Finset ℤ) (n : ℤ) : resid (resid A n + resid B n) n = resid (A + B) n := by
  ext s
  simp only [mem_resid, mem_add]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by rw [Int.add_emod]⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x % n + y % n, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, by rw [← Int.add_emod]⟩

/-- The fibre count. -/
theorem card_ge_fibers (T : Finset ℤ) (n : ℤ) (Λ S3 : Finset ℤ) (hΛ : Λ ⊆ resid T n)
    (h2 : ∀ s ∈ Λ, 2 ≤ (fib T n s).card) (hS3 : S3 ⊆ Λ) (h3 : ∀ s ∈ S3, 3 ≤ (fib T n s).card) :
    (resid T n).card + Λ.card + S3.card + betaR T n Λ ≤ (T.card : ℤ) := by
  have hsplit := card_filter_add_card_filter_not (s := T) (p := fun t => t % n ∈ Λ)
  have hsum : (T.filter (fun t => t % n ∈ Λ)).card = ∑ s ∈ Λ, (fib T n s).card := by
    rw [card_eq_sum_card_fiberwise (s := T.filter (fun t => t % n ∈ Λ)) (f := fun t => t % n)
      (t := Λ) (fun t ht => (mem_filter.1 ht).2)]
    apply sum_congr rfl
    intro s hs
    congr 1
    ext t; simp only [mem_filter, fib]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hs⟩, h2⟩
  have hlow : 2 * Λ.card + S3.card ≤ ∑ s ∈ Λ, (fib T n s).card := by
    have e : ∑ s ∈ Λ, (2 + if s ∈ S3 then 1 else 0) = 2 * Λ.card + S3.card := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, mul_comm]
      congr 1
      rw [show Λ.filter (· ∈ S3) = S3 by
        ext s; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS3 h, h⟩⟩]
      simp
    rw [← e]
    apply sum_le_sum
    intro s hs
    split_ifs with hs3
    · exact h3 s hs3
    · have := h2 s hs; omega
  have hres := card_sdiff_add_card_inter (resid T n) Λ
  rw [inter_eq_right.2 hΛ] at hres
  unfold betaR
  omega

/-- At most `β` residues outside `Λ` have two representatives. -/
theorem card_double_le (T : Finset ℤ) (n : ℤ) (Λ : Finset ℤ) :
    ((((resid T n) \ Λ).filter (fun s => 2 ≤ (fib T n s).card)).card : ℤ) ≤ betaR T n Λ := by
  unfold betaR
  have hsum : (T.filter (fun t => t % n ∉ Λ)).card = ∑ s ∈ resid T n \ Λ, (fib T n s).card := by
    rw [card_eq_sum_card_fiberwise (s := T.filter (fun t => t % n ∉ Λ)) (f := fun t => t % n)
      (t := resid T n \ Λ)
      (fun t ht => mem_sdiff.2 ⟨mem_image_of_mem _ (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩)]
    apply sum_congr rfl
    intro s hs
    congr 1
    ext t; simp only [mem_filter, fib]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact (mem_sdiff.1 hs).2⟩, h2⟩
  have hlow : ∑ s ∈ resid T n \ Λ, (1 + if 2 ≤ (fib T n s).card then 1 else 0) ≤
      ∑ s ∈ resid T n \ Λ, (fib T n s).card := by
    apply sum_le_sum
    intro s hs
    have : 1 ≤ (fib T n s).card := by
      obtain ⟨t, ht, e⟩ := mem_resid.1 (mem_sdiff.1 hs).1
      exact card_pos.2 ⟨t, mem_filter.2 ⟨ht, e⟩⟩
    split_ifs with h <;> omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_boole] at hlow
  simp only [Nat.cast_id] at hlow
  omega

/-- **Prop Q** (w4b `prop:w4b-Q`), integer form: `P, Q` the residues of `A, B` modulo `n`,
`Λ = P ∪ Q`, `D` the residues of `T = A + B`, `β` as in `betaR`. -/
def PropQHyp : Prop :=
  ∀ (n : ℤ) (A B : Finset ℤ) (κ : ℤ), 3 ≤ n → 0 ∈ resid A n → 0 ∈ resid B n →
    2 ≤ (resid A n).card → 2 ≤ (resid B n).card →
    (insert n (resid A n ∪ resid B n)).gcd id = 1 →
    κ ≤ (resid A n).card → κ ≤ (resid B n).card →
    κ + 1 ≤ ((resid A n ∪ resid B n).card : ℤ) →
    ((resid (A + B) n).card : ℤ) + betaR (A + B) n (resid A n ∪ resid B n) ≤
      (resid A n).card + (resid B n).card - 1 - ((resid A n ∪ resid B n).card - κ - 1) →
    ((resid (A + B) n).card : ℤ) ≤ n - 2 →
    ∃ k : ℕ, (k : ℤ) ∣ n ∧ HasHeightMod A B k

end BridgePlan.Finite
