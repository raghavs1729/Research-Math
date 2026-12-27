import P.Bridge.Finite.LQL3

/-!
# The quotient lemma: condition (2), second shortcut

`shortB`: `V₀ = V ∖ {β}` stabilizes `U₀ = U ∖ {α}`. Then `α + V₀` misses `U₀` and, by the count,
`U₀ + β ⊆ U₀ ∪ (α + V₀)`. If `U₀ + β ⊆ U₀`, `α` gets its own height; otherwise a full class of the
least period `K` of `U₀` lies in `α + V₀`, so `V₀` is the subgroup of order `n/K` and modulo `K` the
sum adds the one class of `γ = α + β` (two-point case).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

set_option maxHeartbeats 3200000 in
theorem shortB {U V : Finset ℤ} {n α β : ℤ} (hn : 0 < n) (hU : ∀ x ∈ U, 0 ≤ x ∧ x < n)
    (hV : ∀ y ∈ V, 0 ≤ y ∧ y < n) (hU2 : 2 ≤ U.card) (hα : α ∈ U) (hβ : β ∈ V)
    (h0V : (0 : ℤ) ∈ V) (hβ0 : β ≠ 0) (hV3 : 3 ≤ V.card)
    (hcrit : ((resid (U + V) n).card : ℤ) + 1 = U.card + V.card)
    (huq : UniqRep n U V α β)
    (hB : ∀ x ∈ U.erase α, ∀ t ∈ V.erase β, (x + t) % n ∈ U.erase α) : ResHeight n U V := by
  set U0 := U.erase α
  set V0 := V.erase β
  have hU0b : ∀ x ∈ U0, 0 ≤ x ∧ x < n := fun x hx => hU x (mem_of_mem_erase hx)
  have h0V0 : (0 : ℤ) ∈ V0 := mem_erase.2 ⟨Ne.symm hβ0, h0V⟩
  set γ := (α + β) % n
  set Aα := V0.image (fun t => (α + t) % n)
  set Bβ := U0.image (fun x => (x + β) % n)
  have hAc : Aα.card = V0.card := card_image_of_injOn (fun t ht t' ht' e => by
    have hb := hV t (mem_of_mem_erase ht); have hb' := hV t' (mem_of_mem_erase ht')
    have := Int.ModEq.dvd (show (α + t') % n = (α + t) % n from e.symm)
    rw [show α + t - (α + t') = t - t' by ring] at this
    exact eq_of_dvd_of_bounds hb.1 hb.2 hb'.1 hb'.2 this)
  -- closure of `U₀` under `−t`, `t ∈ V₀`
  have hneg : ∀ t ∈ V0, ∀ x ∈ U0, (x - t) % n ∈ U0 := by
    intro t ht x hx
    have h := closed_gcd hn hU0b (fun x hx => hB x hx t ht)
    obtain ⟨k, hk⟩ := Int.gcd_dvd_left t n
    have := h (-k) x hx
    rwa [show x + -k * (Int.gcd t n : ℤ) = x - (Int.gcd t n : ℤ) * k by ring, ← hk] at this
  -- `α + V₀` misses `U₀`
  have hAU : Disjoint U0 Aα := by
    rw [disjoint_left]; intro z hz hz'
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hz'
    have := hneg t ht _ hz
    rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl n), ← Int.sub_emod, show α + t - t = α by ring,
      Int.emod_eq_of_lt (hU α hα).1 (hU α hα).2] at this
    exact (notMem_erase α U) this
  -- `γ` is new
  have hγU0 : γ ∉ U0 := fun h' => by
    have := huq γ (mem_of_mem_erase h') 0 h0V (by
      rw [add_zero, Int.emod_eq_of_lt (hU0b γ h').1 (hU0b γ h').2])
    exact hβ0 this.2.symm
  have hγA : γ ∉ Aα := fun h' => by
    obtain ⟨t, ht, e⟩ := mem_image.1 h'
    exact (ne_of_mem_erase ht) (huq α hα t (mem_of_mem_erase ht) e).2
  have hγB : γ ∉ Bβ := fun h' => by
    obtain ⟨x, hx, e⟩ := mem_image.1 h'
    exact (ne_of_mem_erase hx) (huq x (mem_of_mem_erase hx) β hβ e).1
  -- the sum
  have hS : resid (U + V) n = U0 ∪ Aα ∪ Bβ ∪ {γ} := by
    ext z; simp only [mem_resid, mem_add, mem_union, mem_singleton]
    constructor
    · rintro ⟨s, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      by_cases hxa : x = α <;> by_cases hyb : y = β
      · right; rw [hxa, hyb]
      · left; left; right
        exact mem_image.2 ⟨y, mem_erase.2 ⟨hyb, hy⟩, by rw [hxa]⟩
      · left; right; exact mem_image.2 ⟨x, mem_erase.2 ⟨hxa, hx⟩, by rw [hyb]⟩
      · left; left; left; exact hB x (mem_erase.2 ⟨hxa, hx⟩) y (mem_erase.2 ⟨hyb, hy⟩)
    · rintro (((hz | hz) | hz) | hz)
      · exact ⟨z + 0, ⟨z, mem_of_mem_erase hz, 0, h0V, rfl⟩,
          by rw [add_zero, Int.emod_eq_of_lt (hU0b z hz).1 (hU0b z hz).2]⟩
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hz
        exact ⟨α + t, ⟨α, hα, t, mem_of_mem_erase ht, rfl⟩, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        exact ⟨x + β, ⟨x, mem_of_mem_erase hx, β, hβ, rfl⟩, rfl⟩
      · rw [hz]; exact ⟨α + β, ⟨α, hα, β, hβ, rfl⟩, rfl⟩
  have hU0c : U0.card = U.card - 1 := card_erase_of_mem hα
  have hV0c : V0.card = V.card - 1 := card_erase_of_mem hβ
  -- `U₀ + β ⊆ U₀ ∪ (α + V₀)`
  have hBsub : Bβ ⊆ U0 ∪ Aα := by
    by_contra hc
    obtain ⟨z, hzB, hzn⟩ := not_subset.1 hc
    have h1 : U0 ∪ Aα ∪ {z} ∪ {γ} ⊆ resid (U + V) n := by
      rw [hS]; intro w hw
      simp only [mem_union, mem_singleton] at hw ⊢
      rcases hw with ((hw | hw) | hw) | hw
      · left; left; left; exact hw
      · left; left; right; exact hw
      · left; right; rw [hw]; exact hzB
      · right; exact hw
    have h2 := card_le_card h1
    rw [card_union_of_disjoint (disjoint_singleton_right.2 (by
        simp only [mem_union, mem_singleton, not_or]
        exact ⟨⟨hγU0, hγA⟩, fun e => hγB (e ▸ hzB)⟩)),
      card_union_of_disjoint (disjoint_singleton_right.2 hzn), card_union_of_disjoint hAU,
      card_singleton, card_singleton] at h2
    push_cast [hU0c, hV0c, hAc, Nat.cast_sub (show 1 ≤ U.card by omega),
      Nat.cast_sub (show 1 ≤ V.card by omega)] at h2
    omega
  by_cases hBU : Bβ ⊆ U0
  · -- `α` gets its own height
    apply alpha_res hα hU2
    intro x hx hxa y hy y' hy' e
    have hxy : (x + y') % n ∈ U0 := by
      by_cases hyb : y' = β
      · exact hBU (mem_image.2 ⟨x, mem_erase.2 ⟨hxa, hx⟩, by rw [hyb]⟩)
      · exact hB x (mem_erase.2 ⟨hxa, hx⟩) y' (mem_erase.2 ⟨hyb, hy'⟩)
    rw [← e] at hxy
    by_cases hyb : y = β
    · rw [hyb] at hxy; exact hγU0 hxy
    · exact disjoint_left.1 hAU hxy (mem_image.2 ⟨y, mem_erase.2 ⟨hyb, hy⟩, rfl⟩)
  · -- a full class inside `α + V₀`
    obtain ⟨z1, hz1B, hz1U⟩ := not_subset.1 hBU
    obtain ⟨x1, hx1, rfl⟩ := mem_image.1 hz1B
    obtain ⟨t0, ht0, ht0ne⟩ : ∃ t0 ∈ V0, t0 ≠ 0 := by
      by_contra hno; push Not at hno
      have := card_le_card (show V0 ⊆ {0} from fun y hy => mem_singleton.2 (hno y hy))
      rw [card_singleton] at this; omega
    have ht0b := hV t0 (mem_of_mem_erase ht0)
    obtain ⟨K, hK0, hKn', hKn, hKcl, hmin⟩ := min_period hn hU0b
      ⟨t0, by omega, ht0b.2, fun x hx => hB x hx t0 ht0⟩
    have hVm : ∀ t ∈ V0, t % K = 0 := fun t ht =>
      Int.emod_eq_zero_of_dvd (period_mult hn hU0b hK0 hKcl hmin (fun x hx => hB x hx t ht))
    have hpos : 0 < n / K := Int.ediv_pos_of_pos_of_dvd hn hK0.le hKn
    -- the class of `z₁` lies in `α + V₀`
    have hcls : (Ico 0 n).filter (fun r => r % K = (x1 + β) % n % K) ⊆ Aα := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
      obtain ⟨hr0, hrn⟩ := mem_Ico.1 hr1
      obtain ⟨q, hq⟩ : K ∣ r - (x1 + β) := by
        have : r % K = (x1 + β) % K := by rw [hr2, Int.emod_emod_of_dvd _ hKn]
        exact Int.ModEq.dvd this.symm
      have hx' := closed_mul hn hK0 hKn hU0b hKcl q x1 hx1
      have hrB : r ∈ Bβ := mem_image.2 ⟨(x1 + q * K) % n, hx', by
        rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl n), ← Int.add_emod,
          show x1 + q * K + β = r by rw [mul_comm]; linarith, Int.emod_eq_of_lt hr0 hrn]⟩
      have hrU : r ∉ U0 := fun h' => hz1U (closed_class hn hK0 hKn hU0b hKcl h'
        (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn) (by rw [hr2]))
      rcases mem_union.1 (hBsub hrB) with h' | h'
      · exact absurd h' hrU
      · exact h'
    have hclc := card_class (l := n) hK0 hpos (Int.mul_ediv_cancel' hKn).symm
      (Int.emod_nonneg ((x1 + β) % n) hK0.ne') (Int.emod_lt_of_pos ((x1 + β) % n) hK0)
    have h1 := card_le_card hcls
    -- `V₀` is the subgroup of multiples of `K`
    set M := (range (n / K).toNat).image (fun j : ℕ => (j : ℤ) * K)
    have hMc : (M.card : ℤ) = n / K := by
      rw [card_image_of_injective _ (fun i j e => by
        have := mul_right_cancel₀ hK0.ne' e; exact_mod_cast this), card_range,
        Int.toNat_of_nonneg hpos.le]
    have hV0M : V0 ⊆ M := by
      intro y hy
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (hVm y hy)
      have hyb := hV y (mem_of_mem_erase hy)
      have hq0 : 0 ≤ q := by nlinarith
      have hqn : q < n / K := by
        have : K * q < K * (n / K) := by rw [Int.mul_ediv_cancel' hKn]; omega
        exact lt_of_mul_lt_mul_left this hK0.le
      exact mem_image.2 ⟨q.toNat, mem_range.2 (by omega), by rw [Int.toNat_of_nonneg hq0, hq]; ring⟩
    have hV0eq : V0 = M := eq_of_subset_of_card_le hV0M (by
      have := card_le_card hV0M; push_cast at h1 hclc hMc; omega)
    have hβK : β % K ≠ 0 := by
      intro hb
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hb
      have hβb := hV β hβ
      have hq0 : 0 ≤ q := by nlinarith
      have hqn : q < n / K := by
        have : K * q < K * (n / K) := by rw [Int.mul_ediv_cancel' hKn]; omega
        exact lt_of_mul_lt_mul_left this hK0.le
      have : β ∈ M := mem_image.2 ⟨q.toNat, mem_range.2 (by omega), by
        rw [Int.toNat_of_nonneg hq0, hq]; ring⟩
      rw [← hV0eq] at this
      exact (notMem_erase β V) this
    have hV' : resid V K = {0, β % K} := by
      ext y; simp only [mem_resid, mem_insert, mem_singleton]
      constructor
      · rintro ⟨t, ht, rfl⟩
        by_cases htb : t = β
        · right; rw [htb]
        · left; exact hVm t (mem_erase.2 ⟨htb, ht⟩)
      · rintro (rfl | rfl)
        · exact ⟨0, h0V, by simp⟩
        · exact ⟨β, hβ, rfl⟩
    -- the classes of the sum
    have hαK : α % K ∉ resid U0 K := fun h' => by
      obtain ⟨x, hx, ex⟩ := mem_resid.1 h'
      exact (notMem_erase α U) (closed_class hn hK0 hKn hU0b hKcl hx (hU α hα).1 (hU α hα).2 ex.symm)
    have hγK : γ % K ∉ resid U0 K := fun h' => by
      obtain ⟨x, hx, ex⟩ := mem_resid.1 h'
      exact hγU0 (closed_class hn hK0 hKn hU0b hKcl hx (Int.emod_nonneg _ hn.ne')
        (Int.emod_lt_of_pos _ hn) ex.symm)
    have hαγ : γ % K ≠ α % K := by
      intro e
      apply hβK
      have : (α + β) % K = α % K := by rw [← Int.emod_emod_of_dvd (α + β) hKn]; exact e
      have := Int.ModEq.dvd this.symm
      rw [show α + β - α = β by ring] at this
      exact Int.emod_eq_zero_of_dvd this
    have hUK : resid U K = insert (α % K) (resid U0 K) := by
      ext c; simp only [mem_resid, mem_insert]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxa : x = α
        · left; rw [hxa]
        · right; exact ⟨x, mem_erase.2 ⟨hxa, hx⟩, rfl⟩
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨α, hα, rfl⟩
        · exact ⟨x, mem_of_mem_erase hx, rfl⟩
    have hAK : ∀ z ∈ Aα, z % K = α % K := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hz
      rw [Int.emod_emod_of_dvd _ hKn, Int.add_emod, hVm t ht, add_zero, Int.emod_emod_of_dvd _ (dvd_refl K)]
    have hSK : resid (U + V) K = insert (γ % K) (insert (α % K) (resid U0 K)) := by
      rw [← resid_resid (U + V) hKn, hS]
      ext c; simp only [mem_resid, mem_union, mem_singleton, mem_insert]
      constructor
      · rintro ⟨w, ((hw | hw) | hw) | hw, rfl⟩
        · right; right; exact ⟨w, hw, rfl⟩
        · right; left; exact hAK w hw
        · rcases mem_union.1 (hBsub hw) with h' | h'
          · right; right; exact ⟨w, h', rfl⟩
          · right; left; exact hAK w h'
        · left; rw [hw]
      · rintro (rfl | rfl | ⟨w, hw, rfl⟩)
        · exact ⟨γ, Or.inr rfl, rfl⟩
        · exact ⟨(α + 0) % n, Or.inl (Or.inl (Or.inr (mem_image.2 ⟨0, h0V0, rfl⟩))), by
            rw [add_zero, Int.emod_emod_of_dvd _ hKn]⟩
        · exact ⟨w, Or.inl (Or.inl (Or.inl hw)), rfl⟩
    have hcrit' : ((resid (U + V) K).card : ℤ) = (resid U K).card + 1 := by
      rw [hSK, hUK, card_insert_of_notMem (by
          simp only [mem_insert, not_or]; exact ⟨hαγ, hγK⟩),
        card_insert_of_notMem hαK]
      push_cast; ring
    exact quot_two hK0 hKn hV' (lt_of_le_of_ne (Int.emod_nonneg _ hK0.ne') (Ne.symm hβK))
      (Int.emod_lt_of_pos _ hK0) hcrit' (card_pos.2 ⟨α % K, mem_resid.2 ⟨α, hα, rfl⟩⟩)

end BridgePlan.Finite
