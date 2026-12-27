import P.Bridge.HalfA.Lim

-- ===== Annuli =====

/-!
# The sparse-case cut (LIMITFORMS l.47, "Average over a diverging number of disjoint dyadic annuli")

`annulus_pigeon`: among `m ≥ 1` dyadic annuli `(N₀ 2^j, N₀ 2^{j+1}]`, `j < m`, one carries at most
`S / m` points of `T` if all of them together carry at most `S`.
-/

open Finset

namespace BridgePlan.HalfA

theorem annulus_pigeon (T : Finset ℤ) (N₀ : ℤ) (hN₀ : 0 < N₀) (m : ℕ) (hm : 1 ≤ m) (S : ℝ)
    (hS : ((T.filter (fun x => N₀ < x ∧ x ≤ N₀ * 2 ^ m)).card : ℝ) ≤ S) :
    ∃ j < m, ((T.filter (fun x => N₀ * 2 ^ j < x ∧ x ≤ N₀ * 2 ^ (j + 1))).card : ℝ) * m ≤ S := by
  classical
  by_contra hcon
  push Not at hcon
  -- the annuli are disjoint and lie inside `(N₀, N₀ 2^m]`
  have hsub : (range m).biUnion (fun j => T.filter (fun x => N₀ * 2 ^ j < x ∧ x ≤ N₀ * 2 ^ (j + 1))) ⊆
      T.filter (fun x => N₀ < x ∧ x ≤ N₀ * 2 ^ m) := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := mem_biUnion.1 hx
    rw [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_, ?_⟩
    · have : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith [hx.2.1]
    · have : (2 : ℤ) ^ (j + 1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by rw [mem_range] at hj; omega)
      nlinarith [hx.2.2]
  have hdisj : Set.PairwiseDisjoint (range m : Set ℕ)
      (fun j => T.filter (fun x => N₀ * 2 ^ j < x ∧ x ≤ N₀ * 2 ^ (j + 1))) := by
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro x h1 h2
    rw [mem_filter] at h1 h2
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (2 : ℤ) ^ (i + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) h
      nlinarith [h1.2.2, h2.2.1]
    · have : (2 : ℤ) ^ (j + 1) ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) h
      nlinarith [h2.2.2, h1.2.1]
  have hc := card_le_card hsub
  rw [card_biUnion hdisj] at hc
  have hc' : (∑ j ∈ range m, ((T.filter (fun x => N₀ * 2 ^ j < x ∧ x ≤ N₀ * 2 ^ (j + 1))).card : ℝ)) ≤ S := by
    have : ((∑ j ∈ range m, (T.filter (fun x => N₀ * 2 ^ j < x ∧ x ≤ N₀ * 2 ^ (j + 1))).card : ℕ) : ℝ) ≤ S :=
      le_trans (by exact_mod_cast hc) hS
    push_cast at this; exact this
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : ∑ j ∈ range m, S / m < ∑ j ∈ range m, ((T.filter (fun x => N₀ * 2 ^ j < x ∧ x ≤ N₀ * 2 ^ (j + 1))).card : ℝ) := by
    apply sum_lt_sum_of_nonempty ⟨0, mem_range.2 (by omega)⟩
    intro j hj
    have := hcon j (mem_range.1 hj)
    rw [div_lt_iff₀ hm']; linarith
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hm')] at this
  linarith

end BridgePlan.HalfA

-- ===== CutOfRegion =====

namespace BridgePlan.HalfA

open Finset Filter

/-- **A cut from a sparse region**: `O(W)` points in `(N₀, Top]`, arbitrarily many doublings from `N₀` to
`Top`, `Top = o(p)`, `N₀ / W → ∞` ⇒ a cut `N` (`N = o(p)`, `N / W → ∞`) with `o(W)` points in
`(N/2, N]`. -/
theorem cut_of_region (p W : ℕ → ℕ) (T : ℕ → Finset ℤ) (N₀ Top : ℕ → ℤ) (K : ℝ) (hK : 0 ≤ K)
    (hN₀ : ∀ᶠ n in Uf, 0 < N₀ n) (hdbl : ∀ M : ℕ, ∀ᶠ n in Uf, N₀ n * 2 ^ M ≤ Top n)
    (hcount : ∀ᶠ n in Uf, (((T n).filter (fun x => N₀ n < x ∧ x ≤ Top n)).card : ℝ) ≤ K * W n)
    (hTop : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (Top n : ℝ) ≤ ε * p n)
    (hN₀W : ∀ M : ℝ, ∀ᶠ n in Uf, M * W n ≤ N₀ n) :
    ∃ N : ℕ → ℕ, (∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (N n : ℝ) ≤ ε * p n) ∧ (∀ M : ℝ, ∀ᶠ n in Uf, M * W n ≤ N n) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ n in Uf,
        (((T n).filter (fun x => (N n : ℤ) / 2 < x ∧ x ≤ (N n : ℤ))).card : ℝ) ≤ ε * W n) := by
  classical
  -- the number of available doublings
  set m : ℕ → ℕ := fun n => Nat.findGreatest (fun m => N₀ n * 2 ^ m ≤ Top n) n
  have hm_spec : ∀ᶠ n in Uf, N₀ n * 2 ^ m n ≤ Top n := by
    filter_upwards [hdbl 0] with n hn
    exact Nat.findGreatest_spec (P := fun m => N₀ n * 2 ^ m ≤ Top n) (Nat.zero_le n) (by simpa using hn)
  have hm_big : ∀ M : ℕ, ∀ᶠ n in Uf, M ≤ m n := by
    intro M
    have hev : ∀ᶠ n in Uf, M ≤ n := Nat.hyperfilter_le_atTop (eventually_ge_atTop M)
    filter_upwards [hdbl M, hev] with n hn hMn
    exact Nat.le_findGreatest hMn hn
  -- the good annulus at each index
  have hgood : ∀ᶠ n in Uf, ∃ j < max 1 (m n), (((T n).filter (fun x => N₀ n * 2 ^ j < x ∧
      x ≤ N₀ n * 2 ^ (j + 1))).card : ℝ) * (max 1 (m n) : ℕ) ≤ K * W n := by
    filter_upwards [hN₀, hm_spec, hcount, hm_big 1] with n h0 hs hc hm1
    refine annulus_pigeon (T n) (N₀ n) h0 (max 1 (m n)) (le_max_left _ _) (K * W n) (le_trans ?_ hc)
    rw [max_eq_right hm1]
    exact_mod_cast card_le_card (fun x hx => by
      simp only [mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1, hx.2.2.trans hs⟩)
  set j : ℕ → ℕ := fun n => if h : ∃ j < max 1 (m n), (((T n).filter (fun x => N₀ n * 2 ^ j < x ∧
      x ≤ N₀ n * 2 ^ (j + 1))).card : ℝ) * (max 1 (m n) : ℕ) ≤ K * W n then h.choose else 0
  have hj : ∀ᶠ n in Uf, j n < max 1 (m n) ∧ (((T n).filter (fun x => N₀ n * 2 ^ j n < x ∧
      x ≤ N₀ n * 2 ^ (j n + 1))).card : ℝ) * (max 1 (m n) : ℕ) ≤ K * W n := by
    filter_upwards [hgood] with n h
    simp only [j, dif_pos h]; exact h.choose_spec
  refine ⟨fun n => (N₀ n * 2 ^ (j n + 1)).toNat, fun ε hε => ?_, fun M => ?_, fun ε hε => ?_⟩
  · filter_upwards [hj, hN₀, hm_spec, hTop ε hε, hm_big 1] with n hjn h0 hs ht hm1
    have hpow : (2 : ℤ) ^ (j n + 1) ≤ 2 ^ m n := pow_le_pow_right₀ (by norm_num) (by
      have := hjn.1; rw [max_eq_right hm1] at this; omega)
    have : N₀ n * 2 ^ (j n + 1) ≤ Top n := le_trans (by nlinarith) hs
    have h' : ((N₀ n * 2 ^ (j n + 1)).toNat : ℤ) = N₀ n * 2 ^ (j n + 1) := Int.toNat_of_nonneg (by positivity)
    have : (((N₀ n * 2 ^ (j n + 1)).toNat : ℕ) : ℝ) ≤ (Top n : ℝ) := by
      rw [show (((N₀ n * 2 ^ (j n + 1)).toNat : ℕ) : ℝ) = ((N₀ n * 2 ^ (j n + 1) : ℤ) : ℝ) by
        rw [← h']; push_cast; rfl]
      exact_mod_cast this
    linarith
  · filter_upwards [hN₀W M, hN₀] with n hn h0
    have h' : ((N₀ n * 2 ^ (j n + 1)).toNat : ℤ) = N₀ n * 2 ^ (j n + 1) := Int.toNat_of_nonneg (by positivity)
    have : (N₀ n : ℝ) ≤ (((N₀ n * 2 ^ (j n + 1)).toNat : ℕ) : ℝ) := by
      rw [show (((N₀ n * 2 ^ (j n + 1)).toNat : ℕ) : ℝ) = ((N₀ n * 2 ^ (j n + 1) : ℤ) : ℝ) by
        rw [← h']; push_cast; rfl]
      have : N₀ n ≤ N₀ n * 2 ^ (j n + 1) := by
        have : (1 : ℤ) ≤ 2 ^ (j n + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      exact_mod_cast this
    linarith
  · obtain ⟨M, hM⟩ := exists_nat_gt (K / ε)
    filter_upwards [hj, hN₀, hm_big (max 1 M)] with n hjn h0 hmM
    have h' : ((N₀ n * 2 ^ (j n + 1)).toNat : ℤ) = N₀ n * 2 ^ (j n + 1) := Int.toNat_of_nonneg (by positivity)
    have hhalf : ((N₀ n * 2 ^ (j n + 1)).toNat : ℤ) / 2 = N₀ n * 2 ^ j n := by
      rw [h', pow_succ, ← mul_assoc, Int.mul_ediv_cancel _ (by norm_num)]
    show (((T n).filter (fun x => ((N₀ n * 2 ^ (j n + 1)).toNat : ℤ) / 2 < x ∧
      x ≤ ((N₀ n * 2 ^ (j n + 1)).toNat : ℤ))).card : ℝ) ≤ ε * W n
    rw [hhalf, h']
    have hm1 : (1 : ℕ) ≤ max 1 (m n) := le_max_left _ _
    have hmM' : (M : ℝ) ≤ ((max 1 (m n) : ℕ) : ℝ) := by
      have : M ≤ max 1 (m n) := le_trans (le_max_right 1 M) (le_trans hmM (le_max_right _ _))
      exact_mod_cast this
    have hW0 : (0 : ℝ) ≤ W n := Nat.cast_nonneg _
    have hc := hjn.2
    have hpos : (0 : ℝ) < ((max 1 (m n) : ℕ) : ℝ) := by exact_mod_cast hm1
    -- `count ≤ K W / m ≤ ε W`
    have hKM : K ≤ ε * M := by
      have h1 := (div_lt_iff₀ hε).1 hM
      have h2 : (M : ℝ) * ε = ε * M := mul_comm _ _
      linarith
    have hcnt : (((T n).filter (fun x => N₀ n * 2 ^ j n < x ∧ x ≤ N₀ n * 2 ^ (j n + 1))).card : ℝ) *
        ((max 1 (m n) : ℕ) : ℝ) ≤ ε * W n * ((max 1 (m n) : ℕ) : ℝ) := by
      calc _ ≤ K * W n := hc
        _ ≤ ε * M * W n := mul_le_mul_of_nonneg_right hKM hW0
        _ ≤ ε * W n * ((max 1 (m n) : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_left hmM' (mul_nonneg hε.le hW0)
          linarith [mul_comm (ε * M) (W n : ℝ), mul_assoc ε (M : ℝ) (W n : ℝ), mul_assoc ε (W n : ℝ) (M : ℝ)]
    exact le_of_mul_le_mul_right hcnt hpos

end BridgePlan.HalfA
