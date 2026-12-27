import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.NAry
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Intervals in `ℤ/N`

`I x a = {x, x + 1, …, x + a − 1}` in `ZMod N`. Used as the images of near sequences in the proof of
`KemCore` (Boothby–DeVos–Montejano, Section 7).

* `eq_I_of_crit`: if `|I x a + D| ≤ a + |D| − 1`, `a ≥ 2` and the sum is not everything, `D` is an
  interval;
* `stab_I`: the stabilizer of a proper nonempty interval is trivial;
* `compl_neg_I`: the complement of minus an interval is an interval.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.Trio

variable {N : ℕ} [NeZero N]

/-- The interval `{x, …, x + a − 1}` of `ZMod N`. -/
def I (x : ZMod N) (a : ℕ) : Finset (ZMod N) := (range a).image (fun i : ℕ => x + i)

theorem mem_I {x y : ZMod N} {a : ℕ} : y ∈ I x a ↔ ∃ i < a, x + (i : ZMod N) = y := by
  simp [I]

theorem natCast_inj_lt {i j : ℕ} (hi : i < N) (hj : j < N) (h : (i : ZMod N) = j) : i = j := by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

theorem card_I {x : ZMod N} {a : ℕ} (h : a ≤ N) : (I x a).card = a := by
  rw [I, card_image_of_injOn, card_range]
  intro i hi j hj e
  simp only [coe_range, Set.mem_Iio] at hi hj
  exact natCast_inj_lt (by omega) (by omega) (add_left_cancel e)

theorem I_univ {x : ZMod N} {a : ℕ} (h : N ≤ a) : I x a = univ := by
  rw [eq_univ_iff_forall]; intro y
  exact mem_I.2 ⟨(y - x).val, lt_of_lt_of_le (ZMod.val_lt _) h, by simp⟩

theorem I_add {x y : ZMod N} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    I x a + I y b = I (x + y) (a + b - 1) := by
  ext z
  rw [mem_add, mem_I]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_I.1 hu
    obtain ⟨j, hj, rfl⟩ := mem_I.1 hv
    exact ⟨i + j, by omega, by push_cast; ring⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨x + (min p (a - 1) : ℕ), mem_I.2 ⟨_, by omega, rfl⟩, y + (p - min p (a - 1) : ℕ),
      mem_I.2 ⟨_, by omega, rfl⟩, ?_⟩
    rw [Nat.cast_sub (by omega)]; ring

theorem univ_of_succ {S : Finset (ZMod N)} (hS : S.Nonempty) (h : ∀ s ∈ S, s + 1 ∈ S) : S = univ := by
  obtain ⟨s, hs⟩ := hS
  have : ∀ n : ℕ, s + n ∈ S := by
    intro n; induction n with
    | zero => simpa
    | succ n ih => have := h _ ih; push_cast; rwa [← add_assoc]
  rw [eq_univ_iff_forall]; intro x
  have := this (x - s).val
  simpa using this

/-- A proper nonempty set with one right end is an interval. -/
theorem eq_I_of_end {D : Finset (ZMod N)} (hD : D.Nonempty) (hne : D ≠ univ)
    (hE : ∀ e ∈ D, ∀ e' ∈ D, e + 1 ∉ D → e' + 1 ∉ D → e = e') : ∃ y, D = I y D.card := by
  classical
  obtain ⟨e, he, he1⟩ : ∃ e ∈ D, e + 1 ∉ D := by
    by_contra h; push Not at h; exact hne (univ_of_succ hD h)
  have hex : ∃ n : ℕ, e - n ∉ D := ⟨N - 1, by
    rw [Nat.cast_sub (show 1 ≤ N from NeZero.pos N)]; simpa using he1⟩
  set L := Nat.find hex with hL
  have hL1 : e - (L : ZMod N) ∉ D := Nat.find_spec hex
  have hL2 : ∀ m < L, e - (m : ZMod N) ∈ D := fun m hm => by
    have := Nat.find_min hex hm; push Not at this; exact this
  have hLpos : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h] at hL1; simp [he] at hL1
    · exact h
  have hLN : L ≤ N := (Nat.find_min' hex (m := N - 1) (by
    rw [Nat.cast_sub (NeZero.pos N)]; simpa using he1)).trans (Nat.sub_le _ _)
  have key : D = I (e - (L : ZMod N) + 1) L := by
    ext w
    rw [mem_I]
    constructor
    · intro hw
      have hex' : ∃ n : ℕ, w + n ∉ D := by
        by_contra h; push Not at h
        apply hL1
        have := h (e - (L : ZMod N) - w).val
        simpa using this
      set M := Nat.find hex'
      have hM1 : w + (M : ZMod N) ∉ D := Nat.find_spec hex'
      have hM2 : ∀ m < M, w + (m : ZMod N) ∈ D := fun m hm => by
        have := Nat.find_min hex' hm; push Not at this; exact this
      obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := by
        rcases Nat.eq_zero_or_pos M with h | h
        · rw [h] at hM1; simp [hw] at hM1
        · exact ⟨M - 1, by omega⟩
      have hwe : w + M' = e := hE _ (hM2 M' (by omega)) _ he
        (by rw [hM'] at hM1; push_cast at hM1; rwa [← add_assoc] at hM1) he1
      have hlt : M' < L := by
        by_contra hc; push Not at hc
        apply hL1
        have := hM2 (M' - L) (by omega)
        rw [Nat.cast_sub hc] at this
        rwa [← hwe, show w + (M' : ZMod N) - L = w + (M' - L) by ring]
      refine ⟨L - 1 - M', by omega, ?_⟩
      rw [Nat.cast_sub (by omega), Nat.cast_sub hLpos, ← hwe]; push_cast; ring
    · rintro ⟨i, hi, rfl⟩
      have := hL2 (L - 1 - i) (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_sub hLpos] at this
      rwa [show e - (L : ZMod N) + 1 + i = e - (L - (1 : ℕ) - i) by push_cast; ring]
  refine ⟨e - (L : ZMod N) + 1, ?_⟩
  have hc : D.card = L := by conv_lhs => rw [key]
                             exact card_I hLN
  rw [hc]; exact key

/-- If `(I x a, D)` is critical and the sum is not everything, then `D` is an interval. -/
theorem eq_I_of_crit {D : Finset (ZMod N)} {x : ZMod N} {a : ℕ} (hD : D.Nonempty) (ha : 2 ≤ a)
    (hcr : (I x a + D).card + 1 ≤ a + D.card) (hne : I x a + D ≠ univ) :
    ∃ y, D = I y D.card ∧ a + D.card ≤ N := by
  have hsub : ∀ b c : ℕ, b ≤ c → I x b + D ⊆ I x c + D := fun b c hbc =>
    add_subset_add_right (by
      intro z hz; obtain ⟨i, hi, e⟩ := mem_I.1 hz; exact mem_I.2 ⟨i, by omega, e⟩)
  have hstep : ∀ j, 1 ≤ j → j < a → (I x j + D).card + 1 ≤ (I x (j + 1) + D).card := by
    intro j hj hja
    apply card_lt_card
    refine ⟨hsub _ _ (by omega), fun hcon => ?_⟩
    have hne' : (I x j + D).Nonempty := by
      refine Nonempty.add ⟨x, mem_I.2 ⟨0, by omega, by simp⟩⟩ hD
    have : I x j + D = univ := univ_of_succ hne' (fun s hs => by
      obtain ⟨u, hu, d, hd, rfl⟩ := mem_add.1 hs
      obtain ⟨i, hi, rfl⟩ := mem_I.1 hu
      apply hcon
      exact mem_add.2 ⟨x + (i + 1 : ℕ), mem_I.2 ⟨i + 1, by omega, rfl⟩, d, hd, by push_cast; ring⟩)
    apply hne
    rw [eq_univ_iff_forall] at this ⊢
    exact fun z => hsub j a (by omega) (this z)
  have h2 : ∀ k, k + 2 ≤ a → (I x 2 + D).card + k ≤ (I x (k + 2) + D).card := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := hstep (k + 2) (by omega) (by omega)
      rw [show k + 1 + 2 = k + 2 + 1 by ring]; omega
  have h2a := h2 (a - 2) (by omega)
  rw [Nat.sub_add_cancel ha] at h2a
  have hsm : (I x 2 + D).card ≤ D.card + 1 := by omega
  have hDne : D ≠ univ := by
    intro h; apply hne
    rw [h, eq_univ_iff_forall]; intro z
    exact mem_add.2 ⟨x, mem_I.2 ⟨0, by omega, by simp⟩, z - x, mem_univ _, by abel⟩
  obtain ⟨y, hy⟩ := eq_I_of_end hD hDne (by
    intro e he e' he' h1 h1'
    by_contra hee
    have hs : (x +ᵥ (insert (e + 1) (insert (e' + 1) D))) ⊆ I x 2 + D := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_vadd_finset.1 hz
      simp only [vadd_eq_add]
      rcases mem_insert.1 hw with rfl | hw
      · exact mem_add.2 ⟨x + (1 : ℕ), mem_I.2 ⟨1, by omega, rfl⟩, e, he, by push_cast; ring⟩
      rcases mem_insert.1 hw with rfl | hw
      · exact mem_add.2 ⟨x + (1 : ℕ), mem_I.2 ⟨1, by omega, rfl⟩, e', he', by push_cast; ring⟩
      · exact mem_add.2 ⟨x, mem_I.2 ⟨0, by omega, by simp⟩, w, hw, rfl⟩
    have := card_le_card hs
    rw [card_vadd_finset, card_insert_of_notMem, card_insert_of_notMem h1'] at this
    · omega
    · rw [mem_insert]; push Not
      exact ⟨fun h => hee (add_right_cancel h), h1⟩)
  refine ⟨y, hy, ?_⟩
  by_contra hcon; push Not at hcon
  apply hne
  rw [hy, I_add (by omega) (card_pos.2 hD)]
  exact I_univ (by omega)

/-- A proper nonempty interval has trivial stabilizer. -/
theorem stab_I {x g : ZMod N} {a : ℕ} (ha : 1 ≤ a) (haN : a < N)
    (h : ∀ y ∈ I x a, y + g ∈ I x a) (h' : ∀ y ∈ I x a, y - g ∈ I x a) : g = 0 := by
  have hend : ∀ y ∈ I x a, y + 1 ∉ I x a → y = x + (a - 1 : ℕ) := by
    intro y hy hy1
    obtain ⟨i, hi, rfl⟩ := mem_I.1 hy
    by_cases hia : i + 1 < a
    · exact absurd (mem_I.2 ⟨i + 1, hia, by push_cast; ring⟩) hy1
    · rw [show i = a - 1 by omega]
  have h0 : x + ((a - 1 : ℕ) : ZMod N) ∈ I x a := mem_I.2 ⟨a - 1, by omega, rfl⟩
  have h1 : x + ((a - 1 : ℕ) : ZMod N) + 1 ∉ I x a := by
    intro hc
    obtain ⟨i, hi, e⟩ := mem_I.1 hc
    have : (i : ZMod N) = (a : ℕ) := by
      rw [Nat.cast_sub ha] at e; push_cast at e; linear_combination e
    have := natCast_inj_lt (by omega) haN this
    omega
  have h2 := hend _ (h _ h0) (fun hc => h1 (by
    have := h' _ hc
    rwa [show x + ((a - 1 : ℕ) : ZMod N) + g + 1 - g = x + ((a - 1 : ℕ) : ZMod N) + 1 by ring] at this))
  simpa using h2

/-- The complement of minus an interval is an interval. -/
theorem compl_neg_I {z : ZMod N} {L : ℕ} (hL : L ≤ N) : (-(I z L))ᶜ = I (-z + 1) (N - L) := by
  ext w
  rw [mem_compl, mem_neg, mem_I]
  constructor
  · intro h
    by_cases hv : (w + z - 1).val < N - L
    · exact ⟨_, hv, by simp⟩
    · exfalso
      apply h
      have hlt := ZMod.val_lt (w + z - 1)
      refine ⟨-w, mem_I.2 ⟨N - 1 - (w + z - 1).val, by omega, ?_⟩, by simp⟩
      rw [Nat.cast_sub (by omega), Nat.cast_sub (NeZero.pos N)]
      simp; ring
  · rintro ⟨i, hi, rfl⟩ ⟨y, hy, e⟩
    obtain ⟨j, hj, rfl⟩ := mem_I.1 hy
    have : ((i + j + 1 : ℕ) : ZMod N) = (0 : ℕ) := by push_cast; linear_combination -e
    rw [Nat.cast_zero, ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by omega) this
    omega

end BridgePlan.Cited.Trio
