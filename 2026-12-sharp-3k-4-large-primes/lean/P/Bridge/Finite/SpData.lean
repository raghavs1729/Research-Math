import P.Bridge.Finite.SpRigid

/-!
# SPLIT: the data of a normalized lift of loss one

`SD X Y Z A B l m`: an extremal failure `(X, Y, Z)` with `r ≥ 1` and `|Z| ≥ |X|, |Y|`, and a
normalized lift `A ⊆ [0, l]`, `B ⊆ [0, m]` (`0, l ∈ A`, `0, m ∈ B`, `l ≤ m`, `gcd = 1`) of `(X, Y)` of
loss one. Common facts: `p = a + b + c + r`, `|A + B| ≤ a + b + r + 1`, `p ≤ l + m` (the congruent pair),
`2m ≥ p + 1 ≥ a + 2b + r + 1`, sizes at least `R`, and translates have size at least `R + 1`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- The data of SPLIT. -/
structure SD (X Y Z : Finset (ZMod p)) (A B : Finset ℤ) (l m : ℤ) : Prop where
  ext : Extremal X Y Z
  hr : 1 ≤ trioR X Y Z
  hZX : X.card ≤ Z.card
  hZY : Y.card ≤ Z.card
  hA : IsLift A X
  hB : IsLift B Y
  bA : InIcc A l
  bB : InIcc B m
  h0A : (0 : ℤ) ∈ A
  hlA : l ∈ A
  h0B : (0 : ℤ) ∈ B
  hmB : m ∈ B
  hlm : l ≤ m
  hgcd : (A ∪ B).gcd id = 1
  hloss : (A + B).card = (X + Y).card + 1

namespace SD

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {l m : ℤ} (h : SD X Y Z A B l m)
include h

theorem cA : A.card = X.card := h.hA.2
theorem cB : B.card = Y.card := h.hB.2

theorem hp : (p : ℤ) = X.card + Y.card + Z.card + trioR X Y Z := by unfold trioR; ring

theorem sizes : trioR X Y Z + 3 ≤ X.card ∧ trioR X Y Z + 3 ≤ Y.card := by
  obtain ⟨⟨-, -, -, -, hcX, hcY, -⟩, -⟩ := h.ext.bad
  have d1 : 0 ≤ delta (trioR X Y Z) X Y Z := by unfold delta; split_ifs <;> norm_num
  have d2 : 0 ≤ delta (trioR X Y Z) Y X Z := by unfold delta; split_ifs <;> norm_num
  constructor <;> omega

theorem sumXY : (X + Y).card + Z.card ≤ p := by
  obtain ⟨⟨-, -, -, hav, -⟩, -⟩ := h.ext.bad
  exact card_add_le_of_avoids hav

theorem T_le : ((A + B).card : ℤ) ≤ X.card + Y.card + trioR X Y Z + 1 := by
  have := h.sumXY; have := h.hp; rw [h.hloss]; push_cast; omega

/-- Translates have size at least `R + 1` (first correction). -/
theorem translate_size (hT : IsTranslate X Y) : trioR X Y Z + 4 ≤ X.card := by
  obtain ⟨⟨-, -, -, -, hcX, -, -⟩, -⟩ := h.ext.bad
  have hr := h.hr
  have : delta (trioR X Y Z) X Y Z = 1 := by
    unfold delta; rw [if_pos (Or.inl ⟨by omega, Or.inl hT⟩)]
  omega

theorem T_bd {s : ℤ} (hs : s ∈ A + B) : 0 ≤ s ∧ s ≤ l + m := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
  have := h.bA x hx; have := h.bB y hy
  constructor <;> omega

/-- The congruent pair forces `l + m ≥ p`. -/
theorem p_le : (p : ℤ) ≤ l + m := by
  obtain ⟨s1, hs1, s2, hs2, hne, hc, -⟩ := one_collision (image_cast_add h.hA h.hB) h.hloss
  have hdvd : (p : ℤ) ∣ s1 - s2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hc, sub_self]
  have b1 := h.T_bd hs1; have b2 := h.T_bd hs2
  obtain ⟨k, hk⟩ := hdvd
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have : (p : ℤ) * k ≤ -p := by nlinarith
    omega
  · rw [hk0, mul_zero] at hk; omega
  · have : (p : ℤ) ≤ p * k := by nlinarith
    omega

theorem p_odd : (p : ℤ) % 2 = 1 := by
  have hp := (Fact.out : p.Prime)
  have hp2 : p ≠ 2 := by
    intro h2
    have e : (p : ℤ) = 2 := by exact_mod_cast h2
    have := h.hp; have := h.sizes; have := h.hZX; have := h.hr
    omega
  have := hp.eq_one_or_self_of_dvd 2
  have h' : ¬ 2 ∣ p := fun hd => by
    rcases this hd with h1 | h1 <;> omega
  omega

theorem two_m : X.card + 2 * Y.card + trioR X Y Z + 1 ≤ 2 * m := by
  have := h.p_le; have := h.p_odd; have := h.hp; have := h.hZY; have := h.hlm
  omega

end SD

end BridgePlan.Finite
