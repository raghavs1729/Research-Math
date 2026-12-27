import P.Bridge.Finite.SpData
import P.Bridge.Finite.W4bEqual
import P.Bridge.Finite.W4bTransfer

/-!
# THRESHOLD: the data of a normalized lift of loss `e`

`SE X Y Z A B l m e`: as `SD` (an extremal failure with `r ≥ 1`, `|Z| ≥ |X|, |Y|`, a normalized lift
`A ⊆ [0, l]`, `B ⊆ [0, m]`, `l ≤ m`) but of loss `e`. Facts (w4.tex `lem:minheights`(a)):
`|A + B| ≤ a + b + r + e`; `e ≤ l + m − p + 1` (`SE.e_le`: only `t ≥ p` can collide); if equality
holds (and `l + m < 2p`), every `u ∈ [p, l + m]` has `u, u − p ∈ T` (`SE.windows`) and no
`t ∈ [0, l + m] ∖ T` reduces into `X + Y` (`SE.hole_not`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- The data of a normalized lift of loss `e`. -/
structure SE (X Y Z : Finset (ZMod p)) (A B : Finset ℤ) (l m e : ℤ) : Prop where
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
  hloss : ((A + B).card : ℤ) = (X + Y).card + e

namespace SE

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {l m e : ℤ} (h : SE X Y Z A B l m e)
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

theorem T_le : ((A + B).card : ℤ) ≤ X.card + Y.card + trioR X Y Z + e := by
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

theorem cast_T : (A + B).image (fun z : ℤ => (z : ZMod p)) = X + Y := image_cast_add h.hA h.hB

theorem card_mod : (((A + B).image (· % (p : ℤ))).card : ℤ) = (X + Y).card := by
  rw [card_resid_eq, h.cast_T]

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

/-- **`e ≤ l + m − p + 1`.** -/
theorem e_le (he : 1 ≤ e) : e ≤ l + m - p + 1 := by
  have hpp : (0 : ℤ) < p := by have := h.hp; have := h.sizes; have := h.hr; omega
  have h1 := loss_le_high (A + B) p hpp (fun t ht => (h.T_bd ht).1)
  have h2 : (((A + B).filter ((p : ℤ) ≤ ·)).card : ℤ) ≤ l + m - p + 1 := by
    have hsub : (A + B).filter ((p : ℤ) ≤ ·) ⊆ Icc (p : ℤ) (l + m) := by
      intro t ht
      obtain ⟨ht, hpt⟩ := mem_filter.1 ht
      exact mem_Icc.2 ⟨hpt, (h.T_bd ht).2⟩
    have := card_le_card hsub
    rw [Int.card_Icc] at this
    have hpos : 1 ≤ (((A + B).filter ((p : ℤ) ≤ ·)).card : ℤ) := by
      have := h.card_mod; have := h.hloss; omega
    omega
  have := h.card_mod; have := h.hloss
  omega

/-- **The windows**: at `e = l + m − p + 1`, every `u ∈ [p, l + m]` has `u, u − p ∈ T`. -/
theorem windows (heq : e = l + m - p + 1) (h2p : l + m < 2 * p) {u : ℤ} (hu0 : (p : ℤ) ≤ u)
    (hu1 : u ≤ l + m) : u ∈ A + B ∧ u - p ∈ A + B := by
  have hpp : (0 : ℤ) < p := by omega
  have h1 := loss_le_pairs (A + B) p hpp (fun t ht => ⟨(h.T_bd ht).1, by have := h.T_bd ht; omega⟩)
  set F := (A + B).filter (fun t => (p : ℤ) ≤ t ∧ t - p ∈ A + B) with hF
  have hsub : F ⊆ Icc (p : ℤ) (l + m) := by
    intro t ht
    obtain ⟨ht, hpt, -⟩ := mem_filter.1 ht
    exact mem_Icc.2 ⟨hpt, (h.T_bd ht).2⟩
  have hc : (Icc (p : ℤ) (l + m)).card ≤ F.card := by
    have := h.card_mod; have := h.hloss
    rw [Int.card_Icc]
    have : ((l + m + 1 - p).toNat : ℤ) = l + m + 1 - p := Int.toNat_of_nonneg (by omega)
    omega
  have heqF := eq_of_subset_of_card_le hsub hc
  have hu : u ∈ F := by rw [heqF]; exact mem_Icc.2 ⟨hu0, hu1⟩
  obtain ⟨huT, -, hu'⟩ := mem_filter.1 hu
  exact ⟨huT, hu'⟩

/-- **Holes do not reduce into `X + Y`** at `e = l + m − p + 1`. -/
theorem hole_not (heq : e = l + m - p + 1) (h2p : l + m < 2 * p) {t : ℤ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ l + m) (htT : t ∉ A + B) : (t : ZMod p) ∉ X + Y := by
  intro hm'
  rw [← h.cast_T] at hm'
  obtain ⟨s, hs, es⟩ := mem_image.1 hm'
  have hsb := h.T_bd hs
  have hdvd : (p : ℤ) ∣ s - t := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [es, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have : (p : ℤ) * k ≤ -p := by nlinarith
    have hk1 : k = -1 := by
      by_contra hne
      have hk2 : k ≤ -2 := by omega
      have : (p : ℤ) * k ≤ -2 * p := by nlinarith
      omega
    subst hk1
    -- `t = s + p ∈ [p, l + m]`
    exact htT (h.windows heq h2p (u := t) (by omega) ht1).1
  · rw [hk0, mul_zero] at hk; exact htT (by rw [show t = s by omega]; exact hs)
  · have : (p : ℤ) ≤ p * k := by nlinarith
    have hk1 : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      have : 2 * (p : ℤ) ≤ p * k := by nlinarith
      omega
    subst hk1
    -- `s = t + p`, so `t = s − p ∈ T`
    have := (h.windows heq h2p (u := s) (by omega) hsb.2).2
    exact htT (by rw [show t = s - p by omega]; exact this)

end SE

end BridgePlan.Finite
