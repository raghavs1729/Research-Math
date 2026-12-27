import P.Bridge.Finite.E3MixBasic

/-!
# Lemma E3, mixed case, `gcd(d, m) = 1`: `Λ` is one `d`-progression, positions are a height

With `d` a unit modulo `m`, `J = {j ∈ [0, m) : α + j d ∈ Λ}` contains `0`, is closed under `j ↦ j − 1`
(shift fact), and has `a` elements, so `J = [0, a)`. The position `x ↦ (x − α) d⁻¹ mod m` takes values
in `[0, a)` on `Λ`; position sums of `(P, Q)` lie in `[0, 2a − 2] ⊂ [0, m)` and are determined modulo `m`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace E3P

variable {m α β q q' : ℤ} {W : Finset ℤ} (h : E3P m α β q q' W)
include h

theorem mixed_prog (d : ℤ) (hd1 : Int.gcd d m = 1)
    (hS1 : ∀ v ∈ W.erase m, v ≠ α → (v - d) % m ∈ W.erase m) :
    HasHeightMod (W.erase α) (W.erase β) m.toNat := by
  obtain ⟨hLb, hcL, hinR⟩ := h.L_data
  have hm := h.hm; have hm0 := h.mpos
  have hα1 := h.α1; have hα2 := h.α2
  set L := W.erase m with hL
  -- the inverse of `d`
  set dinv := Int.gcdA d m
  have hbez : d * dinv + m * Int.gcdB d m = 1 := by
    have := Int.gcd_eq_gcd_ab d m; rw [hd1] at this; push_cast at this; linarith
  have hinv : ∀ z : ℤ, m ∣ z * d * dinv - z := fun z =>
    ⟨-(z * Int.gcdB d m), by linear_combination z * hbez⟩
  -- the position map and its inverse
  set pos : ℤ → ℤ := fun x => ((x - α) * dinv) % m with hpos
  set elt : ℤ → ℤ := fun j => (α + j * d) % m with helt
  have hposb : ∀ x, 0 ≤ pos x ∧ pos x < m := fun x =>
    ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩
  have hpos_elt : ∀ j, 0 ≤ j → j < m → pos (elt j) = j := by
    intro j h0 h1
    simp only [hpos, helt]
    apply emod_eq_of_dvd h0 h1
    have d1 := dvd_sub_emod m (α + j * d)
    have := dvd_add (dvd_mul_of_dvd_left (dvd_neg.2 d1) dinv) (hinv j)
    rw [show ((α + j * d) % m - α) * dinv - j = -(α + j * d - (α + j * d) % m) * dinv +
      (j * d * dinv - j) by ring]
    exact this
  have helt_pos : ∀ x, 0 ≤ x → x < m → elt (pos x) = x := by
    intro x h0 h1
    simp only [hpos, helt]
    apply emod_eq_of_dvd h0 h1
    have d1 := dvd_sub_emod m ((x - α) * dinv)
    have h2 := hinv (x - α)
    -- `α + ((x−α) d⁻¹ mod m) d − x ≡ (x−α) d⁻¹ d − (x − α) ≡ 0`
    have e : α + (x - α) * dinv % m * d - x =
        -(((x - α) * dinv - (x - α) * dinv % m) * d) + ((x - α) * d * dinv - (x - α)) := by ring
    rw [e]; exact dvd_add (dvd_neg.2 (dvd_mul_of_dvd_left d1 d)) h2
  -- `J = pos '' L` is `[0, a)`
  set J := L.image pos with hJ
  have hJc : J.card = L.card := by
    apply card_image_of_injOn
    intro x hx x' hx' e
    have h1 := hLb x hx; have h2 := hLb x' hx'
    rw [← helt_pos x h1.1 h1.2, ← helt_pos x' h2.1 h2.2]; rw [e]
  have hJdown : ∀ j ∈ J, 1 ≤ j → j - 1 ∈ J := by
    intro j hj hj1
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
    have hxb := hLb x hx
    have hxα : x ≠ α := by
      intro e; subst e; simp [hpos] at hj1
    have := hS1 x hx hxα
    refine mem_image.2 ⟨(x - d) % m, this, ?_⟩
    have hpb : (x - α) * dinv % m < m := (hposb x).2
    have hj1' : 1 ≤ (x - α) * dinv % m := hj1
    -- `pos (x − d) = pos x − 1`
    simp only [hpos]
    apply emod_eq_of_dvd (by omega) (by omega)
    have d1 := dvd_sub_emod m ((x - d) % m - α)
    have d2 := dvd_sub_emod m (x - d)
    have d3 := dvd_sub_emod m ((x - α) * dinv)
    have h4 := hinv 1
    have e : ((x - d) % m - α) * dinv - ((x - α) * dinv % m - 1) =
        -((x - d - (x - d) % m) * dinv) + ((x - α) * dinv - (x - α) * dinv % m) -
          (1 * d * dinv - 1) := by ring
    rw [e]
    exact dvd_sub (dvd_add (dvd_neg.2 (dvd_mul_of_dvd_left d2 dinv)) d3) h4
  have h0J : (0 : ℤ) ∈ J := mem_image.2 ⟨α, mem_erase.2 ⟨by omega, h.αW⟩, by simp [hpos]⟩
  have hJint : ∀ j ∈ J, ∀ i, 0 ≤ i → i ≤ j → i ∈ J := by
    intro j hj i hi hij
    obtain ⟨n, hn⟩ : ∃ n : ℕ, j - i = n := ⟨(j - i).toNat, by omega⟩
    induction n generalizing i with
    | zero => rwa [show i = j by omega]
    | succ n ih =>
      have := ih (i + 1) (by omega) (by omega) (by omega)
      have := hJdown (i + 1) this (by omega)
      rwa [show i + 1 - 1 = i by ring] at this
  have hJb : ∀ j ∈ J, j < (L.card : ℤ) := by
    intro j hj
    have hsub : Icc 0 j ⊆ J := fun i hi => hJint j hj i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2
    have := card_le_card hsub
    rw [Int.card_Icc, hJc] at this
    obtain ⟨x, -, rfl⟩ := mem_image.1 hj
    have := hposb x; omega
  -- positions of residues of `A` and `B`
  have hresL : ∀ w ∈ W, w % m ∈ L := by
    intro w hw
    have := h.mem_le hw
    rcases lt_or_eq_of_le this.2 with e | e
    · rw [Int.emod_eq_of_lt this.1 e]; exact mem_erase.2 ⟨by omega, hw⟩
    · rw [e, Int.emod_self]; exact mem_erase.2 ⟨by omega, h.h0⟩
  have hposL : ∀ w ∈ W, 0 ≤ pos (w % m) ∧ pos (w % m) < (L.card : ℤ) := fun w hw =>
    ⟨(hposb _).1, hJb _ (mem_image.2 ⟨_, hresL w hw, rfl⟩)⟩
  have hposmod : ∀ x, pos (x % m) = pos x := by
    intro x; simp only [hpos]
    apply emod_eq_of_dvd (Int.emod_nonneg _ hm0.ne') (Int.emod_lt_of_pos _ hm0)
    have d1 := dvd_sub_emod m x
    have d2 := dvd_sub_emod m ((x - α) * dinv)
    rw [show (x % m - α) * dinv - (x - α) * dinv % m =
      -((x - x % m) * dinv) + ((x - α) * dinv - (x - α) * dinv % m) by ring]
    exact dvd_add (dvd_neg.2 (dvd_mul_of_dvd_left d1 dinv)) d2
  have hmn : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0.le
  apply hasHeightMod_of m.toNat (by omega) (fun z => (pos z : ℚ)) (fun z => (pos z : ℚ))
  · intro x hx x' hx' y hy y' hy' e
    rw [hmn] at e ⊢
    have hxW := (mem_erase.1 hx).2; have hx'W := (mem_erase.1 hx').2
    have hyW := (mem_erase.1 hy).2; have hy'W := (mem_erase.1 hy').2
    have b1 := hposL x hxW; have b2 := hposL x' hx'W; have b3 := hposL y hyW; have b4 := hposL y' hy'W
    rw [hposmod] at b1 b2 b3 b4 ⊢; rw [hposmod, hposmod, hposmod]
    -- the position sums agree modulo `m`
    have hd : m ∣ (pos x + pos y) - (pos x' + pos y') := by
      simp only [hpos]
      have dx := dvd_sub_emod m ((x - α) * dinv); have dy := dvd_sub_emod m ((y - α) * dinv)
      have dx' := dvd_sub_emod m ((x' - α) * dinv); have dy' := dvd_sub_emod m ((y' - α) * dinv)
      have de := dvd_sub_emod m (x + y)
      have de' := dvd_sub_emod m (x' + y')
      rw [e] at de
      have := dvd_sub de de'
      have key : m ∣ ((x - α) * dinv + (y - α) * dinv) - ((x' - α) * dinv + (y' - α) * dinv) := by
        rw [show (x - α) * dinv + (y - α) * dinv - ((x' - α) * dinv + (y' - α) * dinv) =
          (x + y - (x' + y')) * dinv by ring]
        apply dvd_mul_of_dvd_left
        rwa [show x + y - (x' + y') % m - (x' + y' - (x' + y') % m) = x + y - (x' + y') by ring]
          at this
      have := dvd_sub (dvd_sub (dvd_sub (dvd_sub key dx) dy) (dvd_neg.2 dx')) (dvd_neg.2 dy')
      rw [show (x - α) * dinv % m + (y - α) * dinv % m - ((x' - α) * dinv % m + (y' - α) * dinv % m)
        = (x - α) * dinv + (y - α) * dinv - ((x' - α) * dinv + (y' - α) * dinv) -
          ((x - α) * dinv - (x - α) * dinv % m) - ((y - α) * dinv - (y - α) * dinv % m) -
          -((x' - α) * dinv - (x' - α) * dinv % m) - -((y' - α) * dinv - (y' - α) * dinv % m)
        by ring]
      exact this
    have heq : pos x + pos y = pos x' + pos y' := by
      obtain ⟨c, hc⟩ := hd
      have : c = 0 := by
        rcases lt_trichotomy c 0 with h' | h' | h'
        · nlinarith
        · exact h'
        · nlinarith
      rw [this, mul_zero] at hc; linarith
    exact_mod_cast heq
  · -- `0` and some `x ∉ {0, m}` in `A` have different positions
    have h0A : (0 : ℤ) ∈ W.erase α := mem_erase.2 ⟨by omega, h.h0⟩
    have hcA : 3 ≤ (W.erase α).card := by
      rw [card_erase_of_mem h.αW]; have := h.card; omega
    obtain ⟨x, hx, hx0, hxm⟩ : ∃ x ∈ W.erase α, x ≠ 0 ∧ x ≠ m := by
      by_contra hc; push Not at hc
      have : W.erase α ⊆ {0, m} := fun x hx => by
        by_cases e : x = 0
        · simp [e]
        · simp [hc x hx e]
      have := card_le_card this; have := card_le_two (a := (0 : ℤ)) (b := m); omega
    refine ⟨0, h0A, x, hx, ?_⟩
    rw [hmn]
    have hxb := h.mem_le (mem_erase.1 hx).2
    intro e
    have e' : pos (0 % m) = pos (x % m) := by exact_mod_cast e
    have h1 := helt_pos (0 % m) (by simp) (by simp; omega)
    have h2 := helt_pos (x % m) (Int.emod_nonneg _ hm0.ne') (Int.emod_lt_of_pos _ hm0)
    rw [e', h2] at h1
    rw [Int.emod_eq_of_lt hxb.1 (by omega), Int.zero_emod] at h1
    exact hx0 h1

end E3P

end BridgePlan.Finite
