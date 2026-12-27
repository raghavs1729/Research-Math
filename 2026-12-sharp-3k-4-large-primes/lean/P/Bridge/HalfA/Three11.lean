import P.Bridge.HalfA.Three4
import P.Bridge.HalfA.Three2
import P.Bridge.HalfA.Three8

-- ===== ThreeQDivClass =====

/-!
# THREERESIDUES, inactive `Z` with `o_Z = c ≠ 0` and `q = 3Δ` (l.155–183): classes

`q = 3Δ`: the low parts split into the classes `0` (`3i`, `i ≤ Δ`), `1`, `2` (`ρ + 3i`, `i < Δ`);
reflection fixes class `0` and swaps `1, 2`. `class_slack`: units of `σ_Z` inside one class, with the
points of `Y` there and the reflected points of `X`, are disjoint. `triple_bound`: the three classes
`c` satisfy `x_c + y_c + z_c ≤ 2Δ + c − 1` (integer Cauchy–Davenport).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem Sl_split3 (W : Fin 3) {Δ : ℤ} (hΔ : 0 ≤ Δ) (hq : c.q = 3 * Δ) :
    ((c.Sl W).card : ℤ) = (c.cc W 0 (Δ + 1)).card + (c.cc W 1 Δ).card + (c.cc W 2 Δ).card := by
  classical
  have key : ∀ ρ n : ℤ, 0 ≤ ρ → ρ < 3 → (∀ i, 0 ≤ i → (ρ + 3 * i ≤ c.q ↔ i ≤ n - 1)) →
      ((c.Sl W).filter (fun x => x % 3 = ρ)).card = (c.cc W ρ n).card := by
    intro ρ n h0 h3 hn
    have : (c.Sl W).filter (fun x => x % 3 = ρ) = (c.cc W ρ n).image (fun i => ρ + 3 * i) := by
      ext x
      simp only [Sl, cc, mem_filter, mem_image, mem_Icc]
      constructor
      · rintro ⟨⟨hx, hxq⟩, hr⟩
        have := (c.sub W x hx).1
        refine ⟨x / 3, ⟨⟨by omega, (hn _ (by omega)).1 (by omega)⟩, ?_⟩, by omega⟩
        rwa [show ρ + 3 * (x / 3) = x by omega]
      · rintro ⟨i, ⟨⟨hi0, hi1⟩, hx⟩, rfl⟩
        exact ⟨⟨hx, (hn i hi0).2 hi1⟩, by omega⟩
    rw [this, card_image_of_injective _ (fun a b h => by omega)]
  have k0 := key 0 (Δ + 1) le_rfl (by norm_num) (fun i _ => by omega)
  have k1 := key 1 Δ (by norm_num) (by norm_num) (fun i _ => by omega)
  have k2 := key 2 Δ (by norm_num) (by norm_num) (fun i _ => by omega)
  have t1 := card_filter_add_card_filter_not (s := c.Sl W) (fun x => x % 3 = 0)
  have t2 := card_filter_add_card_filter_not (s := (c.Sl W).filter (fun x => ¬ x % 3 = 0)) (fun x => x % 3 = 1)
  have e1 : ((c.Sl W).filter (fun x => ¬ x % 3 = 0)).filter (fun x => x % 3 = 1) =
      (c.Sl W).filter (fun x => x % 3 = 1) := by
    ext x; simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  have e2 : ((c.Sl W).filter (fun x => ¬ x % 3 = 0)).filter (fun x => ¬ x % 3 = 1) =
      (c.Sl W).filter (fun x => x % 3 = 2) := by
    ext x; simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
  rw [e1, e2] at t2
  omega

/-- Units of `σ_Z` inside one class (positions `ρ + 3i`, `i < n`, reflected onto `ρ' + 3j`) are
disjoint from the points of `Y` there and the reflected points of `X`. -/
theorem class_slack (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (ρ ρ' n : ℤ)
    (hrefl : ∀ i, c.q - (ρ + 3 * i) = ρ' + 3 * (n - 1 - i)) (hn : 0 ≤ n) (T : Finset ℤ)
    (hT : ∀ i ∈ T, 0 ≤ i ∧ i ≤ n - 1 ∧ ρ + 3 * i ∉ c.S Y ∧ c.q - (ρ + 3 * i) ∉ c.S X) :
    (T.card : ℤ) + (c.cc Y ρ n).card + (c.cc X ρ' n).card ≤ n := by
  classical
  have hsub : T ∪ c.cc Y ρ n ∪ (c.cc X ρ' n).image (fun j => n - 1 - j) ⊆ Icc 0 (n - 1) := by
    intro i hi
    simp only [cc, mem_union, mem_image, mem_filter, mem_Icc] at hi ⊢
    rcases hi with (h | ⟨⟨h0, h1⟩, -⟩) | ⟨j, ⟨⟨h0, h1⟩, -⟩, rfl⟩
    · exact ⟨(hT i h).1, (hT i h).2.1⟩
    · exact ⟨h0, h1⟩
    · constructor <;> omega
  have d1 : Disjoint T (c.cc Y ρ n) := by
    rw [disjoint_left]; intro i h1 h2
    simp only [cc, mem_filter] at h2; exact (hT i h1).2.2.1 h2.2
  have d2 : Disjoint (T ∪ c.cc Y ρ n) ((c.cc X ρ' n).image (fun j => n - 1 - j)) := by
    rw [disjoint_left]; intro i h1 h2
    simp only [cc, mem_image, mem_filter] at h2
    obtain ⟨j, ⟨-, hj⟩, rfl⟩ := h2
    have hj' : c.q - (ρ + 3 * (n - 1 - j)) ∈ c.S X := by
      rw [hrefl]; rwa [show n - 1 - (n - 1 - j) = j by ring]
    rcases mem_union.1 h1 with h | h
    · exact (hT _ h).2.2.2 hj'
    · simp only [cc, mem_filter] at h
      exact avoid_any Z X Y hXZ.symm hYZ.symm hXY (c.zero_mem Z) hj' h.2 ⟨0, by ring⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1,
    card_image_of_injective _ (fun a b h => by omega), Int.card_Icc] at this
  have : (((T.card + (c.cc Y ρ n).card + (c.cc X ρ' n).card : ℕ)) : ℤ) ≤ ((n - 1 + 1 - 0).toNat : ℤ) := by
    exact_mod_cast this
  rw [Int.toNat_of_nonneg (by omega)] at this
  push_cast at this; omega

/-- **The triple bound** (l.162): `x_c + y_c + z_c ≤ 2Δ + c − 1` for `c ∈ {1, 2}`, `q = 3Δ`. -/
theorem triple_bound (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {Δ c₀ : ℤ}
    (hq : c.q = 3 * Δ) (hΔ : 0 ≤ Δ) (hc1 : 1 ≤ c₀) (hc2 : c₀ ≤ 2) :
    ((c.cc X c₀ Δ).card : ℤ) + (c.cc Y c₀ Δ).card + (c.cc Z c₀ Δ).card ≤ 2 * Δ + c₀ - 1 := by
  classical
  have hle : ∀ W, ((c.cc W c₀ Δ).card : ℤ) ≤ Δ := by
    intro W
    have := card_le_card (filter_subset (fun j => c₀ + 3 * j ∈ c.S W) (Icc 0 (Δ - 1)))
    rw [Int.card_Icc] at this
    have : ((c.cc W c₀ Δ).card : ℤ) ≤ ((Δ - 1 + 1 - 0).toNat : ℤ) := by unfold cc; exact_mod_cast this
    rw [Int.toNat_of_nonneg (by omega)] at this; omega
  by_cases hX : (c.cc X c₀ Δ).Nonempty
  · by_cases hY : (c.cc Y c₀ Δ).Nonempty
    · -- `I_X + I_Y` avoids `(Δ − c₀) − I_Z`
      set A := c.cc X c₀ Δ + c.cc Y c₀ Δ
      have hA := card_sub_ge (c.cc X c₀ Δ) ((c.cc Y c₀ Δ).image (fun b => -b)) hX (hY.image _)
      rw [card_image_of_injective _ neg_injective, image_image] at hA
      have hid : ((c.cc Y c₀ Δ).image ((fun b => -b) ∘ fun b => -b)) = c.cc Y c₀ Δ := by
        simp
      rw [hid] at hA
      set B := (c.cc Z c₀ Δ).image (fun k => Δ - c₀ - k)
      have hsub : A ∪ B ⊆ Icc (1 - c₀) (2 * Δ - 2) := by
        intro t ht
        simp only [A, B, mem_union, mem_add, mem_image, cc, mem_filter, mem_Icc] at ht ⊢
        rcases ht with ⟨i, ⟨⟨hi0, hi1⟩, -⟩, j, ⟨⟨hj0, hj1⟩, -⟩, rfl⟩ | ⟨k, ⟨⟨hk0, hk1⟩, -⟩, rfl⟩
        · constructor <;> omega
        · constructor <;> omega
      have hd : Disjoint A B := by
        rw [disjoint_left]; intro t h1 h2
        simp only [A, B, mem_add, mem_image, cc, mem_filter] at h1 h2
        obtain ⟨i, ⟨-, hi⟩, j, ⟨-, hj⟩, rfl⟩ := h1
        obtain ⟨k, ⟨-, hk⟩, hk'⟩ := h2
        exact avoid_any X Y Z hXY hXZ hYZ hi hj hk ⟨0, by omega⟩
      have := card_le_card hsub
      rw [card_union_of_disjoint hd, card_image_of_injective _ (fun a b h => by omega), Int.card_Icc] at this
      have : (((A.card + (c.cc Z c₀ Δ).card : ℕ)) : ℤ) ≤ ((2 * Δ - 2 + 1 - (1 - c₀)).toNat : ℤ) := by
        exact_mod_cast this
      have h1 : 1 ≤ (c.cc X c₀ Δ).card := card_pos.2 hX
      rw [Int.toNat_of_nonneg (by have := hle X; omega)] at this
      push_cast at this
      have hAeq : A.card = (c.cc X c₀ Δ + c.cc Y c₀ Δ).card := rfl
      omega
    · rw [not_nonempty_iff_eq_empty.1 hY]; simp
      have := hle X; have := hle Z; omega
  · rw [not_nonempty_iff_eq_empty.1 hX]; simp
    have := hle Y; have := hle Z; omega

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeQDivCases =====

namespace BridgePlan.HalfA

-- upper bound from UB, T, tips
theorem qd_upper (uX uY uZ kX kY cX cY cZ sX sY sZ eX eY eZ a b c0 : ℤ)
    (hc : 0 ≤ cX ∧ 0 ≤ cY ∧ 0 ≤ cZ) (he : 0 ≤ eX ∧ 0 ≤ eY ∧ 0 ≤ eZ) (hc0 : 0 ≤ c0)
    (UB : sX + sY + cX + cY + 2 * cZ + eZ + c0 ≤ uX + uY - uZ + 1)
    (T : 2 * (sX + sY + sZ) + 4 * (cX + cY + cZ) + (eX + eY + eZ) + a + b + c0 ≤ uX + uY + uZ + 3)
    (tX : uX + 1 - cY - cZ ≤ kX) (tY : uY + 1 - cX - cZ ≤ kY) :
    3 * sX + 3 * sY + 2 * sZ ≤ 2 * (kX + kY) - a - b - c0 := by
  obtain ⟨h1, h2, h3⟩ := hc; obtain ⟨h4, h5, h6⟩ := he
  linarith

theorem qd_onezero (D kX kY b c0 x0 xr xc y0 yr yc z0 zc sX sY sZ LY LZ : ℤ)
    (U : 3 * sX + 3 * sY + 2 * sZ ≤ 2 * (kX + kY) - 0 - b - c0)
    (hsX : sX = 3 * D + 1 - (y0 + yr + yc) - (z0 + zc))
    (hsY : sY = 3 * D + 1 - (x0 + xr + xc) - (z0 + zc))
    (hsZ : sZ = 3 * D + 1 - (x0 + xr + xc) - (y0 + yr + yc))
    (hb : 1 ≤ b) (hc1 : 1 ≤ c0) (hc2 : c0 ≤ 2)
    (kYD : kY ≤ D - 1)
    (tri : xc + yc + zc ≤ 2 * D + c0 - 1) (hxr : xr + zc ≤ D) (hyr : yr + zc ≤ D)
    (hyz0 : y0 + z0 ≤ D + 1)
    (lY : LY + y0 + x0 ≤ D + 1) (lZ : LZ + z0 + x0 ≤ D + 1) (spl : kX - 1 ≤ LY + LZ)
    (hLY : 0 ≤ LY) (hLZ : 0 ≤ LZ)
    (t1 : xc + yr ≤ D) (t2 : xr + yc ≤ D) : False := by
  linarith

theorem qd_bothnz_eq (D kX kY a c0 x0 xr xc y0 yr yc z0 zc sX sY sZ nX nY : ℤ)
    (U : 3 * sX + 3 * sY + 2 * sZ ≤ 2 * (kX + kY) - a - a - c0)
    (hsX : sX = 3 * D + 1 - (y0 + yr + yc) - (z0 + zc))
    (hsY : sY = 3 * D + 1 - (x0 + xr + xc) - (z0 + zc))
    (hsZ : sZ = 3 * D + 1 - (x0 + xr + xc) - (y0 + yr + yc))
    (ha : 1 ≤ a) (hc1 : 1 ≤ c0) (hc2 : c0 ≤ 2)
    (tri : xc + yc + zc ≤ 2 * D + c0 - 1) (hxr : xr + zc ≤ D) (hyr : yr + zc ≤ D)
    (hxy0 : x0 + y0 ≤ D + 1) (hxz0 : x0 + z0 ≤ D + 1) (hyz0 : y0 + z0 ≤ D + 1)
    (t1 : xc + yr ≤ D) (t2 : xr + yc ≤ D)
    (z0X : z0 ≤ D - kX + nX) (z0Y : z0 ≤ D - kY + nY)
    (hs : nX + nY ≤ 2 * D - (xr + xc + yr + yc)) : False := by
  linarith

theorem qd_bothnz_ne (D kX kY a b c0 x0 xr xc y0 yr yc z0 zc sX sY sZ : ℤ)
    (U : 3 * sX + 3 * sY + 2 * sZ ≤ 2 * (kX + kY) - a - b - c0)
    (hsX : sX = 3 * D + 1 - (y0 + yr + yc) - (z0 + zc))
    (hsY : sY = 3 * D + 1 - (x0 + xr + xc) - (z0 + zc))
    (hsZ : sZ = 3 * D + 1 - (x0 + xr + xc) - (y0 + yr + yc))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc1 : 1 ≤ c0) (hc2 : c0 ≤ 2)
    (tri : xc + yc + zc ≤ 2 * D + c0 - 1) (hxr : xr + zc ≤ D) (hyr : yr + zc ≤ D)
    (hxy0 : x0 + y0 ≤ D + 1) (hxz0 : x0 + z0 ≤ D + 1) (hyz0 : y0 + z0 ≤ D + 1)
    (t1 : xc + yr ≤ D) (t2 : xr + yc ≤ D)
    (hs : kX + kY - D ≤ 2 * D - (xr + xc + yr + yc)) : False := by
  linarith

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem qd_zr (Z : Fin 3) {Δ c₀ r : ℤ} (hq : c.q = 3 * Δ) (hr : c₀ + r = 3) (hc1 : 1 ≤ c₀) (hZ : c.InactO Z c₀) :
    c.cc Z r Δ = ∅ := by
  ext i
  simp only [cc, mem_filter, mem_Icc, notMem_empty, iff_false, not_and]
  intro hi hz
  exact hZ _ hz (by omega) ⟨Δ - 1 - i, by omega⟩

theorem qd_sl (W : Fin 3) {Δ c₀ r : ℤ} (hΔ : 0 ≤ Δ) (hq : c.q = 3 * Δ)
    (hcr : (c₀ = 1 ∧ r = 2) ∨ (c₀ = 2 ∧ r = 1)) :
    ((c.Sl W).card : ℤ) = (c.cc W 0 (Δ + 1)).card + (c.cc W r Δ).card + (c.cc W c₀ Δ).card := by
  have := Sl_split3 (c := c) W hΔ hq
  rcases hcr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

/-- Generic: a row of residue `a` excludes the reflected class from its top `k` indices. -/
theorem cc_refl_le (X : Fin 3) {a ρ' n k : ℤ} (hR : c.RowO X a k)
    (hrefl : ∀ i, c.q - (a + 3 * i) = ρ' + 3 * (n - 1 - i)) (hkn : k ≤ n) :
    ((c.cc X ρ' n).card : ℤ) ≤ n - k := by
  classical
  have hsub : c.cc X ρ' n ⊆ Icc 0 (n - 1 - k) := by
    intro j hj
    simp only [cc, mem_filter, mem_Icc] at hj ⊢
    refine ⟨hj.1.1, ?_⟩
    by_contra hlt; push Not at hlt
    have := hR.min (n - 1 - j) (by omega) (by omega)
    rw [show 3 * (n - 1 - j) + a = a + 3 * (n - 1 - j) by ring, hrefl,
      show n - 1 - (n - 1 - j) = j by ring] at this
    exact this hj.2
  have := card_le_card hsub
  rw [Int.card_Icc] at this
  have : ((c.cc X ρ' n).card : ℤ) ≤ ((n - 1 - k + 1 - 0).toNat : ℤ) := by exact_mod_cast this
  rw [Int.toNat_of_nonneg (by omega)] at this; omega

/-- `z₀ ≤ Δ − k_X + n_X` (l.169). -/
theorem z0_le (Z : Fin 3) {Δ k : ℤ} (hq : c.q = 3 * Δ) (hk : k ≤ Δ - 1) (hqZ : c.q ∉ c.S Z) :
    ((c.cc Z 0 (Δ + 1)).card : ℤ) ≤ Δ - k + ((Icc 1 k).filter (fun i => 3 * i ∈ c.S Z)).card := by
  classical
  have hsub : c.cc Z 0 (Δ + 1) ⊆ (Icc 1 k).filter (fun i => 3 * i ∈ c.S Z) ∪ ({0} ∪ Icc (k + 1) (Δ - 1)) := by
    intro i hi
    simp only [cc, mem_filter, mem_Icc, zero_add] at hi
    simp only [mem_union, mem_filter, mem_Icc, mem_singleton]
    by_cases h0 : i = 0
    · exact Or.inr (Or.inl h0)
    by_cases hik : i ≤ k
    · exact Or.inl ⟨⟨by omega, hik⟩, hi.2⟩
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      by_contra h; have : i = Δ := by omega
      rw [this, ← hq] at hi; exact hqZ hi.2
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := card_union_le ({0} : Finset ℤ) (Icc (k + 1) (Δ - 1))
  rw [Int.card_Icc, card_singleton] at h2
  have : ((c.cc Z 0 (Δ + 1)).card : ℤ) ≤ ((Icc 1 k).filter (fun i => 3 * i ∈ c.S Z)).card +
      (1 + ((Δ - 1 + 1 - (k + 1)).toNat : ℤ)) := by exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  rw [Int.toNat_of_nonneg (by omega)] at this; omega

/-- Units of row `X` at `w_X − 3i` for `3i ∈ S_Z` (l.171), in the class `a` of `Y`-coordinates. -/
theorem nX_units (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {Δ a k : ℤ}
    (hq : c.q = 3 * Δ) (ha : 1 ≤ a) (ha2 : a ≤ 2) (hR : c.RowO X a k) :
    (((Icc 1 k).filter (fun i => 3 * i ∈ c.S Z)).card : ℤ) + (c.cc Y a Δ).card + (c.cc X (3 - a) Δ).card
      ≤ Δ := by
  have hk := hR.le_q; have hk0 := hR.nonneg
  have := class_slack (c := c) X Y Z hXY hXZ hYZ a (3 - a) Δ (fun i => by omega) (by omega)
    (((Icc 1 k).filter (fun i => 3 * i ∈ c.S Z)).image (fun i => k - i)) (by
    intro j hj
    simp only [mem_image, mem_filter, mem_Icc] at hj
    obtain ⟨i, ⟨⟨h1, h2⟩, hz⟩, rfl⟩ := hj
    have hm := hR.min (k - i) (by omega) (by omega)
    rw [show 3 * (k - i) + a = a + 3 * (k - i) by ring] at hm
    refine ⟨by omega, by omega, fun hy => ?_, hm⟩
    exact avoid_any X Y Z hXY hXZ hYZ hR.mem hy hz ⟨0, by omega⟩)
  rwa [card_image_of_injective _ (fun a b h => by omega)] at this

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem one_le_of_ne {x : ℤ} (h0 : 0 ≤ x) (h : x ≠ 0) : 1 ≤ x := by omega

theorem pair_sum (W : Fin 3) (Δ a : ℤ) (ha : a = 1 ∨ a = 2) :
    ((c.cc W a Δ).card : ℤ) + (c.cc W (3 - a) Δ).card = (c.cc W 1 Δ).card + (c.cc W 2 Δ).card := by
  rcases ha with rfl | rfl
  · norm_num
  · norm_num; ring

/-- The class counts for `q = 3Δ` and an inactive `Z` with `o_Z = c₀ ≠ 0` (`r = 3 − c₀`). -/
theorem qd_counts (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {Δ c₀ : ℤ}
    (hΔq : c.q = 3 * Δ) (hΔ : 0 ≤ Δ) (hc : c₀ = 1 ∨ c₀ = 2) (hZ : c.InactO Z c₀) :
    c.sig X = 3 * Δ + 1 - ((c.cc Y 0 (Δ + 1)).card + (c.cc Y (3 - c₀) Δ).card + (c.cc Y c₀ Δ).card)
        - ((c.cc Z 0 (Δ + 1)).card + (c.cc Z c₀ Δ).card) ∧
      c.sig Y = 3 * Δ + 1 - ((c.cc X 0 (Δ + 1)).card + (c.cc X (3 - c₀) Δ).card + (c.cc X c₀ Δ).card)
        - ((c.cc Z 0 (Δ + 1)).card + (c.cc Z c₀ Δ).card) ∧
      c.sig Z = 3 * Δ + 1 - ((c.cc X 0 (Δ + 1)).card + (c.cc X (3 - c₀) Δ).card + (c.cc X c₀ Δ).card)
        - ((c.cc Y 0 (Δ + 1)).card + (c.cc Y (3 - c₀) Δ).card + (c.cc Y c₀ Δ).card) ∧
      ((c.cc X (3 - c₀) Δ).card : ℤ) + (c.cc Z c₀ Δ).card ≤ Δ ∧
      ((c.cc Y (3 - c₀) Δ).card : ℤ) + (c.cc Z c₀ Δ).card ≤ Δ ∧
      ((c.cc X 0 (Δ + 1)).card : ℤ) + (c.cc Y 0 (Δ + 1)).card ≤ Δ + 1 ∧
      ((c.cc X 0 (Δ + 1)).card : ℤ) + (c.cc Z 0 (Δ + 1)).card ≤ Δ + 1 ∧
      ((c.cc Y 0 (Δ + 1)).card : ℤ) + (c.cc Z 0 (Δ + 1)).card ≤ Δ + 1 ∧
      ((c.cc X c₀ Δ).card : ℤ) + (c.cc Y (3 - c₀) Δ).card ≤ Δ ∧
      ((c.cc X (3 - c₀) Δ).card : ℤ) + (c.cc Y c₀ Δ).card ≤ Δ ∧
      ((c.cc X c₀ Δ).card : ℤ) + (c.cc Y c₀ Δ).card + (c.cc Z c₀ Δ).card ≤ 2 * Δ + c₀ - 1 := by
  have hcr : (c₀ = 1 ∧ 3 - c₀ = 2) ∨ (c₀ = 2 ∧ 3 - c₀ = 1) := by
    rcases hc with h | h <;> [left; right] <;> constructor <;> linarith
  have hc1 : 1 ≤ c₀ := by rcases hc with h | h <;> linarith
  have hc2 : c₀ ≤ 2 := by rcases hc with h | h <;> linarith
  have hqp : c.qp = c.q + 1 := by unfold qp; rw [max_eq_right (by linarith)]
  have zr := qd_zr (c := c) Z hΔq (show c₀ + (3 - c₀) = 3 by ring) hc1 hZ
  have lX := qd_sl (c := c) X hΔ hΔq hcr
  have lY := qd_sl (c := c) Y hΔ hΔq hcr
  have lZ := qd_sl (c := c) Z hΔ hΔq hcr
  rw [zr, card_empty, Nat.cast_zero, add_zero] at lZ
  have sX := sig_symm (c := c) Y Z X hYZ hXY.symm hXZ.symm
  have sY := sig_symm (c := c) X Z Y hXZ hXY hYZ.symm
  have sZ := sig_symm (c := c) X Y Z hXY hXZ hYZ
  have refl0 : ∀ i, c.q - (0 + 3 * i) = 0 + 3 * (Δ + 1 - 1 - i) := fun i => by rw [hΔq]; ring
  have reflr : ∀ i, c.q - ((3 - c₀) + 3 * i) = c₀ + 3 * (Δ - 1 - i) := fun i => by rw [hΔq]; ring
  have reflc : ∀ i, c.q - (c₀ + 3 * i) = (3 - c₀) + 3 * (Δ - 1 - i) := fun i => by rw [hΔq]; ring
  have hΔ1 : 0 ≤ Δ + 1 := by linarith
  have e0 : ∀ i ∈ (∅ : Finset ℤ), False := fun i h => by simp at h
  have hxr := class_slack (c := c) Z X Y hXZ.symm hYZ.symm hXY _ _ Δ reflr hΔ ∅ (fun i h => (e0 i h).elim)
  have hyr := class_slack (c := c) Z Y X hYZ.symm hXZ.symm hXY.symm _ _ Δ reflr hΔ ∅ (fun i h => (e0 i h).elim)
  have hxy0 := class_slack (c := c) X Y Z hXY hXZ hYZ 0 0 (Δ + 1) refl0 hΔ1 ∅ (fun i h => (e0 i h).elim)
  have hxz0 := class_slack (c := c) X Z Y hXZ hXY hYZ.symm 0 0 (Δ + 1) refl0 hΔ1 ∅ (fun i h => (e0 i h).elim)
  have hyz0 := class_slack (c := c) Y Z X hYZ hXY.symm hXZ.symm 0 0 (Δ + 1) refl0 hΔ1 ∅ (fun i h => (e0 i h).elim)
  have t1 := class_slack (c := c) X Y Z hXY hXZ hYZ _ _ Δ reflr hΔ ∅ (fun i h => (e0 i h).elim)
  have t2 := class_slack (c := c) X Y Z hXY hXZ hYZ _ _ Δ reflc hΔ ∅ (fun i h => (e0 i h).elim)
  simp only [card_empty, Nat.cast_zero, zero_add] at hxr hyr hxy0 hxz0 hyz0 t1 t2
  have tri := triple_bound (c := c) (c₀ := c₀) X Y Z hXY hXZ hYZ hΔq hΔ hc1 hc2
  refine ⟨by rw [sX, hqp, lY, lZ, hΔq], by rw [sY, hqp, lX, lZ, hΔq],
    by rw [sZ, hqp, lX, lY, hΔq], hxr, hyr, by linarith, by linarith, by linarith, by linarith,
    by linarith, tri⟩

/-- The upper bound (8) for two rows and the third side. -/
theorem qd_up (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    {kX kY : ℤ} (hRX : c.RowO X (c.oo 3 X) kX) (hRY : c.RowO Y (c.oo 3 Y) kY) :
    3 * c.sig X + 3 * c.sig Y + 2 * c.sig Z ≤ 2 * (kX + kY) - c.oo 3 X - c.oo 3 Y - c.oo 3 Z := by
  have UB := ub_inactO hN hdiv hS hq X Y Z hXY hXZ hYZ
  have T := tot_res hN hdiv hS hq X Y Z hXY hXZ hYZ
  obtain ⟨-, tX⟩ := tip_boundO hN X Y Z hXY hXZ hYZ hRX (D_res hq X)
  obtain ⟨-, tY⟩ := tip_boundO hN Y X Z hXY.symm hYZ hXZ hRY (D_res hq Y)
  have hc0 := oo_nonneg (c := c) (by norm_num : (0:ℤ) < 3) Z
  exact qd_upper (c.uu 3 X) (c.uu 3 Y) (c.uu 3 Z) kX kY _ _ _ (c.sig X) (c.sig Y) (c.sig Z)
    (c.ee X) (c.ee Y) (c.ee Z) (c.oo 3 X) (c.oo 3 Y) (c.oo 3 Z)
    ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩
    ⟨hS.e_nonneg X, hS.e_nonneg Y, hS.e_nonneg Z⟩ hc0 UB (by linarith) tX tY

theorem oo_cases (i : Fin 3) (h : c.oo 3 i ≠ 0) : c.oo 3 i = 1 ∨ c.oo 3 i = 2 := by
  have := oo_nonneg (c := c) (by norm_num : (0:ℤ) < 3) i; have := oo_lt (c := c) i; omega

theorem k_le_of_row (X : Fin 3) {o k Δ : ℤ} (hq : c.q = 3 * Δ) (ho : 1 ≤ o) (hR : c.RowO X o k) :
    k ≤ Δ - 1 := by
  have := hR.le_q; omega

/-- **THREERESIDUES l.167**: `q = 3Δ`, `Z` inactive with `o_Z ≠ 0`, `o_X = 0 ≠ o_Y` is impossible. -/
theorem inact_qd_zero (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (hoZ : c.oo 3 Z ≠ 0)
    {Δ : ℤ} (hΔq : c.q = 3 * Δ) {kX kY : ℤ} (hRX : c.RowO X (c.oo 3 X) kX)
    (hRY : c.RowO Y (c.oo 3 Y) kY) (hZ : c.InactO Z (c.oo 3 Z)) (hX0 : c.oo 3 X = 0)
    (hY0 : c.oo 3 Y ≠ 0) : False := by
  have hΔ : 0 ≤ Δ := by have := hq; linarith
  have hc := oo_cases (c := c) Z hoZ
  obtain ⟨hsX, hsY, hsZ, hxr, hyr, hxy0, hxz0, hyz0, t1, t2, tri⟩ := qd_counts X Y Z hXY hXZ hYZ hΔq hΔ hc hZ
  have U := qd_up hN hdiv hS hq X Y Z hXY hXZ hYZ hRX hRY
  rw [hX0] at hRX U
  have hb1 := one_le_of_ne (oo_nonneg (c := c) (by norm_num : (0:ℤ) < 3) Y) hY0
  have hkY := k_le_of_row Y hΔq hb1 hRY
  have hkX := hRX.le_q
  have hkX1 : 1 ≤ kX := by
    by_contra h
    have h0 : kX = 0 := le_antisymm (by linarith) hRX.nonneg
    have hm' := hRX.mem; rw [h0] at hm'; simp at hm'
    exact avoid_any X Y Z hXY hXZ hYZ hm' (c.zero_mem Y) (c.zero_mem Z) (by simp)
  have refl0 : ∀ i, c.q - (0 + 3 * i) = 0 + 3 * (Δ + 1 - 1 - i) := fun i => by rw [hΔq]; ring
  have LYb := class_slack (c := c) X Y Z hXY hXZ hYZ 0 0 (Δ + 1) refl0 (by linarith) (c.lA kX 0 Y) (by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := lA_units X Y le_rfl hRX i hi
    simp only [lA, mem_filter, mem_Icc] at hi
    exact ⟨hi.1.1, by linarith [hi.1.2], h3, h4⟩)
  have LZb := class_slack (c := c) X Z Y hXZ hXY hYZ.symm 0 0 (Δ + 1) refl0 (by linarith) (c.lA kX 0 Z) (by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := lA_units X Z le_rfl hRX i hi
    simp only [lA, mem_filter, mem_Icc] at hi
    exact ⟨hi.1.1, by linarith [hi.1.2], h3, h4⟩)
  have spl := lA_zero_split X Y Z hXY hXZ hYZ hRX hkX1
  have hc1 : 1 ≤ c.oo 3 Z := one_le_of_ne (oo_nonneg (c := c) (by norm_num : (0:ℤ) < 3) Z) hoZ
  have hc2 : c.oo 3 Z ≤ 2 := by have := oo_lt (c := c) Z; linarith
  exact qd_onezero Δ kX kY (c.oo 3 Y) (c.oo 3 Z) _ _ _ _ _ _ _ _ (c.sig X) (c.sig Y) (c.sig Z)
    (c.lA kX 0 Y).card (c.lA kX 0 Z).card (by linarith) hsX hsY hsZ hb1 hc1 hc2 hkY tri hxr hyr hyz0
    (by linarith) (by linarith) spl (Int.natCast_nonneg _) (Int.natCast_nonneg _) t1 t2

/-- **THREERESIDUES l.169–171**: `q = 3Δ`, `Z` inactive with `o_Z ≠ 0`, both `o_X, o_Y ≠ 0` is
impossible. -/
theorem inact_qd_nz (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (hoZ : c.oo 3 Z ≠ 0)
    {Δ : ℤ} (hΔq : c.q = 3 * Δ) {kX kY : ℤ} (hRX : c.RowO X (c.oo 3 X) kX)
    (hRY : c.RowO Y (c.oo 3 Y) kY) (hZ : c.InactO Z (c.oo 3 Z)) (hX0 : c.oo 3 X ≠ 0)
    (hY0 : c.oo 3 Y ≠ 0) : False := by
  have hΔ : 0 ≤ Δ := by have := hq; linarith
  have hc := oo_cases (c := c) Z hoZ
  obtain ⟨hsX, hsY, hsZ, hxr, hyr, hxy0, hxz0, hyz0, t1, t2, tri⟩ := qd_counts X Y Z hXY hXZ hYZ hΔq hΔ hc hZ
  have U := qd_up hN hdiv hS hq X Y Z hXY hXZ hYZ hRX hRY
  have hcX := oo_cases (c := c) X hX0
  have hcY := oo_cases (c := c) Y hY0
  have ha1 : 1 ≤ c.oo 3 X := by rcases hcX with h | h <;> linarith
  have ha2 : c.oo 3 X ≤ 2 := by rcases hcX with h | h <;> linarith
  have hb1 : 1 ≤ c.oo 3 Y := by rcases hcY with h | h <;> linarith
  have hb2 : c.oo 3 Y ≤ 2 := by rcases hcY with h | h <;> linarith
  have hc1 : 1 ≤ c.oo 3 Z := by rcases hc with h | h <;> linarith
  have hc2 : c.oo 3 Z ≤ 2 := by rcases hc with h | h <;> linarith
  have hkX := k_le_of_row X hΔq ha1 hRX
  have hkY := k_le_of_row Y hΔq hb1 hRY
  have hqZ : c.q ∉ c.S Z := fun h =>
    avoid_any Z X Y hXZ.symm hYZ.symm hXY h (c.zero_mem X) (c.zero_mem Y) (by simp)
  have z0X := z0_le (c := c) Z hΔq hkX hqZ
  have z0Y := z0_le (c := c) Z hΔq hkY hqZ
  have pX := pair_sum (c := c) X Δ (c.oo 3 Z) hc
  have pY := pair_sum (c := c) Y Δ (c.oo 3 Z) hc
  by_cases hab : c.oo 3 X = c.oo 3 Y
  · have nX := nX_units (c := c) X Y Z hXY hXZ hYZ hΔq ha1 ha2 hRX
    have nY := nX_units (c := c) Y X Z hXY.symm hYZ hXZ hΔq hb1 hb2 hRY
    rw [← hab] at nY
    have qX := pair_sum (c := c) X Δ (c.oo 3 X) hcX
    have qY := pair_sum (c := c) Y Δ (c.oo 3 X) hcX
    rw [hab] at U
    exact qd_bothnz_eq Δ kX kY (c.oo 3 Y) (c.oo 3 Z) _ _ _ _ _ _ _ _ (c.sig X) (c.sig Y) (c.sig Z) _ _
      (by linarith) hsX hsY hsZ hb1 hc1 hc2 tri hxr hyr hxy0 hxz0 hyz0 t1 t2 z0X z0Y (by linarith)
  · have hab3 : c.oo 3 X + c.oo 3 Y = 3 := by
      rcases hcX with h1 | h1 <;> rcases hcY with h2 | h2 <;> [exact absurd (h1.trans h2.symm) hab;
        linarith; linarith; exact absurd (h1.trans h2.symm) hab]
    have xb := cc_refl_le (c := c) X hRX (ρ' := c.oo 3 Y) (n := Δ)
      (fun i => by rw [hΔq, show c.oo 3 Y = 3 - c.oo 3 X by linarith]; ring) (by linarith)
    have ya := cc_refl_le (c := c) Y hRY (ρ' := c.oo 3 X) (n := Δ)
      (fun i => by rw [hΔq, show c.oo 3 X = 3 - c.oo 3 Y by linarith]; ring) (by linarith)
    have ts := class_slack (c := c) X Y Z hXY hXZ hYZ (c.oo 3 Y) (c.oo 3 X) Δ
      (fun i => by rw [hΔq, show c.oo 3 X = 3 - c.oo 3 Y by linarith]; ring) hΔ ∅
      (fun i h => by simp at h)
    simp only [card_empty, Nat.cast_zero, zero_add] at ts
    have qX := pair_sum (c := c) X Δ (c.oo 3 X) hcX
    have qY := pair_sum (c := c) Y Δ (c.oo 3 X) hcX
    rw [show 3 - c.oo 3 X = c.oo 3 Y by linarith] at qX qY
    exact qd_bothnz_ne Δ kX kY (c.oo 3 X) (c.oo 3 Y) (c.oo 3 Z) _ _ _ _ _ _ _ _ (c.sig X) (c.sig Y)
      (c.sig Z) U hsX hsY hsZ ha1 hb1 hc1 hc2 tri hxr hyr hxy0 hxz0 hyz0 t1 t2 (by linarith)

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeQDivZZ =====

/-!
# THREERESIDUES, `q = 3Δ`, inactive `Z` with `o_Z ≠ 0`, `o_X = o_Y = 0` (l.173–183)

All losses vanish (`qd_zz_vanish`): sizes `R`, `C = b = d = 0`, `g = s = Δ' = 0`, `A_X = A_Y = 0`,
`k = u + 1`. Then the low multiples of `X, Y` agree (`k_X = k_Y`), the `r` classes both equal the `r`
positions of `J_Z`, the `c` classes are the reflected complements of the `r` classes; the high parts,
the parts after `q` and the middles agree: `X = Y`, excluded by the corrections.
-/

open Finset

namespace BridgePlan.HalfA

theorem qd_zz_vanish (D kX kY uX uY uZ c0 x0 xr xc y0 yr yc z0 zc sX sY sZ
    cX cY cZ bX bY bZ dX dY dZ eX eY eZ : ℤ)
    (hn : 0 ≤ cX ∧ 0 ≤ cY ∧ 0 ≤ cZ ∧ 0 ≤ bX ∧ 0 ≤ bY ∧ 0 ≤ bZ ∧ 0 ≤ dX ∧ 0 ≤ dY ∧ 0 ≤ dZ ∧
      0 ≤ eX ∧ 0 ≤ eY ∧ 0 ≤ eZ)
    (B : sX + dX + (sY + dY) + 2 * (cZ + bZ) + (cX + bX) + (cY + bY) + eZ + c0 = uX + uY - uZ + 1)
    (T : -(uX + uY + uZ) + 4 * ((cX + bX) + (cY + bY) + (cZ + bZ)) + 2 * ((sX + dX) + (sY + dY) + (sZ + dZ))
      + (eX + eY + eZ) + c0 = 3)
    (tX : uX + 1 - cY - cZ ≤ kX) (tY : uY + 1 - cX - cZ ≤ kY)
    (hsX : sX = 3 * D + 1 - (y0 + yr + yc) - (z0 + zc))
    (hsY : sY = 3 * D + 1 - (x0 + xr + xc) - (z0 + zc))
    (hsZ : sZ = 3 * D + 1 - (x0 + xr + xc) - (y0 + yr + yc))
    (tri : xc + yc + zc ≤ 2 * D + c0 - 1) (hxr : xr + zc ≤ D) (hyr : yr + zc ≤ D)
    (hxy0 : x0 + y0 ≤ D + 1) (hxz0 : x0 + z0 ≤ D + 1) (hyz0 : y0 + z0 ≤ D + 1)
    (t1 : xc + yr ≤ D) (t2 : xr + yc ≤ D) (aX : x0 ≤ D - kX + 1) (aY : y0 ≤ D - kY + 1) :
    eX = 0 ∧ eY = 0 ∧ eZ = 0 ∧ cX = 0 ∧ cY = 0 ∧ cZ = 0 ∧ bX = 0 ∧ bY = 0 ∧ bZ = 0 ∧
      dX = 0 ∧ dY = 0 ∧ dZ = 0 ∧ y0 + z0 = D + 1 ∧ x0 + z0 = D + 1 ∧ xc + yr = D ∧ xr + yc = D ∧
      xr + zc = D ∧ yr + zc = D ∧ x0 = D - kX + 1 ∧ y0 = D - kY + 1 ∧ kX = uX + 1 - cY - cZ ∧
      kY = uY + 1 - cX - cZ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hn
  have key : eX + eY + eZ + cX + cY + cZ + bX + bY + bZ + dX + dY + dZ + (D + 1 - y0 - z0) + (D + 1 - x0 - z0)
      + (D - xc - yr) + (D - xr - yc) + (D - xr - zc) + (D - yr - zc) + (D - kX + 1 - x0) + (D - kY + 1 - y0)
      + (2 * D + c0 - 1 - xc - yc - zc) + (kX - (uX + 1 - cY - cZ)) + (kY - (uY + 1 - cX - cZ)) ≤ 0 := by
    linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- An exact class test: the points of `Y` and the reflected points of `X` fill the class. -/
theorem class_fill (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (ρ ρ' n : ℤ)
    (hrefl : ∀ i, c.q - (ρ + 3 * i) = ρ' + 3 * (n - 1 - i)) (hn : 0 ≤ n)
    (heq : ((c.cc Y ρ n).card : ℤ) + (c.cc X ρ' n).card = n) (i : ℤ) (hi0 : 0 ≤ i) (hi1 : i ≤ n - 1) :
    ρ + 3 * i ∈ c.S Y ↔ c.q - (ρ + 3 * i) ∉ c.S X := by
  classical
  have key := mem_iff_of_fill (A := c.cc Y ρ n) (B := (c.cc X ρ' n).image (fun j => n - 1 - j))
    (I := Icc 0 (n - 1))
    (by intro j hj; simp only [cc, mem_filter] at hj; exact hj.1)
    (by intro j hj; simp only [cc, mem_image, mem_filter, mem_Icc] at hj ⊢
        obtain ⟨k, ⟨⟨h0, h1⟩, -⟩, rfl⟩ := hj; constructor <;> omega)
    (by rw [disjoint_left]; intro j h1 h2
        simp only [cc, mem_image, mem_filter] at h1 h2
        obtain ⟨k, ⟨-, hk⟩, rfl⟩ := h2
        have : c.q - (ρ + 3 * (n - 1 - k)) ∈ c.S X := by rw [hrefl, show n - 1 - (n - 1 - k) = k by ring]; exact hk
        exact avoid_any Z X Y hXZ.symm hYZ.symm hXY (c.zero_mem Z) this h1.2 ⟨0, by ring⟩)
    (by rw [card_image_of_injective _ (fun a b h => by omega), Int.card_Icc]
        have : (((c.cc Y ρ n).card + (c.cc X ρ' n).card : ℕ) : ℤ) = ((n - 1 + 1 - 0).toNat : ℤ) := by
          rw [Int.toNat_of_nonneg (by omega)]; push_cast; omega
        exact_mod_cast this)
    i (mem_Icc.2 ⟨hi0, hi1⟩)
  simp only [cc, mem_filter, mem_image, mem_Icc] at key
  rw [hrefl]
  constructor
  · intro hy hx
    exact (key.1 ⟨⟨hi0, hi1⟩, hy⟩) ⟨n - 1 - i, ⟨⟨by omega, by omega⟩, hx⟩, by ring⟩
  · intro hx
    refine (key.2 ?_).2
    rintro ⟨k, ⟨⟨h0, h1⟩, hk⟩, hki⟩
    exact hx (by rw [show n - 1 - i = k by omega]; exact hk)

/-- A full zero class: `3t ∈ S_X ↔ t ≤ Δ − k` when `x₀ = Δ − k + 1`. -/
theorem zero_full (X : Fin 3) {Δ k : ℤ} (hq : c.q = 3 * Δ) (hR : c.RowO X 0 k)
    (hx0 : ((c.cc X 0 (Δ + 1)).card : ℤ) = Δ - k + 1) (t : ℤ) (ht0 : 0 ≤ t) (ht : t ≤ Δ) :
    3 * t ∈ c.S X ↔ t ≤ Δ - k := by
  classical
  have hsub : c.cc X 0 (Δ + 1) ⊆ Icc 0 (Δ - k) := by
    intro i hi
    simp only [cc, mem_filter, mem_Icc, zero_add] at hi ⊢
    refine ⟨hi.1.1, ?_⟩
    by_contra hlt; push Not at hlt
    have := hR.min (Δ - i) (by omega) (by omega)
    rw [show c.q - (3 * (Δ - i) + 0) = 3 * i by omega] at this
    exact this hi.2
  have hk := hR.le_q; have hk0 := hR.nonneg
  have heq : c.cc X 0 (Δ + 1) = Icc 0 (Δ - k) :=
    eq_of_subset_of_card_le hsub (by
      have h := Int.card_Icc 0 (Δ - k)
      have : ((Icc 0 (Δ - k)).card : ℤ) = Δ - k + 1 := by rw [h, Int.toNat_of_nonneg (by omega)]; ring
      omega)
  constructor
  · intro h
    have : t ∈ c.cc X 0 (Δ + 1) := by simp only [cc, mem_filter, mem_Icc, zero_add]; exact ⟨⟨ht0, by omega⟩, h⟩
    rw [heq, mem_Icc] at this; exact this.2
  · intro h
    have : t ∈ c.cc X 0 (Δ + 1) := by rw [heq, mem_Icc]; exact ⟨ht0, h⟩
    simp only [cc, mem_filter, zero_add] at this; exact this.2

/-- A side whose `r` class has the maximal size `Δ − z_c` is the set of `r` positions of `J_Z`. -/
theorem r_full (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {Δ c₀ r : ℤ}
    (hrefl : ∀ i, c.q - (r + 3 * i) = c₀ + 3 * (Δ - 1 - i)) (hΔ : 0 ≤ Δ)
    (hx : ((c.cc X r Δ).card : ℤ) + (c.cc Z c₀ Δ).card = Δ)
    (t : ℤ) (ht0 : 0 ≤ t) (ht : t ≤ Δ - 1) : r + 3 * t ∈ c.S X ↔ c.q - (r + 3 * t) ∉ c.S Z := by
  classical
  set R := (Icc 0 (Δ - 1)).filter (fun i => c.q - (r + 3 * i) ∉ c.S Z)
  have hsub : c.cc X r Δ ⊆ R := by
    intro i hi
    simp only [cc, R, mem_filter] at hi ⊢
    exact ⟨hi.1, fun hz => avoid_any X Y Z hXY hXZ hYZ hi.2 (c.zero_mem Y) hz ⟨0, by ring⟩⟩
  have hR : (R.card : ℤ) + (c.cc Z c₀ Δ).card ≤ Δ := by
    have hs : R ∪ (c.cc Z c₀ Δ).image (fun j => Δ - 1 - j) ⊆ Icc 0 (Δ - 1) := by
      intro i hi
      simp only [R, cc, mem_union, mem_image, mem_filter, mem_Icc] at hi ⊢
      rcases hi with ⟨⟨h0, h1⟩, -⟩ | ⟨j, ⟨⟨h0, h1⟩, -⟩, rfl⟩
      · exact ⟨h0, h1⟩
      · constructor <;> omega
    have hd : Disjoint R ((c.cc Z c₀ Δ).image (fun j => Δ - 1 - j)) := by
      rw [disjoint_left]; intro i h1 h2
      simp only [R, cc, mem_image, mem_filter] at h1 h2
      obtain ⟨j, ⟨-, hj⟩, rfl⟩ := h2
      exact h1.2 (by rw [hrefl, show Δ - 1 - (Δ - 1 - j) = j by ring]; exact hj)
    have := card_le_card hs
    rw [card_union_of_disjoint hd, card_image_of_injective _ (fun a b h => by omega), Int.card_Icc] at this
    have : (((R.card + (c.cc Z c₀ Δ).card : ℕ)) : ℤ) ≤ ((Δ - 1 + 1 - 0).toNat : ℤ) := by exact_mod_cast this
    rw [Int.toNat_of_nonneg (by omega)] at this; push_cast at this; omega
  have heq : c.cc X r Δ = R := eq_of_subset_of_card_le hsub (by
    have : (R.card : ℤ) ≤ (c.cc X r Δ).card := by omega
    exact_mod_cast this)
  constructor
  · intro h
    have : t ∈ c.cc X r Δ := by simp only [cc, mem_filter, mem_Icc]; exact ⟨⟨ht0, ht⟩, h⟩
    rw [heq] at this; simp only [R, mem_filter] at this; exact this.2
  · intro h
    have : t ∈ R := by simp only [R, mem_filter, mem_Icc]; exact ⟨⟨ht0, ht⟩, h⟩
    rw [← heq] at this; simp only [cc, mem_filter] at this; exact this.2

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem res3 (x Δ c₀ : ℤ) (hc : c₀ = 1 ∨ c₀ = 2) (hx0 : 0 ≤ x) (hxq : x ≤ 3 * Δ) :
    (∃ t, 0 ≤ t ∧ t ≤ Δ ∧ x = 3 * t) ∨ (∃ t, 0 ≤ t ∧ t ≤ Δ - 1 ∧ x = (3 - c₀) + 3 * t) ∨
      (∃ t, 0 ≤ t ∧ t ≤ Δ - 1 ∧ x = c₀ + 3 * t) := by
  have h3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h3 with h | h | h
  · exact Or.inl ⟨x / 3, by omega, by omega, by omega⟩
  · rcases hc with rfl | rfl
    · exact Or.inr (Or.inr ⟨x / 3, by omega, by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨x / 3, by omega, by omega, by omega⟩)
  · rcases hc with rfl | rfl
    · exact Or.inr (Or.inl ⟨x / 3, by omega, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨x / 3, by omega, by omega, by omega⟩)

set_option maxHeartbeats 1000000 in
/-- **THREERESIDUES l.173–183** (finite core): `X = Y` and all sizes are `R`. -/
theorem zz_core (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (hoZ : c.oo 3 Z ≠ 0)
    {Δ : ℤ} (hΔq : c.q = 3 * Δ) (hX0 : c.oo 3 X = 0) (hY0 : c.oo 3 Y = 0) {kX kY : ℤ}
    (hRX : c.RowO X 0 kX) (hRY : c.RowO Y 0 kY) (hZ : c.InactO Z (c.oo 3 Z)) :
    c.S X = c.S Y ∧ c.ee X = 0 ∧ c.ee Y = 0 ∧ c.ee Z = 0 := by
  have hΔ : 0 ≤ Δ := by have := hq; linarith
  have hc := oo_cases (c := c) Z hoZ
  set c₀ := c.oo 3 Z
  have hc1 : 1 ≤ c₀ := by rcases hc with h | h <;> linarith
  have hc2 : c₀ ≤ 2 := by rcases hc with h | h <;> linarith
  obtain ⟨hsX, hsY, hsZ, hxr, hyr, hxy0, hxz0, hyz0, t1, t2, tri⟩ := qd_counts X Y Z hXY hXZ hYZ hΔq hΔ hc hZ
  have ha : c.aa = 0 := by unfold aa; rw [max_eq_left (by linarith)]
  have B := bform hN hdiv Z X Y hXZ.symm hYZ.symm hXY
  have T := budget_sum (by norm_num : (0 : ℤ) < 3) hN hdiv
  rw [← sum3 (c.uu 3) X Y Z hXY hXZ hYZ, ← sum3 (c.zz N 3) X Y Z hXY hXZ hYZ,
    ← sum3 (c.gg N) X Y Z hXY hXZ hYZ, ← sum3 c.ee X Y Z hXY hXZ hYZ,
    ← sum3 (c.oo 3) X Y Z hXY hXZ hYZ] at T
  have zX := zz_eq hN hdiv hS X; have zY := zz_eq hN hdiv hS Y; have zZ := zz_eq hN hdiv hS Z
  unfold gg at B T
  rw [ha, zX, zY, zZ] at B T
  rw [hX0, hY0] at T
  have tX := (tip_boundO hN X Y Z hXY hXZ hYZ (by rw [hX0]; exact hRX) (D_res hq X)).2
  have tY := (tip_boundO hN Y X Z hXY.symm hYZ hXZ (by rw [hY0]; exact hRY) (D_res hq Y)).2
  have aX := cc_refl_le (c := c) X hRX (ρ' := 0) (n := Δ + 1) (fun i => by rw [hΔq]; ring)
    (by have := hRX.le_q; linarith)
  have aY := cc_refl_le (c := c) Y hRY (ρ' := 0) (n := Δ + 1) (fun i => by rw [hΔq]; ring)
    (by have := hRY.le_q; linarith)
  obtain ⟨eX, eY, eZ, cX, cY, cZ, bX, bY, bZ, dX, dY, dZ, g1, g2, f1, f2, r1, r2, ax, ay, kx, ky⟩ :=
    qd_zz_vanish Δ kX kY (c.uu 3 X) (c.uu 3 Y) (c.uu 3 Z) c₀ _ _ _ _ _ _ _ _ (c.sig X) (c.sig Y) (c.sig Z)
      _ _ _ (c.bb N 3 X) (c.bb N 3 Y) (c.bb N 3 Z) (c.dd N X) (c.dd N Y) (c.dd N Z) (c.ee X) (c.ee Y) (c.ee Z)
      ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, bb_nonneg' X, bb_nonneg' Y,
        bb_nonneg' Z, dd_nonneg hN X, dd_nonneg hN Y, dd_nonneg hN Z, hS.e_nonneg X, hS.e_nonneg Y,
        hS.e_nonneg Z⟩ (by linarith) (by linarith) tX tY hsX hsY hsZ tri hxr hyr hxy0 hxz0 hyz0 t1 t2
      (by linarith) (by linarith)
  refine ⟨?_, eX, eY, eZ⟩
  have hkk : kX = kY := by linarith
  have huu : c.uu 3 X = c.uu 3 Y := by
    have h1 : ((c.Cm N 3 Y).card : ℤ) = 0 := cY; have h2 : ((c.Cm N 3 Z).card : ℤ) = 0 := cZ
    have h3 : ((c.Cm N 3 X).card : ℤ) = 0 := cX
    linarith
  have hL : c.L X = c.L Y := by
    apply L_eq_of_D; rw [D_res hq X, D_res hq Y, hX0, hY0, huu]
  have hm : c.m X = c.m Y := by unfold m; rw [hL]
  have hCm : ∀ W, ((c.Cm N 3 W).card : ℤ) = 0 → c.Cm N 3 W = ∅ := fun W h =>
    card_eq_zero.1 (by exact_mod_cast h)
  -- the low part through `q`
  have refl0r : ∀ i, c.q - ((3 - c₀) + 3 * i) = c₀ + 3 * (Δ - 1 - i) := fun i => by rw [hΔq]; ring
  have reflc : ∀ i, c.q - (c₀ + 3 * i) = (3 - c₀) + 3 * (Δ - 1 - i) := fun i => by rw [hΔq]; ring
  have low0 : ∀ x, 0 ≤ x → x ≤ c.q → (x ∈ c.S X ↔ x ∈ c.S Y) := by
    intro x hx0 hxq
    have hres := res3 x Δ c₀ hc hx0 (by rw [← hΔq]; exact hxq)
    rcases hres with ⟨t, h0, h1, rfl⟩ | ⟨t, h0, h1, rfl⟩ | ⟨t, h0, h1, rfl⟩
    · rw [zero_full X hΔq hRX ax t h0 h1, zero_full Y hΔq hRY ay t h0 h1, hkk]
    · rw [r_full X Y Z hXY hXZ hYZ refl0r hΔ r1 t h0 h1, r_full Y X Z hXY.symm hYZ hXZ refl0r hΔ r2 t h0 h1]
    · have fY := class_fill X Y Z hXY hXZ hYZ c₀ (3 - c₀) Δ reflc hΔ (by linarith) t h0 h1
      have fX := class_fill Y X Z hXY.symm hYZ hXZ c₀ (3 - c₀) Δ reflc hΔ (by linarith) t h0 h1
      rw [reflc] at fX fY
      have rX := r_full X Y Z hXY hXZ hYZ refl0r hΔ r1 (Δ - 1 - t) (by linarith) (by linarith)
      have rY := r_full Y X Z hXY.symm hYZ hXZ refl0r hΔ r2 (Δ - 1 - t) (by linarith) (by linarith)
      rw [fX, fY, rX, rY]
  -- orientation
  rcases two_cases Z X Y hXZ.symm hYZ.symm hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact sides_equal_low hN Z hL low0 dX dY
      (fun x hx1 hx2 => by
        rw [low_iff (by norm_num) hN _ (dense_three hN hdiv hS _) bX x hx1 hx2,
          low_iff (by norm_num) hN _ (dense_three hN hdiv hS _) bY x hx1 (by rw [← hm]; exact hx2), hm])
      (by ext v; rw [defic_eq_mult hdiv _ (hCm _ cX), defic_eq_mult hdiv _ (hCm _ cY)])
  · exact (sides_equal_low hN Z hL.symm (fun x h0 h1 => (low0 x h0 h1).symm) dY dX
      (fun x hx1 hx2 => by
        rw [low_iff (by norm_num) hN _ (dense_three hN hdiv hS _) bY x hx1 hx2,
          low_iff (by norm_num) hN _ (dense_three hN hdiv hS _) bX x hx1 (by rw [hm]; exact hx2), hm])
      (by ext v; rw [defic_eq_mult hdiv _ (hCm _ cY), defic_eq_mult hdiv _ (hCm _ cX)])).symm

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeInactExtremal =====

/-!
# THREERESIDUES: exactly two active sides (l.118–183), for a lifted extremal failure
-/

open Finset

namespace BridgePlan.HalfA

open LowDensity

/-- Side `W` has an outlier for its residue `o_W = (D_W + a) mod 3`: a low point `x ≤ q` with
`x ≡ q − o_W (mod 3)` (THREERESIDUES l.9, 63). -/
def LiftCfg.ActiveO {p : ℕ} (c : LiftCfg p) (W : Fin 3) : Prop :=
  ∃ x ∈ c.S W, x ≤ c.q ∧ (3 : ℤ) ∣ c.q - c.oo 3 W - x

/-- **THREERESIDUES l.118–183**: with an exact cut at divisor three and `q > 0`, a lifted extremal
failure (`r ≥ 10`) cannot have exactly two active sides. -/
theorem three_two_active (hL3 : LossGeThreeStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C)
    (N : ℤ) (hN : c.Cut N) (hdiv : c.DivCut N 3) (hq : 0 < c.q)
    (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hX : c.ActiveO X) (hY : c.ActiveO Y) (hZ : ¬ c.ActiveO Z) : False := by
  have hS := sizeHyp_of_extremal hL3 hE c hc hr (by norm_num) hN hdiv
  have hrow : ∀ W, c.ActiveO W → ∃ k, c.RowO W (c.oo 3 W) k := fun W ⟨x, hx, hxq, h3⟩ =>
    LiftCfg.exists_rowO W _ (LiftCfg.oo_nonneg (by norm_num) W) (LiftCfg.oo_lt W) x hx hxq h3
  obtain ⟨kX, hRX⟩ := hrow X hX
  obtain ⟨kY, hRY⟩ := hrow Y hY
  have hZO : c.InactO Z (c.oo 3 Z) := fun x hx hxq h3 => hZ ⟨x, hx, hxq, h3⟩
  by_cases hoZ : c.oo 3 Z = 0
  · exact LiftCfg.inact_zero hN hdiv hS hq X Y Z hXY hXZ hYZ hoZ hRX hRY
      (fun x hx hxq h3 => hZO x hx hxq (by rw [hoZ, sub_zero]; exact h3))
  by_cases h3q : (3 : ℤ) ∣ c.q
  · obtain ⟨Δ, hΔq⟩ := h3q
    by_cases hX0 : c.oo 3 X = 0
    · by_cases hY0 : c.oo 3 Y = 0
      · rw [hX0] at hRX; rw [hY0] at hRY
        obtain ⟨hsame, eX, eY, eZ⟩ :=
          LiftCfg.zz_core hN hdiv hS hq X Y Z hXY hXZ hYZ hoZ hΔq hX0 hY0 hRX hRY hZO
        rcases LiftCfg.two_cases Z X Y hXZ.symm hYZ.symm hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact corrections_contra hE c hc (by omega) Z hsame (Or.inl ⟨eX, eY⟩)
        · exact corrections_contra hE c hc (by omega) Z hsame.symm (Or.inl ⟨eY, eX⟩)
      · exact LiftCfg.inact_qd_zero hN hdiv hS hq X Y Z hXY hXZ hYZ hoZ hΔq hRX hRY hZO hX0 hY0
    · by_cases hY0 : c.oo 3 Y = 0
      · exact LiftCfg.inact_qd_zero hN hdiv hS hq Y X Z hXY.symm hYZ hXZ hoZ hΔq hRY hRX hZO hY0 hX0
      · exact LiftCfg.inact_qd_nz hN hdiv hS hq X Y Z hXY hXZ hYZ hoZ hΔq hRX hRY hZO hX0 hY0
  · exact LiftCfg.inact_nz hN hdiv hS hq X Y Z hXY hXZ hYZ hoZ h3q hRX hRY hZO

end BridgePlan.HalfA

-- ===== RowCharges =====

/-!
# The charges of one row (THREERESIDUES l.70–81)

Row `X` with residue `o ∈ {1, 2}` and index `k` (`w_X = 3k + o`): `K = k + 1 − o`, `t = ⌈K/2⌉`.
Primaries at `o + 3i` (`i < t`), secondaries at `2o + 3j` (`j ∈ [d, K − 1 − d]`), and in the even
exception two extras at `o + 3t`. Partners `Y, Z`.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- The even exception (l.78): if every pair of indices summing to `j* = 2t − 1 − f` is lost, both
partners miss `o + 3t`. -/
theorem extras_lemma (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {o t : ℤ}
    (AY AZ : Finset ℤ) (hAY : AY = (Icc 0 (t - 1)).filter (fun i => o + 3 * i ∉ c.S Y))
    (hAZ : AZ = (Icc 0 (t - 1)).filter (fun i => o + 3 * i ∉ c.S Z))
    (hf : (AY.card : ℤ) + AZ.card < t)
    (hx : c.q - (2 * o + 3 * (2 * t - 1 - (AY.card + AZ.card))) ∈ c.S X) :
    o + 3 * t ∉ c.S Y ∧ o + 3 * t ∉ c.S Z := by
  classical
  set f : ℤ := AY.card + AZ.card
  set js := 2 * t - 1 - f
  set I := Icc (t - f) (t - 1)
  have hcov : I ⊆ (AY.filter (· ∈ I)) ∪ (AZ.filter (· ∈ I)).image (fun i => js - i) := by
    intro i hi
    have hi' := mem_Icc.1 hi
    by_cases hy : o + 3 * i ∈ c.S Y
    · by_cases hz : o + 3 * (js - i) ∈ c.S Z
      · exact (avoid_any X Y Z hXY hXZ hYZ hx hy hz ⟨0, by ring⟩).elim
      · apply mem_union_right
        refine mem_image.2 ⟨js - i, ?_, by ring⟩
        rw [hAZ]; simp only [mem_filter, mem_Icc, I]
        exact ⟨⟨⟨by omega, by omega⟩, hz⟩, by omega, by omega⟩
    · apply mem_union_left
      rw [hAY]; simp only [mem_filter, mem_Icc, I]
      exact ⟨⟨⟨by omega, by omega⟩, hy⟩, by omega, by omega⟩
  have h1 := (card_le_card hcov).trans (card_union_le _ _)
  have h2 := card_image_le (s := AZ.filter (· ∈ I)) (f := fun i => js - i)
  have hI : (I.card : ℤ) = f := by
    simp only [I]; rw [Int.card_Icc, Int.toNat_of_nonneg (by have := Int.natCast_nonneg AY.card; omega)]; ring
  have k1 := card_filter_le AY (· ∈ I)
  have k2 := card_filter_le AZ (· ∈ I)
  have heqY : (AY.filter (· ∈ I)).card = AY.card := by
    have : ((AY.filter (· ∈ I)).card : ℤ) + (AZ.filter (· ∈ I)).card ≥ f := by
      have : ((I.card : ℕ) : ℤ) ≤ ((AY.filter (· ∈ I)).card : ℤ) + (AZ.filter (· ∈ I)).card := by
        exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
      omega
    have : ((AY.filter (· ∈ I)).card : ℤ) ≤ AY.card := by exact_mod_cast k1
    have : ((AZ.filter (· ∈ I)).card : ℤ) ≤ AZ.card := by exact_mod_cast k2
    omega
  have heqZ : (AZ.filter (· ∈ I)).card = AZ.card := by
    have : ((I.card : ℕ) : ℤ) ≤ ((AY.filter (· ∈ I)).card : ℤ) + (AZ.filter (· ∈ I)).card := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
    have : ((AY.filter (· ∈ I)).card : ℤ) ≤ AY.card := by exact_mod_cast k1
    have : ((AZ.filter (· ∈ I)).card : ℤ) ≤ AZ.card := by exact_mod_cast k2
    omega
  have sY : AY ⊆ I := by
    intro i hi
    have := (filter_eq_self.1 (eq_of_subset_of_card_le (filter_subset _ _) heqY.ge)) i hi
    exact this
  have sZ : AZ ⊆ I := by
    intro i hi
    exact (filter_eq_self.1 (eq_of_subset_of_card_le (filter_subset _ _) heqZ.ge)) i hi
  have hf0 : 0 ≤ f := by positivity
  have m0 : t - 1 - f ∉ AY := fun h => by have := mem_Icc.1 (sY h); omega
  have m0' : t - 1 - f ∉ AZ := fun h => by have := mem_Icc.1 (sZ h); omega
  have yin : o + 3 * (t - 1 - f) ∈ c.S Y := by
    by_contra h; apply m0; rw [hAY]; simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, h⟩
  have zin : o + 3 * (t - 1 - f) ∈ c.S Z := by
    by_contra h; apply m0'; rw [hAZ]; simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, h⟩
  constructor
  · intro hy
    exact avoid_any X Y Z hXY hXZ hYZ hx hy zin ⟨0, by ring⟩
  · intro hz
    exact avoid_any X Y Z hXY hXZ hYZ hx yin hz ⟨0, by ring⟩

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- Data of the charges of a row of residue `o ∈ {1,2}` (l.72–81). -/
structure RowCh (c : LiftCfg p) (X Y Z : Fin 3) (o k : ℤ) (Pr Se Ex : Finset (Fin 3 × ℤ)) (d : ℤ) : Prop where
  dPS : Disjoint Pr Se
  dPE : Disjoint Pr Ex
  dSE : Disjoint Se Ex
  demand : k + 1 - o ≤ 2 * (Pr.card : ℤ) + Se.card + Ex.card
  pr : ∀ u ∈ Pr, ∃ W i, (W = Y ∨ W = Z) ∧ 0 ≤ i ∧ 2 * i + 1 ≤ k + 1 - o ∧ u = c.cu X W (o + 3 * i) ∧
    o + 3 * i ∉ c.S W ∧ c.q - (o + 3 * i) ∉ c.S X
  ex : ∀ u ∈ Ex, ∃ W, (W = Y ∨ W = Z) ∧ (k + 1 - o) % 2 = 0 ∧ 0 ≤ (k + 1 - o) / 2 ∧
    u = c.cu X W (o + 3 * ((k + 1 - o) / 2)) ∧ o + 3 * ((k + 1 - o) / 2) ∉ c.S W ∧
    c.q - (o + 3 * ((k + 1 - o) / 2)) ∉ c.S X
  se : ∀ u ∈ Se, ∃ W j, (W = Y ∨ W = Z) ∧ d ≤ j ∧ j ≤ k - o - d ∧ u = c.cu X W (2 * o + 3 * j) ∧
    2 * o + 3 * j ∉ c.S W ∧ c.q - (2 * o + 3 * j) ∉ c.S X
  jr : ∀ j, d ≤ j → j ≤ k - o - d → c.q - (2 * o + 3 * j) ∉ c.S X
  d0 : 0 ≤ d

theorem rowr_charges (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {o k : ℤ}
    (ho1 : 1 ≤ o) (ho2 : o ≤ 2) (hR : c.RowO X o k) :
    ∃ Pr Se Ex d, c.RowCh X Y Z o k Pr Se Ex d := by
  classical
  have hk := hR.le_q; have hk0 := hR.nonneg
  by_cases hK : k + 1 - o ≤ 0
  · refine ⟨∅, ∅, ∅, 0, ⟨by simp, by simp, by simp, by simp; omega, by simp, by simp, by simp,
      fun j h1 h2 => by omega, le_rfl⟩⟩
  push Not at hK
  set K := k + 1 - o with hKdef
  set t := (K + 1) / 2 with htdef
  have ht1 : 1 ≤ t := by omega
  have htk : t ≤ k := by omega
  set AY := (Icc 0 (t - 1)).filter (fun i => o + 3 * i ∉ c.S Y)
  set AZ := (Icc 0 (t - 1)).filter (fun i => o + 3 * i ∉ c.S Z)
  set A := AY.image (fun i => c.cu X Y (o + 3 * i)) ∪ AZ.image (fun i => c.cu X Z (o + 3 * i))
  have hiY : Set.InjOn (fun i => c.cu X Y (o + 3 * i)) AY := fun a _ b _ h => by
    have := (cu_inj X Y Y hXY hXY _ _ h).2; omega
  have hiZ : Set.InjOn (fun i => c.cu X Z (o + 3 * i)) AZ := fun a _ b _ h => by
    have := (cu_inj X Z Z hXZ hXZ _ _ h).2; omega
  have hdA : Disjoint (AY.image (fun i => c.cu X Y (o + 3 * i))) (AZ.image (fun i => c.cu X Z (o + 3 * i))) := by
    rw [disjoint_left]; intro u h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨i, -, rfl⟩ := h1; obtain ⟨j, -, hj⟩ := h2
    exact hYZ (cu_inj X Z Y hXZ hXY _ _ hj).1.symm
  have hAc : (A.card : ℤ) = AY.card + AZ.card := by
    simp only [A]; rw [card_union_of_disjoint hdA, card_image_of_injOn hiY, card_image_of_injOn hiZ]; push_cast; ring
  -- primaries are genuine
  have hApr : ∀ u ∈ A, ∃ W i, (W = Y ∨ W = Z) ∧ 0 ≤ i ∧ 2 * i + 1 ≤ K ∧ u = c.cu X W (o + 3 * i) ∧
      o + 3 * i ∉ c.S W ∧ c.q - (o + 3 * i) ∉ c.S X := by
    intro u hu
    rcases mem_union.1 hu with h | h
    · simp only [AY, mem_image, mem_filter, mem_Icc] at h
      obtain ⟨i, ⟨⟨h0, h1⟩, hy⟩, rfl⟩ := h
      have hm := hR.min i h0 (by omega); rw [show 3 * i + o = o + 3 * i by ring] at hm
      exact ⟨Y, i, Or.inl rfl, h0, by omega, rfl, hy, hm⟩
    · simp only [AZ, mem_image, mem_filter, mem_Icc] at h
      obtain ⟨i, ⟨⟨h0, h1⟩, hz⟩, rfl⟩ := h
      have hm := hR.min i h0 (by omega); rw [show 3 * i + o = o + 3 * i by ring] at hm
      exact ⟨Z, i, Or.inr rfl, h0, by omega, rfl, hz, hm⟩
  by_cases hf : t ≤ A.card
  · obtain ⟨Pr, hPr, hPc⟩ := exists_subset_card_eq (s := A) (n := t.toNat) (by omega)
    refine ⟨Pr, ∅, ∅, K, ⟨by simp, by simp, by simp, ?_, fun u hu => hApr u (hPr hu), by simp, by simp,
      fun j h1 h2 => by omega, by omega⟩⟩
    rw [hPc]; simp; omega
  push Not at hf
  set f : ℤ := AY.card + AZ.card with hfdef
  have hft : f < t := by omega
  have hf0 : 0 ≤ f := by positivity
  -- the positions `2o + 3j` in `J_X`
  have hrep : ∀ j, f ≤ j → j ≤ 2 * t - 2 - f → c.q - (2 * o + 3 * j) ∉ c.S X := by
    intro j h1 h2 hx
    obtain ⟨i, hi, hi'⟩ := reps ((Icc 0 (t - 1)).filter (fun i => o + 3 * i ∈ c.S Y))
      ((Icc 0 (t - 1)).filter (fun i => o + 3 * i ∈ c.S Z)) t f j ht1 (filter_subset _ _) (filter_subset _ _)
      (by
        have e1 := card_filter_add_card_filter_not (s := Icc 0 (t - 1)) (fun i => o + 3 * i ∈ c.S Y)
        have e2 := card_filter_add_card_filter_not (s := Icc 0 (t - 1)) (fun i => o + 3 * i ∈ c.S Z)
        rw [Int.card_Icc] at e1 e2
        have : ((Icc 0 (t - 1)).card : ℤ) = t := by rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
        rw [Int.card_Icc] at this
        simp only [AY, AZ] at hfdef
        omega) h1 h2
    simp only [mem_filter] at hi hi'
    exact avoid_any X Y Z hXY hXZ hYZ hx hi.2 hi'.2 ⟨0, by ring⟩
  set E : Prop := K % 2 = 0 ∧ c.q - (2 * o + 3 * (K - 1 - f)) ∈ c.S X with hEdef
  set d : ℤ := if E then f + 1 else f with hddef
  have hjr : ∀ j, d ≤ j → j ≤ k - o - d → c.q - (2 * o + 3 * j) ∉ c.S X := by
    intro j h1 h2
    by_cases hE : E
    · rw [hddef, if_pos hE] at h1 h2
      exact hrep j (by omega) (by have := hE.1; omega)
    · rw [hddef, if_neg hE] at h1 h2
      by_cases hj : j ≤ 2 * t - 2 - f
      · exact hrep j h1 hj
      · have hKe : K % 2 = 0 := by omega
        have hjK : j = K - 1 - f := by omega
        rw [hjK]; exact fun hx => hE ⟨hKe, hx⟩
  have hd0 : 0 ≤ d := by rw [hddef]; split_ifs <;> omega
  have hdK : 2 * d ≤ K := by rw [hddef]; split_ifs with hE <;> [have := hE.1; skip] <;> omega
  -- secondaries
  set sel : ℤ → Fin 3 × ℤ := fun j =>
    if 2 * o + 3 * j ∈ c.S Y then c.cu X Z (2 * o + 3 * (K - 1 - j)) else c.cu X Y (2 * o + 3 * j)
  set Se := (Icc d (K - 1 - d)).image sel
  have hselinj : Set.InjOn sel (Icc d (K - 1 - d)) := by
    intro a _ b _ h
    simp only [sel] at h
    split_ifs at h with ha hb hb
    · have := (cu_inj X Z Z hXZ hXZ _ _ h).2; omega
    · exact absurd (cu_inj X Z Y hXZ hXY _ _ h).1 hYZ.symm
    · exact absurd (cu_inj X Y Z hXY hXZ _ _ h).1 hYZ
    · have := (cu_inj X Y Y hXY hXY _ _ h).2; omega
  have hSec : (Se.card : ℤ) = K - 2 * d := by
    simp only [Se]; rw [card_image_of_injOn hselinj, Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
  have hSe : ∀ u ∈ Se, ∃ W j, (W = Y ∨ W = Z) ∧ d ≤ j ∧ j ≤ k - o - d ∧ u = c.cu X W (2 * o + 3 * j) ∧
      2 * o + 3 * j ∉ c.S W ∧ c.q - (2 * o + 3 * j) ∉ c.S X := by
    intro u hu
    simp only [Se, mem_image, mem_Icc] at hu
    obtain ⟨j, ⟨h1, h2⟩, rfl⟩ := hu
    simp only [sel]
    split_ifs with hy
    · refine ⟨Z, K - 1 - j, Or.inr rfl, by omega, by omega, rfl, fun hz => ?_, hjr _ (by omega) (by omega)⟩
      exact avoid_any X Y Z hXY hXZ hYZ hR.mem hy hz ⟨0, by omega⟩
    · exact ⟨Y, j, Or.inl rfl, h1, by omega, rfl, hy, hjr j h1 (by omega)⟩
  -- extras
  set Ex : Finset (Fin 3 × ℤ) := if E then {c.cu X Y (o + 3 * t), c.cu X Z (o + 3 * t)} else ∅
  have htK : (K + 1) / 2 = t := rfl
  have hEx : ∀ u ∈ Ex, ∃ W, (W = Y ∨ W = Z) ∧ K % 2 = 0 ∧ 0 ≤ K / 2 ∧
      u = c.cu X W (o + 3 * (K / 2)) ∧ o + 3 * (K / 2) ∉ c.S W ∧ c.q - (o + 3 * (K / 2)) ∉ c.S X := by
    intro u hu
    by_cases hE : E
    · simp only [Ex, if_pos hE, mem_insert, mem_singleton] at hu
      have hK2 : K / 2 = t := by have := hE.1; omega
      rw [hK2]
      have hx : c.q - (2 * o + 3 * (2 * t - 1 - (AY.card + AZ.card))) ∈ c.S X := by
        have := hE.2; rw [show K - 1 - f = 2 * t - 1 - (AY.card + AZ.card) by have := hE.1; omega] at this
        exact this
      obtain ⟨ey, ez⟩ := extras_lemma X Y Z hXY hXZ hYZ AY AZ rfl rfl (by omega) hx
      have hm := hR.min t (by omega) (by have := hE.1; omega)
      rw [show 3 * t + o = o + 3 * t by ring] at hm
      rcases hu with rfl | rfl
      · exact ⟨Y, Or.inl rfl, hE.1, by omega, rfl, ey, hm⟩
      · exact ⟨Z, Or.inr rfl, hE.1, by omega, rfl, ez, hm⟩
    · simp [Ex, if_neg hE] at hu
  have hExc : (Ex.card : ℤ) = if E then 2 else 0 := by
    by_cases hE : E
    · simp only [Ex, if_pos hE]
      rw [card_insert_of_notMem (fun h => by
        rw [mem_singleton] at h; exact hYZ (cu_inj X Y Z hXY hXZ _ _ h).1)]; simp
    · simp [Ex, if_neg hE]
  have hne : ∀ W, (W = Y ∨ W = Z) → X ≠ W := fun W hW => by rcases hW with rfl | rfl <;> assumption
  refine ⟨A, Se, Ex, d, ⟨?_, ?_, ?_, ?_, hApr, hEx, hSe, hjr, hd0⟩⟩
  · rw [disjoint_left]; intro u h1 h2
    obtain ⟨W, i, hW, -, -, rfl, -⟩ := hApr u h1
    obtain ⟨W', j, hW', -, -, hj, -⟩ := hSe _ h2
    have := (cu_inj X W W' (hne W hW) (hne W' hW') _ _ hj).2; omega
  · rw [disjoint_left]; intro u h1 h2
    obtain ⟨W, i, hW, -, hi, rfl, -⟩ := hApr u h1
    obtain ⟨W', hW', hK2, -, hj, -⟩ := hEx _ h2
    have := (cu_inj X W W' (hne W hW) (hne W' hW') _ _ hj).2; omega
  · rw [disjoint_left]; intro u h1 h2
    obtain ⟨W, j, hW, -, -, rfl, -⟩ := hSe u h1
    obtain ⟨W', hW', hK2, -, hj, -⟩ := hEx _ h2
    have := (cu_inj X W W' (hne W hW) (hne W' hW') _ _ hj).2; omega
  · rw [hAc, hSec, hExc]
    by_cases hE : E
    · rw [if_pos hE]; rw [hddef, if_pos hE] at hSec ⊢; omega
    · rw [if_neg hE]; rw [hddef, if_neg hE] at hSec ⊢; omega

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- Charges of a row of residue `0` (l.70): one per `j ∈ [1, k−1]`, at `3j` (partner `Y`) or
`3(k − j)` (partner `Z`); written as positions `3 + 3j`, `0 ≤ j ≤ k − 2`. -/
theorem row0_charges (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {k : ℤ}
    (hR : c.RowO X 0 k) :
    ∃ Se : Finset (Fin 3 × ℤ), k - 1 ≤ (Se.card : ℤ) ∧
      (∀ u ∈ Se, ∃ W j, (W = Y ∨ W = Z) ∧ 0 ≤ j ∧ j ≤ k - 2 ∧ u = c.cu X W (3 + 3 * j) ∧
        3 + 3 * j ∉ c.S W ∧ c.q - (3 + 3 * j) ∉ c.S X) ∧
      (∀ j, 0 ≤ j → j ≤ k - 2 → c.q - (3 + 3 * j) ∉ c.S X) := by
  classical
  have hk := hR.le_q; have hk0 := hR.nonneg
  have hjr : ∀ j, 0 ≤ j → j ≤ k - 2 → c.q - (3 + 3 * j) ∉ c.S X := fun j h0 h1 => by
    have := hR.min (j + 1) (by omega) (by omega)
    rwa [show 3 * (j + 1) + 0 = 3 + 3 * j by ring] at this
  set sel : ℤ → Fin 3 × ℤ := fun j =>
    if 3 * j ∈ c.S Y then c.cu X Z (3 * (k - j)) else c.cu X Y (3 * j)
  have hselinj : Set.InjOn sel (Icc 1 (k - 1)) := by
    intro a _ b _ h
    simp only [sel] at h
    split_ifs at h with ha hb hb
    · have := (cu_inj X Z Z hXZ hXZ _ _ h).2; omega
    · exact absurd (cu_inj X Z Y hXZ hXY _ _ h).1 hYZ.symm
    · exact absurd (cu_inj X Y Z hXY hXZ _ _ h).1 hYZ
    · have := (cu_inj X Y Y hXY hXY _ _ h).2; omega
  refine ⟨(Icc 1 (k - 1)).image sel, ?_, ?_, hjr⟩
  · rw [card_image_of_injOn hselinj, Int.card_Icc]
    have := Int.self_le_toNat (k - 1 + 1 - 1); omega
  · intro u hu
    simp only [mem_image, mem_Icc] at hu
    obtain ⟨j, ⟨h1, h2⟩, rfl⟩ := hu
    simp only [sel]
    split_ifs with hy
    · refine ⟨Z, k - j - 1, Or.inr rfl, by omega, by omega, by rw [show 3 + 3 * (k - j - 1) = 3 * (k - j) by ring],
        fun hz => ?_, hjr _ (by omega) (by omega)⟩
      rw [show 3 + 3 * (k - j - 1) = 3 * (k - j) by ring] at hz
      exact avoid_any X Y Z hXY hXZ hYZ hR.mem hy hz ⟨0, by omega⟩
    · refine ⟨Y, j - 1, Or.inl rfl, by omega, by omega, by rw [show 3 + 3 * (j - 1) = 3 * j by ring], ?_,
        hjr _ (by omega) (by omega)⟩
      rw [show 3 + 3 * (j - 1) = 3 * j by ring]; exact hy

end LiftCfg

end BridgePlan.HalfA

-- ===== RowData =====

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- Unified data of the charges of row `X` (partners `Y, Z`): residue `o`, index `k`, demand `K`,
secondary base `cb` (`2o`, or `3` for `o = 0`), lower index `d`; primaries `P`, secondaries `Se`,
extras `Ex`. -/
structure RowData (c : LiftCfg p) (X Y Z : Fin 3) (o k K cb d : ℤ) (P Se Ex : Finset (Fin 3 × ℤ)) : Prop where
  dPS : Disjoint P Se
  dPE : Disjoint P Ex
  dSE : Disjoint Se Ex
  demand : K ≤ 2 * (P.card : ℤ) + Se.card + Ex.card
  pr : ∀ u ∈ P, ∃ W i, (W = Y ∨ W = Z) ∧ 0 ≤ i ∧ 2 * i + 1 ≤ K ∧ u = c.cu X W (o + 3 * i) ∧
    o + 3 * i ∉ c.S W ∧ c.q - (o + 3 * i) ∉ c.S X
  ex : ∀ u ∈ Ex, ∃ W, (W = Y ∨ W = Z) ∧ K % 2 = 0 ∧ 0 ≤ K / 2 ∧ u = c.cu X W (o + 3 * (K / 2)) ∧
    o + 3 * (K / 2) ∉ c.S W ∧ c.q - (o + 3 * (K / 2)) ∉ c.S X
  se : ∀ u ∈ Se, ∃ W j, (W = Y ∨ W = Z) ∧ d ≤ j ∧ j ≤ K - 1 - d ∧ u = c.cu X W (cb + 3 * j) ∧
    cb + 3 * j ∉ c.S W ∧ c.q - (cb + 3 * j) ∉ c.S X
  jr : ∀ j, d ≤ j → j ≤ K - 1 - d → c.q - (cb + 3 * j) ∉ c.S X
  d0 : 0 ≤ d
  hP : P.Nonempty → 1 ≤ o
  hEx : Ex.Nonempty → 1 ≤ o
  hK : (1 ≤ o → K = k + 1 - o) ∧ (o = 0 → K = k - 1)
  hcb : (1 ≤ o → cb = 2 * o) ∧ (o = 0 → cb = 3)

theorem rowData_exists (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {o k : ℤ}
    (ho0 : 0 ≤ o) (ho2 : o ≤ 2) (hR : c.RowO X o k) :
    ∃ K cb d P Se Ex, c.RowData X Y Z o k K cb d P Se Ex := by
  classical
  by_cases h0 : o = 0
  · subst h0
    obtain ⟨Se, hd, hse, hjr⟩ := row0_charges X Y Z hXY hXZ hYZ hR
    refine ⟨k - 1, 3, 0, ∅, Se, ∅, ⟨by simp, by simp, by simp, by simp; omega, by simp, by simp,
      fun u hu => ?_, fun j h1 h2 => hjr j h1 (by omega), le_rfl, fun h => by simp at h,
      fun h => by simp at h, ⟨fun h => by omega, fun _ => rfl⟩, ⟨fun h => by omega, fun _ => rfl⟩⟩⟩
    obtain ⟨W, j, hW, h1, h2, hu, h3, h4⟩ := hse u hu
    exact ⟨W, j, hW, h1, by omega, hu, h3, h4⟩
  · have ho1 : 1 ≤ o := by omega
    obtain ⟨P, Se, Ex, d, h⟩ := rowr_charges X Y Z hXY hXZ hYZ ho1 ho2 hR
    refine ⟨k + 1 - o, 2 * o, d, P, Se, Ex, ⟨h.dPS, h.dPE, h.dSE, h.demand, h.pr, h.ex,
      fun u hu => ?_, fun j h1 h2 => h.jr j h1 (by omega), h.d0, fun _ => ho1, fun _ => ho1,
      ⟨fun _ => rfl, fun h' => absurd h' h0⟩, ⟨fun _ => rfl, fun h' => absurd h' h0⟩⟩⟩
    obtain ⟨W, j, hW, h1, h2, hu, h3, h4⟩ := h.se u hu
    exact ⟨W, j, hW, h1, by omega, hu, h3, h4⟩

end LiftCfg

end BridgePlan.HalfA

-- ===== PairFacts =====

/-!
# Pairs of rows (THREERESIDUES l.85–99)

A primary of one row never shares a unit with a primary or an extra of another (`2t ≤ w − 2`,
`2t ≤ w + 1`, `w ≤ q`). For an ordered pair (`X` primary, `Y` secondary) the shared units are at most
the compensating units `a + 3i`, `t'_X ≤ i < min(k_X, M − d_Y)`, which no row charges with more than a
half.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem RowData.swap {X Y Z : Fin 3} {o k K cb d : ℤ} {P Se Ex : Finset (Fin 3 × ℤ)}
    (h : c.RowData X Y Z o k K cb d P Se Ex) : c.RowData X Z Y o k K cb d P Se Ex := by
  refine ⟨h.dPS, h.dPE, h.dSE, h.demand, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, h.jr, h.d0,
    h.hP, h.hEx, h.hK, h.hcb⟩
  · obtain ⟨W, i, hW, r⟩ := h.pr u hu; exact ⟨W, i, hW.symm, r⟩
  · obtain ⟨W, hW, r⟩ := h.ex u hu; exact ⟨W, hW.symm, r⟩
  · obtain ⟨W, j, hW, r⟩ := h.se u hu; exact ⟨W, j, hW.symm, r⟩

theorem ne_of_or {X Y Z W : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hW : W = Y ∨ W = Z) : X ≠ W := by
  rcases hW with rfl | rfl <;> assumption

/-- No unit is a primary of two rows. -/
theorem pp_false {X Y Z X' Y' Z' : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hXY' : X' ≠ Y') (hXZ' : X' ≠ Z')
    (hXX : X ≠ X') {o k K cb d o' k' K' cb' d' : ℤ} {P Se Ex P' Se' Ex' : Finset (Fin 3 × ℤ)}
    (hd : c.RowData X Y Z o k K cb d P Se Ex) (hd' : c.RowData X' Y' Z' o' k' K' cb' d' P' Se' Ex')
    (hR : c.RowO X o k) (hR' : c.RowO X' o' k') (u : Fin 3 × ℤ) (h1 : u ∈ P) (h2 : u ∈ P') : False := by
  have ho := hd.hP ⟨u, h1⟩; have ho' := hd'.hP ⟨u, h2⟩
  obtain ⟨W, i, hW, hi0, hi, rfl, -⟩ := hd.pr u h1
  obtain ⟨W', i', hW', hi0', hi', he, -⟩ := hd'.pr _ h2
  obtain ⟨-, -, hq⟩ := cu_other X W X' W' (ne_of_or hXY hXZ hW) (ne_of_or hXY' hXZ' hW') hXX _ _ he
  have := hR.le_q; have := hR'.le_q
  have hK := hd.hK.1 ho; have hK' := hd'.hK.1 ho'
  omega

/-- No unit is a primary of one row and an extra of another. -/
theorem pe_false {X Y Z X' Y' Z' : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hXY' : X' ≠ Y') (hXZ' : X' ≠ Z')
    (hXX : X ≠ X') {o k K cb d o' k' K' cb' d' : ℤ} {P Se Ex P' Se' Ex' : Finset (Fin 3 × ℤ)}
    (hd : c.RowData X Y Z o k K cb d P Se Ex) (hd' : c.RowData X' Y' Z' o' k' K' cb' d' P' Se' Ex')
    (hR : c.RowO X o k) (hR' : c.RowO X' o' k') (u : Fin 3 × ℤ) (h1 : u ∈ P) (h2 : u ∈ Ex') : False := by
  have ho := hd.hP ⟨u, h1⟩; have ho' := hd'.hEx ⟨u, h2⟩
  obtain ⟨W, i, hW, hi0, hi, rfl, -⟩ := hd.pr u h1
  obtain ⟨W', hW', hKe, hK0, he, -⟩ := hd'.ex _ h2
  obtain ⟨-, -, hq⟩ := cu_other X W X' W' (ne_of_or hXY hXZ hW) (ne_of_or hXY' hXZ' hW') hXX _ _ he
  have := hR.le_q; have := hR'.le_q
  have hK := hd.hK.1 ho; have hK' := hd'.hK.1 ho'
  have : K' = 2 * (K' / 2) := by omega
  omega

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- The compensating units of an ordered pair (l.87–97). -/
theorem pair_comp {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    {oX kX KX cbX dX oY kY KY cbY dY : ℤ} {PX SeX ExX PY SeY ExY : Finset (Fin 3 × ℤ)}
    (hd : c.RowData X Y Z oX kX KX cbX dX PX SeX ExX) (hdY : c.RowData Y X Z oY kY KY cbY dY PY SeY ExY)
    (hRX : c.RowO X oX kX) (hRY : c.RowO Y oY kY) (hoX1 : 1 ≤ oX) (hoX2 : oX ≤ 2) (hoY0 : 0 ≤ oY)
    (hoY2 : oY ≤ 2) :
    ∃ comp : Finset (Fin 3 × ℤ), (PX ∩ SeY).card ≤ comp.card ∧
      (∀ u ∈ comp, ∃ i, u = c.cu X Y (oX + 3 * i) ∧ 0 ≤ oX + 3 * i ∧ oX + 3 * i ≤ c.q ∧
        oX + 3 * i ∉ c.S Y ∧ c.q - (oX + 3 * i) ∉ c.S X) ∧
      (∀ u ∈ comp, u ∉ PX ∧ u ∉ SeX ∧ u ∉ ExX ∧ u ∉ PY ∧ u ∉ ExY) ∧
      (comp.Nonempty → (3 : ℤ) ∣ c.q - oX - cbY) := by
  classical
  by_cases hB : (PX ∩ SeY).Nonempty
  swap
  · refine ⟨∅, by simp [not_nonempty_iff_eq_empty.1 hB], by simp, by simp, fun h => ?_⟩
    simp at h
  obtain ⟨u0, hu0⟩ := hB
  rw [mem_inter] at hu0
  obtain ⟨W, i0, hW, hi00, hi0, rfl, -, -⟩ := hd.pr _ hu0.1
  obtain ⟨W', j0, hW', hj01, hj02, he, -, -⟩ := hdY.se _ hu0.2
  obtain ⟨hYW, -, hq0⟩ := cu_other X W Y W' (ne_of_or hXY hXZ hW) (ne_of_or hXY.symm hYZ hW') hXY _ _ he
  set M := i0 + j0 + 1 with hMdef
  have hKX := hd.hK.1 hoX1
  have hkX := hRX.le_q; have hkY := hRY.le_q; have hkX0 := hRX.nonneg; have hkY0 := hRY.nonneg
  have hdY0 := hdY.d0
  set t := (KX + 1) / 2 with htdef
  set t' := KX + 1 - t with ht'def
  set comp := (Icc t' (min kX (M - dY) - 1)).image (fun i => c.cu X Y (oX + 3 * i))
  have hinj : Set.InjOn (fun i => c.cu X Y (oX + 3 * i)) (Icc t' (min kX (M - dY) - 1)) := fun a _ b _ h => by
    have := (cu_inj X Y Y hXY hXY _ _ h).2; omega
  -- the shared units
  have hsub : PX ∩ SeY ⊆ (Icc (M - KY + dY) (t - 1)).image (fun i => c.cu X Y (oX + 3 * i)) := by
    intro u hu
    rw [mem_inter] at hu
    obtain ⟨W1, i, hW1, hi0', hi, rfl, -, -⟩ := hd.pr _ hu.1
    obtain ⟨W1', j, hW1', hj1, hj2, he1, -, -⟩ := hdY.se _ hu.2
    obtain ⟨hYW1, -, hq1⟩ := cu_other X W1 Y W1' (ne_of_or hXY hXZ hW1) (ne_of_or hXY.symm hYZ hW1') hXY _ _ he1
    subst hYW1
    exact mem_image.2 ⟨i, mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩
  -- the key inequality (l.95–97)
  have hineq : t - 1 + 1 - (M - KY + dY) ≤ min kX (M - dY) - 1 + 1 - t' := by
    have hcases : (oY = 0 ∧ KY = kY - 1 ∧ cbY = 3) ∨ (1 ≤ oY ∧ KY = kY + 1 - oY ∧ cbY = 2 * oY) := by
      by_cases h : oY = 0
      · exact Or.inl ⟨h, hdY.hK.2 h, hdY.hcb.2 h⟩
      · exact Or.inr ⟨by omega, hdY.hK.1 (by omega), hdY.hcb.1 (by omega)⟩
    rcases le_total kX (M - dY) with hm | hm
    · rw [min_eq_left hm]; rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
    · rw [min_eq_right hm]; rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
  refine ⟨comp, ?_, ?_, ?_, fun _ => ⟨M - 1, by omega⟩⟩
  · have h1 := (card_le_card hsub).trans card_image_le
    rw [Int.card_Icc] at h1
    rw [card_image_of_injOn hinj, Int.card_Icc]
    exact h1.trans (Int.toNat_le_toNat hineq)
  · intro u hu
    simp only [comp, mem_image, mem_Icc] at hu
    obtain ⟨i, ⟨h1, h2⟩, rfl⟩ := hu
    have hm := hRX.min i (by omega) (by have := min_le_left kX (M - dY); omega)
    rw [show 3 * i + oX = oX + 3 * i by ring] at hm
    have hj := hdY.jr (M - 1 - i) (by have := min_le_right kX (M - dY); omega) (by omega)
    rw [show c.q - (cbY + 3 * (M - 1 - i)) = oX + 3 * i by omega] at hj
    exact ⟨i, rfl, by omega, by have := min_le_left kX (M - dY); omega, hj, hm⟩
  · intro u hu
    simp only [comp, mem_image, mem_Icc] at hu
    obtain ⟨i, ⟨h1, h2⟩, rfl⟩ := hu
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨W1, i1, hW1, -, hi1, he1, -⟩ := hd.pr _ h
      have := (cu_inj X Y W1 hXY (ne_of_or hXY hXZ hW1) _ _ he1).2; omega
    · obtain ⟨W1, j1, hW1, -, -, he1, -⟩ := hd.se _ h
      have := (cu_inj X Y W1 hXY (ne_of_or hXY hXZ hW1) _ _ he1).2
      have := hd.hcb.1 hoX1; omega
    · obtain ⟨W1, hW1, hKe, -, he1, -⟩ := hd.ex _ h
      have := (cu_inj X Y W1 hXY (ne_of_or hXY hXZ hW1) _ _ he1).2; omega
    · have hoY := hdY.hP ⟨_, h⟩
      obtain ⟨W1, i1, hW1, -, -, he1, -⟩ := hdY.pr _ h
      obtain ⟨-, -, hq1⟩ := cu_other X Y Y W1 hXY (ne_of_or hXY.symm hYZ hW1) hXY _ _ he1
      have := hdY.hcb.1 hoY; omega
    · have hoY := hdY.hEx ⟨_, h⟩
      obtain ⟨W1, hW1, -, -, he1, -⟩ := hdY.ex _ h
      obtain ⟨-, -, hq1⟩ := cu_other X Y Y W1 hXY (ne_of_or hXY.symm hYZ hW1) hXY _ _ he1
      have := hdY.hcb.1 hoY; omega

end LiftCfg

end BridgePlan.HalfA

-- ===== Claim7Prep =====

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem pt_arith (p0 p1 p2 h0 h1 h2 s b : ℕ) (hp0 : p0 ≤ 1) (hp1 : p1 ≤ 1) (hp2 : p2 ≤ 1)
    (hh0 : h0 ≤ 1) (hh1 : h1 ≤ 1) (hh2 : h2 ≤ 1) (hs : s ≤ 1) (hb : b ≤ 1)
    (d0 : p0 + h0 ≤ 1) (d1 : p1 + h1 ≤ 1) (d2 : p2 + h2 ≤ 1)
    (two : (p0 + h0) + (p1 + h1) + (p2 + h2) ≤ 2)
    (pp01 : p0 + p1 ≤ 1) (pp02 : p0 + p2 ≤ 1) (pp12 : p1 + p2 ≤ 1)
    (ps01 : p0 = 0 ∨ h1 = 0 ∨ b = 1) (ps02 : p0 = 0 ∨ h2 = 0 ∨ b = 1)
    (ps10 : p1 = 0 ∨ h0 = 0 ∨ b = 1) (ps12 : p1 = 0 ∨ h2 = 0 ∨ b = 1)
    (ps20 : p2 = 0 ∨ h0 = 0 ∨ b = 1) (ps21 : p2 = 0 ∨ h1 = 0 ∨ b = 1)
    (sp : s = 0 ∨ 2 * (p0 + p1 + p2) + (h0 + h1 + h2) ≤ 1) :
    (2 * p0 + h0) + (2 * p1 + h1) + (2 * p2 + h2) + s ≤ 2 + b := by
  omega

/-- The two rows of a pair, with matching partners. -/
theorem pair_data {o k K cb d : Fin 3 → ℤ} {P Se Ex : Fin 3 → Finset (Fin 3 × ℤ)}
    (hD : ∀ X, c.RowData X (X + 1) (X + 2) (o X) (k X) (K X) (cb X) (d X) (P X) (Se X) (Ex X))
    (X Y : Fin 3) (hXY : X ≠ Y) :
    ∃ Z, X ≠ Z ∧ Y ≠ Z ∧ c.RowData X Y Z (o X) (k X) (K X) (cb X) (d X) (P X) (Se X) (Ex X) ∧
      c.RowData Y X Z (o Y) (k Y) (K Y) (cb Y) (d Y) (P Y) (Se Y) (Ex Y) := by
  fin_cases X <;> fin_cases Y <;> simp at hXY
  · exact ⟨2, by decide, by decide, hD 0, (hD 1).swap⟩
  · exact ⟨1, by decide, by decide, (hD 0).swap, hD 2⟩
  · exact ⟨2, by decide, by decide, (hD 1).swap, hD 0⟩
  · exact ⟨0, by decide, by decide, hD 1, (hD 2).swap⟩
  · exact ⟨1, by decide, by decide, hD 2, (hD 0).swap⟩
  · exact ⟨0, by decide, by decide, (hD 2).swap, hD 1⟩

/-- A charge of row `X` is a genuine unit, not of `σ_X`. -/
theorem charge_fst {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) {o k K cb d : ℤ}
    {P Se Ex : Finset (Fin 3 × ℤ)} (hd : c.RowData X Y Z o k K cb d P Se Ex) (hR : c.RowO X o k)
    (ho : 0 ≤ o) (u : Fin 3 × ℤ)
    (hu : u ∈ P ∨ u ∈ Se ∨ u ∈ Ex) : u.1 ≠ X ∧ (0 ≤ u.2 ∧ u.2 ≤ c.q ∧ u.2 ∉ c.S (u.1 + 1) ∧
      c.q - u.2 ∉ c.S (u.1 + 2)) := by
  have hk := hR.le_q; have hk0 := hR.nonneg
  rcases hu with h | h | h
  · have ho1 := hd.hP ⟨_, h⟩
    have hK := hd.hK.1 ho1
    obtain ⟨W, i, hW, hi0, hi, rfl, h1, h2⟩ := hd.pr u h
    have hne := ne_of_or hXY hXZ hW
    exact ⟨(third_spec X W hne).1, cu_valid X W hne _ (by omega) (by omega) h1 h2⟩
  · obtain ⟨W, j, hW, hj0, hj, rfl, h1, h2⟩ := hd.se u h
    have hne := ne_of_or hXY hXZ hW
    have hd0 := hd.d0
    have hb : 0 ≤ cb + 3 * j ∧ cb + 3 * j ≤ c.q := by
      by_cases h0 : o = 0
      · have := hd.hK.2 h0; have := hd.hcb.2 h0; subst h0; constructor <;> omega
      · have := hd.hK.1 (by omega); have := hd.hcb.1 (by omega); constructor <;> omega
    exact ⟨(third_spec X W hne).1, cu_valid X W hne _ hb.1 hb.2 h1 h2⟩
  · have ho1 := hd.hEx ⟨_, h⟩
    have hK := hd.hK.1 ho1
    obtain ⟨W, hW, hKe, hK0, rfl, h1, h2⟩ := hd.ex u h
    have hne := ne_of_or hXY hXZ hW
    exact ⟨(third_spec X W hne).1, cu_valid X W hne _ (by omega) (by omega) h1 h2⟩

end LiftCfg

end BridgePlan.HalfA

-- ===== Claim7 =====

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem ite_two (a : Prop) [Decidable a] : (if a then 2 else 0 : ℕ) = 2 * (if a then 1 else 0) := by
  split_ifs <;> rfl

theorem ind_le (a : Prop) [Decidable a] : (if a then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> simp

theorem ind_pair (a b : Prop) [Decidable a] [Decidable b] (h : ¬ (a ∧ b)) :
    (if a then 1 else 0 : ℕ) + (if b then 1 else 0) ≤ 1 := by
  split_ifs <;> simp_all

theorem ind_imp (a b e : Prop) [Decidable a] [Decidable b] [Decidable e] (h : a → b → e) :
    (if a then 1 else 0 : ℕ) = 0 ∨ (if b then 1 else 0 : ℕ) = 0 ∨ (if e then 1 else 0 : ℕ) = 1 := by
  by_cases ha : a <;> by_cases hb : b <;> simp_all

theorem ind_or (a b : Prop) [Decidable a] [Decidable b] (h : ¬ (a ∧ b)) :
    (if a then 1 else 0 : ℕ) + (if b then 1 else 0) = if a ∨ b then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> simp_all

theorem ind3 (a0 a1 a2 : Prop) [Decidable a0] [Decidable a1] [Decidable a2] (h : ¬ (a0 ∧ a1 ∧ a2)) :
    (if a0 then 1 else 0 : ℕ) + (if a1 then 1 else 0) + (if a2 then 1 else 0) ≤ 2 := by
  by_cases h0 : a0 <;> by_cases h1 : a1 <;> by_cases h2 : a2 <;> simp_all

theorem mem_pair_of_ne_third (A B W : Fin 3) (h : A ≠ B) (hW : third A B ≠ W) : W = A ∨ W = B := by
  revert A B W; unfold third; decide

theorem ind_zero (a : Prop) [Decidable a] (h : ¬ a) : (if a then 1 else 0 : ℕ) = 0 := by simp [h]

theorem charge_frame_bonus {α : Type*} [DecidableEq α] (U : Finset α) (P H : Fin 3 → Finset α)
    (bad spare : Finset α) (s : α → ℕ) (hP : ∀ X, P X ⊆ U) (hH : ∀ X, H X ⊆ U)
    (hpt : ∀ u ∈ U, (∑ X : Fin 3, ((if u ∈ P X then 2 else 0) + (if u ∈ H X then 1 else 0)) : ℕ) +
      (if u ∈ spare then 1 else 0) + s u ≤ 2 + (if u ∈ bad then 1 else 0)) :
    (∑ X : Fin 3, (2 * (P X).card + (H X).card)) + (U.filter (· ∈ spare)).card + ∑ u ∈ U, s u ≤
      2 * U.card + (U.filter (· ∈ bad)).card := by
  classical
  have hcount : ∀ X, 2 * (P X).card + (H X).card =
      ∑ u ∈ U, ((if u ∈ P X then 2 else 0) + (if u ∈ H X then 1 else 0)) := by
    intro X
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
      mul_one, filter_mem_eq_inter, filter_mem_eq_inter, inter_eq_right.2 (hP X), inter_eq_right.2 (hH X)]
    ring
  have h1 : ∑ X : Fin 3, (2 * (P X).card + (H X).card) =
      ∑ u ∈ U, ∑ X : Fin 3, ((if u ∈ P X then 2 else 0) + (if u ∈ H X then 1 else 0)) := by
    rw [sum_comm]; exact sum_congr rfl (fun X _ => hcount X)
  have h2 : (U.filter (· ∈ spare)).card = ∑ u ∈ U, (if u ∈ spare then 1 else 0) := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have h3 : (U.filter (· ∈ bad)).card = ∑ u ∈ U, (if u ∈ bad then 1 else 0) := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [h1, h2, h3, ← sum_add_distrib, ← sum_add_distrib, card_eq_sum_ones, mul_sum, ← sum_add_distrib]
  exact sum_le_sum (fun u hu => by have := hpt u hu; simpa using this)

set_option maxHeartbeats 2000000 in
/-- **Claim (7)** with bonus units (THREERESIDUES l.65–99, 107–116): `Σ K_X + Σ_{u ∈ B} s u ≤ 2S`
for a set `B` of genuine units, none of the compensating shape, each with `load + s ≤ 2`. -/
theorem claim7_bonus (hq0 : 0 ≤ c.q) {o k K cb d : Fin 3 → ℤ} {P Se Ex : Fin 3 → Finset (Fin 3 × ℤ)}
    (hR : ∀ X, c.RowO X (o X) (k X)) (ho0 : ∀ X, 0 ≤ o X) (ho2 : ∀ X, o X ≤ 2)
    (hD : ∀ X, c.RowData X (X + 1) (X + 2) (o X) (k X) (K X) (cb X) (d X) (P X) (Se X) (Ex X))
    (B : Finset (Fin 3 × ℤ)) (s : Fin 3 × ℤ → ℕ)
    (hBv : ∀ u ∈ B, 0 ≤ u.2 ∧ u.2 ≤ c.q ∧ u.2 ∉ c.S (u.1 + 1) ∧ c.q - u.2 ∉ c.S (u.1 + 2))
    (hBc : ∀ u ∈ B, ∀ A A' i, A ≠ A' → 1 ≤ o A → u ≠ c.cu A A' (o A + 3 * i))
    (hBl : ∀ u ∈ B, (∑ X : Fin 3, ((if u ∈ P X then 2 else 0) + (if u ∈ Se X ∪ Ex X then 1 else 0)) : ℕ) +
      s u ≤ 2) :
    K 0 + K 1 + K 2 + ∑ u ∈ B, (s u : ℤ) ≤ 2 * (c.sig 0 + c.sig 1 + c.sig 2) := by
  classical
  -- compensating sets
  have hcomp : ∀ X Y : Fin 3, ∃ comp : Finset (Fin 3 × ℤ), (X ≠ Y → (P X ∩ Se Y).card ≤ comp.card) ∧
      (∀ u ∈ comp, X ≠ Y ∧ 1 ≤ o X ∧ ∃ i, u = c.cu X Y (o X + 3 * i) ∧ 0 ≤ o X + 3 * i ∧
        o X + 3 * i ≤ c.q ∧ o X + 3 * i ∉ c.S Y ∧ c.q - (o X + 3 * i) ∉ c.S X) ∧
      (∀ u ∈ comp, u ∉ P X ∧ u ∉ Se X ∧ u ∉ Ex X ∧ u ∉ P Y ∧ u ∉ Ex Y) ∧
      (comp.Nonempty → (3 : ℤ) ∣ c.q - o X - cb Y) := by
    intro X Y
    by_cases hXY : X = Y
    · exact ⟨∅, fun h => absurd hXY h, by simp, by simp, by simp⟩
    by_cases hoX : o X = 0
    · have hPX : P X = ∅ := by
        by_contra h; have := (hD X).hP (nonempty_iff_ne_empty.2 h); omega
      exact ⟨∅, fun _ => by simp [hPX], by simp, by simp, by simp⟩
    obtain ⟨Z, hXZ, hYZ, h1, h2⟩ := pair_data hD X Y hXY
    obtain ⟨comp, a1, a2, a3, a4⟩ := pair_comp hXY hXZ hYZ h1 h2 (hR X) (hR Y) (by have := ho0 X; omega)
      (ho2 X) (ho0 Y) (ho2 Y)
    exact ⟨comp, fun _ => a1, fun u hu => ⟨hXY, by have := ho0 X; omega, a2 u hu⟩, a3, a4⟩
  choose comp hc1 hc2 hc3 hc4 using hcomp
  set pairs := (univ : Finset (Fin 3 × Fin 3)).filter (fun xy => xy.1 ≠ xy.2)
  set spare := pairs.biUnion (fun xy => comp xy.1 xy.2)
  set bad := pairs.biUnion (fun xy => P xy.1 ∩ Se xy.2)
  set H : Fin 3 → Finset (Fin 3 × ℤ) := fun X => Se X ∪ Ex X
  set U := (univ.biUnion (fun X => P X ∪ H X)) ∪ spare ∪ B
  have hPU : ∀ X, P X ⊆ U := fun X u hu =>
    mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨X, mem_univ _, mem_union_left _ hu⟩))
  have hHU : ∀ X, H X ⊆ U := fun X u hu =>
    mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨X, mem_univ _, mem_union_right _ hu⟩))
  have hsU : spare ⊆ U := fun u hu => mem_union_left _ (mem_union_right _ hu)
  have hBU : B ⊆ U := fun u hu => mem_union_right _ hu
  have hBs : ∀ u ∈ B, u ∉ spare := by
    intro u hu hs
    simp only [spare, mem_biUnion] at hs
    obtain ⟨xy, -, h'⟩ := hs
    obtain ⟨hAB, hoA, i, he, -⟩ := hc2 xy.1 xy.2 u h'
    exact hBc u hu xy.1 xy.2 i hAB hoA he
  have hbU : bad ⊆ U := by
    intro u hu
    simp only [bad, mem_biUnion, mem_inter] at hu
    obtain ⟨xy, -, h1, -⟩ := hu
    exact hPU _ h1
  -- facts on charges
  have hfst : ∀ X u, (u ∈ P X ∨ u ∈ H X) → u.1 ≠ X ∧ (0 ≤ u.2 ∧ u.2 ≤ c.q ∧ u.2 ∉ c.S (u.1 + 1) ∧
      c.q - u.2 ∉ c.S (u.1 + 2)) := by
    intro X u hu
    have hX1 := fin3_ne1 X; have hX2 := fin3_ne2 X
    refine charge_fst hX1.symm hX2.symm (hD X) (hR X) (ho0 X) u ?_
    rcases hu with h | h
    · exact Or.inl h
    · rcases mem_union.1 h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  have hpp : ∀ X Y, X ≠ Y → ∀ u, ¬ (u ∈ P X ∧ u ∈ P Y) := by
    intro X Y hXY u ⟨h1, h2⟩
    exact pp_false (fin3_ne1 X).symm (fin3_ne2 X).symm (fin3_ne1 Y).symm (fin3_ne2 Y).symm hXY
      (hD X) (hD Y) (hR X) (hR Y) u h1 h2
  have hpe : ∀ X Y, X ≠ Y → ∀ u, u ∈ P X → u ∈ H Y → u ∈ bad := by
    intro X Y hXY u h1 h2
    rcases mem_union.1 h2 with h | h
    · exact mem_biUnion.2 ⟨(X, Y), by simp [pairs, hXY], mem_inter.2 ⟨h1, h⟩⟩
    · exact (pe_false (fin3_ne1 X).symm (fin3_ne2 X).symm (fin3_ne1 Y).symm (fin3_ne2 Y).symm hXY
        (hD X) (hD Y) (hR X) (hR Y) u h1 h).elim
  have hdis : ∀ X u, ¬ (u ∈ P X ∧ u ∈ H X) := by
    intro X u ⟨h1, h2⟩
    rcases mem_union.1 h2 with h | h
    · exact disjoint_left.1 (hD X).dPS h1 h
    · exact disjoint_left.1 (hD X).dPE h1 h
  have hthree : ∀ u, ¬ ((u ∈ P 0 ∨ u ∈ H 0) ∧ (u ∈ P 1 ∨ u ∈ H 1) ∧ (u ∈ P 2 ∨ u ∈ H 2)) := by
    intro u ⟨h0, h1, h2⟩
    have a0 := (hfst 0 u h0).1; have a1 := (hfst 1 u h1).1; have a2 := (hfst 2 u h2).1
    revert a0 a1 a2; generalize u.1 = Z; fin_cases Z <;> simp
  have hsp : ∀ u ∈ spare, ∀ X, (u ∈ P X → False) ∧ (u ∈ H X → ∀ Y, Y ≠ X → u ∈ P Y ∨ u ∈ H Y → False) := by
    intro u hu X
    simp only [spare, mem_biUnion] at hu
    obtain ⟨⟨A, B⟩, hAB, hu⟩ := hu
    simp only [pairs, mem_filter, mem_univ, true_and] at hAB
    obtain ⟨-, -, i, rfl, -⟩ := hc2 A B u hu
    obtain ⟨n1, n2, n3, n4, n5⟩ := hc3 A B _ hu
    have hthird : ∀ W, (c.cu A B (o A + 3 * i) ∈ P W ∨ c.cu A B (o A + 3 * i) ∈ H W) → W = A ∨ W = B := by
      intro W hW
      exact mem_pair_of_ne_third A B W hAB (hfst W _ hW).1
    constructor
    · intro h
      rcases hthird X (Or.inl h) with rfl | rfl
      · exact n1 h
      · exact n4 h
    · intro h Y hYX hY
      rcases hthird X (Or.inr h) with rfl | rfl
      · rcases mem_union.1 h with h' | h'
        · exact n2 h'
        · exact n3 h'
      · rcases hthird Y hY with rfl | rfl
        · rcases hY with h' | h'
          · exact n1 h'
          · rcases mem_union.1 h' with h'' | h''
            · exact n2 h''
            · exact n3 h''
        · exact hYX rfl
  -- the pointwise bound
  set s' : Fin 3 × ℤ → ℕ := fun u => if u ∈ B then s u else 0
  have hpt0 : ∀ u ∈ U, (∑ X : Fin 3, ((if u ∈ P X then 2 else 0) + (if u ∈ H X then 1 else 0)) : ℕ) +
      (if u ∈ spare then 1 else 0) ≤ 2 + (if u ∈ bad then 1 else 0) := by
    intro u _
    rw [Fin.sum_univ_three, ite_two, ite_two, ite_two]
    have hh : ∀ X Y, X ≠ Y → u ∈ spare → ¬ (u ∈ H X ∧ u ∈ H Y) := fun X Y hXY hs ⟨h1, h2⟩ =>
      (hsp u hs X).2 h1 Y hXY.symm (Or.inr h2)
    have two : ((if u ∈ P 0 then 1 else 0) + (if u ∈ H 0 then 1 else 0)) +
        ((if u ∈ P 1 then 1 else 0) + (if u ∈ H 1 then 1 else 0)) +
        ((if u ∈ P 2 then 1 else 0) + (if u ∈ H 2 then 1 else 0)) ≤ 2 := by
      rw [ind_or _ _ (hdis 0 u), ind_or _ _ (hdis 1 u), ind_or _ _ (hdis 2 u)]
      exact ind3 _ _ _ (hthree u)
    have sp : (if u ∈ spare then 1 else 0) = 0 ∨
        2 * ((if u ∈ P 0 then 1 else 0) + (if u ∈ P 1 then 1 else 0) + (if u ∈ P 2 then 1 else 0)) +
          ((if u ∈ H 0 then 1 else 0) + (if u ∈ H 1 then 1 else 0) + (if u ∈ H 2 then 1 else 0)) ≤ 1 := by
      by_cases hs : u ∈ spare
      · right
        rw [ind_zero _ (fun h => (hsp u hs 0).1 h), ind_zero _ (fun h => (hsp u hs 1).1 h),
          ind_zero _ (fun h => (hsp u hs 2).1 h)]
        have e01 := ind_pair _ _ (hh 0 1 (by decide) hs)
        have e02 := ind_pair _ _ (hh 0 2 (by decide) hs)
        have e12 := ind_pair _ _ (hh 1 2 (by decide) hs)
        have := ind_le (u ∈ H 0); omega
      · left; exact ind_zero _ hs
    exact pt_arith _ _ _ _ _ _ _ _ (ind_le _) (ind_le _) (ind_le _) (ind_le _) (ind_le _) (ind_le _)
      (ind_le _) (ind_le _) (ind_pair _ _ (hdis 0 u)) (ind_pair _ _ (hdis 1 u)) (ind_pair _ _ (hdis 2 u))
      two (ind_pair _ _ (hpp 0 1 (by decide) u)) (ind_pair _ _ (hpp 0 2 (by decide) u))
      (ind_pair _ _ (hpp 1 2 (by decide) u)) (ind_imp _ _ _ (hpe 0 1 (by decide) u))
      (ind_imp _ _ _ (hpe 0 2 (by decide) u)) (ind_imp _ _ _ (hpe 1 0 (by decide) u))
      (ind_imp _ _ _ (hpe 1 2 (by decide) u)) (ind_imp _ _ _ (hpe 2 0 (by decide) u))
      (ind_imp _ _ _ (hpe 2 1 (by decide) u)) sp
  have hpt : ∀ u ∈ U, (∑ X : Fin 3, ((if u ∈ P X then 2 else 0) + (if u ∈ H X then 1 else 0)) : ℕ) +
      (if u ∈ spare then 1 else 0) + s' u ≤ 2 + (if u ∈ bad then 1 else 0) := by
    intro u hu
    by_cases hB : u ∈ B
    · have h1 := hBl u hB
      simp only [s', if_pos hB, if_neg (hBs u hB), add_zero]
      exact h1.trans (Nat.le_add_right _ _)
    · simp only [s', if_neg hB, add_zero]; exact hpt0 u hu
  have F := charge_frame_bonus U P H bad spare s' hPU hHU hpt
  rw [filter_mem_eq_inter, inter_eq_right.2 hsU, filter_mem_eq_inter, inter_eq_right.2 hbU,
    Fin.sum_univ_three] at F
  have hsB : ∑ u ∈ U, s' u = ∑ u ∈ B, s u := by
    simp only [s']; rw [sum_ite_mem, inter_eq_right.2 hBU]
  have hHc : ∀ X, (H X).card = (Se X).card + (Ex X).card := fun X => card_union_of_disjoint (hD X).dSE
  have hb1 : bad.card ≤ ∑ xy ∈ pairs, (P xy.1 ∩ Se xy.2).card := card_biUnion_le
  have hb2 : ∑ xy ∈ pairs, (P xy.1 ∩ Se xy.2).card ≤ ∑ xy ∈ pairs, (comp xy.1 xy.2).card :=
    sum_le_sum (fun xy hxy => hc1 xy.1 xy.2 (by simpa [pairs] using hxy))
  have hdisj : (pairs : Set (Fin 3 × Fin 3)).PairwiseDisjoint (fun xy => comp xy.1 xy.2) := by
    intro xy hxy xy' hxy' hne
    rw [Function.onFun, disjoint_left]
    intro u h1 h2
    obtain ⟨hAB, hoA, i, rfl, -⟩ := hc2 xy.1 xy.2 u h1
    obtain ⟨hAB', hoA', i', he, -⟩ := hc2 xy'.1 xy'.2 _ h2
    by_cases hA : xy.1 = xy'.1
    · have := (cu_inj xy.1 xy.2 xy'.2 hAB (by rw [hA]; exact hAB') _ _ (by have h' := he; rw [← hA] at h'; exact h')).1
      exact hne (Prod.ext hA this)
    · obtain ⟨h3, h4, h5⟩ := cu_other xy.1 xy.2 xy'.1 xy'.2 hAB hAB' hA _ _ he
      obtain ⟨m1, hm1⟩ := hc4 xy.1 xy.2 ⟨_, h1⟩
      obtain ⟨m2, hm2⟩ := hc4 xy'.1 xy'.2 ⟨_, h2⟩
      rw [h3] at hoA' hm2 h5; rw [h4] at hm2
      have e1 := (hD xy.2).hcb.1 hoA'
      have e2 := (hD xy.1).hcb.1 hoA
      have := ho2 xy.2
      omega
  have hs1 : spare.card = ∑ xy ∈ pairs, (comp xy.1 xy.2).card := card_biUnion hdisj
  have hUS : (U.card : ℤ) ≤ c.sig 0 + c.sig 1 + c.sig 2 := by
    apply card_units_le hq0 U
    intro u hu
    rcases mem_union.1 hu with h | h
    swap
    · exact hBv u h
    rcases mem_union.1 h with h | h
    · obtain ⟨X, -, hX⟩ := mem_biUnion.1 h
      rcases mem_union.1 hX with h' | h'
      · exact (hfst X u (Or.inl h')).2
      · exact (hfst X u (Or.inr h')).2
    · simp only [spare, mem_biUnion] at h
      obtain ⟨xy, -, h'⟩ := h
      obtain ⟨hAB, -, i, rfl, h0, hq, hY, hX⟩ := hc2 xy.1 xy.2 u h'
      exact cu_valid xy.1 xy.2 hAB _ h0 hq hY hX
  have d0 := (hD 0).demand; have d1 := (hD 1).demand; have d2 := (hD 2).demand
  have := hHc 0; have := hHc 1; have := hHc 2
  rw [hsB] at F
  have F' : (((2 * (P 0).card + (H 0).card) + (2 * (P 1).card + (H 1).card) +
      (2 * (P 2).card + (H 2).card) + spare.card + ∑ u ∈ B, s u : ℕ) : ℤ) ≤ ((2 * U.card + bad.card : ℕ) : ℤ) := by
    exact_mod_cast F
  have hbs : (bad.card : ℤ) ≤ spare.card := by rw [hs1]; exact_mod_cast hb1.trans hb2
  push_cast at F'
  simp only [hHc] at F'
  push_cast at F'
  linarith

/-- **Claim (7)** (THREERESIDUES l.65–99) with all three rows: `Σ K_X ≤ 2S`. -/
theorem claim7 (hq0 : 0 ≤ c.q) {o k K cb d : Fin 3 → ℤ} {P Se Ex : Fin 3 → Finset (Fin 3 × ℤ)}
    (hR : ∀ X, c.RowO X (o X) (k X)) (ho0 : ∀ X, 0 ≤ o X) (ho2 : ∀ X, o X ≤ 2)
    (hD : ∀ X, c.RowData X (X + 1) (X + 2) (o X) (k X) (K X) (cb X) (d X) (P X) (Se X) (Ex X)) :
    K 0 + K 1 + K 2 ≤ 2 * (c.sig 0 + c.sig 1 + c.sig 2) := by
  have := claim7_bonus hq0 hR ho0 ho2 hD ∅ (fun _ => 0) (by simp) (by simp) (by simp)
  simpa using this

end LiftCfg

end BridgePlan.HalfA

-- ===== AllActive =====

/-!
# THREERESIDUES, all three sides active (l.101–116)

`h` = number of nonzero residues. (7) with (3′) and (4) gives `2h + 2C + 4b + 2d₀ + e ≤ 3`; `h = 0` is
part 1; for `h = 1` all losses vanish and the surplus `2S − ΣK ≤ 1` is examined with bonus units.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- The units of `σ_Z` are exactly `σ_Z` many. -/
theorem units_count_eq (hq : 0 ≤ c.q) (Z : Fin 3) :
    (((Icc 0 c.q).filter (fun t => t ∉ c.S (Z + 1) ∧ c.q - t ∉ c.S (Z + 2))).card : ℤ) = c.sig Z := by
  classical
  have hqp : c.qp = c.q + 1 := by unfold qp; omega
  set T := (Icc 0 c.q).filter (fun t => t ∉ c.S (Z + 1) ∧ c.q - t ∉ c.S (Z + 2))
  set A := c.Sl (Z + 1)
  set B := (c.Sl (Z + 2)).image (fun x => c.q - x)
  have hB : B.card = (c.Sl (Z + 2)).card := card_image_of_injective _ (fun a b h => by simpa using h)
  have hU : A ∪ B ∪ T = Icc 0 c.q := by
    ext t
    simp only [A, B, T, Sl, mem_union, mem_filter, mem_image, mem_Icc]
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨x, ⟨h1, h2⟩, rfl⟩) | ⟨h, -⟩)
      · exact ⟨(c.sub _ t h1).1, h2⟩
      · have := (c.sub _ x h1).1; constructor <;> omega
      · exact h
    · intro ht
      by_cases h1 : t ∈ c.S (Z + 1)
      · exact Or.inl (Or.inl ⟨h1, ht.2⟩)
      · by_cases h2 : c.q - t ∈ c.S (Z + 2)
        · exact Or.inl (Or.inr ⟨c.q - t, ⟨h2, by omega⟩, by ring⟩)
        · exact Or.inr ⟨ht, h1, h2⟩
  have d1 : Disjoint A B := by
    rw [disjoint_left]; intro t ht ht'
    simp only [A, B, Sl, mem_filter, mem_image] at ht ht'
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := ht'
    exact c.avoid' Z (c.zero_mem Z) ht.1 hx (by rw [show 0 + (c.q - x) + x - c.q = 0 by ring]; simp)
  have d2 : Disjoint (A ∪ B) T := by
    rw [disjoint_left]; intro t ht htT
    simp only [T, mem_filter] at htT
    simp only [A, B, Sl, mem_union, mem_filter, mem_image] at ht
    rcases ht with ⟨h, _⟩ | ⟨x, ⟨hx, _⟩, hxt⟩
    · exact htT.2.1 h
    · exact htT.2.2 (by rw [← hxt, show c.q - (c.q - x) = x by ring]; exact hx)
  have := congrArg card hU
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hB, Int.card_Icc] at this
  have : ((A.card + (c.Sl (Z + 2)).card + T.card : ℕ) : ℤ) = ((c.q + 1 - 0).toNat : ℤ) := by
    exact_mod_cast this
  rw [Int.toNat_of_nonneg (by omega)] at this
  have hA : A.card = (c.Sl (Z + 1)).card := rfl
  unfold sig; rw [hqp]; push_cast at this; omega

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

theorem all_arith (u0 u1 u2 k0 k1 k2 o0 o1 o2 K0 K1 K2 C0 C1 C2 b0 b1 b2 d0 d1 d2 e0 e1 e2 s0 s1 s2 : ℤ)
    (hC : 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2) (hb : 0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2) (hd : 0 ≤ d0 ∧ 0 ≤ d1 ∧ 0 ≤ d2)
    (he : 0 ≤ e0 ∧ 0 ≤ e1 ∧ 0 ≤ e2)
    (hK0 : (o0 = 0 ∧ K0 = k0 - 1) ∨ (1 ≤ o0 ∧ o0 ≤ 2 ∧ K0 = k0 + 1 - o0))
    (hK1 : (o1 = 0 ∧ K1 = k1 - 1) ∨ (1 ≤ o1 ∧ o1 ≤ 2 ∧ K1 = k1 + 1 - o1))
    (hK2 : (o2 = 0 ∧ K2 = k2 - 1) ∨ (1 ≤ o2 ∧ o2 ≤ 2 ∧ K2 = k2 + 1 - o2))
    (t0 : u0 + 1 - C1 - C2 ≤ k0) (t1 : u1 + 1 - C2 - C0 ≤ k1) (t2 : u2 + 1 - C0 - C1 ≤ k2)
    (h7 : K0 + K1 + K2 ≤ 2 * (s0 + s1 + s2))
    (T : -(u0 + u1 + u2) + 4 * ((C0 + b0) + (C1 + b1) + (C2 + b2)) + 2 * ((s0 + d0) + (s1 + d1) + (s2 + d2))
      + (e0 + e1 + e2) + (o0 + o1 + o2) = 3)
    (hnz : 1 ≤ o0) (hz1 : o1 = 0) (hz2 : o2 = 0) :
    C0 = 0 ∧ C1 = 0 ∧ C2 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ e0 + e1 + e2 ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := hC; obtain ⟨h4, h5, h6⟩ := hb; obtain ⟨h7', h8, h9⟩ := hd; obtain ⟨h10, h11, h12⟩ := he
  rcases hK0 with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;> rcases hK1 with ⟨b1', b2'⟩ | ⟨b1', b2', b3'⟩ <;>
    rcases hK2 with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ <;> omega

theorem two_nz (u0 u1 u2 k0 k1 k2 o0 o1 o2 K0 K1 K2 C0 C1 C2 b0 b1 b2 d0 d1 d2 e0 e1 e2 s0 s1 s2 : ℤ)
    (hC : 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2) (hb : 0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2) (hd : 0 ≤ d0 ∧ 0 ≤ d1 ∧ 0 ≤ d2)
    (he : 0 ≤ e0 ∧ 0 ≤ e1 ∧ 0 ≤ e2)
    (hK0 : (o0 = 0 ∧ K0 = k0 - 1) ∨ (1 ≤ o0 ∧ o0 ≤ 2 ∧ K0 = k0 + 1 - o0))
    (hK1 : (o1 = 0 ∧ K1 = k1 - 1) ∨ (1 ≤ o1 ∧ o1 ≤ 2 ∧ K1 = k1 + 1 - o1))
    (hK2 : (o2 = 0 ∧ K2 = k2 - 1) ∨ (1 ≤ o2 ∧ o2 ≤ 2 ∧ K2 = k2 + 1 - o2))
    (t0 : u0 + 1 - C1 - C2 ≤ k0) (t1 : u1 + 1 - C2 - C0 ≤ k1) (t2 : u2 + 1 - C0 - C1 ≤ k2)
    (h7 : K0 + K1 + K2 ≤ 2 * (s0 + s1 + s2))
    (T : -(u0 + u1 + u2) + 4 * ((C0 + b0) + (C1 + b1) + (C2 + b2)) + 2 * ((s0 + d0) + (s1 + d1) + (s2 + d2))
      + (e0 + e1 + e2) + (o0 + o1 + o2) = 3)
    (h2 : (1 ≤ o0 ∧ 1 ≤ o1) ∨ (1 ≤ o0 ∧ 1 ≤ o2) ∨ (1 ≤ o1 ∧ 1 ≤ o2)) : False := by
  obtain ⟨h1, h2', h3⟩ := hC; obtain ⟨h4, h5, h6⟩ := hb; obtain ⟨h7', h8, h9⟩ := hd; obtain ⟨h10, h11, h12⟩ := he
  rcases hK0 with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;> rcases hK1 with ⟨b1', b2'⟩ | ⟨b1', b2', b3'⟩ <;>
    rcases hK2 with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ <;> omega

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- The facts of the case `h = 1` (l.105–107): `e = 0`, all `u ≥ 2`, `k ≥ u + 1`,
`σ_Y + σ_Z = U − 2u_X + 1 − a`, `2S = U + 3 − a`. -/
theorem h1_facts (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q) (X : Fin 3)
    {k : Fin 3 → ℤ} (hR : ∀ W, c.RowO W (c.oo 3 W) (k W))
    (hC : ∀ W, ((c.Cm N 3 W).card : ℤ) = 0) (hb : ∀ W, c.bb N 3 W = 0) (hd : ∀ W, c.dd N W = 0)
    (he : c.ee 0 + c.ee 1 + c.ee 2 ≤ 1) (hY : c.oo 3 (X + 1) = 0) (hZ : c.oo 3 (X + 2) = 0) :
    (∀ W, c.ee W = 0) ∧ (∀ W, 2 ≤ c.uu 3 W) ∧ (∀ W, c.uu 3 W + 1 ≤ k W) ∧
      c.sig (X + 1) + c.sig (X + 2) = c.uu 3 0 + c.uu 3 1 + c.uu 3 2 - 2 * c.uu 3 X + 1 - c.oo 3 X ∧
      2 * (c.sig 0 + c.sig 1 + c.sig 2) = c.uu 3 0 + c.uu 3 1 + c.uu 3 2 + 3 - c.oo 3 X := by
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨hmax, hev⟩ := allmax hS 0 1 2 d01 d02 d12
  have e0 := hS.e_nonneg 0; have e1 := hS.e_nonneg 1; have e2 := hS.e_nonneg 2
  have hE : c.ee 0 + c.ee 1 + c.ee 2 = 0 := by omega
  have hee : ∀ W, c.ee W = 0 := by intro W; fin_cases W <;> simp <;> omega
  have hu2 : ∀ W, 2 ≤ c.uu 3 W := by
    intro W; rcases hmax with h | ⟨h0, h1, h2⟩
    · omega
    · fin_cases W <;> simp <;> assumption
  have hk : ∀ W, c.uu 3 W + 1 ≤ k W := by
    intro W
    obtain ⟨hn, ht⟩ := tip_boundO hN W (W + 1) (W + 2) (fin3_ne1 W).symm (fin3_ne2 W).symm (fin3_ne12 W)
      (hR W) (D_res hq W)
    rw [hC, hC] at ht
    omega
  have ha : c.aa = 0 := by unfold aa; omega
  have B := bform hN hdiv X (X + 1) (X + 2) (fin3_ne1 X).symm (fin3_ne2 X).symm (fin3_ne12 X)
  have T := budget_sum (by norm_num : (0 : ℤ) < 3) hN hdiv
  have hz : ∀ W, c.zz N 3 W = 0 := fun W => by rw [zz_eq hN hdiv hS W, hC, hb]; ring
  unfold gg at B T
  rw [ha, hz, hz, hz, hd, hd, hee X] at B
  simp only [hz, hd, hee] at T
  rw [ha] at T
  have hsu := sum3 (c.uu 3) X (X + 1) (X + 2) (fin3_ne1 X).symm (fin3_ne2 X).symm (fin3_ne12 X)
  have hso := sum3 (c.oo 3) X (X + 1) (X + 2) (fin3_ne1 X).symm (fin3_ne2 X).symm (fin3_ne12 X)
  rw [hY, hZ] at hso
  refine ⟨hee, hu2, hk, by linarith, by linarith⟩

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem sum3N (f : Fin 3 → ℕ) (X : Fin 3) : ∑ W : Fin 3, f W = f X + f (X + 1) + f (X + 2) := by
  rw [Fin.sum_univ_three]; fin_cases X <;> simp <;> ring

theorem row_of_rowO0 (W : Fin 3) {k : ℤ} (hR : c.RowO W 0 k) (hk : 1 ≤ k) : c.Row W k :=
  ⟨hk, by have := hR.le_q; omega, by simpa using hR.mem, fun i h0 h1 => by simpa using hR.min i h0 h1⟩

/-- The units of `σ_X` as canonical units. -/
def unitsOf (c : LiftCfg p) (X : Fin 3) : Finset (Fin 3 × ℤ) :=
  (({X} : Finset (Fin 3)) ×ˢ Icc 0 c.q).filter (fun u => u.2 ∉ c.S (u.1 + 1) ∧ c.q - u.2 ∉ c.S (u.1 + 2))

theorem unitsOf_card (hq : 0 ≤ c.q) (X : Fin 3) : ((c.unitsOf X).card : ℤ) = c.sig X := by
  classical
  rw [← units_count_eq hq X]
  have : c.unitsOf X = ((Icc 0 c.q).filter (fun t => t ∉ c.S (X + 1) ∧ c.q - t ∉ c.S (X + 2))).image
      (fun t => (X, t)) := by
    ext u
    simp only [unitsOf, mem_filter, mem_product, mem_singleton, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨u.2, ⟨h2, by rw [← h1]; exact h3⟩, Prod.ext h1.symm rfl⟩
    · rintro ⟨t, ⟨h2, h3⟩, rfl⟩; exact ⟨⟨rfl, h2⟩, h3⟩
  rw [this, card_image_of_injective _ (fun a b h => by simpa using h)]

theorem unitsOf_mem {X : Fin 3} {u : Fin 3 × ℤ} (hu : u ∈ c.unitsOf X) :
    u.1 = X ∧ 0 ≤ u.2 ∧ u.2 ≤ c.q ∧ u.2 ∉ c.S (u.1 + 1) ∧ c.q - u.2 ∉ c.S (u.1 + 2) := by
  simp only [unitsOf, mem_filter, mem_product, mem_singleton, mem_Icc] at hu
  exact ⟨hu.1.1, hu.1.2.1, hu.1.2.2, hu.2⟩

/-- **THREERESIDUES l.109**: `h = 1` and `3 ∤ q` is impossible. -/
theorem h1_nondiv (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q) (X : Fin 3)
    {k K cb d : Fin 3 → ℤ} {P Se Ex : Fin 3 → Finset (Fin 3 × ℤ)}
    (hR : ∀ W, c.RowO W (c.oo 3 W) (k W))
    (hD : ∀ W, c.RowData W (W + 1) (W + 2) (c.oo 3 W) (k W) (K W) (cb W) (d W) (P W) (Se W) (Ex W))
    (hC : ∀ W, ((c.Cm N 3 W).card : ℤ) = 0) (hb : ∀ W, c.bb N 3 W = 0) (hd : ∀ W, c.dd N W = 0)
    (he : c.ee 0 + c.ee 1 + c.ee 2 ≤ 1) (hoX : 1 ≤ c.oo 3 X) (hY : c.oo 3 (X + 1) = 0)
    (hZ : c.oo 3 (X + 2) = 0) (h3q : ¬ (3 : ℤ) ∣ c.q) : False := by
  classical
  obtain ⟨hee, hu2, hk, hsYZ, h2S⟩ := h1_facts hN hdiv hS hq X hR hC hb hd he hY hZ
  set Y := X + 1 with hYdef
  set Z := X + 2 with hZdef
  have hXY : X ≠ Y := (fin3_ne1 X).symm
  have hXZ : X ≠ Z := (fin3_ne2 X).symm
  have hYZ : Y ≠ Z := fin3_ne12 X
  have hq0 := hq.le
  have ho0 : ∀ W, 0 ≤ c.oo 3 W := fun W => oo_nonneg (by norm_num) W
  have ho2 : ∀ W, c.oo 3 W ≤ 2 := fun W => by have := oo_lt (c := c) W; omega
  -- rows `Y, Z` of residue zero
  have hRY : c.Row Y (k Y) := row_of_rowO0 Y (by rw [← hY]; exact hR Y) (by have := hk Y; have := hu2 Y; omega)
  have hRZ : c.Row Z (k Z) := row_of_rowO0 Z (by rw [← hZ]; exact hR Z) (by have := hk Z; have := hu2 Z; omega)
  have s1 := sig_pair_nondiv hq0 h3q Y Z X hYZ hXY.symm hXZ.symm hRY hRZ
  have s2 := sig_chg hq0 Y X Z hXY.symm hYZ hXZ hRY
  have s3 := sig_chg hq0 Z X Y hXZ.symm hYZ.symm hXY hRZ
  have r1 := row_split Y X Z hXY.symm hYZ hXZ hRY
  have r2 := row_split Z X Y hXZ.symm hYZ.symm hXY hRZ
  have hsum := sum3 c.sig X Y Z hXY hXZ hYZ
  have husum := sum3 (c.uu 3) X Y Z hXY hXZ hYZ
  -- the bonus units: all units of `σ_X`, each at most half charged
  have hPY : P Y = ∅ := by
    by_contra h; have := (hD Y).hP (nonempty_iff_ne_empty.2 h); rw [hY] at this; omega
  have hPZ : P Z = ∅ := by
    by_contra h; have := (hD Z).hP (nonempty_iff_ne_empty.2 h); rw [hZ] at this; omega
  have hEY : Ex Y = ∅ := by
    by_contra h; have := (hD Y).hEx (nonempty_iff_ne_empty.2 h); rw [hY] at this; omega
  have hEZ : Ex Z = ∅ := by
    by_contra h; have := (hD Z).hEx (nonempty_iff_ne_empty.2 h); rw [hZ] at this; omega
  have hcbY : cb Y = 3 := (hD Y).hcb.2 hY
  have hcbZ : cb Z = 3 := (hD Z).hcb.2 hZ
  have hXch : ∀ u, u.1 = X → u ∉ P X ∧ u ∉ Se X ∪ Ex X := by
    intro u hu
    have hX1 := fin3_ne1 X; have hX2 := fin3_ne2 X
    refine ⟨fun h => (charge_fst hX1.symm hX2.symm (hD X) (hR X) (ho0 X) u (Or.inl h)).1 hu, fun h => ?_⟩
    rcases mem_union.1 h with h' | h'
    · exact (charge_fst hX1.symm hX2.symm (hD X) (hR X) (ho0 X) u (Or.inr (Or.inl h'))).1 hu
    · exact (charge_fst hX1.symm hX2.symm (hD X) (hR X) (ho0 X) u (Or.inr (Or.inr h'))).1 hu
  have hYZ' : ∀ u, ¬ (u ∈ Se Y ∧ u ∈ Se Z) := by
    intro u ⟨h1, h2⟩
    obtain ⟨W1, j1, hW1, -, -, rfl, -⟩ := (hD Y).se u h1
    obtain ⟨W2, j2, hW2, -, -, he, -⟩ := (hD Z).se _ h2
    obtain ⟨-, -, hq'⟩ := cu_other Y W1 Z W2 (ne_of_or (fin3_ne1 Y).symm (fin3_ne2 Y).symm hW1)
      (ne_of_or (fin3_ne1 Z).symm (fin3_ne2 Z).symm hW2) hYZ _ _ he
    rw [hcbY, hcbZ] at hq'
    exact h3q ⟨j1 + j2 + 2, by omega⟩
  have B7 := claim7_bonus hq0 hR ho0 ho2 hD (c.unitsOf X) (fun _ => 1)
    (fun u hu => (unitsOf_mem hu).2)
    (fun u hu A A' i hAA hoA he => by
      have hA : A = X := by
        by_contra hA
        have : A = Y ∨ A = Z := by
          have := mem_pair_of_ne_third X Y A hXY (by
            show third X Y ≠ A
            have : third X Y = Z := by simp only [third, hYdef, hZdef]; fin_cases X <;> decide
            rw [this]; intro h; rw [← h] at hoA; rw [hZ] at hoA; omega)
          rcases this with h | h
          · exact absurd h hA
          · exact Or.inl h
        rcases this with h | h
        · rw [h, hY] at hoA; omega
        · rw [h, hZ] at hoA; omega
      subst hA
      have h1 := (unitsOf_mem hu).1
      rw [he] at h1
      exact (third_spec A A' hAA).1 h1)
    (fun u hu => by
      have h1 := (unitsOf_mem hu).1
      obtain ⟨n1, n2⟩ := hXch u h1
      rw [sum3N _ X, if_neg n1, if_neg n2, hPY, hPZ, hEY, hEZ]
      simp only [notMem_empty, if_false, union_empty, zero_add]
      have := hYZ' u
      by_cases a1 : u ∈ Se Y <;> by_cases a2 : u ∈ Se Z <;> simp_all)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_one, mul_one] at B7
  rw [unitsOf_card hq0 X] at B7
  have hKX := (hD X).hK.1 hoX
  have hKY := (hD Y).hK.2 hY
  have hKZ := (hD Z).hK.2 hZ
  have hKsum := sum3 K X Y Z hXY hXZ hYZ
  have kX := hk X; have kY := hk Y; have kZ := hk Z
  have uX := hu2 X; have uY := hu2 Y; have uZ := hu2 Z
  have ha2 := ho2 X
  linarith

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem cu_snd (R P : Fin 3) (t : ℤ) : (c.cu R P t).2 = t ∨ (c.cu R P t).2 = c.q - t := by
  unfold cu; split_ifs <;> simp

theorem unitsOf_of_cu (R P : Fin 3) (h : R ≠ P) (t : ℤ) (h0 : 0 ≤ t) (hq : t ≤ c.q) (hP : t ∉ c.S P)
    (hR : c.q - t ∉ c.S R) : c.cu R P t ∈ c.unitsOf (third R P) := by
  obtain ⟨a1, a2, a3, a4⟩ := cu_valid (c := c) R P h t h0 hq hP hR
  simp only [unitsOf, mem_filter, mem_product, mem_singleton, mem_Icc]
  exact ⟨⟨rfl, a1, a2⟩, a3, a4⟩

set_option maxHeartbeats 2000000 in
/-- **THREERESIDUES l.111–116**: `h = 1` and `3 ∣ q` is impossible. -/
theorem h1_div (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q) (X : Fin 3)
    {k K cb d : Fin 3 → ℤ} {P Se Ex : Fin 3 → Finset (Fin 3 × ℤ)}
    (hR : ∀ W, c.RowO W (c.oo 3 W) (k W))
    (hD : ∀ W, c.RowData W (W + 1) (W + 2) (c.oo 3 W) (k W) (K W) (cb W) (d W) (P W) (Se W) (Ex W))
    (hC : ∀ W, ((c.Cm N 3 W).card : ℤ) = 0) (hb : ∀ W, c.bb N 3 W = 0) (hd : ∀ W, c.dd N W = 0)
    (he : c.ee 0 + c.ee 1 + c.ee 2 ≤ 1) (hoX : 1 ≤ c.oo 3 X) (hY : c.oo 3 (X + 1) = 0)
    (hZ : c.oo 3 (X + 2) = 0) (h3q : (3 : ℤ) ∣ c.q) : False := by
  classical
  obtain ⟨hee, hu2, hk, hsYZ, h2S⟩ := h1_facts hN hdiv hS hq X hR hC hb hd he hY hZ
  set Y := X + 1 with hYdef
  set Z := X + 2 with hZdef
  set a := c.oo 3 X with hadef
  have hXY : X ≠ Y := (fin3_ne1 X).symm
  have hXZ : X ≠ Z := (fin3_ne2 X).symm
  have hYZ : Y ≠ Z := fin3_ne12 X
  have hq0 := hq.le
  have ho0 : ∀ W, 0 ≤ c.oo 3 W := fun W => oo_nonneg (by norm_num) W
  have ho2 : ∀ W, c.oo 3 W ≤ 2 := fun W => by have := oo_lt (c := c) W; omega
  have ha2 := ho2 X
  obtain ⟨Δ, hΔ⟩ := h3q
  have hthXY : third X Y = Z := by simp only [third, hYdef, hZdef]; fin_cases X <;> decide
  have hthYX : third Y X = Z := by simp only [third, hYdef, hZdef]; fin_cases X <;> decide
  have hthXZ : third X Z = Y := by simp only [third, hYdef, hZdef]; fin_cases X <;> decide
  have hthZX : third Z X = Y := by simp only [third, hYdef, hZdef]; fin_cases X <;> decide
  have hthYZ : third Y Z = X := by simp only [third, hYdef, hZdef]; fin_cases X <;> decide
  have hthZY : third Z Y = X := by simp only [third, hYdef, hZdef]; fin_cases X <;> decide
  have hPY : P Y = ∅ := by
    by_contra h; have := (hD Y).hP (nonempty_iff_ne_empty.2 h); rw [hY] at this; omega
  have hPZ : P Z = ∅ := by
    by_contra h; have := (hD Z).hP (nonempty_iff_ne_empty.2 h); rw [hZ] at this; omega
  have hEY : Ex Y = ∅ := by
    by_contra h; have := (hD Y).hEx (nonempty_iff_ne_empty.2 h); rw [hY] at this; omega
  have hEZ : Ex Z = ∅ := by
    by_contra h; have := (hD Z).hEx (nonempty_iff_ne_empty.2 h); rw [hZ] at this; omega
  have hcbY : cb Y = 3 := (hD Y).hcb.2 hY
  have hcbZ : cb Z = 3 := (hD Z).hcb.2 hZ
  have hcbX : cb X = 2 * a := (hD X).hcb.1 hoX
  have hfst : ∀ W u, (u ∈ P W ∨ u ∈ Se W ∨ u ∈ Ex W) → u.1 ≠ W := fun W u h =>
    (charge_fst (fin3_ne1 W).symm (fin3_ne2 W).symm (hD W) (hR W) (ho0 W) u h).1
  -- residues of the charges
  have hXres : ∀ u, (u ∈ P X ∨ u ∈ Se X ∨ u ∈ Ex X) → ¬ (3 : ℤ) ∣ u.2 := by
    intro u hu h3
    rcases hu with h | h | h
    · obtain ⟨W, i, -, -, -, rfl, -⟩ := (hD X).pr u h
      rcases cu_snd (c := c) X W (a + 3 * i) with e | e <;> rw [e] at h3 <;> obtain ⟨m, hm⟩ := h3 <;> omega
    · obtain ⟨W, j, -, -, -, rfl, -⟩ := (hD X).se u h
      rw [hcbX] at *
      rcases cu_snd (c := c) X W (2 * a + 3 * j) with e | e <;> rw [e] at h3 <;> obtain ⟨m, hm⟩ := h3 <;> omega
    · obtain ⟨W, -, -, -, rfl, -⟩ := (hD X).ex u h
      rcases cu_snd (c := c) X W (a + 3 * (K X / 2)) with e | e <;> rw [e] at h3 <;> obtain ⟨m, hm⟩ := h3 <;>
        omega
  have hYres : ∀ W, (W = Y ∨ W = Z) → ∀ u ∈ Se W, (3 : ℤ) ∣ u.2 := by
    intro W hW u hu
    obtain ⟨W', j, -, -, -, rfl, -⟩ := (hD W).se u hu
    have hcb : cb W = 3 := by rcases hW with rfl | rfl <;> assumption
    rw [hcb]
    rcases cu_snd (c := c) W W' (3 + 3 * j) with e | e <;> rw [e]
    · exact ⟨1 + j, by ring⟩
    · exact ⟨Δ - 1 - j, by omega⟩
  -- the bonus sets
  set B1 := (c.unitsOf X).filter (fun u => ¬ (3 : ℤ) ∣ u.2)
  set B2 := (c.unitsOf Y ∪ c.unitsOf Z).filter (fun u => (3 : ℤ) ∣ u.2)
  have hdB : Disjoint B1 B2 := by
    rw [disjoint_left]; intro u h1 h2
    simp only [B1, B2, mem_filter] at h1 h2
    exact h1.2 h2.2
  have hB1X : ∀ u ∈ B1, u.1 = X := fun u hu => (unitsOf_mem (mem_filter.1 hu).1).1
  have hB2X : ∀ u ∈ B2, u.1 = Y ∨ u.1 = Z := by
    intro u hu
    rcases mem_union.1 (mem_filter.1 hu).1 with h | h
    · exact Or.inl (unitsOf_mem h).1
    · exact Or.inr (unitsOf_mem h).1
  have B7 := claim7_bonus hq0 hR ho0 ho2 hD (B1 ∪ B2) (fun u => if u.1 = X then 2 else 1)
    (fun u hu => by
      rcases mem_union.1 hu with h | h
      · exact (unitsOf_mem (mem_filter.1 h).1).2
      · rcases mem_union.1 (mem_filter.1 h).1 with h' | h'
        · exact (unitsOf_mem h').2
        · exact (unitsOf_mem h').2)
    (fun u hu A A' i hAA hoA he => by
      have hA : A = X := by
        by_contra hA
        have : A = Y ∨ A = Z := by fin_cases X <;> fin_cases A <;> simp_all [hYdef, hZdef]
        rcases this with h | h
        · rw [h, hY] at hoA; omega
        · rw [h, hZ] at hoA; omega
      rw [hA] at he
      rcases mem_union.1 hu with h | h
      · have h1 := hB1X u h
        rw [he] at h1
        exact (third_spec X A' (by rw [← hA]; exact hAA)).1 h1
      · have h3 := (mem_filter.1 h).2
        rw [he] at h3
        rcases cu_snd (c := c) X A' (a + 3 * i) with e | e <;> rw [e] at h3 <;> obtain ⟨m, hm⟩ := h3 <;> omega)
    (fun u hu => by
      rw [sum3N _ X, hPY, hPZ, hEY, hEZ]
      simp only [notMem_empty, if_false, union_empty, zero_add]
      have nX : u ∉ P X ∧ u ∉ Se X ∪ Ex X := by
        rcases mem_union.1 hu with h | h
        · have h1 := hB1X u h
          exact ⟨fun h' => hfst X u (Or.inl h') h1, fun h' => by
            rcases mem_union.1 h' with h'' | h''
            · exact hfst X u (Or.inr (Or.inl h'')) h1
            · exact hfst X u (Or.inr (Or.inr h'')) h1⟩
        · have h3 := (mem_filter.1 h).2
          exact ⟨fun h' => hXres u (Or.inl h') h3, fun h' => by
            rcases mem_union.1 h' with h'' | h''
            · exact hXres u (Or.inr (Or.inl h'')) h3
            · exact hXres u (Or.inr (Or.inr h'')) h3⟩
      rw [if_neg nX.1, if_neg nX.2]
      rcases mem_union.1 hu with h | h
      · have h1 := hB1X u h
        have h3 := (mem_filter.1 h).2
        rw [if_pos h1, if_neg (fun h' => h3 (hYres Y (Or.inl rfl) u h')),
          if_neg (fun h' => h3 (hYres Z (Or.inr rfl) u h'))]
      · have h1 : u.1 ≠ X := by rcases hB2X u h with e | e <;> rw [e] <;> [exact hXY.symm; exact hXZ.symm]
        rw [if_neg h1]
        rcases hB2X u h with e | e
        · rw [if_neg (fun h' => hfst Y u (Or.inr (Or.inl h')) e)]
          split_ifs <;> simp
        · rw [if_neg (fun h' => hfst Z u (Or.inr (Or.inl h')) e)]
          split_ifs <;> simp)
  rw [sum_union hdB] at B7
  have hs1 : ∑ u ∈ B1, ((if u.1 = X then 2 else 1 : ℕ) : ℤ) = 2 * B1.card := by
    rw [sum_congr rfl (fun u hu => by rw [if_pos (hB1X u hu)])]; simp; ring
  have hs2 : ∑ u ∈ B2, ((if u.1 = X then 2 else 1 : ℕ) : ℤ) = B2.card := by
    rw [sum_congr rfl (fun u hu => by
      rw [if_neg (by rcases hB2X u hu with e | e <;> rw [e] <;> [exact hXY.symm; exact hXZ.symm])])]
    simp
  rw [hs1, hs2] at B7
  have hKX := (hD X).hK.1 hoX
  have hKY := (hD Y).hK.2 hY
  have hKZ := (hD Z).hK.2 hZ
  have hKsum := sum3 K X Y Z hXY hXZ hYZ
  have hsum := sum3 c.sig X Y Z hXY hXZ hYZ
  have husum := sum3 (c.uu 3) X Y Z hXY hXZ hYZ
  have kX := hk X; have kY := hk Y; have kZ := hk Z
  have uX := hu2 X; have uY := hu2 Y; have uZ := hu2 Z
  have hB : 2 * (B1.card : ℤ) + B2.card ≤ 1 := by linarith
  have hB1 : B1 = ∅ := by
    by_contra h; have := card_pos.2 (nonempty_iff_ne_empty.2 h); omega
  have hB2 : (B2.card : ℤ) ≤ 1 := by have := Int.natCast_nonneg B1.card; linarith
  have noB1 : ∀ u ∈ c.unitsOf X, (3 : ℤ) ∣ u.2 := by
    intro u hu; by_contra h
    have : u ∈ B1 := mem_filter.2 ⟨hu, h⟩
    rw [hB1] at this; simp at this
  have hΔ1 : 1 ≤ Δ := by omega
  have kY3 : 3 ≤ k Y := by omega
  have kZ3 : 3 ≤ k Z := by omega
  have hRY := hR Y; rw [hY] at hRY
  have hRZ := hR Z; rw [hZ] at hRZ
  have two_B2 : ∀ u v, u ∈ B2 → v ∈ B2 → u ≠ v → False := by
    intro u v hu hv hne
    have : ({u, v} : Finset (Fin 3 × ℤ)) ⊆ B2 := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
    have := card_le_card this
    rw [card_pair hne] at this
    omega
  -- `3 ∈ X` (l.112)
  have h3X : (3 : ℤ) ∈ c.S X := by
    by_contra h3X
    have m1 := hRY.min 1 (by norm_num) (by omega)
    have m2 := hRZ.min 1 (by norm_num) (by omega)
    simp only [mul_one, add_zero] at m1 m2
    have u1 := unitsOf_of_cu (c := c) Y X hXY.symm 3 (by norm_num) (by omega) h3X m1
    have u2 := unitsOf_of_cu (c := c) Z X hXZ.symm 3 (by norm_num) (by omega) h3X m2
    rw [hthYX] at u1; rw [hthZX] at u2
    have d1 : (3 : ℤ) ∣ (c.cu Y X 3).2 := by
      rcases cu_snd (c := c) Y X 3 with e | e <;> rw [e]
      all_goals exact ⟨Δ - 1, by omega⟩
    have d2 : (3 : ℤ) ∣ (c.cu Z X 3).2 := by
      rcases cu_snd (c := c) Z X 3 with e | e <;> rw [e]
      all_goals exact ⟨Δ - 1, by omega⟩
    refine two_B2 _ _ (mem_filter.2 ⟨mem_union_right _ u1, d1⟩) (mem_filter.2 ⟨mem_union_left _ u2, d2⟩) ?_
    intro he
    have := congrArg Prod.fst he
    simp only [cu, hthYX, hthZX] at this
    exact hYZ this.symm
  -- the shift rule (l.112)
  have shift : ∀ W V, ((W = Y ∧ V = Z) ∨ (W = Z ∧ V = Y)) → ∀ y ∈ c.S W, ¬ (3 : ℤ) ∣ y → y + 3 ≤ c.q →
      y + 3 ∈ c.S W := by
    intro W V hWV y hy h3 hyq
    by_contra hy3
    have hy0 := (c.sub W y hy).1
    have hz : c.q - (y + 3) ∉ c.S V := by
      intro hz
      rcases hWV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact avoid_any X Y Z hXY hXZ hYZ h3X hy hz ⟨0, by ring⟩
      · exact avoid_any X Z Y hXZ hXY hYZ.symm h3X hy hz ⟨0, by ring⟩
    have hVW : V ≠ W := by rcases hWV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hYZ.symm; exact hYZ]
    have hu := unitsOf_of_cu (c := c) V W hVW (y + 3) (by omega) hyq hy3 hz
    have hth : third V W = X := by rcases hWV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    rw [hth] at hu
    have := noB1 _ hu
    rcases cu_snd (c := c) V W (y + 3) with e | e <;> rw [e] at this <;> obtain ⟨m, hm⟩ := this <;>
      exact h3 ⟨m - 1, by omega⟩ <;> exact h3 ⟨Δ - 1 - m, by omega⟩
  -- the class of `w_X` is missing on `Y` and `Z` below `w_X` (l.114)
  have hkX := (hR X).le_q
  have miss : ∀ W V, ((W = Y ∧ V = Z) ∨ (W = Z ∧ V = Y)) → ∀ n : ℕ, (n : ℤ) ≤ k X →
      a + 3 * (k X - n) ∉ c.S W := by
    intro W V hWV n
    induction n with
    | zero =>
      intro _ h
      simp only [Nat.cast_zero, sub_zero] at h
      have hx := (hR X).mem
      rcases hWV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact avoid_any X Y Z hXY hXZ hYZ hx h (c.zero_mem Z)
          ⟨0, by ring⟩
      · exact avoid_any X Z Y hXZ hXY hYZ.symm hx h
          (c.zero_mem Y) ⟨0, by ring⟩
    | succ n ih =>
      intro hn h
      apply ih (by omega)
      have := shift W V hWV _ h (fun ⟨m, hm⟩ => by push_cast at hm; omega) (by push_cast; omega)
      push_cast at this ⊢
      rwa [show a + 3 * (k X - (n + 1)) + 3 = a + 3 * (k X - n) by ring] at this
  have missI : ∀ W V, ((W = Y ∧ V = Z) ∨ (W = Z ∧ V = Y)) → ∀ i, 0 ≤ i → i < k X → a + 3 * i ∉ c.S W := by
    intro W V hWV i h0 h1
    have := miss W V hWV (k X - i).toNat (by omega)
    rwa [Int.toNat_of_nonneg (by omega), show k X - (k X - i) = i by ring] at this
  -- `σ_Z, σ_Y ≥ k_X` (l.115)
  have sZ : k X ≤ c.sig Z := by
    have := slack_ge hq0 X Y Z hXY hXZ hYZ ((Icc 0 (k X - 1)).image (fun i => a + 3 * i)) (by
      intro t ht
      simp only [mem_image, mem_Icc] at ht
      obtain ⟨i, ⟨h0, h1⟩, rfl⟩ := ht
      have hm := (hR X).min i h0 (by omega); rw [show 3 * i + a = a + 3 * i by ring] at hm
      exact ⟨by omega, by omega, missI Y Z (Or.inl ⟨rfl, rfl⟩) i h0 (by omega), hm⟩)
    rw [card_image_of_injective _ (fun x y h => by omega), Int.card_Icc, Int.toNat_of_nonneg (by omega)] at this
    linarith
  have sY : k X ≤ c.sig Y := by
    have := slack_ge hq0 X Z Y hXZ hXY hYZ.symm ((Icc 0 (k X - 1)).image (fun i => a + 3 * i)) (by
      intro t ht
      simp only [mem_image, mem_Icc] at ht
      obtain ⟨i, ⟨h0, h1⟩, rfl⟩ := ht
      have hm := (hR X).min i h0 (by omega); rw [show 3 * i + a = a + 3 * i by ring] at hm
      exact ⟨by omega, by omega, missI Z Y (Or.inr ⟨rfl, rfl⟩) i h0 (by omega), hm⟩)
    rw [card_image_of_injective _ (fun x y h => by omega), Int.card_Icc, Int.toNat_of_nonneg (by omega)] at this
    linarith
  -- `σ_X = 0`
  have sX0 : c.sig X ≤ 0 := by linarith
  have hUX : c.unitsOf X = ∅ := by
    have := unitsOf_card hq0 X
    have h0 := sig_nonneg (c := c) X
    exact card_eq_zero.1 (by omega)
  -- the charges of `Y` all lie in `B2` (l.116)
  have hSeB2 : Se Y ⊆ B2 := by
    intro u hu
    obtain ⟨hne, hv⟩ := charge_fst (fin3_ne1 Y).symm (fin3_ne2 Y).symm (hD Y) (hR Y) (ho0 Y) u
      (Or.inr (Or.inl hu))
    have hu1 : u.1 = X ∨ u.1 = Z := by
      have : u.1 = X ∨ u.1 = Y ∨ u.1 = Z := by
        generalize u.1 = T; fin_cases T <;> fin_cases X <;> simp [hYdef, hZdef]
      rcases this with h | h | h
      · exact Or.inl h
      · exact absurd h hne
      · exact Or.inr h
    have hmem : u ∈ c.unitsOf u.1 := by
      simp only [unitsOf, mem_filter, mem_product, mem_singleton, mem_Icc, true_and]
      exact ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩
    rcases hu1 with h | h
    · rw [h, hUX] at hmem; simp at hmem
    · rw [h] at hmem
      exact mem_filter.2 ⟨mem_union_right _ hmem, hYres Y (Or.inl rfl) u hu⟩
  have hSeY := (hD Y).demand
  rw [hPY, hEY] at hSeY
  simp only [card_empty, Nat.cast_zero, mul_zero, zero_add, add_zero] at hSeY
  have := card_le_card hSeB2
  have : (k Y - 1 : ℤ) ≤ B2.card := by
    have : ((Se Y).card : ℤ) ≤ B2.card := by exact_mod_cast this
    linarith
  linarith



end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- The arithmetic of (7), (3′), (4) for three rows (l.103–105), in the rotation of `X`. -/
theorem h_facts (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q) (X : Fin 3)
    {k K cb d : Fin 3 → ℤ} {P Se Ex : Fin 3 → Finset (Fin 3 × ℤ)}
    (hR : ∀ W, c.RowO W (c.oo 3 W) (k W))
    (hD : ∀ W, c.RowData W (W + 1) (W + 2) (c.oo 3 W) (k W) (K W) (cb W) (d W) (P W) (Se W) (Ex W)) :
    (((1 ≤ c.oo 3 X ∧ 1 ≤ c.oo 3 (X + 1)) ∨ (1 ≤ c.oo 3 X ∧ 1 ≤ c.oo 3 (X + 2)) ∨
      (1 ≤ c.oo 3 (X + 1) ∧ 1 ≤ c.oo 3 (X + 2))) → False) ∧
    ((1 ≤ c.oo 3 X ∧ c.oo 3 (X + 1) = 0 ∧ c.oo 3 (X + 2) = 0) →
      (∀ W, ((c.Cm N 3 W).card : ℤ) = 0) ∧ (∀ W, c.bb N 3 W = 0) ∧ (∀ W, c.dd N W = 0) ∧
        c.ee 0 + c.ee 1 + c.ee 2 ≤ 1) := by
  have hq0 := hq.le
  have ho0 : ∀ W, 0 ≤ c.oo 3 W := fun W => oo_nonneg (by norm_num) W
  have ho2 : ∀ W, c.oo 3 W ≤ 2 := fun W => by have := oo_lt (c := c) W; omega
  have h7 := claim7 hq0 hR ho0 ho2 hD
  have T := budget_sum (by norm_num : (0 : ℤ) < 3) hN hdiv
  have ha : c.aa = 0 := by unfold aa; omega
  have hz : ∀ W, c.zz N 3 W = (c.Cm N 3 W).card + c.bb N 3 W := zz_eq hN hdiv hS
  unfold gg at T
  simp only [hz] at T
  rw [ha] at T
  have hY := fin3_ne1 X; have hZ := fin3_ne2 X; have hYZ := fin3_ne12 X
  have e1 := sum3 (c.uu 3) X (X + 1) (X + 2) hY.symm hZ.symm hYZ
  have e2 := sum3 (fun W => ((c.Cm N 3 W).card : ℤ) + c.bb N 3 W) X (X + 1) (X + 2) hY.symm hZ.symm hYZ
  have e3 := sum3 (fun W => c.sig W + c.dd N W) X (X + 1) (X + 2) hY.symm hZ.symm hYZ
  have e4 := sum3 c.ee X (X + 1) (X + 2) hY.symm hZ.symm hYZ
  have e5 := sum3 (c.oo 3) X (X + 1) (X + 2) hY.symm hZ.symm hYZ
  have e6 := sum3 K X (X + 1) (X + 2) hY.symm hZ.symm hYZ
  have e7 := sum3 c.sig X (X + 1) (X + 2) hY.symm hZ.symm hYZ
  have hK : ∀ W, (c.oo 3 W = 0 ∧ K W = k W - 1) ∨ (1 ≤ c.oo 3 W ∧ c.oo 3 W ≤ 2 ∧ K W = k W + 1 - c.oo 3 W) := by
    intro W
    by_cases h : c.oo 3 W = 0
    · exact Or.inl ⟨h, (hD W).hK.2 h⟩
    · exact Or.inr ⟨by have := ho0 W; omega, ho2 W, (hD W).hK.1 (by have := ho0 W; omega)⟩
  have ht : ∀ W, c.uu 3 W + 1 - (c.Cm N 3 (W + 1)).card - (c.Cm N 3 (W + 2)).card ≤ k W := fun W =>
    (tip_boundO hN W (W + 1) (W + 2) (fin3_ne1 W).symm (fin3_ne2 W).symm (fin3_ne12 W) (hR W) (D_res hq W)).2
  have t1 := ht (X + 1); have t2 := ht (X + 2)
  rw [fin3_11, fin3_12] at t1; rw [fin3_21, fin3_22] at t2
  have T' : -(c.uu 3 X + c.uu 3 (X + 1) + c.uu 3 (X + 2)) +
      4 * ((((c.Cm N 3 X).card : ℤ) + c.bb N 3 X) + (((c.Cm N 3 (X + 1)).card : ℤ) + c.bb N 3 (X + 1)) +
        (((c.Cm N 3 (X + 2)).card : ℤ) + c.bb N 3 (X + 2))) +
      2 * ((c.sig X + c.dd N X) + (c.sig (X + 1) + c.dd N (X + 1)) + (c.sig (X + 2) + c.dd N (X + 2))) +
      (c.ee X + c.ee (X + 1) + c.ee (X + 2)) + (c.oo 3 X + c.oo 3 (X + 1) + c.oo 3 (X + 2)) = 3 := by
    linarith
  have h7' : K X + K (X + 1) + K (X + 2) ≤ 2 * (c.sig X + c.sig (X + 1) + c.sig (X + 2)) := by linarith
  have nn := fun W => (⟨Int.natCast_nonneg (c.Cm N 3 W).card, bb_nonneg' (c := c) (N := N) W,
    dd_nonneg hN W, hS.e_nonneg W⟩ : 0 ≤ ((c.Cm N 3 W).card : ℤ) ∧ 0 ≤ c.bb N 3 W ∧ 0 ≤ c.dd N W ∧ 0 ≤ c.ee W)
  obtain ⟨c0, b0, d0, f0⟩ := nn X; obtain ⟨c1, b1, d1, f1⟩ := nn (X + 1); obtain ⟨c2, b2, d2, f2⟩ := nn (X + 2)
  constructor
  · intro h2
    exact two_nz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨c0, c1, c2⟩ ⟨b0, b1, b2⟩ ⟨d0, d1, d2⟩
      ⟨f0, f1, f2⟩ (hK X) (hK (X + 1)) (hK (X + 2)) (ht X) t1 t2 h7' T' h2
  · rintro ⟨h1, hz1, hz2⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := all_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ ⟨c0, c1, c2⟩ ⟨b0, b1, b2⟩ ⟨d0, d1, d2⟩ ⟨f0, f1, f2⟩ (hK X) (hK (X + 1)) (hK (X + 2)) (ht X) t1 t2 h7' T'
      h1 hz1 hz2
    have hall : ∀ (f : Fin 3 → ℤ), f X = 0 → f (X + 1) = 0 → f (X + 2) = 0 → ∀ W, f W = 0 := by
      intro f h0 h1 h2 W
      have : W = X ∨ W = X + 1 ∨ W = X + 2 := by fin_cases X <;> fin_cases W <;> simp
      rcases this with rfl | rfl | rfl <;> assumption
    exact ⟨hall _ a1 a2 a3, hall _ a4 a5 a6, hall _ a7 a8 a9, by linarith⟩

end LiftCfg

open LowDensity

/-- **THREERESIDUES l.101–116**: three active sides are impossible. -/
theorem three_all_active (hL3 : LossGeThreeStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C)
    (N : ℤ) (hN : c.Cut N) (hdiv : c.DivCut N 3) (hq : 0 < c.q) (hall : ∀ W, c.ActiveO W) : False := by
  classical
  have hS := sizeHyp_of_extremal hL3 hE c hc hr (by norm_num) hN hdiv
  have hrow : ∀ W, ∃ k, c.RowO W (c.oo 3 W) k := fun W => by
    obtain ⟨x, hx, hxq, h3⟩ := hall W
    exact LiftCfg.exists_rowO W _ (LiftCfg.oo_nonneg (by norm_num) W) (LiftCfg.oo_lt W) x hx hxq h3
  choose k hR using hrow
  by_cases hz : ∀ W, c.oo 3 W = 0
  · obtain ⟨x0, hx0, hxq0, h30⟩ := hall 0
    obtain ⟨x1, hx1, hxq1, h31⟩ := hall 1
    exact three_zero_extremal hL3 hE c hc hr N hN hdiv hq hz 0 1 (by decide)
      ⟨x0, hx0, hxq0, by rwa [hz 0, sub_zero] at h30⟩ ⟨x1, hx1, hxq1, by rwa [hz 1, sub_zero] at h31⟩
  push Not at hz
  obtain ⟨X, hX⟩ := hz
  have hdata : ∀ W, ∃ K cb d P Se Ex, c.RowData W (W + 1) (W + 2) (c.oo 3 W) (k W) K cb d P Se Ex :=
    fun W => LiftCfg.rowData_exists W (W + 1) (W + 2) (LiftCfg.fin3_ne1 W).symm (LiftCfg.fin3_ne2 W).symm
      (LiftCfg.fin3_ne12 W) (LiftCfg.oo_nonneg (by norm_num) W) (by have := LiftCfg.oo_lt (c := c) W; omega) (hR W)
  choose K cb d P Se Ex hD using hdata
  have hX1 : 1 ≤ c.oo 3 X := by have := LiftCfg.oo_nonneg (c := c) (h := 3) (by norm_num) X; omega
  obtain ⟨h2, h1⟩ := LiftCfg.h_facts hN hdiv hS hq X hR hD
  by_cases hY : c.oo 3 (X + 1) = 0
  · by_cases hZ : c.oo 3 (X + 2) = 0
    · obtain ⟨hC, hb, hd, he⟩ := h1 ⟨hX1, hY, hZ⟩
      by_cases h3q : (3 : ℤ) ∣ c.q
      · exact LiftCfg.h1_div hN hdiv hS hq X hR hD hC hb hd he hX1 hY hZ h3q
      · exact LiftCfg.h1_nondiv hN hdiv hS hq X hR hD hC hb hd he hX1 hY hZ h3q
    · exact h2 (Or.inr (Or.inl ⟨hX1, by have := LiftCfg.oo_nonneg (c := c) (h := 3) (by norm_num) (X + 2); omega⟩))
  · exact h2 (Or.inl ⟨hX1, by have := LiftCfg.oo_nonneg (c := c) (h := 3) (by norm_num) (X + 1); omega⟩)

/-- **THREERESIDUES** (THREERESIDUES, finite form): with an exact cut `N` at divisor three
(`Cut N`, all deficits through `N` multiples of three), `q > 0`, and two distinct sides having an
outlier for their residue (`ActiveO`), a lifted extremal failure with `r ≥ 10` is impossible. -/
theorem threeResidues (hL3 : LossGeThreeStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C)
    (N : ℤ) (hN : c.Cut N) (hdiv : c.DivCut N 3) (hq : 0 < c.q) (X Y : Fin 3) (hXY : X ≠ Y)
    (hX : c.ActiveO X) (hY : c.ActiveO Y) : False := by
  have h3rd : ∀ X Y : Fin 3, X ≠ Y → ∃ Z, X ≠ Z ∧ Y ≠ Z := by decide
  obtain ⟨Z, hXZ, hYZ⟩ := h3rd X Y hXY
  by_cases hZ : c.ActiveO Z
  · apply three_all_active hL3 hE c hc hr N hN hdiv hq
    intro W
    have : W = X ∨ W = Y ∨ W = Z := by
      fin_cases W <;> fin_cases X <;> fin_cases Y <;> fin_cases Z <;> simp at hXY hXZ hYZ ⊢
    rcases this with rfl | rfl | rfl <;> assumption
  · exact three_two_active hL3 hE c hc hr N hN hdiv hq X Y Z hXY hXZ hYZ hX hY hZ

end BridgePlan.HalfA
