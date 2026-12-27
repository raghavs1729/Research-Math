import P.Bridge.Extremal.RigidCount

/-!
# Rigidity of integer pairs (`PairRigid`), proved

`pairRigid_of : IntThreeKFour → VosperHyp → PairRigid`. See the counting lemmas in `RigidCount.lean`. Both inputs are lowdensity theorems (`intThreeKFour`, `vosper`).
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Pointwise

namespace BridgePlan.Rigid

open LowDensity

theorem blk_eq {N i i' k k' : ℤ} (hi : 0 ≤ i) (hi' : i < N) (hj : 0 ≤ i') (hj' : i' < N)
    (e : i + N * k = i' + N * k') : k = k' ∧ i = i' := by
  have hk : k = k' := by
    rcases lt_trichotomy k k' with h | h | h
    · have : N * (k + 1) ≤ N * k' := mul_le_mul_of_nonneg_left (by omega) (by omega)
      nlinarith
    · exact h
    · have : N * (k' + 1) ≤ N * k := mul_le_mul_of_nonneg_left (by omega) (by omega)
      nlinarith
  subst hk; exact ⟨rfl, by linarith⟩

/-- The integer set `{i + N k : k < H, i < ρ k}`. -/
def enc (ρ : ℕ → ℕ) (H N : ℕ) : Finset ℤ :=
  (Finset.range H).biUnion (fun k => (Finset.range (ρ k)).image (fun i : ℕ => (i : ℤ) + N * k))

theorem mem_enc {ρ : ℕ → ℕ} {H N : ℕ} {z : ℤ} :
    z ∈ enc ρ H N ↔ ∃ k i : ℕ, k < H ∧ i < ρ k ∧ z = i + N * k := by
  simp only [enc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, i, hi, rfl⟩; exact ⟨k, i, hk, hi, rfl⟩
  · rintro ⟨k, i, hk, hi, rfl⟩; exact ⟨k, hk, i, hi, rfl⟩

theorem enc_nonneg {ρ : ℕ → ℕ} {H N : ℕ} {z : ℤ} (hz : z ∈ enc ρ H N) : 0 ≤ z := by
  obtain ⟨k, i, -, -, rfl⟩ := mem_enc.mp hz; positivity

theorem card_enc (ρ : ℕ → ℕ) (H N : ℕ) (hρ : ∀ k, ρ k ≤ N) :
    (enc ρ H N).card = ∑ k ∈ Finset.range H, ρ k := by
  rw [enc, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_image_of_injective _ (fun i j e => by
      have := add_right_cancel e; exact_mod_cast this), Finset.card_range]
  · intro k _ k' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, hj, e⟩ := Finset.mem_image.mp hz'
    have := hρ k; have := hρ k'
    have hi := Finset.mem_range.mp hi; have hj := Finset.mem_range.mp hj
    have := (blk_eq (N := (N : ℤ)) (by positivity) (by omega) (by positivity) (by omega) e).1
    exact hne (by exact_mod_cast this.symm)

/-- The points of `enc` below `N` are row `0`. -/
theorem card_enc_filter_lt (ρ : ℕ → ℕ) (H N : ℕ) (hH : 0 < H) (hρ : ρ 0 ≤ N) :
    ((enc ρ H N).filter (fun z : ℤ => z < (N : ℤ))).card = ρ 0 := by
  have : (enc ρ H N).filter (fun z : ℤ => z < (N : ℤ)) = (Finset.range (ρ 0)).image (fun i : ℕ => (i : ℤ)) := by
    ext z
    simp only [Finset.mem_filter, mem_enc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨k, i, hk, hi, rfl⟩, hlt⟩
      have hk0 : k = 0 := by
        by_contra hk0
        have : (N : ℤ) ≤ N * k := by
          have h1 : (1 : ℤ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
          have := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ N by positivity)
          rwa [mul_one] at this
        have : (0 : ℤ) ≤ i := by positivity
        omega
      subst hk0
      exact ⟨i, hi, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨0, i, hH, hi, by simp⟩, by omega⟩
  rw [this, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

variable {p : ℕ} [Fact p.Prime]

theorem image_add_image_eq {A B : Finset ℤ} (f g : ℤ → ℤ) :
    A.image f + B.image g = (A ×ˢ B).image (fun q => f q.1 + g q.2) := by
  ext z
  simp only [Finset.mem_add, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩

theorem add_eq_image {A B : Finset ℤ} : A + B = (A ×ˢ B).image (fun q => q.1 + q.2) := by
  have := image_add_image_eq (A := A) (B := B) id id
  rwa [Finset.image_id, Finset.image_id] at this

set_option maxHeartbeats 1000000 in
/-- Main step: a height constant along one unit step of `X` is constant on `X` and on `Y`. -/
theorem core (hI : IntThreeKFour) (hV : VosperHyp) {X Y : Finset ℤ} (hYne : Y.Nonempty)
    (hX0 : ∀ x ∈ X, 0 ≤ x) (hY0 : ∀ y ∈ Y, 0 ≤ y) (hsum : ∀ x ∈ X, ∀ y ∈ Y, x + y < p)
    (hle : Y.card ≤ X.card) (hS : (X + Y).card + 2 ≤ p)
    (hr : ((X + Y).card : ℤ) - X.card - Y.card ≤
      (Y.card : ℤ) - 3 - (open Classical in if ∃ t : ℤ, X = Y.image (fun x => x + t) then 1 else 0))
    {φ χ : ℤ → ZMod p} (hh : IsHeight φ χ X Y)
    {x₁ : ℤ} (hx₁ : x₁ ∈ X) (hx₁' : x₁ + 1 ∈ X) (hφ : φ (x₁ + 1) = φ x₁) :
    (X.image φ).card ≤ 1 ∧ (Y.image χ).card ≤ 1 := by
  classical
  by_contra hnc
  have hnc' : 2 ≤ (X.image φ).card ∨ 2 ≤ (Y.image χ).card := by omega
  have hXne : X.Nonempty := ⟨x₁, hx₁⟩
  set a := X.card with ha
  set b := Y.card with hb
  set s := (X + Y).card with hs
  have hsab : a + b ≤ s + 1 := by
    have := cauchy_davenport_add_of_linearOrder_isCancelAdd hXne hYne; omega
  set N : ℕ := s + a + b + 2 with hN
  set ρ : ℕ → ℕ := fun k => (rows φ X k).card with hρ
  set σ : ℕ → ℕ := fun j => (rows χ Y j).card with hσ
  set τ : ℕ → ℕ := fun t => (Tset φ χ X Y t).card with hτ
  have hρa : ∀ k, ρ k ≤ a := fun k => card_rows_le φ X k
  have hσb : ∀ j, σ j ≤ b := fun j => card_rows_le χ Y j
  have hτs : ∀ t, τ t ≤ s := fun t =>
    le_trans (Finset.single_le_sum (f := τ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self t))) (sum_card_Tset_le hh (t + 1))
  set U' := enc ρ (a + 1) N with hU'
  set V' := enc σ (b + 1) N with hV'
  set L := a + b + 2 with hL
  set W' := enc τ L N with hW'
  have cU : U'.card = a := by
    rw [hU', card_enc _ _ _ (fun k => (hρa k).trans (by omega))]
    exact sum_card_rows φ X (a + 1) (by omega)
  have cV : V'.card = b := by
    rw [hV', card_enc _ _ _ (fun k => (hσb k).trans (by omega))]
    exact sum_card_rows χ Y (b + 1) (by omega)
  have cW : W'.card ≤ s := by
    rw [hW', card_enc _ _ _ (fun t => (hτs t).trans (by omega))]
    exact sum_card_Tset_le hh L
  have sub : U' + V' ⊆ W' := by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨k, i, hk, hi, rfl⟩ := mem_enc.mp hu
    obtain ⟨j, i', hj, hi', rfl⟩ := mem_enc.mp hv
    have hkne : (rows φ X k).Nonempty := Finset.card_pos.mp (by simp only [hρ] at hi; omega)
    have hjne : (rows χ Y j).Nonempty := Finset.card_pos.mp (by simp only [hσ] at hi'; omega)
    have hT := card_Tset_ge hkne hjne (by have := hτs (k + j); simp only [hτ] at this; omega)
    simp only [hρ, hσ] at hi hi'
    exact mem_enc.mpr ⟨k + j, i + i', by omega, by simp only [hτ]; omega, by push_cast; ring⟩
  have cUV : (U' + V').card ≤ s := (Finset.card_le_card sub).trans cW
  -- points of `U'`, `V'`
  have hρ0 : ρ 0 = (X.image φ).card := by simp only [hρ, rows_zero]
  have hσ0 : σ 0 = (Y.image χ).card := by simp only [hσ, rows_zero]
  have hρ0p : 0 < ρ 0 := by rw [hρ0]; exact Finset.card_pos.mpr (hXne.image φ)
  have hσ0p : 0 < σ 0 := by rw [hσ0]; exact Finset.card_pos.mpr (hYne.image χ)
  have ha1 : 2 ≤ a := by
    have : ({x₁, x₁ + 1} : Finset ℤ) ⊆ X := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rw [Finset.card_pair (by omega)] at this; omega
  have hρ1 : 0 < ρ 1 := by
    simp only [hρ]
    refine Finset.card_pos.mpr ⟨φ x₁, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx₁, ?_⟩⟩
    have : ({x₁, x₁ + 1} : Finset ℤ) ⊆ lev φ X (φ x₁) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_lev.mpr ⟨hx₁, rfl⟩
      · exact mem_lev.mpr ⟨hx₁', hφ⟩
    have := Finset.card_le_card this
    rw [Finset.card_pair (by omega)] at this; omega
  have h0U : (0 : ℤ) ∈ U' := mem_enc.mpr ⟨0, 0, by omega, hρ0p, by simp⟩
  have h0V : (0 : ℤ) ∈ V' := mem_enc.mpr ⟨0, 0, by omega, hσ0p, by simp⟩
  have hNU : (N : ℤ) ∈ U' := mem_enc.mpr ⟨1, 0, by omega, hρ1, by simp⟩
  have hunit : (∃ u, u ∈ U' ∧ u + 1 ∈ U') ∨ (∃ u, u ∈ V' ∧ u + 1 ∈ V') := by
    rcases hnc' with h | h
    · exact Or.inl ⟨0, h0U, mem_enc.mpr ⟨0, 1, by omega, by omega, by simp⟩⟩
    · exact Or.inr ⟨0, h0V, mem_enc.mpr ⟨0, 1, by omega, by omega, by simp⟩⟩
  by_cases hc : ((U' + V').card : ℤ) - U'.card - V'.card ≤ (V'.card : ℤ) - 3 -
      (if ∃ t : ℤ, U' = V'.image (fun x => x + t) then 1 else 0)
  · have := diam_of_unit hI U' V' ⟨0, h0U⟩ ⟨0, h0V⟩ (by omega) hc hunit 0 h0U _ hNU
    rw [cV] at this
    omega
  -- the tight case
  rw [cU, cV] at hc
  have hδ' : ∃ t : ℤ, U' = V'.image (fun x => x + t) := by
    by_contra h; rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)] at hc; split_ifs at hr <;> omega
  have hδ : ¬ ∃ t : ℤ, X = Y.image (fun x => x + t) := by
    intro h; rw [if_pos h] at hr; rw [if_pos hδ'] at hc; omega
  rw [if_neg hδ] at hr; rw [if_pos hδ'] at hc
  have hUVs : (U' + V').card = s := by omega
  have hsab' : s + 3 = a + 2 * b := by omega
  obtain ⟨t, ht⟩ := hδ'
  have ht0 : t = 0 := by
    obtain ⟨v, hv, hv'⟩ := Finset.mem_image.mp (ht ▸ h0U : (0 : ℤ) ∈ V'.image (fun x => x + t))
    have h2 : (0 : ℤ) + t ∈ U' := ht ▸ Finset.mem_image_of_mem _ h0V
    have := enc_nonneg h2; have := enc_nonneg hv; omega
  subst ht0
  simp only [add_zero, Finset.image_id'] at ht
  have hρσ : ρ 0 = σ 0 := by
    have e1 := card_enc_filter_lt ρ (a + 1) N (by omega) ((hρa 0).trans (by omega))
    have e2 := card_enc_filter_lt σ (b + 1) N (by omega) ((hσb 0).trans (by omega))
    rw [← hU', ht] at e1; rw [← hV'] at e2
    omega
  -- row 0 of the second compression is `U + V`, of size `2m − 1`
  have hWeq : W' = U' + V' := (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  have hτ0 : τ 0 + 1 ≤ ρ 0 + σ 0 := by
    by_contra hlt
    have hmem : ((ρ 0 + σ 0 - 1 : ℕ) : ℤ) ∈ W' :=
      mem_enc.mpr ⟨0, ρ 0 + σ 0 - 1, by omega, by omega, by simp⟩
    rw [hWeq] at hmem
    obtain ⟨u, hu, v, hv, e⟩ := Finset.mem_add.mp hmem
    obtain ⟨k, i, hk, hi, rfl⟩ := mem_enc.mp hu
    obtain ⟨j, i', hj, hi', rfl⟩ := mem_enc.mp hv
    have := hρa 0; have := hσb 0
    have hc' : ((ρ 0 + σ 0 - 1 : ℕ) : ℤ) < N := by push_cast [Nat.cast_sub (by omega : 1 ≤ ρ 0 + σ 0)]; omega
    have hkj : k = 0 ∧ j = 0 := by
      have h1 : (0 : ℤ) ≤ (N : ℤ) * k := by positivity
      have h2 : (0 : ℤ) ≤ (N : ℤ) * j := by positivity
      constructor
      · by_contra hk0
        have : (N : ℤ) ≤ N * k := by
          have h1 : (1 : ℤ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
          have := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ N by positivity)
          rwa [mul_one] at this
        have : (0 : ℤ) ≤ i := by positivity
        have : (0 : ℤ) ≤ i' := by positivity
        omega
      · by_contra hj0
        have : (N : ℤ) ≤ N * j := by
          have h1 : (1 : ℤ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
          have := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ N by positivity)
          rwa [mul_one] at this
        have : (0 : ℤ) ≤ i := by positivity
        have : (0 : ℤ) ≤ i' := by positivity
        omega
    obtain ⟨rfl, rfl⟩ := hkj
    push_cast [Nat.cast_sub (by omega : 1 ≤ ρ 0 + σ 0)] at e
    omega
  have hT0 : Tset φ χ X Y 0 = X.image φ + Y.image χ := by
    simp [Tset, rows_zero]
  have hUV : (X.image φ + Y.image χ).card + 1 = (X.image φ).card + (Y.image χ).card := by
    have cd := ZMod.cauchy_davenport (Fact.out : p.Prime) (hXne.image φ) (hYne.image χ)
    have : τ 0 = (X.image φ + Y.image χ).card := by simp only [hτ, hT0]
    have := hτs 0
    rw [← hρ0, ← hσ0] at cd ⊢; omega
  have hm2 : 2 ≤ (X.image φ).card ∧ 2 ≤ (Y.image χ).card := by omega
  have hUVp : (X.image φ + Y.image χ).card + 2 ≤ p := by
    have : τ 0 = (X.image φ + Y.image χ).card := by simp only [hτ, hT0]
    have := hτs 0; omega
  obtain ⟨e, he, ⟨u₀, hUe⟩, ⟨v₀, hVe⟩⟩ := hV p _ _ hm2.1 hm2.2 hUV hUVp
  set m := (X.image φ).card with hm
  have hmY : (Y.image χ).card = m := by omega
  have hmp : 2 * m + 1 ≤ p := by omega
  have posX : ∀ x ∈ X, ∃ i : ℕ, i < m ∧ φ x = u₀ + (i : ZMod p) * e := by
    intro x hx
    have h := Finset.mem_image_of_mem φ hx
    rw [hUe] at h
    obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp h
    exact ⟨i, Finset.mem_range.mp hi, hie.symm⟩
  have posY : ∀ y ∈ Y, ∃ j : ℕ, j < m ∧ χ y = v₀ + (j : ZMod p) * e := by
    intro y hy
    have h := Finset.mem_image_of_mem χ hy
    rw [hVe, hmY] at h
    obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp h
    exact ⟨j, Finset.mem_range.mp hj, hje.symm⟩
  set f' : ℤ → ℤ := fun x => (((φ x - u₀) / e : ZMod p).val : ℤ) with hf'
  set g' : ℤ → ℤ := fun y => (((χ y - v₀) / e : ZMod p).val : ℤ) with hg'
  have f'eq : ∀ x, ∀ i : ℕ, i < m → φ x = u₀ + (i : ZMod p) * e → f' x = i := by
    intro x i hi hφx
    simp only [hf', hφx, add_sub_cancel_left, mul_div_cancel_right₀ _ he]
    rw [ZMod.val_natCast_of_lt (by omega)]
  have g'eq : ∀ y, ∀ j : ℕ, j < m → χ y = v₀ + (j : ZMod p) * e → g' y = j := by
    intro y j hj hχy
    simp only [hg', hχy, add_sub_cancel_left, mul_div_cancel_right₀ _ he]
    rw [ZMod.val_natCast_of_lt (by omega)]
  have hgt : ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, x + y = x' + y' →
      f' x + g' y = f' x' + g' y' := by
    intro x hx x' hx' y hy y' hy' hxy
    obtain ⟨i, hi, hix⟩ := posX x hx
    obtain ⟨i', hi', hix'⟩ := posX x' hx'
    obtain ⟨j, hj, hjy⟩ := posY y hy
    obtain ⟨j', hj', hjy'⟩ := posY y' hy'
    rw [f'eq x i hi hix, f'eq x' i' hi' hix', g'eq y j hj hjy, g'eq y' j' hj' hjy']
    have h1 := hh x hx x' hx' y hy y' hy' hxy
    rw [hix, hix', hjy, hjy'] at h1
    have h2 : ((i + j : ℕ) : ZMod p) = ((i' + j' : ℕ) : ZMod p) := by
      push_cast
      exact mul_right_cancel₀ he (by linear_combination h1)
    have h3 := congrArg ZMod.val h2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h3
    omega
  have hcol : f' (x₁ + 1) = f' x₁ := by simp only [hf', hφ]
  have hpick : ∀ i : ℕ, i < m → ∃ x ∈ X, f' x = i := by
    intro i hi
    have h : u₀ + (i : ZMod p) * e ∈ X.image φ := by
      rw [hUe]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp h
    exact ⟨x, hx, f'eq x i hi hxe⟩
  obtain ⟨xa, hxa, hfa⟩ := hpick 0 (by omega)
  obtain ⟨xb, hxb, hfb⟩ := hpick 1 (by omega)
  obtain ⟨y₀, hy₀⟩ := hYne
  have hxp : ∀ x ∈ X, x < p := fun x hx => by have := hsum x hx y₀ hy₀; have := hY0 y₀ hy₀; omega
  have hyp : ∀ y ∈ Y, y < p := fun y hy => by
    have := hsum x₁ hx₁ y hy; have := hX0 x₁ hx₁; omega
  set N₂ : ℤ := 4 * p with hN₂
  set XN := X.image (fun x => x + N₂ * f' x) with hXN
  set YN := Y.image (fun y => y + N₂ * g' y) with hYN
  have cXN : XN.card = a := by
    refine Finset.card_image_of_injOn fun x hx x' hx' e' => ?_
    have := hxp x hx; have := hxp x' hx'; have := hX0 x hx; have := hX0 x' hx'
    exact (blk_eq (N := N₂) (by assumption) (by omega) (by assumption) (by omega) e').2
  have cYN : YN.card = b := by
    refine Finset.card_image_of_injOn fun y hy y' hy' e' => ?_
    have := hyp y hy; have := hyp y' hy'; have := hY0 y hy; have := hY0 y' hy'
    exact (blk_eq (N := N₂) (by assumption) (by omega) (by assumption) (by omega) e').2
  have cS : (XN + YN).card = s := by
    rw [hXN, hYN, image_add_image_eq, hs, add_eq_image]
    refine card_image_eq_of_iff _ _ _ ?_
    rintro ⟨x, y⟩ hq ⟨x', y'⟩ hq'
    rw [Finset.mem_product] at hq hq'
    simp only
    constructor
    · intro e'
      have := hsum x hq.1 y hq.2; have := hsum x' hq'.1 y' hq'.2
      have := hX0 x hq.1; have := hY0 y hq.2; have := hX0 x' hq'.1; have := hY0 y' hq'.2
      exact (blk_eq (N := N₂) (i := x + y) (i' := x' + y') (k := f' x + g' y)
        (k' := f' x' + g' y') (by omega) (by omega) (by omega) (by omega)
        (by linear_combination e')).2
    · intro e'
      have := hgt x hq.1 x' hq'.1 y hq.2 y' hq'.2 e'
      linear_combination e' + N₂ * this
  have hnt : ¬ ∃ t : ℤ, XN = YN.image (fun z => z + t) := by
    rintro ⟨t, ht⟩
    apply hδ
    have hm1 : y₀ + N₂ * g' y₀ + t ∈ XN := ht ▸ Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ hy₀)
    obtain ⟨xs, hxs, exs⟩ := Finset.mem_image.mp hm1
    have key : ∀ x ∈ X, ∀ y ∈ Y, x + N₂ * f' x = y + N₂ * g' y + t → x = y + (xs - y₀) := by
      intro x hx y hy e'
      have hd : N₂ ∣ (x - y) - (xs - y₀) :=
        ⟨(g' y - f' x) - (g' y₀ - f' xs), by linear_combination e' - exs⟩
      have := hxp x hx; have := hxp xs hxs; have := hyp y hy; have := hyp y₀ hy₀
      have := hX0 x hx; have := hX0 xs hxs; have := hY0 y hy; have := hY0 y₀ hy₀
      have h0 := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
      omega
    refine ⟨xs - y₀, ?_⟩
    ext z
    simp only [Finset.mem_image]
    constructor
    · intro hz
      have h := Finset.mem_image_of_mem (fun x => x + N₂ * f' x) hz
      rw [← hXN, ht] at h
      obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨y, hy, (key z hz y hy hwe.symm).symm⟩
    · rintro ⟨y, hy, rfl⟩
      have h : y + N₂ * g' y + t ∈ XN := ht ▸ Finset.mem_image_of_mem _
        (Finset.mem_image_of_mem _ hy)
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp h
      rw [← key x hx y hy hxe]; exact hx
  have hcN : ((XN + YN).card : ℤ) - XN.card - YN.card ≤ (YN.card : ℤ) - 3 -
      (if ∃ t : ℤ, XN = YN.image (fun x => x + t) then 1 else 0) := by
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' hnt), cS, cXN, cYN]; omega
  have hunitN : (∃ u, u ∈ XN ∧ u + 1 ∈ XN) ∨ (∃ u, u ∈ YN ∧ u + 1 ∈ YN) := by
    refine Or.inl ⟨x₁ + N₂ * f' x₁, Finset.mem_image_of_mem _ hx₁, ?_⟩
    have h := Finset.mem_image_of_mem (fun x => x + N₂ * f' x) hx₁'
    simp only [hcol] at h
    convert h using 1; ring
  have := diam_of_unit hI XN YN ⟨_, Finset.mem_image_of_mem _ hxa⟩
    ⟨_, Finset.mem_image_of_mem _ hy₀⟩ (by omega) hcN hunitN _ (Finset.mem_image_of_mem _ hxa) _
    (Finset.mem_image_of_mem _ hxb)
  rw [cS, cYN, hfa, hfb] at this
  have := hxp xa hxa; have := hX0 xb hxb
  omega

end BridgePlan.Rigid

namespace BridgePlan

/-- **G1 closed**: rigidity of integer pairs from the integer theorem and Vosper's theorem. -/
theorem pairRigid_of (hI : IntThreeKFour) (hV : VosperHyp) : PairRigid := by
  intro p _ X Y hX hY hX0 hY0 hsum hle _ hS hu hr F G hFG
  obtain ⟨x₁, hx₁, hx₁'⟩ := hu
  obtain ⟨y₀, hy₀⟩ := hY
  set d : ZMod p := F (x₁ + 1) - F x₁ with hd
  set φ : ℤ → ZMod p := fun x => F x - (x : ZMod p) * d with hφdef
  set χ : ℤ → ZMod p := fun y => G y - (y : ZMod p) * d with hχdef
  have hh : Rigid.IsHeight φ χ X Y := fun x hx x' hx' y hy y' hy' e => by
    have h1 := hFG x hx x' hx' y hy y' hy' e
    have e' : ((x : ZMod p) + y) = x' + y' := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) e
    simp only [hφdef, hχdef]
    linear_combination h1 - d * e'
  have hφ : φ (x₁ + 1) = φ x₁ := by simp only [hφdef, hd]; push_cast; ring
  obtain ⟨h1, h2⟩ := Rigid.core hI hV ⟨y₀, hy₀⟩ hX0 hY0 hsum hle hS hr hh hx₁ hx₁' hφ
  refine ⟨φ x₁, χ y₀, d, fun x hx => ?_, fun y hy => ?_⟩
  · have := Finset.card_le_one.mp h1 _ (Finset.mem_image_of_mem _ hx) _
      (Finset.mem_image_of_mem _ hx₁)
    simp only [hφdef] at this ⊢
    linear_combination this
  · have := Finset.card_le_one.mp h2 _ (Finset.mem_image_of_mem _ hy) _
      (Finset.mem_image_of_mem _ hy₀)
    simp only [hχdef] at this ⊢
    linear_combination this

end BridgePlan

#print axioms BridgePlan.pairRigid_of
