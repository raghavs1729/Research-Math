/-
Theorem B of `largeprime/T63-sizes.md`: for `p ≥ p0B ε`, the two small sides of an extremal
failure have size at most `(1 + ε)(r + 3)`.  Proposition 5.3 (run-count form of the exchange
lemma), Corollary 5.4, and the assembly with the pigeonhole (Lemma 6.3), the removal lemma
(Proposition 7.2) and the finite criterion (Theorem 4.3).
-/
import LowDensity.LargePrime.Criterion
import LowDensity.LargePrime.Pigeon
import LowDensity.LargePrime.Removal
import LowDensity.MainZ

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- `τ(ε) = min(1, 27 δ(ε/99360) / 147)`, `δ = SimpleGraph.triangleRemovalBound`. -/
noncomputable def tauB (ε : ℝ) : ℝ :=
  min 1 (27 * SimpleGraph.triangleRemovalBound (ε / 99360) / 147)

/-- The explicit threshold of Theorem B: `max(⌈920/ε⌉, ⌈1/τ⌉ ^ ⌊1/τ²⌋ + 1)`. -/
noncomputable def p0B (ε : ℝ) : ℕ :=
  max ⌈920 / ε⌉₊ (⌈1 / tauB ε⌉₊ ^ ⌊1 / tauB ε ^ 2⌋₊ + 1)

/-- Proposition 5.3 (run-count form of the exchange lemma): for any member `X` of an extremal
failure `(X, Y, Z)`, `t ≠ 0` and `X ∩ (X + t) ≠ ∅`: `v_Z(t) ≤ 2 v_X(t) - 1`, where
`v_W(t) = |W| - |W ∩ (W + t)|`. -/
theorem Extremal.run_exchange {X Y Z : Finset (ZMod p)} (h : Extremal X Y Z) (P : Prop211 p)
    (t : ZMod p) (ht : t ≠ 0) (hv : 0 < ovl X t) :
    (Z.card : ℤ) - ovl Z t ≤ 2 * ((X.card : ℤ) - ovl X t) - 1 := by
  obtain ⟨hX, hY, hZ, hav, cX, cY, cZ⟩ := h.bad.1
  have dX := delta_nonneg (trioR X Y Z) X Y Z
  have hXu : X ≠ Finset.univ := ne_univ_of_avoids hY hZ hav
  have hSne : (X ∩ X.image (fun x => x + t)).Nonempty := Finset.card_pos.mp hv
  have e := overlap_exchange ht hX hXu hav hSne
  have g := h.exchange P e
  unfold gain at g
  have cV := card_union_image_sub Z t
  have hovX : ovl X t = (X ∩ X.image (fun x => x + t)).card := rfl
  have hovZ : ovl Z t = (Z ∩ Z.image (fun x => x + t)).card := rfl
  rw [← hovX, cV, ← hovZ] at g
  have hlt := card_inter_image_lt ht hX hXu
  rw [← hovX] at hlt
  have hlt' : (ovl X t : ℤ) < X.card := by exact_mod_cast hlt
  rcases le_total (1 : ℤ) (trioR X Y Z + 3 - ovl X t) with hm | hm
  · rw [max_eq_right hm] at g
    linarith
  · rw [max_eq_left hm] at g
    linarith

/-- Corollary 5.4: if `|B| > (1 + ε) R` then every nonzero shift moves more than `εR/2` points of
each side. -/
theorem Extremal.runs_large {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hB : (1 + ε) * ((trioR A B C : ℝ) + 3) < B.card) (d : ZMod p) (hd : d ≠ 0) :
    ε * ((trioR A B C : ℝ) + 3) / 2 < (A.card : ℝ) - ovl A d ∧
      ε * ((trioR A B C : ℝ) + 3) / 2 < (B.card : ℝ) - ovl B d ∧
      ε * ((trioR A B C : ℝ) + 3) / 2 < (C.card : ℝ) - ovl C d := by
  obtain ⟨hAne, hBne, hCne, hav, cA, cB, cC⟩ := h.bad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have dC := delta_nonneg (trioR A B C) C A B
  have hr0 : 0 ≤ trioR A B C := h.bad.zero_le_trioR
  have hR0 : (0 : ℝ) < (trioR A B C : ℝ) + 3 := by
    have : (0 : ℝ) ≤ (trioR A B C : ℝ) := by exact_mod_cast hr0
    linarith
  have hsw : trioR B A C = trioR A B C := by unfold trioR; ring
  -- `v_B(d) > εR`
  have hoB : (ovl B d : ℝ) ≤ (trioR A B C : ℝ) + 3 := by
    have := h.swap.overlap_le P hbc d hd
    rw [hsw] at this
    exact_mod_cast this
  have hvB : ε * ((trioR A B C : ℝ) + 3) < (B.card : ℝ) - ovl B d := by linarith
  have hvB2 : ε * ((trioR A B C : ℝ) + 3) / 2 < (B.card : ℝ) - ovl B d := by
    have : 0 < ε * ((trioR A B C : ℝ) + 3) := mul_pos hε0 hR0
    linarith
  -- the other two sides, via Proposition 5.3 with `Z = B`
  have hRhalf : ε * ((trioR A B C : ℝ) + 3) / 2 < (trioR A B C : ℝ) + 3 := by
    have : ε * ((trioR A B C : ℝ) + 3) ≤ (trioR A B C : ℝ) + 3 := by
      have := mul_le_mul_of_nonneg_right hε1 hR0.le
      linarith
    linarith
  have side : ∀ {X Y : Finset (ZMod p)}, Extremal X Y B → trioR X Y B = trioR A B C →
      ((trioR A B C : ℝ) + 3 ≤ X.card) →
      ε * ((trioR A B C : ℝ) + 3) / 2 < (X.card : ℝ) - ovl X d := by
    intro X Y hX hr hXc
    rcases Nat.eq_zero_or_pos (ovl X d) with h0 | hpos
    · rw [h0, Nat.cast_zero, sub_zero]
      linarith
    · have := hX.run_exchange P d hd hpos
      have h' : ((B.card : ℤ) : ℝ) - ((ovl B d : ℤ) : ℝ) ≤
          2 * (((X.card : ℤ) : ℝ) - ((ovl X d : ℤ) : ℝ)) - 1 := by exact_mod_cast this
      push_cast at h'
      linarith
  have hAR : (trioR A B C : ℝ) + 3 ≤ A.card := by
    have : trioR A B C + 3 ≤ (A.card : ℤ) := by linarith
    exact_mod_cast this
  have hCR : (trioR A B C : ℝ) + 3 ≤ C.card := by
    have : trioR A B C + 3 ≤ (C.card : ℤ) := by linarith
    exact_mod_cast this
  refine ⟨side h.rotate.rotate.swap (by unfold trioR; ring) hAR, hvB2,
    side h.rotate.rotate (by unfold trioR; ring) hCR⟩

/-- `|X ∪ (X + d)| = |X| + v_X(d)`. -/
theorem card_shU (X : Finset (ZMod p)) (d : ZMod p) :
    ((shU X d).card : ℤ) = 2 * X.card - ovl X d := by
  classical
  have h1 := Finset.card_union_add_card_inter X (X.image (fun x => x + d))
  have h2 : (X.image (fun x => x + d)).card = X.card :=
    Finset.card_image_of_injective _ (add_left_injective d)
  unfold shU ovl
  rw [h2] at h1
  have : (((X ∪ X.image (fun x => x + d)).card + (X ∩ X.image (fun x => x + d)).card : ℕ) : ℤ)
      = ((X.card + X.card : ℕ) : ℤ) := by rw [h1]
  push_cast at this
  linarith

theorem tauB_pos {ε : ℝ} (hε : 0 < ε) : 0 < tauB ε := by
  unfold tauB
  have : 0 < SimpleGraph.triangleRemovalBound (ε / 99360) :=
    SimpleGraph.triangleRemovalBound_pos (by positivity)
  exact lt_min one_pos (by positivity)

/-- Theorem B of T63-sizes. -/
theorem Extremal.small_sides {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hp : p0B ε ≤ p) :
    (B.card : ℝ) ≤ (1 + ε) * ((trioR A B C : ℝ) + 3) := by
  classical
  by_contra hcon
  push Not at hcon
  have P : Prop211 p := prop211_of_published' (prop211Published_of_int intThreeKFour)
  obtain ⟨hAne, hBne, hCne, hav, cA, cB, cC⟩ := h.bad.1
  have hr0 : 0 ≤ trioR A B C := h.bad.zero_le_trioR
  have hr0' : (0 : ℝ) ≤ (trioR A B C : ℝ) := by exact_mod_cast hr0
  set R : ℝ := (trioR A B C : ℝ) + 3 with hRdef
  have hR0 : 0 < R := by linarith
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  -- Step 1: `p < 230 R`
  have h230 : (p : ℝ) < 230 * R := by
    by_contra hc
    push Not at hc
    have : (230 : ℤ) * (trioR A B C + 3) ≤ p := by
      have : ((230 * (trioR A B C + 3) : ℤ) : ℝ) ≤ ((p : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact h.bad.2 (trio_lowDensity_unconditional A B C h.bad.1 this)
  -- Step 2: a good shift
  have htrip0 : trip A B C 0 = 0 := by
    unfold trip
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y, z⟩ hx h0
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    obtain ⟨hy, hz⟩ := Finset.mem_product.mp hx2
    exact hav x hx1 y hy z hz h0
  set τ := tauB ε with hτdef
  have hτ0 : 0 < τ := tauB_pos hε0
  have hτ1 : τ ≤ 1 := min_le_left _ _
  set M : ℕ := ⌈1 / τ⌉₊ with hMdef
  set m : ℕ := ⌊1 / τ ^ 2⌋₊ with hmdef
  have hM : 1 ≤ τ * M := by
    have h1 : 1 / τ ≤ (M : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hτ0] at h1
    linarith
  have hm : 1 < τ ^ 2 * (m + 1) := by
    have h1 : 1 / τ ^ 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  have hpM : M ^ m < p := by
    have : M ^ m + 1 ≤ p := le_trans (le_max_right _ _) hp
    omega
  obtain ⟨d, hd, hF1, hF2, hF3⟩ := exists_good_shift A B C htrip0 τ hτ0 hτ1 M m hM hm hpM
  -- Step 3: few zero triples in the shifted unions, then removal
  set κ : ℝ := ε / 3680 with hκdef
  have hκ0 : 0 < κ := by positivity
  have hshU := trip_shU_zero A B C htrip0 d
  have hT : (trip (shU A d) (shU B d) (shU C d) 0 : ℝ) <
      27 * SimpleGraph.triangleRemovalBound (κ / 27) * (p : ℝ) ^ 2 := by
    have h1 : (trip (shU A d) (shU B d) (shU C d) 0 : ℝ) ≤
        3 * (trip A B C (-d) : ℝ) + 3 * (trip A B C (-(2 * d)) : ℝ) + (trip A B C (-(3 * d)) : ℝ) := by
      exact_mod_cast hshU
    have h2 : τ ≤ 27 * SimpleGraph.triangleRemovalBound (κ / 27) / 147 := by
      have e : κ / 27 = ε / 99360 := by rw [hκdef]; ring
      rw [e]; exact min_le_right _ _
    have h3 : 147 * τ * (p : ℝ) ^ 2 ≤ 27 * SimpleGraph.triangleRemovalBound (κ / 27) * (p : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 147 * (p : ℝ) ^ 2)
      linarith
    linarith
  obtain ⟨D₁, D₂, D₃, hD₁, hD₂, hD₃, cD₁, cD₂, cD₃, havD⟩ :=
    removal_zmod κ hκ0 (shU A d) (shU B d) (shU C d) hT
  -- Step 4: the finite criterion with `h = ⌊κ p⌋`
  set hh : ℕ := ⌊κ * p⌋₊ with hhdef
  have hκp : 0 ≤ κ * p := by positivity
  have hD : ∀ D : Finset (ZMod p), (D.card : ℝ) ≤ κ * p → D.card ≤ hh := fun D hDc =>
    Nat.le_floor hDc
  have hhle : (hh : ℝ) ≤ κ * p := Nat.floor_le hκp
  -- `4h + 1 < v_X(d)` for each side
  obtain ⟨vA, vB, vC⟩ := h.runs_large P hab hbc ε hε0 hε1 hcon d hd
  have hp920 : 920 / ε ≤ (p : ℝ) := by
    have : ⌈920 / ε⌉₊ ≤ p := le_trans (le_max_left _ _) hp
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have h4h : 4 * (hh : ℝ) + 1 ≤ ε * R / 2 := by
    have e1 : 1 ≤ ε * p / 920 := by
      rw [div_le_iff₀ hε0] at hp920
      linarith
    have e2 : ε * p / 460 < ε * R / 2 := by nlinarith
    have e3 : 4 * (hh : ℝ) ≤ ε * p / 920 := by rw [hκdef] at hhle; linarith
    linarith
  have gain : ∀ (X D : Finset (ZMod p)), (D.card : ℝ) ≤ κ * p →
      ε * R / 2 < (X.card : ℝ) - ovl X d →
      X.card + 3 * hh + 1 ≤ (shU X d \ D).card ∧ (X \ (shU X d \ D)).card ≤ hh := by
    intro X D hDc hv
    have hDh := hD D hDc
    have hsd : (shU X d).card - D.card ≤ (shU X d \ D).card := Finset.le_card_sdiff _ _
    have hcs := card_shU X d
    have hovl : ovl X d ≤ X.card := ovl_le_card X d
    constructor
    · have hv' : 4 * (hh : ℝ) + 1 < (X.card : ℝ) - ovl X d := by linarith
      have hv'' : 4 * hh + 1 < X.card - ovl X d := by
        have : ((4 * hh + 1 : ℕ) : ℝ) < ((X.card - ovl X d : ℕ) : ℝ) := by
          rw [Nat.cast_sub hovl]; push_cast; linarith
        exact_mod_cast this
      have hcs' : (shU X d).card = 2 * X.card - ovl X d := by omega
      omega
    · have : X \ (shU X d \ D) ⊆ D := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_sdiff, not_and, not_not] at hx
        exact hx.2 (Finset.mem_union_left _ hx.1)
      exact (Finset.card_le_card this).trans hDh
  obtain ⟨gA, lA⟩ := gain A D₁ cD₁ vA
  obtain ⟨gB, lB⟩ := gain B D₂ cD₂ vB
  obtain ⟨gC, lC⟩ := gain C D₃ cD₃ vC
  obtain ⟨_, kB, _⟩ := h.finite_criterion hh havD lA lB lC gA gB gC
  -- Step 5: contradiction
  have kB' : (B.card : ℝ) ≤ (trioR A B C : ℝ) + 4 * hh := by exact_mod_cast kB
  have : 4 * (hh : ℝ) < ε * R := by nlinarith
  have hεR : 0 < ε * R := mul_pos hε0 hR0
  nlinarith

end LowDensity
