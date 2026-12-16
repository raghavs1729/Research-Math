/-
Reduction of the small-excess theorem to the finite propositions `FP r` (FP.lean): an extremal
failure with sorted sizes, excess `r ≤ 3` and `p > 29`, after labelling (item 10 of `Q`) and an
affine normalisation along a direction of largest overlap (item 5), satisfies every item of
`Q r A B`.

* `thr_mem_fourierTable`: every size triple allowed by `Q` has its line `(r, a, b, thr r a b)` in
  `fourierTable` (a Boolean check evaluated by the kernel);
* `sqOv`, `sqOv_eq_of_ov`: the sum `Σ_{t ≠ 0} ov X t ²` and its invariance under `t ↦ d t`;
* `Extremal.exists_labelled`: swap `A`, `B` when `|A| = |B|` and `B` has the larger sum;
* `Extremal.exists_normal`: normalise `A` so that `0 ∈ A`, `-1 ∉ A`, the step `1` has the largest
  overlap and at most `m` runs, and `0 ∈ B` (given a direction with at most `m` runs);
* `Extremal.q_of_normal`: all items of `Q r A B` for a sorted, labelled, normalised extremal
  failure;
* `Extremal.false_of_FP`: an extremal failure with sorted sizes, `trioR ≤ 3` and `p > 29`
  contradicts `FP`.
-/
import LowDensity.SmallExcess.FP
import LowDensity.SmallExcess.FourierSizes
import LowDensity.SmallExcess.SerraZemor
import LowDensity.SmallExcess.CheapOverlap
import LowDensity.SmallExcess.CheapConnected
import LowDensity.SmallExcess.CheapUnique
import LowDensity.SmallExcess.Normalize
import LowDensity.SmallExcess.CheapBridge

open Finset
open scoped Pointwise

namespace LowDensity.SmallExcess

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-! ### The size table -/

/-- Boolean form of the table check: every size triple `(r, a, b)` allowed by `Q` (`r ≤ 3`,
`r + 3 ≤ a ≤ b`, `a ≤ 2r + 4`, `b ≤ 2r + 5`) has the line `(r, a, b, thr r a b)` in
`fourierTable`. -/
def tableCheck : Bool :=
  (List.range 4).all fun r => (List.range 11).all fun a => (List.range 12).all fun b =>
    !(decide (r + 3 ≤ a ∧ a ≤ b ∧ a ≤ 2 * r + 4 ∧ b ≤ 2 * r + 5)) ||
      fourierTable.contains ((r : ℤ), a, b, ((thr r a b : ℕ) : ℤ))

theorem tableCheck_eq : tableCheck = true := by decide +kernel

theorem thr_mem_fourierTable {r a b : ℕ} (hr : r ≤ 3) (h1 : r + 3 ≤ a) (h2 : a ≤ b)
    (h3 : a ≤ 2 * r + 4) (h4 : b ≤ 2 * r + 5) :
    ((r : ℤ), a, b, ((thr r a b : ℕ) : ℤ)) ∈ fourierTable := by
  have h := tableCheck_eq
  unfold tableCheck at h
  simp only [List.all_eq_true, List.mem_range] at h
  have := h r (by omega) a (by omega) b (by omega)
  have hc : decide (r + 3 ≤ a ∧ a ≤ b ∧ a ≤ 2 * r + 4 ∧ b ≤ 2 * r + 5) = true :=
    decide_eq_true ⟨h1, h2, h3, h4⟩
  rw [hc] at this
  simpa using this

/-- A linear bound for the binomial coefficient in the Serra–Zémor hypothesis. -/
theorem choose_le {r : ℕ} (hr : r ≤ 3) : (r + 4).choose 2 ≤ 5 * r + 6 := by
  interval_cases r <;> decide

/-! ### Sums of squared overlaps -/

/-- `Σ_{t ≠ 0} ov X t ^ 2`. -/
def sqOv (X : Finset (ZMod p)) : ℕ := ∑ t ∈ Finset.univ.erase (0 : ZMod p), ov X t ^ 2

/-- The sum of squared overlaps is invariant under a dilation of the steps. -/
theorem sqOv_eq_of_ov {X Y : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0)
    (h : ∀ t, ov X t = ov Y (d * t)) : sqOv X = sqOv Y := by
  unfold sqOv
  apply Finset.sum_nbij' (fun t => d * t) (fun t => d⁻¹ * t)
  · intro t ht
    rw [Finset.mem_erase] at ht ⊢
    exact ⟨mul_ne_zero hd ht.1, Finset.mem_univ _⟩
  · intro t ht
    rw [Finset.mem_erase] at ht ⊢
    exact ⟨mul_ne_zero (inv_ne_zero hd) ht.1, Finset.mem_univ _⟩
  · intro t _
    simp only [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  · intro t _
    simp only [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  · intro t _
    simp only [h t]

/-! ### Labels -/

/-- Labelling (item 10 of `Q`): if `|A| = |B|`, the first member has the larger sum of squared
overlaps (otherwise swap `A` and `B`). -/
theorem Extremal.exists_labelled {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) :
    ∃ A' B' : Finset (ZMod p), Extremal A' B' C ∧ trioR A' B' C = trioR A B C ∧
      A'.card ≤ B'.card ∧ B'.card ≤ C.card ∧ (A'.card = B'.card → sqOv B' ≤ sqOv A') := by
  by_cases hs : A.card = B.card ∧ sqOv A < sqOv B
  · exact ⟨B, A, h.swap, by unfold trioR; ring, hs.1.ge, hs.1.le.trans hbc, fun _ => hs.2.le⟩
  · refine ⟨A, B, h, rfl, hab, hbc, fun he => ?_⟩
    by_contra hlt
    exact hs ⟨he, not_le.mp hlt⟩

/-! ### Normalisation -/

/-- Normalisation (item 5 of `Q`): given a direction with at most `m` runs of `A`, move to an
extremal failure with the same sizes and excess in which `0` starts a run of `A` in step `1`,
the step `1` has the largest overlap of `A` and at most `m` runs, and `0 ∈ B`; the labelling is
kept. -/
theorem Extremal.exists_normal {A B C : Finset (ZMod p)} (h : Extremal A B C) {m : ℕ}
    (hd₀ : ∃ d₀ : ZMod p, d₀ ≠ 0 ∧ runs A d₀ ≤ m)
    (hsq : A.card = B.card → sqOv B ≤ sqOv A) :
    ∃ A' B' C' : Finset (ZMod p), Extremal A' B' C' ∧ trioR A' B' C' = trioR A B C ∧
      A'.card = A.card ∧ B'.card = B.card ∧ C'.card = C.card ∧
      (0 : ZMod p) ∈ A' ∧ (-1 : ZMod p) ∉ A' ∧ runs A' 1 ≤ m ∧
      (∀ t : ZMod p, t ≠ 0 → ov A' t ≤ ov A' 1) ∧ (0 : ZMod p) ∈ B' ∧
      (A'.card = B'.card → sqOv B' ≤ sqOv A') := by
  classical
  obtain ⟨d₀, hd₀, hr₀⟩ := hd₀
  obtain ⟨hAne, hBne, hCne, hav, -, -, -⟩ := h.bad.1
  have hmem₀ : d₀ ∈ Finset.univ.erase (0 : ZMod p) :=
    Finset.mem_erase.mpr ⟨hd₀, Finset.mem_univ _⟩
  -- a direction of largest overlap
  obtain ⟨d, hdmem, hdmax⟩ :=
    Finset.exists_max_image (Finset.univ.erase (0 : ZMod p)) (ov A) ⟨d₀, hmem₀⟩
  have hd : d ≠ 0 := (Finset.mem_erase.mp hdmem).1
  have hrd : runs A d ≤ m := by
    have e1 := ov_add_runs A d
    have e2 := ov_add_runs A d₀
    have := hdmax d₀ hmem₀
    omega
  -- a run start of `A` in direction `d`
  have hstart : ∃ x ∈ A, x - d ∉ A := by
    by_contra hcon
    have hcon' : ∀ x ∈ A, x - d ∈ A := fun x hx => by
      by_contra hn
      exact hcon ⟨x, hx, hn⟩
    have hsub : A.image (fun x => x + -d) ⊆ A := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [← sub_eq_add_neg]
      exact hcon' x hx
    have heq : A.image (fun x => x + -d) = A :=
      Finset.eq_of_subset_of_card_le hsub
        (Finset.card_image_of_injective _ (add_left_injective (-d))).ge
    exact ne_univ_of_avoids hBne hCne hav
      (eq_univ_of_image_add_eq (neg_ne_zero.mpr hd) heq hAne)
  obtain ⟨x₀, hx₀, hx₀'⟩ := hstart
  obtain ⟨y₀, hy₀⟩ := hBne
  obtain ⟨A', B', C', h', hA', hB', -, cA, cB, cC, hr', -, ovA, ovB, -, runsA, -, -⟩ :=
    Extremal.normalize h hd x₀ y₀
  refine ⟨A', B', C', h', hr', cA, cB, cC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA', mul_zero, zero_add]
    exact hx₀
  · rw [hA', show d * (-1) + x₀ = x₀ - d by ring]
    exact hx₀'
  · rw [runsA, mul_one]
    exact hrd
  · intro t ht
    rw [ovA, ovA, mul_one]
    exact hdmax (d * t) (Finset.mem_erase.mpr ⟨mul_ne_zero hd ht, Finset.mem_univ _⟩)
  · rw [hB', mul_zero, zero_add]
    exact hy₀
  · intro he
    rw [sqOv_eq_of_ov hd ovA, sqOv_eq_of_ov hd ovB]
    exact hsq (by rw [← cA, ← cB]; exact he)

/-! ### The predicate `Q` -/

/-- Every item of `Q r A B` holds for a sorted, labelled and normalised extremal failure with
excess `r ≤ 3` at a prime `p > 29`. -/
theorem Extremal.q_of_normal {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    {r : ℕ} (hr3 : r ≤ 3) (hp : 29 < p) (hr : trioR A B C = r)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card)
    (h0A : (0 : ZMod p) ∈ A) (h1A : (-1 : ZMod p) ∉ A) (hrunsA : runs A 1 ≤ r + 2)
    (hmax : ∀ t : ZMod p, t ≠ 0 → ov A t ≤ ov A 1) (h0B : (0 : ZMod p) ∈ B)
    (hsq : A.card = B.card → sqOv B ≤ sqOv A) :
    Q r A B := by
  have hpp : p.Prime := Fact.out
  have hC : C = negCompl A B := h.eq_negCompl
  have hcard := h.card_add
  obtain ⟨hAne, hBne, hCne, hav, cA, cB, cC⟩ := h.bad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have dB := delta_nonneg (trioR A B C) B A C
  have dC := delta_nonneg (trioR A B C) C A B
  have hrdef : trioR A B C = (p : ℤ) - A.card - B.card - C.card := rfl
  have one_ne : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hsw : trioR B A C = trioR A B C := by unfold trioR; ring
  have hac : A.card ≤ C.card := hab.trans hbc
  -- item 4, cap for `A`
  have capA : ∀ t : ZMod p, t ≠ 0 → ov A t ≤ r + 2 := by
    intro t ht
    have := Extremal.ov_le_smallest h P hab hac t ht
    rw [hr] at this
    omega
  have hA1 := ov_add_runs A 1
  -- item 1, sizes
  have ha_ge : r + 3 ≤ A.card := by omega
  have ha_le : A.card ≤ 2 * r + 4 := by
    have := capA 1 one_ne
    omega
  have hb_le : B.card ≤ 2 * r + 5 := by
    have hp33 : p ≠ 33 := by
      rintro rfl
      norm_num at hpp
    by_cases hsmall : r = 3 ∧ p ≤ 33
    · omega
    · have hch := choose_le hr3
      obtain ⟨d', hd', hruns⟩ := serra_zemor r B A (by omega) (by omega) (by omega)
        (by rw [add_comm B A]; omega) (by rw [add_comm B A]; omega)
      have hovB := Extremal.ov_le_second h P hab hbc d' hd'
      have e := ov_add_runs B d'
      rw [hr] at hovB
      omega
  -- item 7
  have hovA1 : 1 ≤ ov A 1 := by omega
  obtain ⟨gB1, gC1⟩ := Extremal.runs_le_smallest h P hab hac 1 one_ne hovA1
  rw [hr] at gB1 gC1
  exact {
    size_a := ha_ge
    size_ab := hab
    size_bc := by rw [← hC]; exact hbc
    card_sum := by omega
    a_le := ha_le
    b_le := hb_le
    p_lt := by
      have := Extremal.p_lt_sizes h hab hbc (thr_mem_fourierTable hr3 ha_ge hab ha_le hb_le)
        hr rfl rfl
      exact_mod_cast this
    sat_A := by
      intro x hx
      by_contra hxA
      obtain ⟨b, hb, c, hc, e⟩ := h.saturated x hxA
      obtain ⟨a', ha', b', hb', e'⟩ := Finset.mem_add.mp (hx b hb)
      exact hav a' ha' b' hb' c hc (by rw [e']; exact e)
    sat_B := by
      intro y hy
      by_contra hyB
      obtain ⟨a, ha, c, hc, e⟩ := h.swap.saturated y hyB
      obtain ⟨a', ha', b', hb', e'⟩ := Finset.mem_add.mp (hy a ha)
      exact hav a' ha' b' hb' c hc (by rw [e']; linear_combination e)
    adm := by rw [← hC]; exact h.bad.1
    cap_A := capA
    cap_B := by
      intro t ht
      have := Extremal.ov_le_second h P hab hbc t ht
      rw [hr] at this
      omega
    cap_B_eq := by
      intro heq t ht
      have := Extremal.ov_le_second_of_eq h P heq hbc t ht
      rw [hr] at this
      omega
    zero_A := h0A
    neg_one_A := h1A
    runs_A := hrunsA
    ov_max := hmax
    zero_B := h0B
    rep_two := by
      intro hsize z hz
      exact Extremal.two_le_card_rep h P hab hbc (by rw [hr]; omega) z hz
    runs_B1 := gB1
    runs_C1 := by rw [← hC]; exact gC1
    couple_AB := by
      intro t ht h1
      obtain ⟨g, -⟩ := Extremal.runs_le_smallest h P hab hac t ht h1
      rw [hr] at g
      have e1 : (ov A t : ℤ) + runs A t = A.card := by exact_mod_cast ov_add_runs A t
      have e2 : (ov B t : ℤ) + runs B t = B.card := by exact_mod_cast ov_add_runs B t
      linarith
    couple_BA := by
      intro t ht h1
      have e1 : (ov A t : ℤ) + runs A t = A.card := by exact_mod_cast ov_add_runs A t
      have e2 : (ov B t : ℤ) + runs B t = B.card := by exact_mod_cast ov_add_runs B t
      by_cases heq : A.card = B.card
      · rw [ite_eq_left heq]
        obtain ⟨g, -⟩ := Extremal.runs_le_smallest h.swap P heq.ge hbc t ht h1
        rw [hsw, hr] at g
        linarith
      · rw [ite_eq_right heq]
        obtain ⟨g, -⟩ := Extremal.runs_le h.swap P t ht h1
        rw [hsw, hr] at g
        linarith
    conn := Extremal.connected_B h
    sq_label := hsq
    boundary := by
      intro ha hb x hx y hy hone
      exact Extremal.isTranslate_erase h P (by rw [hr]; omega) (by rw [hr]; omega) hbc hx hy
        hone }

/-! ### The contradiction -/

/-- An extremal failure with sorted sizes and excess `≤ 3` at a prime `p > 29` contradicts the
finite propositions `FP r`. -/
theorem Extremal.false_of_FP {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hFP : ∀ r : ℕ, r ≤ 3 → FP r) (hp : 29 < p) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr3 : trioR A B C ≤ 3) : False := by
  have P : Prop211 p := prop211_of_published' (prop211Published_of_int intThreeKFour)
  have hpp : p.Prime := Fact.out
  have hp30 : p ≠ 30 := by
    rintro rfl
    norm_num at hpp
  have hr0 : 0 ≤ trioR A B C := h.bad.zero_le_trioR
  obtain ⟨r, hr⟩ : ∃ r : ℕ, trioR A B C = r :=
    ⟨(trioR A B C).toNat, (Int.toNat_of_nonneg hr0).symm⟩
  have hr3' : r ≤ 3 := by omega
  -- labels
  obtain ⟨A₁, B₁, h₁, hr₁, hab₁, hbc₁, hsq₁⟩ := Extremal.exists_labelled h hab hbc
  -- a direction with at most `r + 2` runs of `A₁` (Serra–Zémor)
  obtain ⟨hA₁ne, hB₁ne, hCne, hav₁, cA₁, cB₁, cC₁⟩ := h₁.bad.1
  have hrdef₁ : trioR A₁ B₁ C = (p : ℤ) - A₁.card - B₁.card - C.card := rfl
  have hcard₁ := h₁.card_add
  have dA := delta_nonneg (trioR A₁ B₁ C) A₁ B₁ C
  have dC := delta_nonneg (trioR A₁ B₁ C) C A₁ B₁
  have hch := choose_le hr3'
  have hd₀ := serra_zemor r A₁ B₁ (by omega) (by omega) (by omega) (by omega) (by omega)
  -- normalisation
  obtain ⟨A₂, B₂, C₂, h₂, hr₂, cA, cB, cC, h0A, h1A, hrunsA, hmax, h0B, hsq₂⟩ :=
    Extremal.exists_normal h₁ hd₀ hsq₁
  have hQ : Q r A₂ B₂ := Extremal.q_of_normal h₂ P hr3' hp (by rw [hr₂, hr₁, hr])
    (by omega) (by omega) h0A h1A hrunsA hmax h0B hsq₂
  have hs := hFP r hr3' p hp A₂ B₂ hQ
  apply h₂.bad.2
  rw [hr₂, hr₁, hr, h₂.eq_negCompl]
  exact hs

end LowDensity.SmallExcess

#print axioms LowDensity.SmallExcess.tableCheck_eq
#print axioms LowDensity.SmallExcess.thr_mem_fourierTable
#print axioms LowDensity.SmallExcess.sqOv_eq_of_ov
#print axioms LowDensity.SmallExcess.Extremal.exists_labelled
#print axioms LowDensity.SmallExcess.Extremal.exists_normal
#print axioms LowDensity.SmallExcess.Extremal.q_of_normal
#print axioms LowDensity.SmallExcess.Extremal.false_of_FP
