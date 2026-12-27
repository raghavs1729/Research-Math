import P.Bridge.Windows.AboveGridCfg

/-!
# Above four: masses on arcs from finite data, and the restart by minimality

* `mass_arc`: if, for every `η > 0`, eventually all but `η α p` points of `Y` have a lift within `η`
  of an arc `[P n, P n + ℓ]`, then the limit primitive of `Y` has its full mass on one arc of
  length `ℓ`.
* `restart`: (w5 Lemma P0 and the case `a = b = 2`, `E > 0`) if `A` and `B` carry their mass on arcs
  of lengths `a`, `b` and `S = A + B` has mass `σ < 3` on the sum arc, there is a new multiplier whose
  configuration puts `A` and `B` on arcs of length `σ - 1` (minimality of the failures: the trio of
  the retained parts is admissible of smaller excess, hence solved).
-/

open Finset Filter Topology Set
open scoped Pointwise

namespace BridgePlan.Above

open LowDensity Windows

variable {F : FailSeq} (hG : GoodLimit F)

/-! ### Elementary window facts -/

lemma cw_le_one {m : (n : ℕ) → ZMod (F.p n)} (n : ℕ) (y : ZMod (F.p n)) {t₁ t₂ : ℝ}
    (h : t₂ ≤ t₁ + 1) : cw m n y t₁ t₂ ≤ 1 := by
  rw [cw]
  have := Int.ceil_mono (show t₂ - ph m n y ≤ t₁ - ph m n y + (1 : ℤ) by push_cast; linarith)
  rw [Int.ceil_add_intCast] at this; omega

lemma one_le_cw {m : (n : ℕ) → ZMod (F.p n)} (n : ℕ) (y : ZMod (F.p n)) {t₁ t₂ : ℝ} (j : ℤ)
    (h1 : t₁ ≤ ph m n y + j) (h2 : ph m n y + j < t₂) : 1 ≤ cw m n y t₁ t₂ := by
  rw [cw]
  have a1 : ⌈t₁ - ph m n y⌉ ≤ j := Int.ceil_le.2 (by linarith)
  have a2 : j < ⌈t₂ - ph m n y⌉ := Int.lt_ceil.2 (by linarith)
  omega

lemma cw_eq_zero {m : (n : ℕ) → ZMod (F.p n)} (n : ℕ) (y : ZMod (F.p n)) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (h : ∀ j : ℤ, ¬ (t₁ ≤ ph m n y + j ∧ ph m n y + j < t₂)) : cw m n y t₁ t₂ = 0 := by
  by_contra hne
  have h0 := cw_nonneg m n y ht
  have : 1 ≤ cw m n y t₁ t₂ := by omega
  rw [cw] at this
  apply h ⌈t₁ - ph m n y⌉
  constructor
  · linarith [Int.le_ceil (t₁ - ph m n y)]
  · have := Int.lt_ceil.1 (show ⌈t₁ - ph m n y⌉ < ⌈t₂ - ph m n y⌉ by omega); linarith

/-! ### Mass on an arc from finite data -/

/-- A count bound by a multiple of `α p` passes to the limit primitive. -/
lemma Φ_le_of_cnt_le (m : (n : ℕ) → ZMod (F.p n)) (Y : (n : ℕ) → Finset (ZMod (F.p n)))
    {x y K : ℝ} (h : ∀ᶠ n in Uf, ((cnt m n (Y n) (hG.α * y) - cnt m n (Y n) (hG.α * x) : ℤ) : ℝ) ≤
      K * (hG.α * F.p n)) : Φ hG m Y y - Φ hG m Y x ≤ K := by
  have ha := alpha_pos hG
  apply le_of_tendsto_of_tendsto ((tendsto_Φ hG m Y y).sub (tendsto_Φ hG m Y x)) tendsto_const_nhds
  filter_upwards [h] with n hn
  have hp := p_pos' (F := F) n
  rw [← sub_div, div_le_iff₀ (by positivity)]
  push_cast at hn; exact hn

/-- A count lower bound by a multiple of `α p` passes to the limit primitive. -/
lemma Φ_ge_of_cnt_ge (m : (n : ℕ) → ZMod (F.p n)) (Y : (n : ℕ) → Finset (ZMod (F.p n)))
    {x y K : ℝ} (h : ∀ᶠ n in Uf, K * (hG.α * F.p n) ≤
      ((cnt m n (Y n) (hG.α * y) - cnt m n (Y n) (hG.α * x) : ℤ) : ℝ)) :
    K ≤ Φ hG m Y y - Φ hG m Y x := by
  have ha := alpha_pos hG
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ((tendsto_Φ hG m Y y).sub (tendsto_Φ hG m Y x))
  filter_upwards [h] with n hn
  have hp := p_pos' (F := F) n
  rw [← sub_div, le_div_iff₀ (by positivity)]
  push_cast at hn; exact hn

/-- Eventual strict count bound from a strict limit bound. -/
lemma eventually_cnt_lt (m : (n : ℕ) → ZMod (F.p n)) (Y : (n : ℕ) → Finset (ZMod (F.p n)))
    {x y K : ℝ} (h : Φ hG m Y y - Φ hG m Y x < K) :
    ∀ᶠ n in Uf, ((cnt m n (Y n) (hG.α * y) - cnt m n (Y n) (hG.α * x) : ℤ) : ℝ) <
      K * (hG.α * F.p n) := by
  have ha := alpha_pos hG
  have := ((tendsto_Φ hG m Y y).sub (tendsto_Φ hG m Y x)).eventually (gt_mem_nhds h)
  filter_upwards [this] with n hn
  have hp := p_pos' (F := F) n
  rw [← sub_div, div_lt_iff₀ (by positivity)] at hn
  push_cast; exact hn

open Classical in
/-- **Mass on an arc.** -/
theorem mass_arc (m : (n : ℕ) → ZMod (F.p n))
    (Y : (n : ℕ) → Finset (ZMod (F.p n))) (tot : ℝ)
    (hper : ∀ x, Φ hG m Y (x + 1 / hG.α) = Φ hG m Y x + tot)
    (hlip : ∀ x y, x ≤ y → Φ hG m Y y - Φ hG m Y x ≤ y - x) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ < 1 / hG.α) (P : ℕ → ℝ) (hP : ∀ n, 0 ≤ P n ∧ P n ≤ 1 / hG.α)
    (hbad : ∀ η > 0, ∀ᶠ n in Uf, (((Y n).filter (fun a => ¬ ∃ j : ℤ,
      P n - η ≤ (ph m n a + j) / hG.α ∧ (ph m n a + j) / hG.α ≤ P n + ℓ + η)).card : ℝ) ≤
        η * (hG.α * F.p n)) :
    ∃ c, Φ hG m Y (c + ℓ) - Φ hG m Y c = tot := by
  have ha := alpha_pos hG
  set L := 1 / hG.α with hL
  have hLα : hG.α * L = 1 := by rw [hL]; field_simp
  set c := ulim P
  have hc : Tendsto P Uf (𝓝 c) := by
    apply tendsto_ulim L
    filter_upwards with n
    rw [abs_of_nonneg (hP n).1]; exact (hP n).2
  refine ⟨c, ?_⟩
  have hmono : Φ hG m Y (c + ℓ) ≤ Φ hG m Y (c + L) := Φ_mono hG m Y (by linarith)
  -- the mass outside `[c, c + ℓ]` is at most `7η` for every small `η`
  have hout : ∀ η > 0, η < (L - ℓ) / 8 → Φ hG m Y (c + L) - Φ hG m Y (c + ℓ) ≤ 7 * η := by
    intro η hη hηs
    have key := Φ_le_of_cnt_le hG m Y (x := c + ℓ + 3 * η) (y := c + L - 3 * η) (K := η) (by
      filter_upwards [hbad η hη, hc.eventually (Metric.ball_mem_nhds c hη)] with n hn hcn
      rw [Real.dist_eq, abs_lt] at hcn
      rw [cnt_sub]
      refine le_trans ?_ hn
      rw [← sum_filter_add_sum_filter_not (Y n) (fun a => ¬ ∃ j : ℤ,
        P n - η ≤ (ph m n a + j) / hG.α ∧ (ph m n a + j) / hG.α ≤ P n + ℓ + η)]
      have hgood : ∑ a ∈ (Y n).filter (fun a => ¬ ¬ ∃ j : ℤ,
          P n - η ≤ (ph m n a + j) / hG.α ∧ (ph m n a + j) / hG.α ≤ P n + ℓ + η),
          cw m n a (hG.α * (c + ℓ + 3 * η)) (hG.α * (c + L - 3 * η)) = 0 := by
        refine sum_eq_zero fun a hamem => ?_
        rw [mem_filter, not_not] at hamem
        obtain ⟨j, hj1, hj2⟩ := hamem.2
        apply cw_eq_zero n a (by nlinarith)
        rintro j' ⟨h1, h2⟩
        rw [le_div_iff₀ ha] at hj1; rw [div_le_iff₀ ha] at hj2
        have e1 : ((j' - j : ℤ) : ℝ) > 0 := by push_cast; nlinarith
        have e2 : ((j' - j : ℤ) : ℝ) < 1 := by push_cast; nlinarith
        have f1 : (0 : ℤ) < j' - j := by exact_mod_cast e1
        have f2 : j' - j < (1 : ℤ) := by exact_mod_cast e2
        omega
      rw [hgood, add_zero]
      have : (∑ a ∈ (Y n).filter (fun a => ¬ ∃ j : ℤ,
          P n - η ≤ (ph m n a + j) / hG.α ∧ (ph m n a + j) / hG.α ≤ P n + ℓ + η),
          cw m n a (hG.α * (c + ℓ + 3 * η)) (hG.α * (c + L - 3 * η)) : ℤ) ≤
          ((Y n).filter (fun a => ¬ ∃ j : ℤ,
          P n - η ≤ (ph m n a + j) / hG.α ∧ (ph m n a + j) / hG.α ≤ P n + ℓ + η)).card := by
        rw [card_eq_sum_ones, Nat.cast_sum]
        exact sum_le_sum fun a _ => by
          simpa using cw_le_one n a (by nlinarith [mul_nonneg ha.le (show 0 ≤ ℓ + 6 * η by linarith)])
      exact_mod_cast this)
    have l1 := hlip (c + L - 3 * η) (c + L) (by linarith)
    have l2 := hlip (c + ℓ) (c + ℓ + 3 * η) (by linarith)
    linarith
  have h0 : Φ hG m Y (c + L) - Φ hG m Y (c + ℓ) ≤ 0 := by
    apply le_of_forall_pos_lt_add
    intro δ hδ
    set η := min (δ / 8) ((L - ℓ) / 16) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    have := hout η hη0 (by have := min_le_right (δ / 8) ((L - ℓ) / 16); linarith)
    have := min_le_left (δ / 8) ((L - ℓ) / 16)
    linarith
  have := hper c
  linarith

/-! ### The restart -/

/-- Phase for a single multiplier. -/
noncomputable def ph1 {p : ℕ} (k a : ZMod p) : ℝ := ((k * a).val : ℝ) / p

lemma ph_eq_ph1 (m : (n : ℕ) → ZMod (F.p n)) (n : ℕ) (a : ZMod (F.p n)) : ph m n a = ph1 (m n) a := rfl

/-- Lifts along a progression of difference `d`, in the coordinates of `d⁻¹`. -/
lemma lift_prog {p : ℕ} [Fact p.Prime] (d a0 : ZMod p) (hd : d ≠ 0) (i : ℕ) :
    ∃ j : ℤ, ph1 d⁻¹ (a0 + i * d) + j = ph1 d⁻¹ a0 + i / p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e : d⁻¹ * (a0 + i * d) = d⁻¹ * a0 + (i : ZMod p) := by
    rw [mul_add, mul_comm (i : ZMod p) d, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  rw [ph1, ph1, e, ZMod.val_add, ZMod.val_natCast]
  set u := (d⁻¹ * a0).val
  have h1 := Nat.mod_add_div (u + i % p) p
  have h2 := Nat.mod_add_div i p
  refine ⟨((u + i % p) / p : ℕ) + (i / p : ℕ), ?_⟩
  have e1 : (((u + i % p) % p : ℕ) : ℝ) + p * ((u + i % p) / p : ℕ) = u + ((i % p : ℕ) : ℝ) := by
    exact_mod_cast h1
  have e2 : ((i % p : ℕ) : ℝ) + p * ((i / p : ℕ) : ℝ) = i := by exact_mod_cast h2
  rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast]
  field_simp
  linarith

open Classical in
/-- Number of points of `Y` with no lift (in units `1/α`) in `[P, P + ℓ]` for the multiplier `k`. -/
noncomputable def badCount {p : ℕ} (k : ZMod p) (Y : Finset (ZMod p)) (α P ℓ : ℝ) : ℕ :=
  (Y.filter fun a => ¬ ∃ j : ℤ, P ≤ (ph1 k a + j) / α ∧ (ph1 k a + j) / α ≤ P + ℓ).card

open Classical in
lemma badCount_le_of_subset {p : ℕ} (k : ZMod p) (Y Y' : Finset (ZMod p)) (α P ℓ : ℝ)
    (h : ∀ a ∈ Y', ∃ j : ℤ, P ≤ (ph1 k a + j) / α ∧ (ph1 k a + j) / α ≤ P + ℓ) :
    badCount k Y α P ℓ ≤ (Y \ Y').card := by
  rw [badCount]
  apply Finset.card_le_card
  intro a ha
  rw [mem_filter] at ha
  rw [Finset.mem_sdiff]
  exact ⟨ha.1, fun h' => ha.2 (h a h')⟩

open Classical in
lemma badCount_mono {p : ℕ} (k : ZMod p) (Y : Finset (ZMod p)) (α P ℓ P' ℓ' : ℝ) (hP : P' ≤ P)
    (hℓ : P + ℓ ≤ P' + ℓ') : badCount k Y α P' ℓ' ≤ badCount k Y α P ℓ := by
  rw [badCount, badCount]
  apply Finset.card_le_card
  intro a ha
  rw [mem_filter] at ha ⊢
  refine ⟨ha.1, fun ⟨j, h1, h2⟩ => ha.2 ⟨j, by linarith, by linarith⟩⟩

end BridgePlan.Above
