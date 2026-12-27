import P.Bridge.Windows.AboveGridCfg
import P.Bridge.Windows.FoldFinite

/-!
# Fold: window counts as counts of integer lifts

For a multiplier `m` and `Y ⊆ ℤ/p`, the integer `N` is a *lift* of `Y` (`Lf m n Y N`) if
`N ≡ m a (mod p)` for some `a ∈ Y`. The window count `cnt m n Y t₂ - cnt m n Y t₁` is the number of
lifts in `[⌈t₁ p⌉, ⌈t₂ p⌉)` (`cnt_sub_eq_card`), lifts of `Y₁` and `Y₂` add to lifts of `Y₁ + Y₂`
(`lf_add`), and divided by `α p` these counts converge to the increments of the limit primitives
`Φ` (`tendsto_lifts`). Also the elementary passage to the limit `le_of_ev` and the shift of a
counted window `card_filter_le_shift`.
-/

open Finset Filter Topology
open scoped Pointwise

namespace BridgePlan.Above.Fold

open LowDensity Windows

variable {F : FailSeq}

/-- `N` is a lift of `Y` for the multiplier `m`. -/
def Lf (m : (n : ℕ) → ZMod (F.p n)) (n : ℕ) (Y : Finset (ZMod (F.p n))) (N : ℤ) : Prop :=
  (N : ZMod (F.p n)) ∈ Y.image (m n * ·)

instance (m : (n : ℕ) → ZMod (F.p n)) (n : ℕ) (Y : Finset (ZMod (F.p n))) :
    DecidablePred (Lf m n Y) := fun N => by unfold Lf; infer_instance

/-- Lifts of `Y` in `[⌈t₁ p⌉, ⌈t₂ p⌉)`. -/
noncomputable def lifts (m : (n : ℕ) → ZMod (F.p n)) (n : ℕ) (Y : Finset (ZMod (F.p n))) (t1 t2 : ℝ) :
    Finset ℤ :=
  (Finset.Ico ⌈t1 * F.p n⌉ ⌈t2 * F.p n⌉).filter (Lf m n Y)

variable (m : (n : ℕ) → ZMod (F.p n))

theorem lf_add {n : ℕ} {Y1 Y2 Z : Finset (ZMod (F.p n))} (hsum : ∀ a ∈ Y1, ∀ b ∈ Y2, a + b ∈ Z)
    {N1 N2 : ℤ} (h1 : Lf m n Y1 N1) (h2 : Lf m n Y2 N2) : Lf m n Z (N1 + N2) := by
  obtain ⟨a, ha, ea⟩ := mem_image.1 h1
  obtain ⟨b, hb, eb⟩ := mem_image.1 h2
  refine mem_image.2 ⟨a + b, hsum a ha b hb, ?_⟩
  push_cast
  rw [← ea, ← eb]; ring

/-- One residue: its lifts in `[⌈t₁ p⌉, ⌈t₂ p⌉)` number `cw`. -/
theorem cw_eq_card (n : ℕ) (y : ZMod (F.p n)) {t1 t2 : ℝ} (h : t1 ≤ t2) :
    cw m n y t1 t2 = (((Finset.Ico ⌈t1 * F.p n⌉ ⌈t2 * F.p n⌉).filter
      (fun N : ℤ => (N : ZMod (F.p n)) = m n * y)).card : ℤ) := by
  haveI : NeZero (F.p n) := ⟨(p_pos n).ne'⟩
  have hp := p_pos' (F := F) n
  set v : ℕ := (m n * y).val
  set A := ⌈t1 * (F.p n)⌉
  set B := ⌈t2 * (F.p n)⌉
  have hAB : A ≤ B := Int.ceil_mono (by nlinarith)
  have hph : ph m n y = (v : ℝ) / (F.p n) := rfl
  rw [cw, hph, ceil_sub_div_eq (p_pos n), ceil_sub_div_eq (p_pos n)]
  set jA := ⌈((A : ℝ) - v) / (F.p n)⌉
  set jB := ⌈((B : ℝ) - v) / (F.p n)⌉
  have hjAB : jA ≤ jB := Int.ceil_mono (div_le_div_of_nonneg_right (by
    have : (A : ℝ) ≤ B := by exact_mod_cast hAB
    linarith) hp.le)
  have e : (Finset.Ico A B).filter (fun N : ℤ => (N : ZMod (F.p n)) = m n * y) =
      (Finset.Ico jA jB).image (fun j : ℤ => (v : ℤ) + j * (F.p n)) := by
    ext N
    simp only [mem_filter, Finset.mem_Ico, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h3' : ((v : ℤ) : ZMod (F.p n)) = ((N : ℤ) : ZMod (F.p n)) := by
        rw [h3]; push_cast; exact ZMod.natCast_zmod_val _
      obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3'
      refine ⟨j, ⟨?_, ?_⟩, by linarith⟩
      · apply Int.ceil_le.2
        rw [div_le_iff₀ hp]
        have : (A : ℝ) ≤ N := by exact_mod_cast h1
        have hN : (N : ℝ) = v + (F.p n) * j := by
          have := congrArg (fun z : ℤ => (z : ℝ)) hj; push_cast at this; linarith
        rw [hN] at this; linarith
      · apply Int.lt_ceil.2
        rw [lt_div_iff₀ hp]
        have : (N : ℝ) < B := by exact_mod_cast h2
        have hN : (N : ℝ) = v + (F.p n) * j := by
          have := congrArg (fun z : ℤ => (z : ℝ)) hj; push_cast at this; linarith
        rw [hN] at this; linarith
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have := Int.ceil_le.1 h1
        rw [div_le_iff₀ hp] at this
        have : (A : ℝ) ≤ ((v : ℤ) + j * (F.p n) : ℤ) := by push_cast; linarith
        exact_mod_cast this
      · have := Int.lt_ceil.1 h2
        rw [lt_div_iff₀ hp] at this
        have : (((v : ℤ) + j * (F.p n) : ℤ) : ℝ) < B := by push_cast; linarith
        exact_mod_cast this
      · push_cast
        rw [ZMod.natCast_self, mul_zero, add_zero]
        exact ZMod.natCast_zmod_val _
  rw [e, card_image_of_injective _ (fun a b hab => by
    have : a * ((F.p n) : ℤ) = b * (F.p n) := by simpa using hab
    exact mul_right_cancel₀ (by exact_mod_cast (p_pos n).ne') this)]
  rw [Int.card_Ico_of_le _ _ hjAB]

/-- **Window counts are counts of lifts.** -/
theorem cnt_sub_eq_card (n : ℕ) (hm : m n ≠ 0) (Y : Finset (ZMod (F.p n))) {t1 t2 : ℝ}
    (h : t1 ≤ t2) : cnt m n Y t2 - cnt m n Y t1 = ((lifts m n Y t1 t2).card : ℤ) := by
  letI := F.fact n
  rw [cnt_sub, Finset.sum_congr rfl (fun y _ => cw_eq_card m n y h)]
  have e : lifts m n Y t1 t2 = Y.biUnion (fun y =>
      (Finset.Ico ⌈t1 * F.p n⌉ ⌈t2 * F.p n⌉).filter (fun N : ℤ => (N : ZMod (F.p n)) = m n * y)) := by
    ext N
    simp only [lifts, Lf, mem_filter, mem_biUnion, mem_image]
    constructor
    · rintro ⟨hN, y, hy, e⟩; exact ⟨y, hy, hN, e.symm⟩
    · rintro ⟨y, hy, hN, e⟩; exact ⟨hN, y, hy, e.symm⟩
  rw [e, card_biUnion]
  · push_cast; rfl
  · intro y _ y' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro N h1 h2
    have := (mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2
    exact hne (mul_left_cancel₀ hm this)

variable (hG : GoodLimit F)

/-- Counts of lifts, normalized, converge to the increments of `Φ`. -/
theorem tendsto_lifts (hm : ∀ᶠ n in Uf, m n ≠ 0) (Y : (n : ℕ) → Finset (ZMod (F.p n))) {x1 x2 : ℝ}
    (h : x1 ≤ x2) :
    Tendsto (fun n => ((lifts m n (Y n) (hG.α * x1) (hG.α * x2)).card : ℝ) / (hG.α * F.p n)) Uf
      (𝓝 (Φ hG m Y x2 - Φ hG m Y x1)) := by
  have ha := alpha_pos hG
  refine ((tendsto_Φ hG m Y x2).sub (tendsto_Φ hG m Y x1)).congr' ?_
  filter_upwards [hm] with n hn
  rw [← sub_div]
  congr 1
  have := cnt_sub_eq_card m n hn (Y n) (mul_le_mul_of_nonneg_left h ha.le)
  exact_mod_cast this

/-- Passage to the limit with an error `c/(α p)`. -/
theorem le_of_ev {f : ℕ → ℝ} {a b c : ℝ} (hf : Tendsto f Uf (𝓝 a))
    (h : ∀ᶠ n in Uf, f n ≤ b + c / (hG.α * F.p n)) : a ≤ b := by
  have ha := alpha_pos hG
  have hc : Tendsto (fun n => b + c / (hG.α * F.p n)) Uf (𝓝 (b + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_p.const_mul_atTop ha))
  rw [add_zero] at hc
  exact le_of_tendsto_of_tendsto hf hc h

/-- Shift of a counted window. -/
theorem card_filter_le_shift {P Q : ℤ → Prop} [DecidablePred P] [DecidablePred Q] {A B c1 c2 s : ℤ}
    (h1 : c1 + s ≤ A) (h2 : B ≤ c2 + s) (hPQ : ∀ N, A ≤ N → N < B → P N → Q (N - s)) :
    ((Finset.Ico A B).filter P).card ≤ ((Finset.Ico c1 c2).filter Q).card := by
  apply card_le_card_of_injOn (fun N => N - s)
  · intro N hN
    simp only [coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hN ⊢
    exact ⟨⟨by omega, by omega⟩, hPQ N hN.1.1 hN.1.2 hN.2⟩
  · intro x _ y _ hxy
    simp only at hxy
    omega

end BridgePlan.Above.Fold
