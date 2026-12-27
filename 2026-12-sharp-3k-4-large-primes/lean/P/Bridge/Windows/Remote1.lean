import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Remote points, finite part 1: effective ends, contacts, full windows (w5 4.7, "Grid set-up", "Contacts")

Integer sets `P ⊆ ℤ` with two walls `N < N'`. With `n_L = |P ∩ (-∞,N]|`, `n_R = |P ∩ [N',∞)|`, the
*effective start* is `s = N + 1 - n_L` and the *effective end* `f = N' + n_R - 1` (w5: `c + ℓ`, `d + ϱ`);
the *middle holes* are the integers strictly between the walls missing from `P`. Then
`|P| = f - s + 1 - holes` (`card_eq`).

*Contact* (`contact`, `contact_eff`): if `m₁ + y + z ≠ Q` for `y ∈ P₂`, `z ∈ P₃`, and the integers in
question lie below the walls, then `Q + 1 ≤ m₁ + s₂ + s₃`; equality forces full start windows
(`full_eff`). The end versions follow by negation (`contact_end_eff`, `full_end_eff`).
-/

namespace BridgePlan.Windows.Remote

open Finset

/-- Points of `P` up to the wall `N`. -/
def nL (P : Finset ℤ) (N : ℤ) : ℕ := (P.filter (· ≤ N)).card

/-- Points of `P` from the wall `N'` on. -/
def nR (P : Finset ℤ) (N' : ℤ) : ℕ := (P.filter (N' ≤ ·)).card

/-- Points strictly between the walls. -/
def nM (P : Finset ℤ) (N N' : ℤ) : ℕ := (P.filter (fun x => N < x ∧ x < N')).card

/-- Effective start. -/
def sEff (P : Finset ℤ) (N : ℤ) : ℤ := N + 1 - nL P N

/-- Effective end. -/
def fEff (P : Finset ℤ) (N' : ℤ) : ℤ := N' + nR P N' - 1

/-- Middle holes. -/
def holes (P : Finset ℤ) (N N' : ℤ) : ℤ := (N' - N - 1) - nM P N N'

lemma card_split (P : Finset ℤ) {N N' : ℤ} (h : N < N') :
    P.card = nL P N + nM P N N' + nR P N' := by
  have h1 := Finset.card_filter_add_card_filter_not (s := P) (fun x => x ≤ N)
  have h2 := Finset.card_filter_add_card_filter_not (s := P.filter (fun x => ¬ x ≤ N))
    (fun x => x < N')
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have e1 : P.filter (fun x => ¬ x ≤ N ∧ x < N') = P.filter (fun x => N < x ∧ x < N') :=
    Finset.filter_congr (fun x _ => by constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, b⟩)
  have e2 : P.filter (fun x => ¬ x ≤ N ∧ ¬ x < N') = P.filter (fun x => N' ≤ x) :=
    Finset.filter_congr (fun x _ => by constructor <;> intro hx <;> omega)
  rw [e1, e2] at h2
  unfold nL nM nR
  omega

lemma card_eq (P : Finset ℤ) {N N' : ℤ} (h : N < N') :
    (P.card : ℤ) = fEff P N' - sEff P N + 1 - holes P N N' := by
  have := card_split P h
  unfold fEff sEff holes
  push_cast [this]
  ring

lemma nM_le (P : Finset ℤ) {N N' : ℤ} (h : N < N') : (nM P N N' : ℤ) ≤ N' - N - 1 := by
  have hs : P.filter (fun x => N < x ∧ x < N') ⊆ Finset.Ioo N N' := by
    intro x hx; rw [Finset.mem_filter] at hx; exact Finset.mem_Ioo.2 hx.2
  have := Finset.card_le_card hs
  rw [Int.card_Ioo] at this
  unfold nM
  omega

lemma holes_nonneg (P : Finset ℤ) {N N' : ℤ} (h : N < N') : 0 ≤ holes P N N' := by
  have := nM_le P h; unfold holes; omega

lemma nL_le {P : Finset ℤ} {lo N : ℤ} (hlo : ∀ x ∈ P, lo ≤ x) (hN : lo ≤ N + 1) :
    (nL P N : ℤ) ≤ N + 1 - lo := by
  have hs : P.filter (· ≤ N) ⊆ Finset.Icc lo N := by
    intro x hx; rw [Finset.mem_filter] at hx; exact Finset.mem_Icc.2 ⟨hlo x hx.1, hx.2⟩
  have := Finset.card_le_card hs
  rw [Int.card_Icc] at this
  unfold nL
  omega

lemma sEff_ge {P : Finset ℤ} {lo N : ℤ} (hlo : ∀ x ∈ P, lo ≤ x) (hN : lo ≤ N + 1) :
    lo ≤ sEff P N := by
  have := nL_le hlo hN; unfold sEff; omega

lemma sEff_le (P : Finset ℤ) (N : ℤ) : sEff P N ≤ N + 1 := by unfold sEff; omega

lemma sEff_of_empty {P : Finset ℤ} {N : ℤ} (h : P.filter (· ≤ N) = ∅) : sEff P N = N + 1 := by
  unfold sEff nL; rw [h]; simp

/-- **Contact** (w5 "Contacts", start version, first place an actual point `m₁`). -/
theorem contact {P₂ P₃ : Finset ℤ} {Q m₁ lo₂ lo₃ N₂ N₃ : ℤ} (h₂ : ∀ y ∈ P₂, lo₂ ≤ y)
    (h₃ : ∀ z ∈ P₃, lo₃ ≤ z) (hN₂ : lo₂ ≤ N₂ + 1) (hN₃ : lo₃ ≤ N₃ + 1)
    (hav : ∀ y ∈ P₂, ∀ z ∈ P₃, m₁ + y + z ≠ Q) (r₂ : Q - m₁ - lo₃ ≤ N₂) (r₃ : Q - m₁ - lo₂ ≤ N₃) :
    Q + 1 ≤ m₁ + sEff P₂ N₂ + sEff P₃ N₃ := by
  have hsub : Finset.Icc lo₂ (Q - m₁ - lo₃) ⊆
      (Finset.Icc lo₂ N₂ \ P₂) ∪ (Finset.Icc lo₃ N₃ \ P₃).image (fun z => Q - m₁ - z) := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    by_cases hyP : y ∈ P₂
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨Q - m₁ - y, ?_, by ring⟩)
      refine Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, fun hz => hav y hyP _ hz (by ring)⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨hy.1, by omega⟩, hyP⟩)
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))
  have cH : ∀ {P : Finset ℤ} {lo N : ℤ}, (∀ x ∈ P, lo ≤ x) → lo ≤ N + 1 →
      ((Finset.Icc lo N \ P).card : ℤ) = sEff P N - lo := by
    intro P lo N hlo hN
    have e : Finset.Icc lo N ∩ P = P.filter (· ≤ N) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, b⟩, c⟩; exact ⟨c, b⟩
      · rintro ⟨c, b⟩; exact ⟨⟨hlo x c, b⟩, c⟩
    have := Finset.card_sdiff_add_card_inter (Finset.Icc lo N) P
    rw [e, Int.card_Icc] at this
    unfold sEff nL
    omega
  have e2 := cH h₂ hN₂
  have e3 := cH h₃ hN₃
  have hI := Int.card_Icc lo₂ (Q - m₁ - lo₃)
  have g2 := sEff_ge h₂ hN₂
  have g3 := sEff_ge h₃ hN₃
  omega

/-- Contact with an effective first place. -/
theorem contact_eff {P₁ P₂ P₃ : Finset ℤ} {Q lo₁ lo₂ lo₃ N₁ N₂ N₃ : ℤ} (h₁ : ∀ x ∈ P₁, lo₁ ≤ x)
    (h₂ : ∀ y ∈ P₂, lo₂ ≤ y) (h₃ : ∀ z ∈ P₃, lo₃ ≤ z) (hN₂ : lo₂ ≤ N₂ + 1) (hN₃ : lo₃ ≤ N₃ + 1)
    (hav : ∀ x ∈ P₁, ∀ y ∈ P₂, ∀ z ∈ P₃, x + y + z ≠ Q) (r₂ : Q - lo₁ - lo₃ ≤ N₂)
    (r₃ : Q - lo₁ - lo₂ ≤ N₃) (e : Q ≤ N₁ + lo₂ + lo₃) :
    Q + 1 ≤ sEff P₁ N₁ + sEff P₂ N₂ + sEff P₃ N₃ := by
  by_cases hne : (P₁.filter (· ≤ N₁)).Nonempty
  · set m := (P₁.filter (· ≤ N₁)).min' hne
    have hm : m ∈ P₁.filter (· ≤ N₁) := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hm
    have hc := contact (m₁ := m) h₂ h₃ hN₂ hN₃ (hav m hm.1) (by have := h₁ m hm.1; omega)
      (by have := h₁ m hm.1; omega)
    have hge : m ≤ sEff P₁ N₁ := by
      refine sEff_ge (fun x hx => ?_) (by omega)
      by_cases hxN : x ≤ N₁
      · exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hx, hxN⟩)
      · omega
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have := sEff_of_empty hne
    have := sEff_ge h₂ hN₂
    have := sEff_ge h₃ hN₃
    omega

/-- **Full start window** in the equality case of a contact. -/
theorem full_eff {P₁ P₂ P₃ : Finset ℤ} {Q lo₁ lo₂ lo₃ N₁ N₂ N₃ : ℤ} (h₁ : ∀ x ∈ P₁, lo₁ ≤ x)
    (h₂ : ∀ y ∈ P₂, lo₂ ≤ y) (h₃ : ∀ z ∈ P₃, lo₃ ≤ z) (hN₂ : lo₂ ≤ N₂ + 1) (hN₃ : lo₃ ≤ N₃ + 1)
    (hav : ∀ x ∈ P₁, ∀ y ∈ P₂, ∀ z ∈ P₃, x + y + z ≠ Q) (r₂ : Q - lo₁ - lo₃ ≤ N₂)
    (r₃ : Q - lo₁ - lo₂ ≤ N₃) (heq : sEff P₁ N₁ + sEff P₂ N₂ + sEff P₃ N₃ ≤ Q + 1) :
    P₁.filter (· ≤ N₁) = Finset.Icc (sEff P₁ N₁) N₁ := by
  by_cases hne : (P₁.filter (· ≤ N₁)).Nonempty
  · set m := (P₁.filter (· ≤ N₁)).min' hne
    have hm : m ∈ P₁.filter (· ≤ N₁) := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hm
    have hc := contact (m₁ := m) h₂ h₃ hN₂ hN₃ (hav m hm.1) (by have := h₁ m hm.1; omega)
      (by have := h₁ m hm.1; omega)
    have hsub : P₁.filter (· ≤ N₁) ⊆ Finset.Icc m N₁ := by
      intro x hx
      exact Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hx, (Finset.mem_filter.1 hx).2⟩
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Icc] at hcard
    have hs : sEff P₁ N₁ = m := by
      unfold sEff nL at *
      omega
    rw [hs]
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Int.card_Icc]
    unfold sEff nL at hs
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, sEff_of_empty hne]
    ext x; simp only [Finset.notMem_empty, Finset.mem_Icc, false_iff]; omega

/-! ### End versions by negation -/

/-- Negation of a finite set of integers. -/
def neg (P : Finset ℤ) : Finset ℤ := P.map (Equiv.neg ℤ).toEmbedding

lemma mem_neg {P : Finset ℤ} {x : ℤ} : x ∈ neg P ↔ -x ∈ P := by
  unfold neg; rw [Finset.mem_map_equiv]; rfl

lemma nL_neg (P : Finset ℤ) (N' : ℤ) : nL (neg P) (-N') = nR P N' := by
  unfold nL nR neg
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp only [Function.comp_apply, Equiv.toEmbedding_apply, Equiv.neg_apply]
  omega

lemma sEff_neg (P : Finset ℤ) (N' : ℤ) : sEff (neg P) (-N') = -fEff P N' := by
  unfold sEff fEff; rw [nL_neg]; ring

theorem contact_end_eff {P₁ P₂ P₃ : Finset ℤ} {Q hi₁ hi₂ hi₃ N₁ N₂ N₃ : ℤ} (h₁ : ∀ x ∈ P₁, x ≤ hi₁)
    (h₂ : ∀ y ∈ P₂, y ≤ hi₂) (h₃ : ∀ z ∈ P₃, z ≤ hi₃) (hN₂ : N₂ ≤ hi₂ + 1) (hN₃ : N₃ ≤ hi₃ + 1)
    (hav : ∀ x ∈ P₁, ∀ y ∈ P₂, ∀ z ∈ P₃, x + y + z ≠ Q) (r₂ : N₂ ≤ Q - hi₁ - hi₃)
    (r₃ : N₃ ≤ Q - hi₁ - hi₂) (e : N₁ + hi₂ + hi₃ ≤ Q) :
    fEff P₁ N₁ + fEff P₂ N₂ + fEff P₃ N₃ ≤ Q - 1 := by
  have := contact_eff (P₁ := neg P₁) (P₂ := neg P₂) (P₃ := neg P₃) (Q := -Q) (lo₁ := -hi₁)
    (lo₂ := -hi₂) (lo₃ := -hi₃) (N₁ := -N₁) (N₂ := -N₂) (N₃ := -N₃)
    (fun x hx => by have := h₁ _ (mem_neg.1 hx); omega)
    (fun x hx => by have := h₂ _ (mem_neg.1 hx); omega)
    (fun x hx => by have := h₃ _ (mem_neg.1 hx); omega) (by omega) (by omega)
    (fun x hx y hy z hz hs => hav _ (mem_neg.1 hx) _ (mem_neg.1 hy) _ (mem_neg.1 hz) (by omega))
    (by omega) (by omega) (by omega)
  rw [sEff_neg, sEff_neg, sEff_neg] at this
  omega

theorem full_end_eff {P₁ P₂ P₃ : Finset ℤ} {Q hi₁ hi₂ hi₃ N₁ N₂ N₃ : ℤ} (h₁ : ∀ x ∈ P₁, x ≤ hi₁)
    (h₂ : ∀ y ∈ P₂, y ≤ hi₂) (h₃ : ∀ z ∈ P₃, z ≤ hi₃) (hN₂ : N₂ ≤ hi₂ + 1) (hN₃ : N₃ ≤ hi₃ + 1)
    (hav : ∀ x ∈ P₁, ∀ y ∈ P₂, ∀ z ∈ P₃, x + y + z ≠ Q) (r₂ : N₂ ≤ Q - hi₁ - hi₃)
    (r₃ : N₃ ≤ Q - hi₁ - hi₂) (heq : Q - 1 ≤ fEff P₁ N₁ + fEff P₂ N₂ + fEff P₃ N₃) :
    P₁.filter (N₁ ≤ ·) = Finset.Icc N₁ (fEff P₁ N₁) := by
  have := full_eff (P₁ := neg P₁) (P₂ := neg P₂) (P₃ := neg P₃) (Q := -Q) (lo₁ := -hi₁)
    (lo₂ := -hi₂) (lo₃ := -hi₃) (N₁ := -N₁) (N₂ := -N₂) (N₃ := -N₃)
    (fun x hx => by have := h₁ _ (mem_neg.1 hx); omega)
    (fun x hx => by have := h₂ _ (mem_neg.1 hx); omega)
    (fun x hx => by have := h₃ _ (mem_neg.1 hx); omega) (by omega) (by omega)
    (fun x hx y hy z hz hs => hav _ (mem_neg.1 hx) _ (mem_neg.1 hy) _ (mem_neg.1 hz) (by omega))
    (by omega) (by omega) (by rw [sEff_neg, sEff_neg, sEff_neg]; omega)
  rw [sEff_neg] at this
  ext x
  have hx : (-x ∈ neg P₁ ∧ -x ≤ -N₁) ↔ (-fEff P₁ N₁ ≤ -x ∧ -x ≤ -N₁) := by
    rw [← Finset.mem_Icc, ← this, Finset.mem_filter]
  simp only [mem_neg, neg_neg] at hx
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨a, b⟩; have := hx.1 ⟨a, by omega⟩; omega
  · rintro ⟨a, b⟩; have := hx.2 ⟨by omega, by omega⟩; exact ⟨this.1, a⟩

/-- A part with full start and end windows and no middle holes is an integer interval. -/
theorem eq_Icc {P : Finset ℤ} {N N' : ℤ} (hNN : N < N')
    (hs : P.filter (· ≤ N) = Finset.Icc (sEff P N) N)
    (he : P.filter (N' ≤ ·) = Finset.Icc N' (fEff P N')) (hh : holes P N N' = 0) :
    P = Finset.Icc (sEff P N) (fEff P N') := by
  have hmid : P.filter (fun x => N < x ∧ x < N') = Finset.Ioo N N' := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rw [Finset.mem_filter] at hx; exact Finset.mem_Ioo.2 hx.2
    · rw [Int.card_Ioo]; unfold holes nM at hh; omega
  have hsN := sEff_le P N
  have hfN : N' - 1 ≤ fEff P N' := by unfold fEff; omega
  ext x
  constructor
  · intro hx
    rw [Finset.mem_Icc]
    rcases le_or_gt x N with h | h
    · have : x ∈ P.filter (· ≤ N) := Finset.mem_filter.2 ⟨hx, h⟩
      rw [hs, Finset.mem_Icc] at this; omega
    rcases lt_or_ge x N' with h' | h'
    · omega
    · have : x ∈ P.filter (N' ≤ ·) := Finset.mem_filter.2 ⟨hx, h'⟩
      rw [he, Finset.mem_Icc] at this; omega
  · intro hx
    rw [Finset.mem_Icc] at hx
    rcases le_or_gt x N with h | h
    · have : x ∈ Finset.Icc (sEff P N) N := Finset.mem_Icc.2 ⟨hx.1, h⟩
      rw [← hs] at this; exact (Finset.mem_filter.1 this).1
    rcases lt_or_ge x N' with h' | h'
    · have : x ∈ Finset.Ioo N N' := Finset.mem_Ioo.2 ⟨h, h'⟩
      rw [← hmid] at this; exact (Finset.mem_filter.1 this).1
    · have : x ∈ Finset.Icc N' (fEff P N') := Finset.mem_Icc.2 ⟨h', hx.2⟩
      rw [← he] at this; exact (Finset.mem_filter.1 this).1

end BridgePlan.Windows.Remote
