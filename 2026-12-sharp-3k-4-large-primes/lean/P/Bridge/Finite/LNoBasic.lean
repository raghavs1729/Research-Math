import P.Bridge.Finite.LF2
import P.Bridge.Finite.LQuot

/-!
# Lemma L, neither neighbour in `B`, `l = m − 1`: setup, bookkeeping, basics of step (iii)
(w4b l.1066–1110)

Reduce modulo `l`: `A' = A mod l` has `a − 1` elements, `B' = B mod l` has `b` (`m ≡ 1`), and for
`y ∈ B` both `y` and `y + l` lie in `T`. Count: `|D'| + b + [2l ∈ T] + [1 ∈ T] + β ≤ |T|`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Data: `1, m − 1 ∉ B`, `l = m − 1`. -/
structure NB (l m a b p q : ℤ) (A B : Finset ℤ) : Prop where
  lq : LQ l m a b p q A B
  h1B : 1 ∉ B
  hm1B : m - 1 ∉ B
  hl : l = m - 1

namespace NB

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : NB l m a b p q A B)
include h

theorem lpos : 25 ≤ l := by have := h.lq.ld.m_ge; have := h.hl; omega

theorem card_A' : ((resid A l).card : ℤ) = a - 1 := by
  have hl := h.lpos
  rw [card_resid_erase A l (by omega) h.lq.ld.h0A h.lq.ld.hlA (by
      intro x hx y hy e
      simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at hx hy
      have := h.lq.ld.hA x hx.1; have := h.lq.ld.hA y hy.1
      simp only at e
      rwa [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at e),
    h.lq.ld.hcA]

theorem B_bd {y : ℤ} (hy : y ∈ B) : 0 ≤ y ∧ y ≤ l + 1 := by
  have := h.lq.ld.hB y hy; have := h.hl; omega

theorem B_ne_l : l ∉ B := by rw [h.hl]; exact h.hm1B

theorem card_B' : ((resid B l).card : ℤ) = b := by
  have hl := h.lpos
  rw [resid, card_image_of_injOn, h.lq.ld.hcB]
  intro x hx y hy e
  have hx' := h.B_bd hx; have hy' := h.B_bd hy
  simp only at e
  have hd : l ∣ x - y := Int.ModEq.dvd e.symm
  obtain ⟨k, hk⟩ := hd
  have : k = 0 ∨ k = 1 ∨ k = -1 := by
    have : -1 ≤ k := by by_contra hc; push Not at hc; nlinarith
    have : k ≤ 1 := by by_contra hc; push Not at hc; nlinarith
    omega
  rcases this with rfl | rfl | rfl
  · linarith
  · exfalso
    rcases (show (x = l ∧ y = 0) ∨ (x = l + 1 ∧ y = 1) by omega) with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact h.B_ne_l (e1 ▸ hx)
    · exact h.h1B (e2 ▸ hy)
  · exfalso
    rcases (show (y = l ∧ x = 0) ∨ (y = l + 1 ∧ x = 1) by omega) with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact h.B_ne_l (e1 ▸ hy)
    · exact h.h1B (e2 ▸ hx)

theorem mem_B' {s : ℤ} (h0 : 0 ≤ s) (h1 : s < l) : s ∈ resid B l ↔ (s ∈ B ∨ s = 1) := by
  have hl := h.lpos
  constructor
  · intro hs
    obtain ⟨y, hy, e⟩ := mem_resid.1 hs
    have hy' := h.B_bd hy
    by_cases hyl : y < l
    · left; rw [Int.emod_eq_of_lt hy'.1 hyl] at e; rwa [← e]
    · right
      have : y = l + 1 := by
        rcases (show y = l ∨ y = l + 1 by omega) with e1 | e1
        · exact absurd (e1 ▸ hy) h.B_ne_l
        · exact e1
      rw [this, show l + 1 = 1 + l * 1 by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by norm_num) (by omega)] at e
      omega
  · rintro (hs | rfl)
    · exact mem_resid.2 ⟨s, hs, Int.emod_eq_of_lt h0 h1⟩
    · refine mem_resid.2 ⟨m, h.lq.ld.hmB, ?_⟩
      rw [show m = 1 + l * 1 by have := h.hl; omega, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by norm_num) (by omega)]

/-- Every class of `B'` has the two representatives `y`, `y + l`. -/
theorem fib_B' {s : ℤ} (hs : s ∈ resid B l) : 2 ≤ (fib (A + B) l s).card := by
  have hl := h.lpos
  obtain ⟨y, hy, rfl⟩ := mem_resid.1 hs
  have hsub : ({y, y + l} : Finset ℤ) ⊆ fib (A + B) l (y % l) := by
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact mem_filter.2 ⟨by simpa using h.lq.ld.mem_T h.lq.ld.h0A hy, rfl⟩
    · rw [mem_singleton.1 hv]
      exact mem_filter.2 ⟨by rw [show y + l = l + y by ring]; exact h.lq.ld.mem_T h.lq.ld.hlA hy,
        Int.add_emod_right _ _⟩
  have := card_le_card hsub
  rwa [card_pair (by omega)] at this

/-- The basic count. -/
theorem count :
    ((resid (A + B) l).card : ℤ) + b + (if 2 * l ∈ A + B then 1 else 0) +
      (if (1 : ℤ) ∈ A + B then 1 else 0) + betaR (A + B) l (resid B l) ≤ 2 * a + b - 1 := by
  have hl := h.lpos
  have hT : ((A + B).card : ℤ) = 2 * a + b - 1 := by rw [h.lq.ld.hT, h.lq.ld.hm]; ring
  set S3 : Finset ℤ := (if 2 * l ∈ A + B then {0} else ∅) ∪ (if (1 : ℤ) ∈ A + B then {1} else ∅)
  have hS3c : (S3.card : ℤ) = (if 2 * l ∈ A + B then 1 else 0) + (if (1 : ℤ) ∈ A + B then 1 else 0) := by
    simp only [S3]
    split_ifs <;> simp
  have h0B' : (0 : ℤ) ∈ resid B l := (h.mem_B' le_rfl (by omega)).2 (Or.inl h.lq.ld.h0B)
  have h1B' : (1 : ℤ) ∈ resid B l := (h.mem_B' (by norm_num) (by omega)).2 (Or.inr rfl)
  have hS3sub : S3 ⊆ resid B l := by
    intro s hs
    simp only [S3, mem_union] at hs
    rcases hs with hs | hs <;> split_ifs at hs <;> simp at hs <;> (subst hs; assumption)
  have hsub : resid B l ⊆ resid (A + B) l := by
    intro s hs
    obtain ⟨y, hy, rfl⟩ := mem_resid.1 hs
    exact mem_resid.2 ⟨0 + y, h.lq.ld.mem_T h.lq.ld.h0A hy, by simp⟩
  have h3 : ∀ s ∈ S3, 3 ≤ (fib (A + B) l s).card := by
    intro s hs
    simp only [S3, mem_union] at hs
    rcases hs with hs | hs <;> split_ifs at hs with hc <;> simp at hs <;> subst hs
    · have hsub : ({0, l, 2 * l} : Finset ℤ) ⊆ fib (A + B) l 0 := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact mem_filter.2 ⟨by simpa using h.lq.ld.mem_T h.lq.ld.h0A h.lq.ld.h0B, by simp⟩
        · exact mem_filter.2 ⟨by simpa using h.lq.ld.mem_T h.lq.ld.hlA h.lq.ld.h0B, by simp⟩
        · exact mem_filter.2 ⟨hc, by simp⟩
      have := card_le_card hsub
      rwa [card_insert_of_notMem (by simp; omega), card_pair (by omega)] at this
    · have hsub : ({1, l + 1, 2 * l + 1} : Finset ℤ) ⊆ fib (A + B) l 1 := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact mem_filter.2 ⟨hc, Int.emod_eq_of_lt (by norm_num) (by omega)⟩
        · have e1 : l + 1 = 0 + m := by have := h.hl; omega
          have e2 : l + 1 ∈ A + B := by rw [e1]; exact h.lq.ld.mem_T h.lq.ld.h0A h.lq.ld.hmB
          refine mem_filter.2 ⟨e2, ?_⟩
          rw [show l + 1 = 1 + l * 1 by ring, Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (by norm_num) (by omega)]
        · have e1 : 2 * l + 1 = l + m := by have := h.hl; omega
          have e2 : 2 * l + 1 ∈ A + B := by rw [e1]; exact h.lq.ld.mem_T h.lq.ld.hlA h.lq.ld.hmB
          refine mem_filter.2 ⟨e2, ?_⟩
          rw [show 2 * l + 1 = 1 + l * 2 by ring, Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (by norm_num) (by omega)]
      have := card_le_card hsub
      rwa [card_insert_of_notMem (by simp; omega), card_pair (by omega)] at this
  have := card_ge_fibers (A + B) l (resid B l) S3 hsub (fun s hs => h.fib_B' hs) hS3sub h3
  rw [hS3c, h.card_B', hT] at this
  linarith

theorem beta_nonneg : 0 ≤ betaR (A + B) l (resid B l) :=
  le_trans (by positivity) (card_double_le (A + B) l (resid B l))

end NB

namespace NB

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : NB l m a b p q A B)
include h

theorem extra (hbig : l - 1 ≤ ((resid (A + B) l).card : ℤ)) :
    b ≤ a + 1 ∧ (if 2 * l ∈ A + B then 1 else 0) + (if (1 : ℤ) ∈ A + B then 1 else 0) +
      betaR (A + B) l (resid B l) ≤ a + 1 - b := by
  have hc := h.count; have hb := h.beta_nonneg
  have hm := h.lq.ld.hm; have hlm := h.hl
  constructor
  · split_ifs at hc <;> omega
  · omega

theorem not_both (hbig : l - 1 ≤ ((resid (A + B) l).card : ℤ)) :
    ¬ ((1 : ℤ) ∈ A + B ∧ 2 * l ∈ A + B) := by
  rintro ⟨h1, h2⟩
  have := (h.extra hbig).2
  rw [if_pos h2, if_pos h1] at this
  have hb := h.beta_nonneg; have := (h.extra hbig).1; have := h.lq.ld.hab
  omega

/-- `2, 2l − 1 ∈ T` (window facts). -/
theorem two_mem (hbig : l - 1 ≤ ((resid (A + B) l).card : ℤ)) :
    (2 : ℤ) ∈ A + B ∧ 2 * l - 1 ∈ A + B := by
  have hw := h.lq.ld.window
  have hp := h.lq.ld.hp; have hlm := h.hl
  have hnb := h.not_both hbig
  have hsub : (({0, 1, 2} : Finset ℤ)).filter (fun s => s ∈ A + B ∧ s + p ∈ A + B) ⊆ {0, 2} := by
    intro s hs
    simp only [mem_filter, mem_insert, mem_singleton] at hs ⊢
    rcases hs.1 with e | e | e
    · left; exact e
    · exfalso; subst e; exact hnb ⟨hs.2.1, by rw [show 2 * l = 1 + p by omega]; exact hs.2.2⟩
    · right; exact e
  have heq := eq_of_subset_of_card_le hsub (by rw [hw]; exact card_le_two)
  have h2 : (2 : ℤ) ∈ (({0, 1, 2} : Finset ℤ)).filter (fun s => s ∈ A + B ∧ s + p ∈ A + B) := by
    rw [heq]; simp
  have h0 : (0 : ℤ) ∈ (({0, 1, 2} : Finset ℤ)).filter (fun s => s ∈ A + B ∧ s + p ∈ A + B) := by
    rw [heq]; simp
  simp only [mem_filter] at h2 h0
  exact ⟨h2.2.1, by rw [show 2 * l - 1 = 0 + p by omega]; exact h0.2.2⟩

/-- The missing class `w`. -/
theorem w_facts (hbig : l - 1 ≤ ((resid (A + B) l).card : ℤ)) {w : ℤ} (hw0 : 0 ≤ w) (hwl : w < l)
    (hw : w ∉ resid (A + B) l) :
    3 ≤ w ∧ w ≤ l - 2 ∧ ∀ s, 0 ≤ s → s < l → (s ∈ resid B l ↔ (w - s) % l ∉ resid A l) := by
  have hl := h.lpos; have hlm := h.hl
  have h2 := h.two_mem hbig
  have hmemT : ∀ t ∈ A + B, t % l ≠ w := fun t ht e => hw (mem_resid.2 ⟨t, ht, e⟩)
  have hw0' : w ≠ 0 := fun e => hmemT 0 (by simpa using h.lq.ld.mem_T h.lq.ld.h0A h.lq.ld.h0B)
    (by simp [e])
  have hw1 : w ≠ 1 := fun e => hmemT m (by simpa using h.lq.ld.mem_T h.lq.ld.h0A h.lq.ld.hmB)
    (by rw [e, show m = 1 + l * 1 by omega, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by norm_num) (by omega)])
  have hw2 : w ≠ 2 := fun e => hmemT 2 h2.1 (by rw [e, Int.emod_eq_of_lt (by norm_num) (by omega)])
  have hwl1 : w ≠ l - 1 := fun e => hmemT _ h2.2 (by
    rw [e, show 2 * l - 1 = (l - 1) + l * 1 by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)])
  refine ⟨by omega, by omega, ?_⟩
  -- `B' ⊆ ℤ/l ∖ (w − A')`, and the sizes agree
  have hsub : resid B l ⊆ (Ico 0 l).filter (fun s => (w - s) % l ∉ resid A l) := by
    intro s hs
    have hsb := resid_bd (by omega) hs
    refine mem_filter.2 ⟨mem_Ico.2 hsb, fun hA => hw ?_⟩
    obtain ⟨x, hx, ex⟩ := mem_resid.1 hA
    obtain ⟨y, hy, ey⟩ := mem_resid.1 hs
    refine mem_resid.2 ⟨x + y, h.lq.ld.mem_T hx hy, ?_⟩
    rw [Int.add_emod, ex, ey, Int.emod_add_emod, show w - s + s = w by ring, Int.emod_eq_of_lt hw0 hwl]
  have hcc : (((Ico 0 l).filter (fun s => (w - s) % l ∉ resid A l)).card : ℤ) = b := by
    have hA' := h.card_A'
    have e : (Ico 0 l).filter (fun s => (w - s) % l ∈ resid A l) =
        (resid A l).image (fun x => (w - x) % l) := by
      ext s
      simp only [mem_filter, mem_Ico, mem_image]
      constructor
      · rintro ⟨⟨h0, h1⟩, hs⟩
        refine ⟨(w - s) % l, hs, ?_⟩
        rw [Int.sub_emod w ((w - s) % l), Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod,
          show w - (w - s) = s by ring, Int.emod_eq_of_lt h0 h1]
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, ?_⟩
        have hxb := resid_bd (by omega) hx
        rw [Int.sub_emod w ((w - x) % l), Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod,
          show w - (w - x) = x by ring, Int.emod_eq_of_lt hxb.1 hxb.2]
        exact hx
    have hinj : ((resid A l).image (fun x => (w - x) % l)).card = (resid A l).card := by
      apply card_image_of_injOn
      intro x hx y hy e
      have hxb := resid_bd (by omega) hx; have hyb := resid_bd (by omega) hy
      simp only at e
      have : l ∣ (w - y) - (w - x) := Int.ModEq.dvd e
      rw [show w - y - (w - x) = x - y by ring] at this
      exact eq_of_dvd_of_bounds hyb.1 hyb.2 hxb.1 hxb.2 (by
        rw [show x - y = -(y - x) by ring, dvd_neg] at this; exact this) |>.symm
    have := card_filter_add_card_filter_not (s := Ico 0 l) (p := fun s => (w - s) % l ∈ resid A l)
    rw [e, hinj, Int.card_Ico] at this
    have hm := h.lq.ld.hm
    push_cast at this ⊢
    omega
  have heq := eq_of_subset_of_card_le hsub (by have := h.card_B'; omega)
  intro s h0 h1
  rw [heq]; simp only [mem_filter, mem_Ico]
  exact ⟨fun h => h.2, fun hs => ⟨⟨h0, h1⟩, hs⟩⟩

end NB

/-- Data of step (iii). -/
structure N3 (l m a b p q w : ℤ) (A B : Finset ℤ) : Prop where
  nb : NB l m a b p q A B
  hbig : l - 1 ≤ ((resid (A + B) l).card : ℤ)
  hw0 : 0 ≤ w
  hwl : w < l
  hw : w ∉ resid (A + B) l
  hβ : betaR (A + B) l (resid B l) = 0

/-- `x` is outer: `w + l − x` is the hole of the class `w − x`. -/
def outerW (w l : ℤ) (A B : Finset ℤ) (x : ℤ) : Prop := w + l - x ∉ A + B

/-- A critical splitting of `A'` is impossible (the mixed case of the source, by Kemperman's
theorem). -/
def CritSplitHyp : Prop :=
  ∀ (l m a b p q w : ℤ) (A B : Finset ℤ), N3 l m a b p q w A B →
    ∀ P1 P2 : Finset ℤ, P1 ⊆ resid A l → P2 ⊆ resid A l → (0 : ℤ) ∈ P1 → (0 : ℤ) ∈ P2 →
      2 ≤ P1.card → 2 ≤ P2.card → resid (P1 + P2) l = resid A l →
      (P1.card : ℤ) + P2.card = (resid A l).card + 1 → False

instance (w l : ℤ) (A B : Finset ℤ) : DecidablePred (outerW w l A B) := fun x => by
  unfold outerW; infer_instance

theorem sub_sub_emod' (q z m : ℤ) : (q - (q - z) % m) % m = z % m := by
  rw [Int.sub_emod q ((q - z) % m), Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod,
    show q - (q - z) = z by ring]

namespace N3

variable {l m a b p q w : ℤ} {A B : Finset ℤ} (h : N3 l m a b p q w A B)
include h

theorem wf : 3 ≤ w ∧ w ≤ l - 2 ∧ ∀ s, 0 ≤ s → s < l → (s ∈ resid B l ↔ (w - s) % l ∉ resid A l) :=
  h.nb.w_facts h.hbig h.hw0 h.hwl h.hw

theorem lpos : 25 ≤ l := h.nb.lpos

theorem Tbd {t : ℤ} (ht : t ∈ A + B) : 0 ≤ t ∧ t ≤ 2 * l + 1 := by
  have := h.nb.lq.ld.T_bd ht; have := h.nb.hl; omega

theorem Dall {s : ℤ} (h0 : 0 ≤ s) (h1 : s < l) (hsw : s ≠ w) : s ∈ resid (A + B) l := by
  have hl := h.lpos
  have hsub : resid (A + B) l ⊆ (Ico 0 l).erase w := by
    intro t ht
    refine mem_erase.2 ⟨fun e => h.hw (e ▸ ht), mem_Ico.2 (resid_bd (by omega) ht)⟩
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_erase_of_mem (mem_Ico.2 ⟨h.hw0, h.hwl⟩), Int.card_Ico]; have := h.hbig; omega)
  rw [heq]; exact mem_erase.2 ⟨hsw, mem_Ico.2 ⟨h0, h1⟩⟩

theorem memA' {x : ℤ} (h1 : 1 ≤ x) (h2 : x ≤ l - 1) : x ∈ resid A l ↔ x ∈ A := by
  constructor
  · intro hx
    obtain ⟨x', hx', e⟩ := mem_resid.1 hx
    have := h.nb.lq.ld.hA x' hx'
    by_cases hxl : x' = l
    · rw [hxl, Int.emod_self] at e; omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at e; rwa [← e]
  · intro hx; exact mem_resid.2 ⟨x, hx, Int.emod_eq_of_lt (by omega) (by omega)⟩

theorem w_notA : w ∉ A := by
  intro hwA
  apply h.hw
  exact mem_resid.2 ⟨w + 0, h.nb.lq.ld.mem_T hwA h.nb.lq.ld.h0B, by
    rw [add_zero, Int.emod_eq_of_lt h.hw0 h.hwl]⟩

/-- A class outside `B'` and `≠ w`, in `[2, l − 1]`, has exactly one representative. -/
theorem single {s : ℤ} (h2 : 2 ≤ s) (h3 : s ≤ l - 1) (hsB : s ∉ resid B l) (hsw : s ≠ w) :
    (s ∈ A + B ↔ s + l ∉ A + B) := by
  have hl := h.lpos
  constructor
  · intro hs hsl
    have hcnt := card_double_le (A + B) l (resid B l)
    rw [h.hβ] at hcnt
    have : s ∈ ((resid (A + B) l) \ resid B l).filter (fun s => 2 ≤ (fib (A + B) l s).card) := by
      refine mem_filter.2 ⟨mem_sdiff.2 ⟨h.Dall (by omega) (by omega) hsw, hsB⟩, ?_⟩
      have hsub : ({s, s + l} : Finset ℤ) ⊆ fib (A + B) l s := by
        intro v hv
        rcases mem_insert.1 hv with rfl | hv
        · exact mem_filter.2 ⟨hs, Int.emod_eq_of_lt (by omega) (by omega)⟩
        · rw [mem_singleton.1 hv]
          exact mem_filter.2 ⟨hsl, by rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]⟩
      have := card_le_card hsub
      rwa [card_pair (by omega)] at this
    have := card_pos.2 ⟨s, this⟩
    omega
  · intro hsl
    obtain ⟨t, ht, e⟩ := mem_resid.1 (h.Dall (by omega) (by omega) hsw)
    have := h.Tbd ht
    rcases (show t = s ∨ t = s + l by
      have hd : l ∣ t - s := by rw [← e]; exact dvd_sub_emod l t
      obtain ⟨k, hk⟩ := hd
      have : k = 0 ∨ k = 1 := by
        have : 0 ≤ k := by by_contra hc; push Not at hc; nlinarith
        have : k ≤ 1 := by by_contra hc; push Not at hc; nlinarith
        omega
      rcases this with rfl | rfl
      · left; linarith
      · right; linarith) with rfl | rfl
    · exact ht
    · exact absurd ht hsl

/-- The class `w − x` of a point `x ∈ A ∩ [1, l − 1]`. -/
theorem cls {x : ℤ} (hx : x ∈ A) (h1 : 1 ≤ x) (h2 : x ≤ l - 1) :
    2 ≤ (w - x) % l ∧ (w - x) % l ≤ l - 1 ∧ (w - x) % l ∉ resid B l ∧ (w - x) % l ≠ w := by
  have hl := h.lpos
  obtain ⟨hw3, hwl2, hiff⟩ := h.wf
  have hs := Int.emod_nonneg (w - x) (show l ≠ 0 by omega)
  have hs' := Int.emod_lt_of_pos (w - x) (show 0 < l by omega)
  have hnB : (w - x) % l ∉ resid B l := by
    rw [hiff _ hs hs', not_not, sub_sub_emod', Int.emod_eq_of_lt (by omega) (by omega)]
    exact (h.memA' h1 h2).2 hx
  have hxw : x ≠ w := fun e => h.w_notA (e ▸ hx)
  have hne0 : (w - x) % l ≠ 0 := by
    intro e
    have hd : l ∣ w - x := Int.dvd_of_emod_eq_zero e
    exact hxw (eq_of_dvd_of_bounds h.hw0 h.hwl (show 0 ≤ x by omega) (show x < l by omega) hd).symm
  have hne1 : (w - x) % l ≠ 1 := fun e =>
    hnB (by rw [e]; exact (h.nb.mem_B' (by norm_num) (by omega)).2 (Or.inr rfl))
  have hnew : (w - x) % l ≠ w := by
    intro e
    have hd := dvd_sub_emod l (w - x)
    rw [e, show w - x - w = -x by ring, dvd_neg] at hd
    have := Int.le_of_dvd (by omega) hd; omega
  exact ⟨by omega, by omega, hnB, hnew⟩

/-- The hole of `x`: exactly one of `w + l − x` and `Hin x` is in `T`. -/
theorem hole {x : ℤ} (hx : x ∈ A) (h1 : 1 ≤ x) (h2 : x ≤ l - 1) :
    (w + l - x ∈ A + B ↔ (if x < w then w - x else w - x + 2 * l) ∉ A + B) := by
  have hl := h.lpos; have hw0 := h.hw0; have hwl := h.hwl
  obtain ⟨hc2, hcl, hcB, hcw⟩ := h.cls hx h1 h2
  have hxw : x ≠ w := fun e => h.w_notA (e ▸ hx)
  by_cases hxlt : x < w
  · rw [if_pos hxlt]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hc2 hcl hcB hcw
    have := h.single hc2 hcl hcB hcw
    rw [show w - x + l = w + l - x by ring] at this
    tauto
  · rw [if_neg hxlt]
    have e : (w - x) % l = w - x + l := emod_eq_of_dvd (by omega) (by omega) ⟨-1, by ring⟩
    rw [e] at hc2 hcl hcB hcw
    have := h.single hc2 hcl hcB hcw
    rw [show w - x + l + l = w - x + 2 * l by ring, show w - x + l = w + l - x by ring] at this
    exact this

end N3


end BridgePlan.Finite
