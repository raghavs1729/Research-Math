import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Long progressions in small sumsets (Bardaji–Grynkiewicz, Theorem 1)

I. Bardaji, D. J. Grynkiewicz, *Long arithmetic progressions in small sumsets*, Integers 10 (2010),
A28, 335–350, Theorem 1 (p. 337), proof in Section 4 (Propositions 3–8, pp. 341–347), here in
normalized form: `A ⊆ [0, M]`, `B ⊆ [0, N]`, `0, M ∈ A`, `0, N ∈ B`, `N ≤ M`, with
`h_A ≤ |B| − 2` (i.e. `diam A ≤ |A| + |B| − 3`), `r ≤ |B| − 2` and `r ≤ |B| − 3` if `A ⊆ B`
(`|A + B| = |A| + |B| − 1 + r`): then `A + B` contains `|A| + |B| − 1` consecutive integers.

`hc X a b` is the number of holes of `X` in `[a, b]`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.BG

/-- Number of holes of `X` in `[a, b]`. -/
def hc (X : Finset ℤ) (a b : ℤ) : ℕ := ((Icc a b).filter (· ∉ X)).card

theorem hc_le (X : Finset ℤ) (a b : ℤ) : (hc X a b : ℤ) ≤ max 0 (b + 1 - a) := by
  have := card_filter_le (Icc a b) (· ∉ X)
  rw [Int.card_Icc] at this
  unfold hc; omega

theorem card_add_hc {X : Finset ℤ} {a b : ℤ} (hX : ∀ x ∈ X, a ≤ x ∧ x ≤ b) (hab : a ≤ b + 1) :
    (X.card : ℤ) + hc X a b = b + 1 - a := by
  have h := card_filter_add_card_filter_not (s := Icc a b) (· ∈ X)
  have e : (Icc a b).filter (· ∈ X) = X := by
    ext x; simp only [mem_filter, mem_Icc]
    exact ⟨fun h => h.2, fun h => ⟨hX x h, h⟩⟩
  rw [e, Int.card_Icc] at h
  unfold hc; omega

theorem hc_mono (X : Finset ℤ) {a b a' b' : ℤ} (h1 : a' ≤ a) (h2 : b ≤ b') : hc X a b ≤ hc X a' b' :=
  card_le_card (filter_subset_filter _ (Icc_subset_Icc h1 h2))

/-- Two intervals `[a, b]`, `[c, d]` (`a ≤ c`, `b ≤ d`) inside `[a', b']`. -/
theorem hc_two (X : Finset ℤ) {a b c d a' b' : ℤ} (hac : a ≤ c) (hbd : b ≤ d) (h1 : a' ≤ a)
    (h4 : d ≤ b') : hc X a b + hc X c d ≤ hc X a' b' + hc X c b := by
  unfold hc
  rw [← card_union_add_card_inter]
  apply Nat.add_le_add
  · apply card_le_card
    intro z hz
    simp only [mem_union, mem_filter, mem_Icc] at hz ⊢
    rcases hz with h | h <;> exact ⟨⟨by omega, by omega⟩, h.2⟩
  · apply card_le_card
    intro z hz
    simp only [mem_inter, mem_filter, mem_Icc] at hz ⊢
    exact ⟨⟨by omega, by omega⟩, hz.1.2⟩

/-- The gap lemma (Propositions 3, 4): a missing sum forces holes. -/
theorem gap {A B : Finset ℤ} {x : ℤ} (hx : x ∉ A + B) (lo hi : ℤ) (hl : lo ≤ hi + 1) :
    hi + 1 - lo ≤ (hc A (x - hi) (x - lo) : ℤ) + hc B lo hi := by
  have hsub : Icc lo hi ⊆ ((Icc lo hi).filter (fun i => x - i ∉ A)) ∪ (Icc lo hi).filter (· ∉ B) := by
    intro i hi'
    by_cases h1 : x - i ∈ A
    · by_cases h2 : i ∈ B
      · exact absurd (mem_add.2 ⟨x - i, h1, i, h2, by ring⟩) hx
      · exact mem_union_right _ (mem_filter.2 ⟨hi', h2⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hi', h1⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : ((Icc lo hi).filter (fun i => x - i ∉ A)).card = hc A (x - hi) (x - lo) := by
    unfold hc
    apply card_bij (fun i _ => x - i)
    · intro i hi'; simp only [mem_filter, mem_Icc] at hi' ⊢; exact ⟨⟨by omega, by omega⟩, hi'.2⟩
    · intro i _ j _ e; omega
    · intro y hy; simp only [mem_filter, mem_Icc] at hy
      exact ⟨x - y, by simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, by simpa using hy.2⟩,
        by ring⟩
  rw [h2, Int.card_Icc] at h1
  unfold hc at *; omega

section Norm

variable {A B : Finset ℤ} {M N : ℤ}

/-- The normalized data of Theorem 1. -/
structure D (A B : Finset ℤ) (M N : ℤ) : Prop where
  hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ M
  hB : ∀ b ∈ B, 0 ≤ b ∧ b ≤ N
  h0A : (0 : ℤ) ∈ A
  hMA : M ∈ A
  h0B : (0 : ℤ) ∈ B
  hNB : N ∈ B
  hNM : N ≤ M
  hhA : (hc A 0 M : ℤ) + 2 ≤ B.card
  hr : ((A + B).card : ℤ) + 1 ≤ A.card + 2 * B.card - 2
  hδ : A ⊆ B → ((A + B).card : ℤ) + 1 ≤ A.card + 2 * B.card - 3

namespace D

variable (h : D A B M N)
include h

theorem N0 : 0 ≤ N := (h.hB 0 h.h0B).2
theorem cA : (A.card : ℤ) + hc A 0 M = M + 1 := by
  have := card_add_hc h.hA (by have := h.N0; have := h.hNM; omega); omega
theorem cB : (B.card : ℤ) + hc B 0 N = N + 1 := by
  have := card_add_hc h.hB (by have := h.N0; omega); omega
theorem sumb : ∀ s ∈ A + B, 0 ≤ s ∧ s ≤ M + N := by
  intro s hs; obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
  have := h.hA a ha; have := h.hB b hb; omega
theorem cS : ((A + B).card : ℤ) + hc (A + B) 0 (M + N) = M + N + 1 := by
  have := card_add_hc h.sumb (by have := h.N0; have := h.hNM; omega); omega

/-- Proposition 3. -/
theorem p3 {x : ℤ} (h1 : N ≤ x) (h2 : x ≤ M) : x ∈ A + B := by
  by_contra hx
  have g := gap hx 0 N (by have := h.N0; omega)
  have := hc_mono A (a := x - N) (b := x - 0) (a' := 0) (b' := M) (by omega) (by omega)
  have := h.cB; have := h.hhA
  omega

/-- Proposition 6. -/
theorem p6 {z : ℤ} (h1 : 0 ≤ z) (h2 : z ≤ N) (hz : z ∉ A + B) (hz' : z + M ∉ A + B) : False := by
  have g1 := gap hz 0 z (by omega)
  have g2 := gap hz' z N (by omega)
  simp only [sub_zero, sub_self] at g1 g2
  rw [show z + M - N = z + (M - N) by ring, show z + M - z = M by ring] at g2
  have := h.cB; have := h.hhA; have := h.hNM
  have o1 := hc_two A (a := 0) (b := z) (c := z + (M - N)) (d := M) (a' := 0) (b' := M)
    (by omega) (by omega) le_rfl le_rfl
  have o2 := hc_two B (a := 0) (b := z) (c := z) (d := N) (a' := 0) (b' := N)
    h1 h2 le_rfl le_rfl
  have e1 := hc_le A (z + (M - N)) z
  have e2 := hc_le B z z
  push_cast at o1 o2
  omega

/-- Left holes, right holes, stable and unstable holes of `B`. -/
def LH (A B : Finset ℤ) (N : ℤ) : Finset ℤ := (Icc 0 (N - 1)).filter (· ∉ A + B)
def RH (A B : Finset ℤ) (M N : ℤ) : Finset ℤ := (Icc (M + 1) (M + N)).filter (· ∉ A + B)
def UB (A B : Finset ℤ) (M N : ℤ) : Finset ℤ :=
  (Icc 0 N).filter (fun z => z ∉ B ∧ z ∈ A + B ∧ z + M ∈ A + B)

theorem holes_eq : ((LH A B N).card : ℤ) + (RH A B M N).card = hc (A + B) 0 (M + N) := by
  have hNM := h.hNM; have hN0 := h.N0
  unfold hc
  rw [← Nat.cast_add, ← card_union_of_disjoint]
  · congr 2
    ext x; simp only [LH, RH, mem_union, mem_filter, mem_Icc]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, by omega⟩, h3⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases c1 : x ≤ N - 1
      · exact Or.inl ⟨⟨h1, c1⟩, h3⟩
      · by_cases c2 : M + 1 ≤ x
        · exact Or.inr ⟨⟨c2, h2⟩, h3⟩
        · exact absurd (h.p3 (by omega) (by omega)) h3
  · rw [disjoint_left]; intro x h1 h2
    simp only [LH, RH, mem_filter, mem_Icc] at h1 h2; omega

theorem unstable : ((UB A B M N).card : ℤ) + hc A 0 M + A.card + B.card = (A + B).card + 1 := by
  have hNM := h.hNM; have hN0 := h.N0
  -- the stable holes of `B` are in bijection with the holes of `A + B`
  set SB := (Icc 0 N).filter (fun z => z ∉ B ∧ ¬ (z ∈ A + B ∧ z + M ∈ A + B))
  have hsplit : SB.card + (UB A B M N).card = hc B 0 N := by
    unfold hc UB
    rw [← card_union_of_disjoint]
    · congr 1; ext z; simp only [SB, mem_union, mem_filter]; tauto
    · rw [disjoint_left]; intro z h1 h2; simp only [SB, mem_filter] at h1 h2
      exact h1.2.2 h2.2.2
  have hSB : (SB.card : ℤ) = (LH A B N).card + (RH A B M N).card := by
    have : SB = LH A B N ∪ (RH A B M N).image (· - M) := by
      ext z; simp only [SB, LH, RH, mem_union, mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        by_cases c : z ∈ A + B
        · have c' : z + M ∉ A + B := fun h' => h4 ⟨c, h'⟩
          right
          have : z ≠ 0 := by rintro rfl; exact c' (by simpa using h.p3 hNM le_rfl)
          exact ⟨z + M, ⟨⟨by omega, by omega⟩, c'⟩, by ring⟩
        · left
          have : z ≠ N := by rintro rfl; exact c (h.p3 le_rfl hNM)
          exact ⟨⟨h1, by omega⟩, c⟩
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨w, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
        · refine ⟨⟨h1, by omega⟩, fun hb => h3 (mem_add.2 ⟨0, h.h0A, z, hb, by ring⟩),
            fun hh => h3 hh.1⟩
        · refine ⟨⟨by omega, by omega⟩, fun hb => h3 (mem_add.2 ⟨M, h.hMA, w - M, hb, by ring⟩),
            fun hh => h3 (by simpa using hh.2)⟩
    rw [this, card_union_of_disjoint, card_image_of_injective _ (fun a b e => by simpa using e)]
    · push_cast; ring
    · rw [disjoint_left]; intro z h1 h2
      simp only [LH, RH, mem_filter, mem_Icc, mem_image] at h1 h2
      obtain ⟨w, ⟨⟨h3, h4⟩, h5⟩, rfl⟩ := h2
      exact h.p6 h1.1.1 (by omega) h1.2 (by simpa using h5)
  have := h.holes_eq; have := h.cA; have := h.cB; have := h.cS
  push_cast at hsplit
  omega

theorem notB_of_LH {x : ℤ} (hx : x ∈ LH A B N) : x ∉ B := fun hb =>
  (mem_filter.1 hx).2 (mem_add.2 ⟨0, h.h0A, x, hb, by ring⟩)

theorem notB_of_RH {w : ℤ} (hw : w ∈ RH A B M N) : w - M ∉ B := fun hb =>
  (mem_filter.1 hw).2 (mem_add.2 ⟨M, h.hMA, w - M, hb, by ring⟩)

/-- Proposition 7. -/
theorem p7 : ∀ x ∈ LH A B N, ∀ w ∈ RH A B M N, x < w - M := by
  have hNM := h.hNM; have hN0 := h.N0
  by_contra hcon
  push Not at hcon
  have hex : ∃ k : ℕ, ∃ x ∈ LH A B N, ∃ w ∈ RH A B M N, x - (w - M) = k := by
    obtain ⟨x, hx, w, hw, hle⟩ := hcon
    exact ⟨(x - (w - M)).toNat, x, hx, w, hw, by omega⟩
  obtain ⟨x, hx, w, hw, hk⟩ := Nat.find_spec hex
  have hmin : ∀ x' ∈ LH A B N, ∀ w' ∈ RH A B M N, w' - M ≤ x' →
      (Nat.find hex : ℤ) ≤ x' - (w' - M) := by
    intro x' hx' w' hw' hle
    have := Nat.find_min' hex (m := (x' - (w' - M)).toNat) ⟨x', hx', w', hw', by omega⟩
    omega
  set y := w - M with hy
  have hxm := mem_filter.1 hx; have hwm := mem_filter.1 hw
  simp only [mem_Icc] at hxm hwm
  -- holes of `B` strictly between `y` and `x` are unstable
  set Uin := (UB A B M N).filter (fun z => y < z ∧ z < x)
  set Uout := (UB A B M N).filter (fun z => ¬ (y < z ∧ z < x))
  have hU : (Uin.card : ℤ) + Uout.card = (UB A B M N).card := by
    exact_mod_cast card_filter_add_card_filter_not _
  have hBin : (hc B y x : ℤ) ≤ 2 + Uin.card := by
    have hsub : (Icc y x).filter (· ∉ B) ⊆ {y, x} ∪ Uin := by
      intro z hz
      simp only [mem_filter, mem_Icc] at hz
      by_cases c1 : z = y
      · exact mem_union_left _ (by simp [c1])
      by_cases c2 : z = x
      · exact mem_union_left _ (by simp [c2])
      refine mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩,
        hz.2, ?_, ?_⟩, by omega, by omega⟩)
      · by_contra hc'
        have := hmin z (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hc'⟩) w hw (by omega)
        omega
      · by_contra hc'
        have := hmin x hx (z + M) (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hc'⟩) (by omega)
        omega
    have := (card_le_card hsub).trans (card_union_le _ _)
    have := card_le_two (a := y) (b := x)
    unfold hc; omega
  have hUin : (Uin.card : ℤ) ≤ max 0 (x - y - 1) := by
    have : Uin ⊆ Ioo y x := fun z hz => by
      simp only [Uin, mem_filter] at hz; exact mem_Ioo.2 hz.2
    have := card_le_card this
    rw [Int.card_Ioo] at this; omega
  have g1 := gap hxm.2 0 x (by omega)
  have g2 := gap hwm.2 y N (by omega)
  simp only [sub_zero, sub_self] at g1
  rw [show w - N = y + (M - N) by omega, show w - y = M by omega] at g2
  have o1 := hc_two A (a := 0) (b := x) (c := y + (M - N)) (d := M) (a' := 0) (b' := M)
    (by omega) (by omega) le_rfl le_rfl
  have o2 := hc_two B (a := 0) (b := x) (c := y) (d := N) (a' := 0) (b' := N)
    (by omega) (by omega) le_rfl le_rfl
  have eA := hc_le A (y + (M - N)) x
  have hun := h.unstable
  have := h.cA; have := h.cB; have := h.hr; have := h.hhA
  push_cast at o1 o2
  -- the counting forces `M = N`, `A`-holes on `[y, x]`, no unstable hole outside
  have hMN : M = N := by omega
  have hout : Uout.card = 0 := by omega
  have key : x + 1 - y - (M - N) ≤ (hc A (y + (M - N)) x : ℤ) := by omega
  have hAall : (hc A y x : ℤ) = x + 1 - y := by
    rw [hMN, sub_self, add_zero] at key
    have := hc_le A y x
    omega
  have hsubAB : A ⊆ B := by
    intro z hz
    by_contra hzB
    have hzb := h.hA z hz
    have hzy : ¬ (y ≤ z ∧ z ≤ x) := by
      intro hzz
      have hall : ((Icc y x).filter (· ∉ A)).card = (Icc y x).card := by
        unfold hc at hAall; rw [Int.card_Icc]; omega
      exact (filter_card_eq hall z (mem_Icc.2 hzz)) hz
    have : z ∈ Uout := mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨hzb.1, by omega⟩, hzB,
      mem_add.2 ⟨z, hz, 0, h.h0B, by ring⟩, mem_add.2 ⟨z, hz, N, h.hNB, by rw [hMN]⟩⟩,
      by omega⟩
    rw [card_eq_zero.1 hout] at this; simp at this
  have := h.hδ hsubAB
  omega

/-- **BDM Theorem 1 / Proposition 8**, normalized. -/
theorem long : ∃ c : ℤ, ∀ i : ℤ, 0 ≤ i → i < A.card + B.card - 1 → c + i ∈ A + B := by
  have hNM := h.hNM; have hN0 := h.N0
  have := h.cA; have := h.cB
  have mem : ∀ e c' : ℤ, (∀ t ∈ LH A B N, t ≤ e) → (∀ t ∈ RH A B M N, c' ≤ t) →
      ∀ t, e < t → t < c' → 0 ≤ t → t ≤ M + N → t ∈ A + B := by
    intro e c' he hc' t h1 h2 h3 h4
    by_contra ht
    by_cases c1 : t ≤ N - 1
    · have := he t (mem_filter.2 ⟨mem_Icc.2 ⟨h3, c1⟩, ht⟩); omega
    by_cases c2 : M + 1 ≤ t
    · have := hc' t (mem_filter.2 ⟨mem_Icc.2 ⟨c2, h4⟩, ht⟩); omega
    exact ht (h.p3 (by omega) (by omega))
  by_cases hL : (LH A B N).Nonempty
  · obtain ⟨e, hee⟩ : ∃ e, (LH A B N).max' hL = e := ⟨_, rfl⟩
    have he : ∀ t ∈ LH A B N, t ≤ e := fun t ht => hee ▸ (LH A B N).le_max' t ht
    have heL : e ∈ LH A B N := hee ▸ (LH A B N).max'_mem hL
    have hem := mem_filter.1 heL
    simp only [mem_Icc] at hem
    have g1 := gap hem.2 0 e (by omega)
    simp only [sub_zero, sub_self] at g1
    by_cases hR : (RH A B M N).Nonempty
    · obtain ⟨c', hcc⟩ : ∃ c', (RH A B M N).min' hR = c' := ⟨_, rfl⟩
      have hc' : ∀ t ∈ RH A B M N, c' ≤ t := fun t ht => hcc ▸ (RH A B M N).min'_le t ht
      have hcR : c' ∈ RH A B M N := hcc ▸ (RH A B M N).min'_mem hR
      have hcm := mem_filter.1 hcR
      simp only [mem_Icc] at hcm
      have h7 := h.p7 _ heL _ hcR
      have g2 := gap hcm.2 (c' - M) N (by omega)
      rw [show c' - (c' - M) = M by ring] at g2
      have o1 := hc_two A (a := 0) (b := e) (c := c' - N) (d := M) (a' := 0) (b' := M)
        (by omega) (by omega) le_rfl le_rfl
      have o2 := hc_two B (a := 0) (b := e) (c := c' - M) (d := N) (a' := 0) (b' := N)
        (by omega) (by omega) le_rfl le_rfl
      have e1 := hc_le A (c' - N) e
      have e2 := hc_le B (c' - M) e
      push_cast at o1 o2
      exact ⟨e + 1, fun i hi0 hi => mem e c' he hc' _ (by omega) (by omega) (by omega) (by omega)⟩
    · have := hc_mono A (a := 0) (b := e) (a' := 0) (b' := M) le_rfl (by omega)
      have := hc_mono B (a := 0) (b := e) (a' := 0) (b' := N) le_rfl (by omega)
      exact ⟨e + 1, fun i hi0 hi => mem e (M + N + 1) (fun t ht => he t ht)
        (fun t ht => absurd ⟨t, ht⟩ hR) _ (by omega) (by omega) (by omega) (by omega)⟩
  · by_cases hR : (RH A B M N).Nonempty
    · obtain ⟨c', hcc⟩ : ∃ c', (RH A B M N).min' hR = c' := ⟨_, rfl⟩
      have hc' : ∀ t ∈ RH A B M N, c' ≤ t := fun t ht => hcc ▸ (RH A B M N).min'_le t ht
      have hcm := mem_filter.1 (hcc ▸ (RH A B M N).min'_mem hR)
      simp only [mem_Icc] at hcm
      have g2 := gap hcm.2 (c' - M) N (by omega)
      rw [show c' - (c' - M) = M by ring] at g2
      have := hc_mono A (a := c' - N) (b := M) (a' := 0) (b' := M) (by omega) le_rfl
      have := hc_mono B (a := c' - M) (b := N) (a' := 0) (b' := N) (by omega) le_rfl
      refine ⟨0, fun i hi0 hi => mem (-1) c' ?_ hc' _
        (by omega) (by omega) (by omega) (by omega)⟩
      intro t ht; exact absurd ⟨t, ht⟩ hL
    · refine ⟨0, fun i hi0 hi => mem (-1) (M + N + 1) ?_ ?_ _ (by omega) (by omega) (by omega)
        (by omega)⟩
      · intro t ht; exact absurd ⟨t, ht⟩ hL
      · intro t ht; exact absurd ⟨t, ht⟩ hR

end D

end Norm

end BridgePlan.Cited.BG
