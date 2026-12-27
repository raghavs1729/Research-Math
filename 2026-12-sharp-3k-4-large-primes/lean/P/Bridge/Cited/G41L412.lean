import P.Bridge.Cited.G41Blocks

/-!
# Grynkiewicz's Theorem 4.1: Lemma 4.12 (`L412Stmt`)

Source: arXiv:0710.1041v1, Lemma 4.12 (p. 25): if `|A + B| = |A| + |B|`, `|A| ≥ 3`, `A + B` aperiodic and
`A` an arithmetic progression with difference `d`, then `h_d(B) = 1` (one point added to `B` gives a
progression with difference `d`) and (16) holds.

Proof here (in `ZMod N`, `A = I x k`): with `f j = |I x j + B|`, the increments `f (j+1) − f j` are
`≥ 1` while the sum is not everything (else the set is `+1`-invariant) and non-increasing (an element new at
step `j + 1`, minus `1`, is new at step `j`). They add up to `k` over `k − 1` steps, so the first is `2` and
the second `1`: then `S = I x 2 + B` has one right end, so it is an interval (`eq_I_of_end`), and `B` is that
interval minus its last point and one hole. The source counts `d`-components instead; same content.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

section Z

variable {N : ℕ} [NeZero N]

theorem I_mono {x : ZMod N} {a b : ℕ} (h : a ≤ b) : I x a ⊆ I x b := by
  intro z hz; obtain ⟨i, hi, e⟩ := mem_I.1 hz; exact mem_I.2 ⟨i, by omega, e⟩

theorem sum_mono (B : Finset (ZMod N)) {x : ZMod N} {a b : ℕ} (h : a ≤ b) : I x a + B ⊆ I x b + B :=
  add_subset_add_right (I_mono h)

/-- New elements at step `j + 1`, shifted by `−1`, are new at step `j`. -/
theorem new_le (B : Finset (ZMod N)) (x : ZMod N) (j : ℕ) :
    ((I x (j + 2) + B) \ (I x (j + 1) + B)).card ≤ ((I x (j + 1) + B) \ (I x j + B)).card := by
  classical
  apply card_le_card_of_injOn (fun z => z - 1)
  · intro z hz
    simp only [coe_sdiff, Set.mem_diff, mem_coe] at hz ⊢
    obtain ⟨h1, h2⟩ := hz
    obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.1 h1
    obtain ⟨i, hi, rfl⟩ := mem_I.1 hu
    have hij : i = j + 1 := by
      by_contra hne
      exact h2 (mem_add.2 ⟨x + i, mem_I.2 ⟨i, by omega, rfl⟩, b, hb, rfl⟩)
    subst hij
    refine ⟨mem_add.2 ⟨x + (j : ℕ), mem_I.2 ⟨j, by omega, rfl⟩, b, hb, by push_cast; ring⟩, ?_⟩
    intro hc
    obtain ⟨u', hu', b', hb', e⟩ := mem_add.1 hc
    obtain ⟨i', hi', rfl⟩ := mem_I.1 hu'
    apply h2
    refine mem_add.2 ⟨x + ((i' + 1 : ℕ) : ZMod N), mem_I.2 ⟨i' + 1, by omega, rfl⟩, b', hb', ?_⟩
    push_cast at e ⊢
    linear_combination e
  · intro z _ z' _ e; simpa using e

/-- A step adds a point while the sum is not everything. -/
theorem new_pos {B : Finset (ZMod N)} (hB : B.Nonempty) {x : ZMod N} {j : ℕ} (hj : 1 ≤ j)
    (hne : I x (j + 1) + B ≠ univ) : 1 ≤ ((I x (j + 1) + B) \ (I x j + B)).card := by
  classical
  by_contra h0
  push_neg at h0
  have hsub : I x (j + 1) + B ⊆ I x j + B := by
    intro z hz; by_contra hz'
    have : z ∈ (I x (j + 1) + B) \ (I x j + B) := mem_sdiff.2 ⟨hz, hz'⟩
    have := card_pos.2 ⟨z, this⟩; omega
  apply hne
  apply univ_of_succ
  · obtain ⟨b, hb⟩ := hB
    exact ⟨x + b, mem_add.2 ⟨x, mem_I.2 ⟨0, by omega, by simp⟩, b, hb, rfl⟩⟩
  · intro s hs
    obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.1 (hsub hs)
    obtain ⟨i, hi, rfl⟩ := mem_I.1 hu
    have : x + ((i + 1 : ℕ) : ZMod N) + b ∈ I x (j + 1) + B :=
      mem_add.2 ⟨_, mem_I.2 ⟨i + 1, by omega, rfl⟩, b, hb, rfl⟩
    push_cast at this
    rwa [show x + (i : ZMod N) + b + 1 = x + ((i : ZMod N) + 1) + b by ring]

theorem card_I1 (B : Finset (ZMod N)) (x : ZMod N) : (I x 1 + B).card = B.card := by
  have : I x 1 = {x} := by ext z; simp [mem_I]; constructor <;> intro h <;> exact h.symm
  rw [this, singleton_add]
  exact card_image_of_injective _ (add_right_injective x)

/-- The end of Lemma 4.12's core: `|I x 2 + B| = |B| + 2` and `|I x 3 + B| = |I x 2 + B| + 1` make `B`
an interval minus one interior point. -/
theorem tail412 {B : Finset (ZMod N)} (hB : B.Nonempty) {x : ZMod N} (hSu : I x 2 + B ≠ univ)
    (d1 : (I x 2 + B).card = B.card + 2) (d2 : (I x 3 + B).card = (I x 2 + B).card + 1) :
    ∃ z β, β ∉ B ∧ insert β B = I z (B.card + 1) := by
  classical
  -- `S = I x 2 + B` is an interval
  set S := I x 2 + B with hS
  have hSne : S.Nonempty := by
    obtain ⟨b, hb⟩ := hB; exact ⟨x + b, mem_add.2 ⟨x, mem_I.2 ⟨0, by omega, by simp⟩, b, hb, rfl⟩⟩
  have hnew : ((I x 3 + B) \ S).card = 1 := by
    have := card_sdiff_add_card_eq_card (sum_mono B (x := x) (show 2 ≤ 3 by omega))
    rw [← hS] at this; omega
  have hend : ∀ e ∈ S, e + 1 ∉ S → e + 1 ∈ (I x 3 + B) \ S := by
    intro e he he1
    obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.1 he
    obtain ⟨i, hi, rfl⟩ := mem_I.1 hu
    refine mem_sdiff.2 ⟨mem_add.2 ⟨x + ((i + 1 : ℕ) : ZMod N), mem_I.2 ⟨i + 1, by omega, rfl⟩, b, hb, ?_⟩, he1⟩
    push_cast; ring
  obtain ⟨y, hy⟩ := eq_I_of_end hSne hSu (by
    intro e he e' he' h1 h2
    obtain ⟨w, hw⟩ := card_eq_one.1 hnew
    have a := hend e he h1; have b := hend e' he' h2
    rw [hw, mem_singleton] at a b
    exact add_right_cancel (a.trans b.symm))
  have hScard : S.card = B.card + 2 := d1
  have hLN : B.card + 2 < N := by
    have := card_le_univ S; rw [ZMod.card] at this
    rcases eq_or_lt_of_le this with h | h
    · exact absurd (eq_univ_of_card S (by rw [h, ZMod.card])) hSu
    · omega
  rw [hScard] at hy
  -- `B' = x + B`
  set B' := I x 1 + B with hB'
  have hB'S : B' ⊆ S := sum_mono B (by omega)
  have hB'c : B'.card = B.card := card_I1 B x
  have hlast : y + ((B.card + 1 : ℕ) : ZMod N) ∉ B' := by
    intro h
    have : y + ((B.card + 1 : ℕ) : ZMod N) + 1 ∈ S := by
      obtain ⟨u, hu, b, hb, e⟩ := mem_add.1 h
      obtain ⟨i, hi, rfl⟩ := mem_I.1 hu
      have : i = 0 := by omega
      subst this
      rw [← e]
      exact mem_add.2 ⟨x + ((1 : ℕ) : ZMod N), mem_I.2 ⟨1, by omega, rfl⟩, b, hb, by push_cast; ring⟩
    rw [hy, mem_I] at this
    obtain ⟨i, hi, e⟩ := this
    have e' : (i : ZMod N) = ((B.card + 2 : ℕ) : ZMod N) := by
      push_cast at e ⊢; linear_combination e
    have := natCast_inj_lt (N := N) (by omega) (by omega) e'
    omega
  have hB'sub : B' ⊆ I y (B.card + 1) := by
    intro u hu
    have := hB'S hu
    rw [hy, mem_I] at this
    obtain ⟨i, hi, rfl⟩ := this
    refine mem_I.2 ⟨i, ?_, rfl⟩
    by_contra hc
    exact hlast (by rwa [show i = B.card + 1 by omega] at hu)
  have hIc : (I y (B.card + 1)).card = B.card + 1 := card_I (by omega)
  obtain ⟨β', hβ'⟩ : ∃ β', β' ∈ I y (B.card + 1) ∧ β' ∉ B' := by
    by_contra h; push_neg at h
    have := card_le_card (show I y (B.card + 1) ⊆ B' from fun z hz => h z hz)
    omega
  have hins : insert β' B' = I y (B.card + 1) := by
    apply eq_of_subset_of_card_le (insert_subset hβ'.1 hB'sub)
    rw [card_insert_of_notMem hβ'.2]; omega
  -- shift back by `−x`
  have hB'eq : B' = B.image (fun b => x + b) := by
    rw [hB']
    have : I x 1 = {x} := by ext z; simp [mem_I]; constructor <;> intro h <;> exact h.symm
    rw [this, singleton_add]; rfl
  refine ⟨y - x, β' - x, ?_, ?_⟩
  · intro hb
    apply hβ'.2
    rw [hB'eq]; exact mem_image.2 ⟨_, hb, by ring⟩
  · ext w
    rw [mem_insert, mem_I]
    have key : ∀ v, v ∈ B ↔ x + v ∈ B' := fun v => by
      rw [hB'eq, mem_image]
      constructor
      · intro h; exact ⟨v, h, rfl⟩
      · rintro ⟨u, hu, e⟩; rwa [add_left_cancel e] at hu
    have := congrArg (fun T => x + w ∈ T) hins
    simp only [mem_insert, mem_I] at this
    rw [key w]
    constructor
    · intro h
      have : ∃ i < B.card + 1, y + (i : ZMod N) = x + w := by
        rw [← this]; rcases h with h | h
        · left; rw [h]; ring
        · right; exact h
      obtain ⟨i, hi, e⟩ := this
      exact ⟨i, hi, by linear_combination e⟩
    · rintro ⟨i, hi, e⟩
      have : x + w = β' ∨ x + w ∈ B' := by
        rw [this]; exact ⟨i, hi, by linear_combination e⟩
      rcases this with h | h
      · left; linear_combination h
      · right; exact h

/-- The core of Lemma 4.12 in `ZMod N`. -/
theorem z412 {B : Finset (ZMod N)} (hB : B.Nonempty) {x : ZMod N} {k : ℕ} (hk : 3 ≤ k)
    (hc : (I x k + B).card = k + B.card) (hne : I x k + B ≠ univ) :
    ∃ z β, β ∉ B ∧ insert β B = I z (B.card + 1) := by
  classical
  set f : ℕ → ℕ := fun j => (I x j + B).card with hf
  have dcard : ∀ j, f (j + 1) = f j + ((I x (j + 1) + B) \ (I x j + B)).card := by
    intro j
    have := card_sdiff_add_card_eq_card (sum_mono B (x := x) (show j ≤ j + 1 by omega))
    simp only [hf]; omega
  have hne' : ∀ j, j ≤ k → I x j + B ≠ univ := fun j hj h =>
    hne (eq_univ_of_forall fun z => sum_mono B hj (h ▸ mem_univ z))
  -- increments at least one, and non-increasing
  have dpos : ∀ j, 1 ≤ j → j + 1 ≤ k → f j + 1 ≤ f (j + 1) := by
    intro j hj hjk
    have := new_pos hB (x := x) hj (hne' _ hjk); rw [dcard]; omega
  have dmono : ∀ j, f (j + 1 + 1) + f j ≤ 2 * f (j + 1) := by
    intro j
    have := new_le B x j
    have e1 : f (j + 1 + 1) = f (j + 1) + ((I x (j + 2) + B) \ (I x (j + 1) + B)).card := dcard (j + 1)
    have e2 := dcard j
    omega
  have f1 : f 1 = B.card := card_I1 B x
  have fk : f k = k + B.card := hc
  -- lower bound: `f m ≥ f a + (m − a)`
  have lower : ∀ a m, 1 ≤ a → a ≤ m → m ≤ k → f a + (m - a) ≤ f m := by
    intro a m ha ham hmk
    induction m, ham using Nat.le_induction with
    | base => simp
    | succ m hm ih => have := dpos m (by omega) hmk; have := ih (by omega); omega
  -- upper bound: `f m ≤ f a + (m − a) (f (a+1) − f a)` for `a ≥ 1`
  have upper : ∀ a m, a ≤ m → f m + (m - a) * f a ≤ f a + (m - a) * f (a + 1) := by
    intro a m ham
    have step : ∀ j, a ≤ j → f (j + 1) + f a ≤ f j + f (a + 1) := by
      intro j haj
      induction j, haj using Nat.le_induction with
      | base => omega
      | succ j hj ih => have := dmono j; omega
    induction m, ham using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have := step m hm
      rw [show m + 1 - a = (m - a) + 1 by omega, add_mul, add_mul, one_mul, one_mul]
      omega
  have d1 : f 2 = B.card + 2 := by
    have l1 := lower 2 k (by omega) (by omega) le_rfl
    have l2 : f 1 + 1 ≤ f 2 := dpos 1 le_rfl (by omega)
    rcases Nat.lt_or_ge (f 2) (B.card + 2) with h | h
    · -- increments `≤ 1` from the first on
      have hu := upper 1 k (by omega)
      have h21 : f (1 + 1) ≤ f 1 + 1 := by show f 2 ≤ f 1 + 1; omega
      have hm := Nat.mul_le_mul_left (k - 1) h21
      rw [mul_add, mul_one] at hm
      omega
    · omega
  have d2 : f 3 = f 2 + 1 := by
    have l1 := lower 3 k (by omega) (by omega) le_rfl
    have l2 : f 2 + 1 ≤ f 3 := dpos 2 (by omega) (by omega)
    omega
  exact tail412 hB (hne' 2 (by omega)) d1 d2

end Z

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Lemma 4.12 with only the hypotheses it uses. -/
theorem l412_gen {A B : Finset G} (hc : (A + B).card = A.card + B.card) (hape : Ape (A + B))
    (hA : 3 ≤ A.card) (hBn : B.Nonempty) (hap : IsAP A) : E16 A B ∧ NS B := by
  classical
  obtain ⟨N, hN, φ, x, hbij, himg⟩ := hap
  have hinj := hbij.1
  have h2 : 2 ≤ Fintype.card G := by have := card_le_univ A; omega
  have hABne : A + B ≠ univ := fun h => not_ape_univ h2 (h ▸ hape)
  have hBz : (B.image φ).card = B.card := card_image_of_injective _ hinj
  have himgAB : (A + B).image φ = A.image φ + B.image φ := image_add φ
  have hcz : (I x A.card + B.image φ).card = A.card + (B.image φ).card := by
    rw [← himg, ← himgAB, card_image_of_injective _ hinj, hc, hBz]
  have hnez : I x A.card + B.image φ ≠ univ := by
    rw [← himg, ← himgAB]; intro h
    apply hABne; ext g; simp only [mem_univ, iff_true]
    have : φ g ∈ (A + B).image φ := h ▸ mem_univ _
    obtain ⟨g', hg', e⟩ := mem_image.1 this; rwa [hinj e] at hg'
  have hBne : (B.image φ).Nonempty := hBn.image φ
  obtain ⟨z, β', hβ', hins⟩ := z412 hBne (by omega : 3 ≤ A.card) hcz hnez
  obtain ⟨β, rfl⟩ := hbij.2 β'
  have hβ : β ∉ B := fun h => hβ' (mem_image_of_mem φ h)
  have hinsimg : (insert β B).image φ = I z (insert β B).card := by
    rw [image_insert, hins, card_insert_of_notMem hβ, hBz]
  refine ⟨?_, ⟨β, Or.inr ⟨N, hN, φ, z, hbij, hinsimg⟩⟩⟩
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < A.card by omega)
  refine ⟨a, β, ?_⟩
  rw [insert_eq_of_mem ha]
  have hle : A.card + B.card ≤ N := by
    have := card_le_univ (I x A.card + B.image φ); rw [ZMod.card, hcz, hBz] at this; exact this
  have hsum : (A + insert β B).image φ = I (x + z) (A.card + B.card) := by
    rw [image_add φ, himg, hinsimg, card_insert_of_notMem hβ, I_add (by omega) (by omega)]
    congr 1
  have hcard := congrArg card hsum
  rw [card_image_of_injective _ hinj, card_I hle] at hcard
  rw [card_insert_of_notMem hβ]; omega

/-- **Lemma 4.12** (`L412Stmt`). -/
theorem l412 : L412Stmt := by
  intro G _ _ _ A B hcore hA hB hap
  obtain ⟨hc, hape, -⟩ := hcore
  exact l412_gen hc hape hA (card_pos.1 (by omega)) hap

end BridgePlan.Cited.G41
