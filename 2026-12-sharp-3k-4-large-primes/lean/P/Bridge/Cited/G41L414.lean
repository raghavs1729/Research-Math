import P.Bridge.Cited.G41L413

/-!
# Grynkiewicz's Theorem 4.1: Lemma 4.14 (`L414Stmt`)

Source: arXiv:0710.1041v1, Lemma 4.14 (pp. 27–28): under `Core A B` and `Adm A B`, if `A ∪ {x}` is an
arithmetic progression (`x ∉ A`), then (16) holds and `NS B`.

Proof here, in the coordinates `ZMod N` of the progression, `A ∪ {x} = I y (k + 1)`, `x = y + i`:
* `i = 0` or `i = k`: `A` is a progression, Lemma 4.12.
* `1 ≤ i ≤ k − 1`: with `U = I y (k + 1) + B ⊇ A + B`, every element of `U \ (A + B)` is `x + b` with `b`
  an isolated point of `B` (`sub_bound`), so `|U| ≤ |A + B| + s`, `s` the number of isolated points. The
  number `c` of runs of `B` (`|I y 2 + B| = |B| + c`, `card_pair_ends`) is `≤ 2`: for `k ≥ 4` by Lemma 4.13
  (the source's step), for `k = 3` directly (`c_le_two_k3`, using `|(A + B)ᶜ| ≥ 4` from `Adm`). If `c = 1`,
  `B` is an interval and Lemma 4.12 applies to `(B, A)`. If `c = 2`, `s ≤ 1` (`|B| ≥ 3`), and the increments
  of `j ↦ |I y j + B|` (Lemma 4.12's core) give `|I y 3 + B| = |I y 2 + B| + 1`: `B` is an interval minus
  one point (`tail412`), and (16) holds with `α = x` (the source's (37) and its two cases).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

section Z

variable {N : ℕ} [NeZero N]

/-- Right ends of runs. -/
def ends (B : Finset (ZMod N)) : Finset (ZMod N) := B.filter (fun b => b + 1 ∉ B)

/-- Isolated points. -/
def sing (B : Finset (ZMod N)) : Finset (ZMod N) := B.filter (fun b => b - 1 ∉ B ∧ b + 1 ∉ B)

theorem sing_sub_ends (B : Finset (ZMod N)) : sing B ⊆ ends B := by
  intro b hb; simp only [sing, ends, mem_filter] at hb ⊢; exact ⟨hb.1, hb.2.2⟩

/-- `|I x 2 + B| = |B| + #ends`. -/
theorem card_pair_ends (B : Finset (ZMod N)) (x : ZMod N) :
    (I x 2 + B).card = B.card + (ends B).card := by
  classical
  have hsub := sum_mono B (x := x) (show 1 ≤ 2 by omega)
  have h1 := card_sdiff_add_card_eq_card hsub
  have h2 := card_I1 B x
  have e : (I x 2 + B) \ (I x 1 + B) = (ends B).image (fun b => x + 1 + b) := by
    ext z
    simp only [mem_sdiff, mem_image, ends, mem_filter]
    constructor
    · rintro ⟨h, hn⟩
      obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.1 h
      obtain ⟨t, ht, rfl⟩ := mem_I.1 hu
      have ht1 : t = 1 := by
        by_contra hne
        exact hn (mem_add.2 ⟨x + (t : ZMod N), mem_I.2 ⟨t, by omega, rfl⟩, b, hb, rfl⟩)
      subst ht1
      refine ⟨b, ⟨hb, fun hb1 => hn ?_⟩, by push_cast; ring⟩
      exact mem_add.2 ⟨x + ((0 : ℕ) : ZMod N), mem_I.2 ⟨0, by omega, rfl⟩, b + 1, hb1, by push_cast; ring⟩
    · rintro ⟨b, ⟨hb, hb1⟩, rfl⟩
      refine ⟨mem_add.2 ⟨x + ((1 : ℕ) : ZMod N), mem_I.2 ⟨1, by omega, rfl⟩, b, hb, by push_cast; ring⟩, ?_⟩
      intro h
      obtain ⟨u, hu, b', hb', e⟩ := mem_add.1 h
      obtain ⟨t, ht, rfl⟩ := mem_I.1 hu
      have : t = 0 := by omega
      subst this
      apply hb1
      have : b' = b + 1 := by push_cast at e; linear_combination e
      rwa [← this]
  rw [e, card_image_of_injective _ (add_right_injective _)] at h1
  omega

/-- If every right end is isolated (and `B ≠ univ`), every point is isolated. -/
theorem all_sing {B : Finset (ZMod N)} (hne : B ≠ univ) (h : ends B ⊆ sing B) : B ⊆ sing B := by
  intro b hb
  have hex : ∃ m : ℕ, b + ((m + 1 : ℕ) : ZMod N) ∉ B := by
    by_contra hc; push Not at hc
    apply hne
    apply eq_univ_of_forall; intro z
    have := hc ((z - b).val + N - 1)
    have e : ((((z - b).val + N - 1) + 1 : ℕ) : ZMod N) = z - b := by
      rw [show (z - b).val + N - 1 + 1 = (z - b).val + N by have := NeZero.pos N; omega]
      push_cast; simp
    rwa [e, add_sub_cancel] at this
  set m := Nat.find hex with hm
  have hm1 : b + ((m + 1 : ℕ) : ZMod N) ∉ B := Nat.find_spec hex
  have hm2 : ∀ j < m, b + ((j + 1 : ℕ) : ZMod N) ∈ B := fun j hj => by
    have := Nat.find_min hex hj; push Not at this; exact this
  have hbm : b + (m : ZMod N) ∈ B := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0]; simpa using hb
    · have := hm2 (m - 1) (by omega)
      rwa [show m - 1 + 1 = m by omega] at this
  have hend : b + (m : ZMod N) ∈ ends B := by
    simp only [ends, mem_filter]; refine ⟨hbm, ?_⟩; push_cast at hm1; rwa [← add_assoc] at hm1
  have hs := h hend
  simp only [sing, mem_filter] at hs
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [h0, Nat.cast_zero, add_zero] at hs
    simp only [sing, mem_filter]; exact ⟨hb, hs.2.1, hs.2.2⟩
  · exfalso; apply hs.2.1
    rcases Nat.eq_zero_or_pos (m - 1) with h1 | h1
    · have : m = 1 := by omega
      rw [this]; simpa using hb
    · have := hm2 (m - 2) (by omega)
      rw [show m - 2 + 1 = m - 1 by omega, Nat.cast_sub (by omega)] at this
      rwa [show b + (m : ZMod N) - 1 = b + ((m : ZMod N) - ((1 : ℕ) : ZMod N)) by push_cast; ring]

/-- Elements of `I y (k + 1) + B` outside `A + B` (`A` = the interval minus the interior point `y + i`)
come from isolated points of `B`. -/
theorem sub_bound {B Az : Finset (ZMod N)} {y : ZMod N} {k i : ℕ} (hi1 : 1 ≤ i) (hik : i + 1 ≤ k)
    (hAmem : ∀ t ≤ k, t ≠ i → y + (t : ZMod N) ∈ Az) (hAsub : Az ⊆ I y (k + 1)) :
    (I y (k + 1) + B).card ≤ (Az + B).card + (sing B).card := by
  classical
  have hsub : Az + B ⊆ I y (k + 1) + B := add_subset_add_right hAsub
  have h1 := card_sdiff_add_card_eq_card hsub
  have h2 : ((I y (k + 1) + B) \ (Az + B)).card ≤ (sing B).card := by
    apply card_le_card_of_injOn (fun z => z - (y + (i : ZMod N)))
    · intro z hz
      simp only [coe_sdiff, Set.mem_diff, mem_coe] at hz ⊢
      obtain ⟨h, hn⟩ := hz
      obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.1 h
      obtain ⟨t, ht, rfl⟩ := mem_I.1 hu
      have hti : t = i := by
        by_contra hne
        exact hn (mem_add.2 ⟨_, hAmem t (by omega) hne, b, hb, rfl⟩)
      subst hti
      have e : y + (t : ZMod N) + b - (y + (t : ZMod N)) = b := by ring
      rw [e]
      simp only [sing, mem_filter]
      refine ⟨hb, fun hb1 => hn ?_, fun hb1 => hn ?_⟩
      · refine mem_add.2 ⟨y + ((t + 1 : ℕ) : ZMod N), hAmem (t + 1) (by omega) (by omega), b - 1, hb1, ?_⟩
        push_cast; ring
      · refine mem_add.2 ⟨y + ((t - 1 : ℕ) : ZMod N), hAmem (t - 1) (by omega) (by omega), b + 1, hb1, ?_⟩
        rw [Nat.cast_sub hi1]; push_cast; ring
    · intro z _ z' _ e; simpa using e
  omega

theorem univ_of_pred {S : Finset (ZMod N)} (hS : S.Nonempty) (h : ∀ s ∈ S, s - 1 ∈ S) : S = univ := by
  have : -S = univ := univ_of_succ hS.neg (fun t ht => by
    rw [mem_neg'] at ht ⊢; have := h _ ht; rwa [neg_add, sub_eq_add_neg] at *)
  rw [eq_univ_iff_forall]; intro z
  have := this ▸ mem_univ (-z)
  rwa [mem_neg', neg_neg] at this

/-- The core of Lemma 4.14 in `ZMod N`, with at most two runs. -/
theorem z414 {B Az : Finset (ZMod N)} (hB : B.Nonempty) (hB3 : 3 ≤ B.card) {y : ZMod N} {k i : ℕ}
    (hk : 3 ≤ k) (hi1 : 1 ≤ i) (hik : i + 1 ≤ k)
    (hAmem : ∀ t ≤ k, t ≠ i → y + (t : ZMod N) ∈ Az) (hAsub : Az ⊆ I y (k + 1))
    (hc : (Az + B).card = k + B.card) (hD3 : 3 ≤ (Az + B)ᶜ.card)
    (hc2 : (I y 2 + B).card ≤ B.card + 2) :
    (∃ z, B = I z B.card) ∨ ∃ z β, β ∉ B ∧ insert β B = I z (B.card + 1) := by
  classical
  set f : ℕ → ℕ := fun j => (I y j + B).card with hf
  have hU := sub_bound (B := B) hi1 hik hAmem hAsub
  have hse := card_le_card (sing_sub_ends B)
  have hpe := card_pair_ends B y
  have hD : (Az + B)ᶜ.card + (Az + B).card = N := by rw [card_compl_add_card, ZMod.card]
  have hUN : I y (k + 1) + B ≠ univ := by
    intro h; have := card_univ (α := ZMod N); rw [← h, ZMod.card] at this; omega
  have hne' : ∀ j, j ≤ k + 1 → I y j + B ≠ univ := fun j hj h =>
    hUN (eq_univ_of_forall fun z => sum_mono B hj (h ▸ mem_univ z))
  have hBu : B ≠ univ := by
    intro h; apply hne' 1 (by omega)
    apply eq_univ_of_forall; intro z
    exact mem_add.2 ⟨y, mem_I.2 ⟨0, by omega, by simp⟩, z - y, h ▸ mem_univ _, by ring⟩
  have dpos : ∀ j, 1 ≤ j → j ≤ k → f j + 1 ≤ f (j + 1) := by
    intro j hj hjk
    have := new_pos hB (x := y) hj (hne' _ (by omega))
    have h2 := card_sdiff_add_card_eq_card (sum_mono B (x := y) (show j ≤ j + 1 by omega))
    simp only [hf]; omega
  have f1 : f 1 = B.card := card_I1 B y
  have lower : ∀ a m, 1 ≤ a → a ≤ m → m ≤ k + 1 → f a + (m - a) ≤ f m := by
    intro a m ha ham hmk
    induction m, ham using Nat.le_induction with
    | base => simp
    | succ m hm ih => have := dpos m (by omega) (by omega); have := ih (by omega); omega
  -- one run: an interval
  have hc1 : 1 ≤ (ends B).card := by
    have h12 : (I y 1 + B).card + 1 ≤ (I y 2 + B).card := dpos 1 le_rfl (by omega)
    have := card_I1 B y
    omega
  rcases (show (ends B).card = 1 ∨ (ends B).card = 2 by omega) with h1 | h2
  · left
    obtain ⟨e, he⟩ := card_eq_one.1 h1
    exact eq_I_of_end hB hBu (fun a ha a' ha' h h' => by
      have a1 : a ∈ ends B := by simp only [ends, mem_filter]; exact ⟨ha, h⟩
      have a2 : a' ∈ ends B := by simp only [ends, mem_filter]; exact ⟨ha', h'⟩
      rw [he, mem_singleton] at a1 a2; rw [a1, a2])
  · right
    -- at most one isolated point
    have hs1 : (sing B).card ≤ 1 := by
      by_contra hc'
      have hse' : sing B = ends B := eq_of_subset_of_card_le (sing_sub_ends B) (by omega)
      have := card_le_card (all_sing hBu (hse' ▸ subset_refl _))
      have := card_le_card (show sing B ⊆ B from filter_subset _ _)
      omega
    have l3 : (I y 3 + B).card + (k + 1 - 3) ≤ (I y (k + 1) + B).card :=
      lower 3 (k + 1) (by omega) (by omega) le_rfl
    have d2 : (I y 2 + B).card + 1 ≤ (I y 3 + B).card := dpos 2 (by omega) (by omega)
    have f2 : (I y 2 + B).card = B.card + 2 := by omega
    exact tail412 hB (hne' 2 (by omega)) f2 (by omega)

/-- For `k = 3`, at most two runs (`|(A + B)ᶜ| ≥ 4`). -/
theorem c_le_two_k3 {B Az : Finset (ZMod N)} (hB : B.Nonempty) {y : ZMod N} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2)
    (hAmem : ∀ t ≤ 3, t ≠ i → y + (t : ZMod N) ∈ Az) (hAsub : Az ⊆ I y 4)
    (hc : (Az + B).card = 3 + B.card) (hD4 : 4 ≤ (Az + B)ᶜ.card) :
    (I y 2 + B).card ≤ B.card + 2 := by
  classical
  have hU : (I y 4 + B).card ≤ (Az + B).card + (sing B).card :=
    sub_bound (B := B) (k := 3) hi1 (by omega) hAmem hAsub
  have hse := card_le_card (sing_sub_ends B)
  have hpe := card_pair_ends B y
  have hD : (Az + B)ᶜ.card + (Az + B).card = N := by rw [card_compl_add_card, ZMod.card]
  -- `c ≤ 3` from a shifted pair inside `A + B`
  have pair_in : ∀ a : ℕ, a + 1 ≤ 3 → a ≠ i → a + 1 ≠ i → I (y + (a : ZMod N)) 2 + B ⊆ Az + B := by
    intro a ha h1 h2
    apply add_subset_add_right
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_I.1 hz
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hAmem a (by omega) h1
    · have := hAmem (a + 1) ha h2; push_cast at this ⊢; rwa [add_assoc]
  have hUN : I y 4 + B ≠ univ := by
    intro h
    have hc3 : (ends B).card ≤ 3 := by
      have a0 : ∃ a : ℕ, a + 1 ≤ 3 ∧ a ≠ i ∧ a + 1 ≠ i := by
        rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
        · exact ⟨2, by omega, by omega, by omega⟩
        · exact ⟨0, by omega, by omega, by omega⟩
      obtain ⟨a, ha, h1, h2⟩ := a0
      have := card_le_card (pair_in a ha h1 h2)
      have := card_pair_ends B (y + (a : ZMod N))
      omega
    have := card_univ (α := ZMod N); rw [← h, ZMod.card] at this; omega
  rcases (show i = 2 ∨ i = 1 by omega) with rfl | rfl
  · -- `A = {y, y+1, y+3}`
    have hin := pair_in 0 (by omega) (by omega) (by omega)
    rw [Nat.cast_zero, add_zero] at hin
    have hne3 : I y 3 + B ≠ univ := fun h =>
      hUN (eq_univ_of_forall fun z => sum_mono B (show 3 ≤ 4 by omega) (h ▸ mem_univ z))
    have : 1 ≤ ((I y 4 + B) \ (I y 3 + B)).card := new_pos hB (x := y) (j := 3) (by omega) hUN
    obtain ⟨z, hz⟩ := card_pos.1 (show 0 < ((I y 4 + B) \ (I y 3 + B)).card by omega)
    obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
    obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.1 hz1
    obtain ⟨t, ht, rfl⟩ := mem_I.1 hu
    have ht3 : t = 3 := by
      by_contra hne
      exact hz2 (mem_add.2 ⟨_, mem_I.2 ⟨t, by omega, rfl⟩, b, hb, rfl⟩)
    subst ht3
    have hzD : y + ((3 : ℕ) : ZMod N) + b ∈ Az + B := mem_add.2 ⟨_, hAmem 3 le_rfl (by omega), b, hb, rfl⟩
    have hzn : y + ((3 : ℕ) : ZMod N) + b ∉ I y 2 + B := fun h =>
      hz2 (sum_mono B (show 2 ≤ 3 by omega) h)
    have := card_le_card (insert_subset hzD hin)
    rw [card_insert_of_notMem hzn] at this
    omega
  · -- `A = {y, y+2, y+3}`
    have hin := pair_in 2 (by omega) (by omega) (by omega)
    have hp2 := card_pair_ends B (y + ((2 : ℕ) : ZMod N))
    -- an element of `I y 4 + B` outside `I (y+1) 3 + B`
    have hsub : I (y + 1) 3 + B ⊆ I y 4 + B := add_subset_add_right (by
      intro z hz; obtain ⟨t, ht, rfl⟩ := mem_I.1 hz
      exact mem_I.2 ⟨t + 1, by omega, by push_cast; ring⟩)
    obtain ⟨z, hz1, hz2⟩ : ∃ z ∈ I y 4 + B, z ∉ I (y + 1) 3 + B := by
      by_contra hcon; push Not at hcon
      apply hUN
      apply univ_of_pred
      · obtain ⟨b, hb⟩ := hB
        exact ⟨y + b, mem_add.2 ⟨y, mem_I.2 ⟨0, by omega, by simp⟩, b, hb, rfl⟩⟩
      · intro s hs
        obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.1 (hcon s hs)
        obtain ⟨t, ht, rfl⟩ := mem_I.1 hu
        exact mem_add.2 ⟨y + (t : ZMod N), mem_I.2 ⟨t, by omega, rfl⟩, b, hb, by ring⟩
    obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.1 hz1
    obtain ⟨t, ht, rfl⟩ := mem_I.1 hu
    have ht0 : t = 0 := by
      by_contra hne
      exact hz2 (mem_add.2 ⟨(y + 1) + ((t - 1 : ℕ) : ZMod N), mem_I.2 ⟨t - 1, by omega, rfl⟩, b, hb, by
        rw [Nat.cast_sub (by omega)]; push_cast; ring⟩)
    subst ht0
    have hzD : y + ((0 : ℕ) : ZMod N) + b ∈ Az + B := mem_add.2 ⟨_, hAmem 0 (by omega) (by omega), b, hb, rfl⟩
    have hzn : y + ((0 : ℕ) : ZMod N) + b ∉ I (y + ((2 : ℕ) : ZMod N)) 2 + B := by
      intro h; apply hz2
      obtain ⟨u', hu', b', hb', e⟩ := mem_add.1 h
      obtain ⟨t', ht', rfl⟩ := mem_I.1 hu'
      exact mem_add.2 ⟨(y + 1) + ((t' + 1 : ℕ) : ZMod N), mem_I.2 ⟨t' + 1, by omega, rfl⟩, b', hb', by
        rw [← e]; push_cast; ring⟩
    have := card_le_card (insert_subset hzD hin)
    rw [card_insert_of_notMem hzn] at this
    omega

end Z

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Lemma 4.14** (`L414Stmt`), from Lemma 4.10 (through Lemma 4.13). -/
theorem l414 (h410 : L410Stmt) : L414Stmt := by
  intro G _ _ _ A B x hcore hadm hx hap
  classical
  have hcore' := hcore
  obtain ⟨hc, hape, -, -, -, -, -⟩ := hcore
  obtain ⟨hA3, hB3, hC3, -, hnAC, -⟩ := hadm
  obtain ⟨N, hN, φ, y, hbij, himg⟩ := hap
  have hinj := hbij.1
  have hcardG : Fintype.card G = N := by rw [Fintype.card_of_bijective hbij, ZMod.card]
  set k := A.card with hkdef
  rw [card_insert_of_notMem hx] at himg
  have hNk : k + 1 ≤ N := by
    have := card_le_univ (insert x A); rw [card_insert_of_notMem hx, hcardG] at this; exact this
  have hBzc : (B.image φ).card = B.card := card_image_of_injective _ hinj
  have hAzc : (A.image φ).card = k := card_image_of_injective _ hinj
  have hxI : φ x ∈ I y (k + 1) := himg ▸ mem_image_of_mem φ (mem_insert_self x A)
  obtain ⟨i, hi, hxi⟩ := mem_I.1 hxI
  have hAz_ins : insert (φ x) (A.image φ) = I y (k + 1) := by rw [← image_insert]; exact himg
  have hAmem : ∀ t ≤ k, t ≠ i → y + (t : ZMod N) ∈ A.image φ := by
    intro t ht hti
    have : y + (t : ZMod N) ∈ insert (φ x) (A.image φ) := hAz_ins ▸ mem_I.2 ⟨t, by omega, rfl⟩
    rcases mem_insert.1 this with h | h
    · exfalso; apply hti; rw [← hxi] at h
      exact natCast_inj_lt (N := N) (by omega) (by omega) (add_left_cancel h)
    · exact h
  have hxAz : φ x ∉ A.image φ := fun h => hx (by
    obtain ⟨a, ha, e⟩ := mem_image.1 h; rwa [hinj e] at ha)
  have hAsub : A.image φ ⊆ I y (k + 1) := hAz_ins ▸ subset_insert _ _
  have hsum : (A + B).image φ = A.image φ + B.image φ := image_add φ
  have hcz : (A.image φ + B.image φ).card = k + (B.image φ).card := by
    rw [← hsum, card_image_of_injective _ hinj, hc, hBzc]
  have hDc : (A.image φ + B.image φ)ᶜ.card = (A + B)ᶜ.card := by
    have h1 := card_compl_add_card (A.image φ + B.image φ)
    have h2 := card_compl_add_card (A + B)
    rw [ZMod.card] at h1; rw [hcardG] at h2
    have h3 : (A.image φ + B.image φ).card = (A + B).card := by
      rw [← hsum, card_image_of_injective _ hinj]
    omega
  have hBne : B.Nonempty := card_pos.1 (by omega)
  have hAne : A.Nonempty := card_pos.1 (by omega)
  -- an end hole: `A` is a progression
  by_cases hend : i = 0 ∨ i = k
  · have hapA : IsAP A := by
      rcases hend with h0 | hk
      · refine ⟨N, hN, φ, y + 1, hbij, ?_⟩
        ext w; rw [mem_I]
        constructor
        · intro hw
          obtain ⟨t, ht, rfl⟩ := mem_I.1 (hAsub hw)
          have ht0 : t ≠ 0 := by
            rintro rfl; apply hxAz; rw [← hxi, h0]; simpa using hw
          exact ⟨t - 1, by omega, by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩
        · rintro ⟨t, ht, rfl⟩
          have := hAmem (t + 1) (by omega) (by omega)
          push_cast at this; rwa [add_assoc, add_comm (1 : ZMod N)]
      · refine ⟨N, hN, φ, y, hbij, ?_⟩
        ext w; rw [mem_I]
        constructor
        · intro hw
          obtain ⟨t, ht, rfl⟩ := mem_I.1 (hAsub hw)
          have htk : t ≠ k := by
            rintro rfl; apply hxAz; rw [← hxi, hk]; exact hw
          exact ⟨t, by omega, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact hAmem t (by omega) (by omega)
    exact l412 G A B hcore' hA3 hB3 hapA
  push Not at hend
  obtain ⟨hi0, hik⟩ := hend
  -- at most two runs of `B`, or the conclusion (Lemma 4.13)
  have key : (I y 2 + B.image φ).card ≤ (B.image φ).card + 2 ∨ (E16 A B ∧ NS B) := by
    by_cases hk3 : k = 3
    · left
      have hD4 : 4 ≤ (A.image φ + B.image φ)ᶜ.card := by
        rw [hDc]; by_contra h; exact hnAC ⟨hk3.symm ▸ rfl, by omega⟩
      exact c_le_two_k3 (hBne.image φ) (i := i) (by omega) (by omega)
        (fun t ht hti => hAmem t (by omega) hti)
        (by have := hAsub; rwa [show k + 1 = 4 by omega] at this) (by rw [hcz, hk3]) hD4
    · obtain ⟨d, hd⟩ := hbij.2 1
      have h10 : (1 : ZMod N) ≠ 0 := by
        intro h
        have := natCast_inj_lt (N := N) (i := 1) (j := 0) (by omega) (by omega) (by simpa using h)
        omega
      have hd0 : d ≠ 0 := by rintro rfl; rw [map_zero] at hd; exact h10 hd.symm
      have hpair : ∀ X : Finset G, (X + {0, d}).image φ = I 0 2 + X.image φ := by
        intro X
        rw [image_add φ, image_insert, image_singleton, map_zero, hd, add_comm]
        congr 1
        ext z; simp only [mem_I, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0, by omega, by simp⟩
          · exact ⟨1, by omega, by simp⟩
        · rintro ⟨t, ht, rfl⟩
          rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp
      have hAd : (A + {0, d}).card = A.card + 2 := by
        rw [← card_image_of_injective _ hinj, hpair]
        have e : I 0 2 + A.image φ = I y (k + 2) := by
          ext w
          constructor
          · intro hw
            obtain ⟨u, hu, a, ha, rfl⟩ := mem_add.1 hw
            obtain ⟨s, hs, rfl⟩ := mem_I.1 hu
            obtain ⟨t, ht, rfl⟩ := mem_I.1 (hAsub ha)
            exact mem_I.2 ⟨s + t, by omega, by push_cast; ring⟩
          · intro hw
            obtain ⟨u, hu, rfl⟩ := mem_I.1 hw
            by_cases hu1 : u = k + 1
            · exact mem_add.2 ⟨0 + ((1 : ℕ) : ZMod N), mem_I.2 ⟨1, by omega, rfl⟩, _,
                hAmem k le_rfl (by omega), by rw [hu1]; push_cast; ring⟩
            by_cases hui : u = i
            · exact mem_add.2 ⟨0 + ((1 : ℕ) : ZMod N), mem_I.2 ⟨1, by omega, rfl⟩, _,
                hAmem (u - 1) (by omega) (by omega), by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩
            · exact mem_add.2 ⟨0 + ((0 : ℕ) : ZMod N), mem_I.2 ⟨0, by omega, rfl⟩, _,
                hAmem u (by omega) hui, by push_cast; ring⟩
        rw [e, card_I]
        have := hcz; have h1 := card_compl_add_card (A.image φ + B.image φ)
        rw [ZMod.card] at h1; omega
      rcases l413 h410 G A B d hcore' (by omega) hB3 hd0 hAd with ⟨hBd, -⟩ | h
      · left
        rw [← card_image_of_injective _ hinj, hpair, card_pair_ends, ← hBzc] at hBd
        rw [card_pair_ends]; omega
      · right; exact h
  rcases key with hc2 | h
  swap; · exact h
  have hD3 : 3 ≤ (A.image φ + B.image φ)ᶜ.card := by rw [hDc]; exact hC3
  rcases z414 (hBne.image φ) (by omega) (by omega : 3 ≤ k) (by omega) (by omega) hAmem hAsub hcz hD3 hc2 with
    ⟨z, hz⟩ | ⟨z, β', hβ', hins⟩
  · -- `B` is a progression: Lemma 4.12 for `(B, A)`
    have hapB : IsAP B := ⟨N, hN, φ, z, hbij, by rw [hz, hBzc]⟩
    have h1 := l412_gen (A := B) (B := A) (by rw [add_comm B A, add_comm B.card]; exact hc)
      (by rw [add_comm]; exact hape) hB3 hAne hapB
    exact ⟨e16_symm h1.1, ns_of_ap hBne hapB⟩
  · obtain ⟨β, rfl⟩ := hbij.2 β'
    have hβ : β ∉ B := fun h => hβ' (mem_image_of_mem φ h)
    have hinsimg : (insert β B).image φ = I z (insert β B).card := by
      rw [image_insert, hins, card_insert_of_notMem hβ, hBzc]
    refine ⟨⟨x, β, ?_⟩, ⟨β, Or.inr ⟨N, hN, φ, z, hbij, hinsimg⟩⟩⟩
    have hle : k + B.card + 1 ≤ N := by
      have h1 := card_compl_add_card (A.image φ + B.image φ)
      rw [ZMod.card] at h1; omega
    have hs : (insert x A + insert β B).image φ = I (y + z) (k + 1 + (B.card + 1) - 1) := by
      rw [image_add φ, himg, hinsimg, card_insert_of_notMem hβ, I_add (by omega) (by omega)]
    have hcard := congrArg card hs
    rw [card_image_of_injective _ hinj, card_I (by omega)] at hcard
    rw [card_insert_of_notMem hx, card_insert_of_notMem hβ]; omega

end BridgePlan.Cited.G41
