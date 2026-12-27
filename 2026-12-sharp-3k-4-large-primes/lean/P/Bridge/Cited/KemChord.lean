import P.Bridge.Cited.KemSeq

/-!
# Towards `KemCore`: sequence stability (Boothby–DeVos–Montejano, Section 7), second part

* `comp`: the third set of a maximal trio is near and quasi-stable when the first two are intervals of
  cosets;
* `two`: their Lemma 7.4 in the form needed (finite `G`): if `A` is near and `(A, B, C)` is a critical
  trio with `B`, `C` not inside one coset, then `φ(A) + φ(B)` or `φ(A) + φ(C)` is not everything. The
  proof here is a direct count (no extremal choice of a counterexample);
* `seq_stab`: their Lemma 7.5: all three sets are near and quasi-stable;
* `sub_near`: their Lemma 7.6.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.Trio

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} [NeZero N]
variable {φ : G →+ ZMod N}

/-- Quasi-stable relative to `ker φ`: full over every class met, except possibly one. -/
def QF (φ : G →+ ZMod N) (X : Finset G) : Prop := ∃ e, ∀ x ∈ X, φ x ≠ e → Full φ X (φ x)

theorem mem_cn {S : Finset G} {c : G} : c ∈ (-S)ᶜ ↔ -c ∉ S := by
  rw [mem_compl, mem_neg']

/-! ### Trios -/

theorem IsTrio.swap12 {A B C : Finset G} (h : IsTrio A B C) : IsTrio B A C :=
  fun b hb a ha c hc e => h a ha b hb c hc (by rw [← e]; abel)

theorem IsTrio.swap23 {A B C : Finset G} (h : IsTrio A B C) : IsTrio A C B :=
  fun a ha c hc b hb e => h a ha b hb c hc (by rw [← e]; abel)

theorem defi_swap12 (A B C : Finset G) : defi B A C = defi A B C := by unfold defi; ring

theorem defi_swap23 (A B C : Finset G) : defi A C B = defi A B C := by unfold defi; ring

theorem IsMax.swap12 {A B C : Finset G} (h : IsMax A B C) : IsMax B A C :=
  ⟨by rw [add_comm]; exact h.1, h.2.2, h.2.1⟩

theorem IsMax.swap23 {A B C : Finset G} (h : IsMax A B C) : IsMax A C B :=
  ⟨h.2.2, by rw [add_comm]; exact h.2.1, h.1⟩

theorem IsTrio.neg_notMem {A B C : Finset G} (h : IsTrio A B C) {c : G} (hc : c ∈ C) :
    -c ∉ A + B := by
  intro hm; obtain ⟨a, ha, b, hb, e⟩ := mem_add.1 hm
  exact h a ha b hb c hc (by rw [e]; abel)

theorem IsTrio.card_le {A B C : Finset G} (h : IsTrio A B C) :
    (A + B).card + C.card ≤ Fintype.card G := by
  rw [← card_neg C, ← card_union_of_disjoint]
  · exact card_le_univ _
  · rw [disjoint_left]; intro x hx hx'
    obtain ⟨c, hc, rfl⟩ := mem_neg.1 hx'
    exact h.neg_notMem hc hx

theorem IsTrio.crit {A B C : Finset G} (h : IsTrio A B C) (hd : 0 < defi A B C) :
    (A + B).card < A.card + B.card := by
  have := h.card_le; unfold defi at hd; omega

/-! ### The third set -/

theorem comp (hφ : Function.Surjective φ) {A B : Finset G} {x y : ZMod N} {a b : ℕ}
    (hA : Near φ A x a) (hb : 2 ≤ b) (hB : B.image φ = I y b) (hN : a + b ≤ N)
    (hcr : (A + B).card < A.card + B.card) (h2 : 2 ≤ (((-(A + B))ᶜ).image φ).card) :
    ∃ z c, Near φ ((-(A + B))ᶜ) z c ∧ a + b + c ≤ N + 2 ∧ QF φ ((-(A + B))ᶜ) := by
  have ha2 := hA.2.1
  obtain ⟨hmid, hend⟩ := full73 hφ hA hb hB hN hcr
  have himg : (A + B).image φ = I (x + y) (a + b - 1) := by
    rw [image_add_hom, hA.1, hB, I_add (by omega) (by omega)]
  obtain ⟨w, e, hfull, hew, hins⟩ : ∃ w e, (∀ u ∈ I w (a + b - 2), Full φ (A + B) u) ∧
      e ∉ I w (a + b - 2) ∧ insert e (I w (a + b - 2)) = I (x + y) (a + b - 1) := by
    rcases hend with h | h
    · refine ⟨x + y + (0 : ℕ), x + y + (a + b - 2 : ℕ), ?_, notMem_I_shift (by omega) (by omega)
        (by omega), ?_⟩
      · intro u hu
        obtain ⟨i, hi, rfl⟩ := mem_I.1 hu
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simpa using h
        · have := hmid i hi0 (by omega)
          simpa using this
      · ext u
        rw [mem_insert, mem_I, mem_I]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨_, by omega, rfl⟩
          · exact ⟨i, by omega, by push_cast; ring⟩
        · rintro ⟨i, hi, rfl⟩
          by_cases h' : i = a + b - 2
          · left; rw [h']
          · right; exact ⟨i, by omega, by push_cast; ring⟩
    · refine ⟨x + y + (1 : ℕ), x + y + (0 : ℕ), ?_, notMem_I_shift (by omega) (by omega)
        (by omega), ?_⟩
      · intro u hu
        obtain ⟨i, hi, rfl⟩ := mem_I.1 hu
        have e : x + y + ((1 : ℕ) : ZMod N) + (i : ZMod N) = x + y + (i + 1 : ℕ) := by
          push_cast; ring
        rw [e]
        by_cases h' : i + 1 = a + b - 2
        · rw [h']; exact h
        · exact hmid _ (by omega) (by omega)
      · ext u
        rw [mem_insert, mem_I, mem_I]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨i + 1, by omega, by push_cast; ring⟩
        · rintro ⟨i, hi, rfl⟩
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · left; rfl
          · right; exact ⟨i - 1, by omega, by rw [Nat.cast_sub hi0]; push_cast; ring⟩
  set C := (-(A + B))ᶜ with hC
  have hCfull : ∀ u, -u ≠ e → -u ∉ I w (a + b - 2) → Full φ C u := by
    intro u h1 h3 z hz
    rw [hC, mem_cn]
    intro hm
    have := mem_image_of_mem φ hm
    rw [himg, ← hins, map_neg, hz] at this
    rcases mem_insert.1 this with h | h
    · exact h1 h
    · exact h3 h
  have hCoff : ∀ c ∈ C, -φ c ∉ I w (a + b - 2) := by
    intro c hc hm
    rw [hC, mem_cn] at hc
    exact hc (hfull _ hm _ (map_neg φ c))
  have hQF : QF φ C := ⟨-e, fun c hc hne => hCfull _ (fun h => hne (by rw [← h, neg_neg])) (hCoff c hc)⟩
  have hmemimg : ∀ u, Full φ C u → u ∈ C.image φ := fun u hu => by
    obtain ⟨g, rfl⟩ := hφ u; exact mem_image_of_mem _ (hu g rfl)
  by_cases hec : -e ∈ C.image φ
  · have hCi : C.image φ = I (-w + 1) (N - (a + b - 2)) := by
      rw [← compl_neg_I (by omega)]
      ext u
      rw [mem_compl, mem_neg']
      constructor
      · intro hu; obtain ⟨c, hc, rfl⟩ := mem_image.1 hu; exact hCoff c hc
      · intro hu
        by_cases h : -u = e
        · rw [← h, neg_neg] at hec; exact hec
        · exact hmemimg _ (hCfull u h hu)
    rw [hCi, card_I (by omega)] at h2
    refine ⟨-w + 1, N - (a + b - 2), ⟨hCi, h2, by omega, ?_⟩, by omega, hQF⟩
    obtain ⟨c0, hc0, hc0e⟩ := mem_image.1 hec
    have := card_ge (S := C) (T := {c0}) (F := (C.image φ).erase (-e)) hφ (by
      intro u hu
      obtain ⟨h1, h3⟩ := mem_erase.1 hu
      obtain ⟨c, hc, rfl⟩ := mem_image.1 h3
      exact hCfull _ (fun h => h1 (by rw [← h, neg_neg])) (hCoff c hc))
      (by simpa using hc0) (by simp [hc0e])
    rw [card_erase_of_mem hec, hCi, card_I (by omega), card_singleton] at this
    omega
  · have hCi : C.image φ = I (-(x + y) + 1) (N - (a + b - 1)) := by
      rw [← compl_neg_I (by omega), ← hins]
      ext u
      rw [mem_compl, mem_neg', mem_insert]; push Not
      constructor
      · intro hu; obtain ⟨c, hc, rfl⟩ := mem_image.1 hu
        exact ⟨fun h => hec (by rw [← h, neg_neg]; exact hu), hCoff c hc⟩
      · intro hu; exact hmemimg _ (hCfull u hu.1 hu.2)
    rw [hCi, card_I (by omega)] at h2
    refine ⟨-(x + y) + 1, N - (a + b - 1), ⟨hCi, h2, by omega, ?_⟩, by omega, hQF⟩
    have := card_ge (S := C) (T := ∅) (F := C.image φ) hφ (by
      intro u hu
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hu
      exact hCfull _ (fun h => hec (by rw [← h, neg_neg]; exact hu)) (hCoff c hc))
      (empty_subset _) (by simp)
    rw [hCi, card_I (by omega), card_empty, add_zero] at this
    refine lt_of_lt_of_le ?_ this
    exact Nat.mul_lt_mul_of_pos_right (by omega) (kc_pos φ)

/-- `A + B` contains `A + S` for a whole coset `S` met by `B`. -/
theorem full_s (hφ : Function.Surjective φ) {A B : Finset G} {x y : ZMod N} {a b : ℕ}
    (hA : Near φ A x a) (hb : 2 ≤ b) (hB : B.image φ = I y b) (hN : a + b ≤ N)
    (hcr : (A + B).card < A.card + B.card) :
    ∃ s ∈ B.image φ, ∀ u ∈ A.image φ, Full φ (A + B) (u + s) := by
  obtain ⟨hmid, hend⟩ := full73 hφ hA hb hB hN hcr
  have ha2 := hA.2.1
  rw [hB, hA.1]
  rcases hend with h | h
  · refine ⟨y + (0 : ℕ), mem_I.2 ⟨0, by omega, rfl⟩, ?_⟩
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_I.1 hu
    rw [show x + (i : ZMod N) + (y + (0 : ℕ)) = x + y + i by push_cast; ring]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact h
    · exact hmid i hi0 (by omega)
  · refine ⟨y + (1 : ℕ), mem_I.2 ⟨1, by omega, rfl⟩, ?_⟩
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_I.1 hu
    rw [show x + (i : ZMod N) + (y + (1 : ℕ)) = x + y + (i + 1 : ℕ) by push_cast; ring]
    by_cases h' : i + 1 = a + b - 2
    · rw [h']; exact h
    · exact hmid _ (by omega) (by omega)

theorem miss {A B C : Finset G} (hT : IsTrio A B C) {s : ZMod N}
    (hs : ∀ u ∈ A.image φ, Full φ (A + B) (u + s)) : A.image φ + C.image φ ≠ univ := by
  intro h
  have : -s ∈ A.image φ + C.image φ := by rw [h]; exact mem_univ _
  obtain ⟨u, hu, v, hv, e⟩ := mem_add.1 this
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hv
  refine hT.neg_notMem hc (hs u hu _ ?_)
  rw [map_neg]; linear_combination -e

/-! ### BDM Lemma 7.4 -/

/-- If two cosets of `B` avoid `−(A + j)`, `j` a coset met by `C`, then `φ(A) + φ(C) ≠` everything. -/
theorem two_case (hφ : Function.Surjective φ) {A B C : Finset G} {x : ZMod N} {a : ℕ}
    (hA : Near φ A x a) (hT : IsTrio A B C) (hd : 0 < defi A B C) {j : ZMod N}
    (hj : j ∈ C.image φ) (hX : 2 ≤ ((B.image φ).filter (fun i => -(i + j) ∉ A.image φ)).card) :
    A.image φ + C.image φ ≠ univ := by
  obtain ⟨c0, hc0, rfl⟩ := mem_image.1 hj
  have hp := purify hA.nonempty (hA.crit hφ) hc0
  set R := c0 +ᵥ fs φ.ker with hR
  have hRm : ∀ z, z ∈ R ↔ φ z = φ c0 := by
    intro z; rw [hR, mem_vadd_finset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have := mem_fs.1 hy
      rw [AddMonoidHom.mem_ker] at this
      simp [this]
    · intro h
      exact ⟨z - c0, mem_fs.2 (by rw [AddMonoidHom.mem_ker, map_sub, h, sub_self]), by simp⟩
  set B' := B.filter (fun b => -(φ b + φ c0) ∉ A.image φ) with hB'
  have hT' : IsTrio A B' (C ∪ R) := by
    intro a ha b hb c hc e
    obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
    rcases mem_union.1 hc with hc | hc
    · exact hT a ha b hb1 c hc e
    · apply hb2
      rw [← (hRm c).1 hc]
      have := congrArg φ e
      rw [map_add, map_add, map_zero] at this
      rw [show -(φ b + φ c) = φ a by linear_combination -this]
      exact mem_image_of_mem _ ha
  have hdiff : (B.filter (fun b => ¬ -(φ b + φ c0) ∉ A.image φ)).card + (A + C).card ≤
      (A + (C ∪ R)).card := by
    rw [← card_neg, ← card_union_of_disjoint]
    · apply card_le_card
      apply union_subset
      · intro z hz
        obtain ⟨b, hb, rfl⟩ := mem_neg.1 hz
        obtain ⟨-, hb2⟩ := mem_filter.1 hb
        push Not at hb2
        obtain ⟨a, ha, e⟩ := mem_image.1 hb2
        exact mem_add.2 ⟨a, ha, -b - a, mem_union_right _ ((hRm _).2 (by
          rw [map_sub, map_neg, e]; ring)), by abel⟩
      · exact add_subset_add_left subset_union_left
    · rw [disjoint_left]; intro z hz hz'
      obtain ⟨b, hb, rfl⟩ := mem_neg.1 hz
      exact hT.swap23.neg_notMem (mem_filter.1 hb).1 hz'
  have hsplit := card_filter_add_card_filter_not (s := B) (fun b => -(φ b + φ c0) ∉ A.image φ)
  rw [← hB'] at hsplit
  have hcr : (A + B').card < A.card + B'.card := by
    have := hT'.card_le; unfold defi at hd; omega
  have himg : B'.image φ = (B.image φ).filter (fun i => -(i + φ c0) ∉ A.image φ) := by
    rw [filter_image]
  rw [← himg] at hX
  have hne : A.image φ + B'.image φ ≠ univ := by
    intro h
    have : -φ c0 ∈ A.image φ + B'.image φ := by rw [h]; exact mem_univ _
    obtain ⟨u, hu, v, hv, e⟩ := mem_add.1 this
    rw [himg] at hv
    apply (mem_filter.1 hv).2
    rwa [show -(v + φ c0) = u by linear_combination -e]
  have hB'ne : B'.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h; rw [h] at hX; simp at hX
  obtain ⟨y, hy, hyN⟩ := cov hφ hA hB'ne hcr hne
  obtain ⟨s, -, hs⟩ := full_s hφ hA hX hy hyN hcr
  exact miss (fun a ha b hb c hc => hT' a ha b hb c (mem_union_left _ hc)) hs

/-- Bookkeeping: the holes of `A` bound sums over its cosets. -/
theorem holes (hφ : Function.Surjective φ) {A : Finset G} {T : Finset (ZMod N)}
    (hT : T ⊆ A.image φ) (g : ZMod N → ℕ) (hg : ∀ k ∈ T, (fib φ A k).card + g k ≤ kc φ) :
    A.card + ∑ k ∈ T, g k ≤ (A.image φ).card * kc φ := by
  have h1 := card_le_off hφ (Subset.refl (A.image φ)) T
  have h2 := sum_le_sum hg
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h2
  have h3 := card_sdiff_add_card_eq_card hT
  rw [← h3, add_mul]
  omega

/-- One row of the count: `|A| + |B| ≤ a h + β`. -/
theorem row (hφ : Function.Surjective φ) {A B C : Finset G} (hT : IsTrio A B C) {j : ZMod N}
    (hj : j ∈ C.image φ) {β : ℕ} (hβ : ∀ i, (fib φ B i).card ≤ β)
    (hX : ((B.image φ).filter (fun i => -(i + j) ∉ A.image φ)).card ≤ 1) :
    A.card + B.card ≤ (A.image φ).card * kc φ + β := by
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hj
  have h1 := holes hφ (Subset.refl (A.image φ)) (fun k => (fib φ B (-(k + φ c))).card) (by
    intro k _
    refine pair_le hφ (hT.neg_notMem hc) ?_
    rw [map_neg]; ring)
  obtain ⟨i0, hi0⟩ : ∃ i0, (B.image φ).filter (fun i => -(i + φ c) ∉ A.image φ) ⊆ {i0} := by
    rcases Nat.lt_or_ge 0 ((B.image φ).filter (fun i => -(i + φ c) ∉ A.image φ)).card with h | h
    · obtain ⟨i, hi⟩ := card_eq_one.1 (le_antisymm hX h)
      exact ⟨i, hi.subset⟩
    · have h := card_eq_zero.1 (Nat.le_zero.1 h)
      exact ⟨0, by rw [h]; exact empty_subset _⟩
  have h2 : B ⊆ (A.image φ).biUnion (fun k => fib φ B (-(k + φ c))) ∪ fib φ B i0 := by
    intro b hb
    by_cases h : -(φ b + φ c) ∈ A.image φ
    · exact mem_union_left _ (mem_biUnion.2 ⟨_, h, mem_fib.2 ⟨hb, by ring⟩⟩)
    · exact mem_union_right _ (mem_fib.2 ⟨hb, mem_singleton.1
        (hi0 (mem_filter.2 ⟨mem_image_of_mem _ hb, h⟩))⟩)
  have h3 := (card_le_card h2).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le (hβ i0)))
  omega

/-- A coset of `B` against all but one coset of `C`: `|A| + 2|B_i| ≤ a h`. -/
theorem colm (hφ : Function.Surjective φ) {A B C : Finset G} (hT : IsTrio A B C) {i j : ZMod N}
    (hj : j ∈ C.image φ) (hij : -(i + j) ∉ A.image φ)
    (hX : ((C.image φ).filter (fun j' => -(j' + i) ∉ A.image φ)).card ≤ 1)
    (hC : 3 ≤ (C.image φ).card) :
    A.card + 2 * (fib φ B i).card ≤ (A.image φ).card * kc φ := by
  have hall : ∀ j' ∈ (C.image φ).erase j, -(i + j') ∈ A.image φ := by
    intro j' hj'
    obtain ⟨h1, h2⟩ := mem_erase.1 hj'
    by_contra h
    exact h1 (card_le_one.1 hX _ (mem_filter.2 ⟨h2, by rwa [add_comm]⟩) _
      (mem_filter.2 ⟨hj, by rwa [add_comm]⟩))
  have h1 := holes (T := ((C.image φ).erase j).image (fun j' => -(i + j'))) hφ (by
    intro k hk; obtain ⟨j', hj', rfl⟩ := mem_image.1 hk; exact hall j' hj')
    (fun _ => (fib φ B i).card) (by
      intro k hk
      obtain ⟨j', hj', rfl⟩ := mem_image.1 hk
      obtain ⟨c, hc, rfl⟩ := mem_image.1 (mem_of_mem_erase hj')
      refine pair_le hφ (hT.neg_notMem hc) ?_
      rw [map_neg]; ring)
  rw [sum_const, smul_eq_mul, card_image_of_injective _ (fun p q h => by simpa using h),
    card_erase_of_mem hj] at h1
  have : 2 * (fib φ B i).card ≤ ((C.image φ).card - 1) * (fib φ B i).card :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **BDM Lemma 7.4**, in the form used. -/
theorem two (hφ : Function.Surjective φ) {A B C : Finset G} {x : ZMod N} {a : ℕ}
    (hA : Near φ A x a) (hT : IsTrio A B C) (hd : 0 < defi A B C)
    (hB : B.Nonempty) (hC : C.Nonempty) :
    A.image φ + B.image φ ≠ univ ∨ A.image φ + C.image φ ≠ univ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hAB, hAC⟩ := hcon
  have hXB : ∀ j ∈ C.image φ, ((B.image φ).filter (fun i => -(i + j) ∉ A.image φ)).card ≤ 1 := by
    intro j hj; by_contra h; push Not at h
    exact two_case hφ hA hT hd hj h hAC
  have hXC : ∀ i ∈ B.image φ, ((C.image φ).filter (fun j => -(j + i) ∉ A.image φ)).card ≤ 1 := by
    intro j hj; by_contra h; push Not at h
    exact two_case hφ hA hT.swap23 (by rw [defi_swap23]; exact hd) hj h hAB
  have haN := hA.2.2.1
  have ha2 := hA.2.1
  have hAc : (A.image φ).card = a := by rw [hA.1, card_I (by omega)]
  have h3 : ∀ D : Finset G, (A + D).card < A.card + D.card → A.image φ + D.image φ = univ →
      3 ≤ (D.image φ).card := by
    intro D hcr hu
    have hp := purify_all (B := D) hA.nonempty (hA.crit hφ)
    rw [← add_assoc, card_sat hφ, card_sat hφ, image_add_hom, hu, card_univ, ZMod.card] at hp
    have h1 := card_le_img hφ A
    rw [hAc] at h1
    have : N * kc φ < (a + (D.image φ).card) * kc φ := by rw [add_mul]; omega
    have := lt_of_mul_lt_mul_right this (Nat.zero_le _)
    omega
  have hB3 := h3 B (hT.crit hd) hAB
  have hC3 := h3 C (hT.swap23.crit (by rw [defi_swap23]; exact hd)) hAC
  obtain ⟨i, hi, himax⟩ := exists_max_image (B.image φ) (fun i => (fib φ B i).card) (hB.image _)
  obtain ⟨j, hj, hjmax⟩ := exists_max_image (C.image φ) (fun i => (fib φ C i).card) (hC.image _)
  have hall : ∀ (D : Finset G) (d : ZMod N),
      (∀ u ∈ D.image φ, (fib φ D u).card ≤ (fib φ D d).card) →
      ∀ u, (fib φ D u).card ≤ (fib φ D d).card := by
    intro D d h u
    by_cases hu : u ∈ D.image φ
    · exact h u hu
    · have : fib φ D u = ∅ := by
        rw [← not_nonempty_iff_eq_empty]; rintro ⟨z, hz⟩
        obtain ⟨hz1, rfl⟩ := mem_fib.1 hz
        exact hu (mem_image_of_mem _ hz1)
      rw [this]; simp
  have r1 := row hφ hT hj (hall B i himax) (hXB j hj)
  have r2 := row hφ hT.swap23 hi (hall C j hjmax) (hXC i hi)
  have hG := card_G hφ
  have hbig : N * kc φ < A.card + B.card + C.card := by
    unfold defi at hd; rw [← hG]; omega
  have hN2 : (a + 2) * kc φ ≤ N * kc φ := Nat.mul_le_mul_right _ haN
  have hAbig := hA.2.2.2
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hAbig
  have hsum : (fib φ B i).card + (fib φ C j).card ≤ kc φ := by
    by_cases hk : -(i + j) ∈ A.image φ
    · obtain ⟨a0, ha0, e⟩ := mem_image.1 hk
      exact pair_le (x := -a0) hφ (hT.swap12.swap23.neg_notMem ha0) (by rw [map_neg, e]; ring)
    · have c1 := colm hφ hT hj hk (hXC i hi) hC3
      have c2 := colm hφ hT.swap23 hi (by rwa [add_comm]) (hXB j hj) hB3
      rw [hAc, add_mul] at c1 c2
      omega
  rw [hAc] at r1 r2
  simp only [add_mul] at *
  omega

/-! ### BDM Lemmas 7.5 and 7.6 -/

/-- The chord conclusion: all three sets are near and quasi-stable relative to `ker φ`. -/
def Chord (φ : G →+ ZMod N) (A B C : Finset G) : Prop :=
  ((∃ x a, Near φ A x a) ∧ QF φ A) ∧ ((∃ x a, Near φ B x a) ∧ QF φ B) ∧
    ((∃ x a, Near φ C x a) ∧ QF φ C)

theorem seq_half (hφ : Function.Surjective φ) {A B C : Finset G} {x : ZMod N} {a : ℕ}
    (hA : Near φ A x a) (hM : IsMax A B C) (hd : 0 < defi A B C)
    (hB : 2 ≤ (B.image φ).card) (hC : 2 ≤ (C.image φ).card)
    (hne : A.image φ + B.image φ ≠ univ) : Chord φ A B C := by
  have hT := hM.trio
  have hBne : B.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at hB
  have hCne : C.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at hC
  have hd' : 0 < defi A C B := by rw [defi_swap23]; exact hd
  obtain ⟨y, hy, hyN⟩ := cov hφ hA hBne (hT.crit hd) hne
  have c1 := comp hφ hA hB hy hyN (hT.crit hd) (by rw [← hM.1]; exact hC)
  rw [← hM.1] at c1
  obtain ⟨z, c, hCn, hsum, hCq⟩ := c1
  obtain ⟨s, -, hs⟩ := full_s hφ hA hB hy hyN (hT.crit hd)
  obtain ⟨z', hz', hzN⟩ := cov hφ hA hCne (hT.swap23.crit hd') (miss hT hs)
  have c2 := comp hφ hA hC hz' hzN (hT.swap23.crit hd') (by rw [← hM.2.2]; exact hB)
  rw [← hM.2.2] at c2
  obtain ⟨y', b, hBn, -, hBq⟩ := c2
  have hbb : (B.image φ).card = b := by rw [hBn.1, card_I (by have := hBn.2.2.1; omega)]
  have ha2 := hA.2.1
  have c3 := comp hφ hBn hCn.2.1 hCn.1 (by omega)
    (hT.swap12.swap23.crit (by rw [defi_swap23, defi_swap12]; exact hd)) (by
      rw [← hM.2.1, hA.1, card_I (by have := hA.2.2.1; omega)]; exact ha2)
  rw [← hM.2.1] at c3
  obtain ⟨_, _, -, -, hAq⟩ := c3
  exact ⟨⟨⟨x, a, hA⟩, hAq⟩, ⟨⟨y', b, hBn⟩, hBq⟩, ⟨⟨z, c, hCn⟩, hCq⟩⟩

/-- **BDM Lemma 7.5** (sequence stability). -/
theorem seq_stab (hφ : Function.Surjective φ) {A B C : Finset G} {x : ZMod N} {a : ℕ}
    (hA : Near φ A x a) (hM : IsMax A B C) (hd : 0 < defi A B C)
    (hB : 2 ≤ (B.image φ).card) (hC : 2 ≤ (C.image φ).card) : Chord φ A B C := by
  have hBne : B.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at hB
  have hCne : C.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at hC
  rcases two hφ hA hM.trio hd hBne hCne with h | h
  · exact seq_half hφ hA hM hd hB hC h
  · obtain ⟨h1, h2, h3⟩ := seq_half hφ hA hM.swap23 (by rw [defi_swap23]; exact hd) hC hB h
    exact ⟨h1, h3, h2⟩

/-- **BDM Lemma 7.6**: a critical subtrio of a maximal trio with `A'` near has `A` near. -/
theorem sub_near (hφ : Function.Surjective φ) {A B C A' B' C' : Finset G} {x : ZMod N} {a : ℕ}
    (hM : IsMax A' B' C') (hB : B'.Nonempty) (hAA : A ⊆ A') (hBB : B ⊆ B') (hCC : C ⊆ C')
    (hd : 0 < defi A B C) (hN : Near φ A' x a) : Near φ A x a := by
  have hle1 := card_le_card hAA
  have hle2 := card_le_card hBB
  have hle3 := card_le_card hCC
  have hd' : 0 < defi A' B' C' := by unfold defi at hd ⊢; omega
  obtain ⟨hst, -, -, hdef⟩ := kneser_trio hM hN.nonempty hB hd'
  have hS : (A' + B').Nonempty := hN.nonempty.add hB
  set K := (A' + B').addStabSubgroup hS
  have hK : fs K = (A' + B').addStab := by ext x; rw [mem_fs, mem_addStabSubgroup]
  rw [← hK] at hst hdef
  have ha2 := hN.2.1
  have haN := hN.2.2.1
  have hmv : ∀ g ∈ K, ∀ y ∈ I x a, y + φ g ∈ I x a := by
    intro g hg y hy
    rw [← hN.1] at hy ⊢
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    rw [← map_add]; exact mem_image_of_mem _ (hst z hz g (mem_fs.2 hg))
  have hKH : K ≤ φ.ker := by
    intro g hg
    rw [AddMonoidHom.mem_ker]
    refine stab_I (x := x) (a := a) (by omega) (by omega) (hmv g hg) ?_
    intro y hy
    have := hmv (-g) (K.neg_mem hg) y hy
    rwa [map_neg, ← sub_eq_add_neg] at this
  obtain ⟨r, hr⟩ := fs_dvd_fs hKH
  obtain ⟨t, ht⟩ := fs_dvd K A'
  rw [add_eq_of_stb (mem_fs.2 K.zero_mem) hst] at ht
  have hbig := hN.2.2.2
  rw [show (fs φ.ker).card = kc φ from rfl] at hr
  have hlt : (a - 1) * r < t := by
    rw [ht, hr] at hbig
    have : (fs K).card * ((a - 1) * r) < (fs K).card * t := by
      calc _ = (a - 1) * ((fs K).card * r) := by ring
        _ < _ := hbig
    exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
  have hA' : (a - 1) * kc φ + (fs K).card ≤ A'.card := by
    rw [ht, hr]
    calc _ = (fs K).card * ((a - 1) * r + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hlt
  have hA : (a - 1) * kc φ < A.card := by unfold defi at hd hdef; omega
  refine ⟨?_, ha2, haN, hA⟩
  rw [← hN.1]
  apply eq_of_subset_of_card_le (image_subset_image hAA)
  rw [hN.1, card_I (by omega)]
  have := lt_of_mul_lt_mul_right (hA.trans_le (card_le_img hφ A)) (Nat.zero_le _)
  omega

end BridgePlan.Cited.Trio
