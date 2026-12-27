import P.Bridge.Cited.G41Main

/-!
# Grynkiewicz's Theorem 4.1: the final case (source p. 39) — `FinalStmt`

`|A| = |B| = 4`, `c_d(A) = c_d(B) = c_d(A + B) = 2`, and no (16):
* if some `a + b` is uniquely represented, the pair `(A, B ∖ b)` (sum `(A + B) ∖ {a + b}`) gives `NS A`
  (Kemperman, `near_one_qstab`, `near2`, or `Small3Stmt` on `(B ∖ b, A)` and step T3);
* otherwise every element of `A + B` is represented exactly twice (`16 = 2 · 8`); the pairs over the two
  right ends of `A + B` are exactly `E_A × E_B` (right ends of `A`, `B`), which forces
  `E_A = {e, e + t}` with `2t = 0 ≠ t`; likewise for the left ends, with the same `t` (`ℤ/N` has one
  element of order 2); then `A + t = A` (`walk`), so `A + B` is periodic.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Right `d`-ends of `X`. -/
def rend (d : G) (X : Finset G) : Finset G := X.filter (fun x => x + d ∉ X)

/-- Number of representations. -/
def rep (A B : Finset G) (s : G) : ℕ := ((A ×ˢ B).filter (fun p => p.1 + p.2 = s)).card

theorem card_rend (d : G) (X : Finset G) : (rend d X).card + X.card = (X + {0, d}).card := by
  rw [card_pd]
  have : (rend d X).card = ((d +ᵥ X) \ X).card := by
    refine card_bij (fun x _ => x + d) (fun x hx => ?_) (fun x _ y _ e => add_right_cancel e) ?_
    · obtain ⟨hx, hxd⟩ := mem_filter.1 hx
      exact mem_sdiff.2 ⟨mem_vadd_finset.2 ⟨x, hx, by rw [vadd_eq_add, add_comm]⟩, hxd⟩
    · intro z hz
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
      obtain ⟨x, hx, rfl⟩ := mem_vadd_finset.1 h1
      exact ⟨x, mem_filter.2 ⟨hx, by rwa [vadd_eq_add, add_comm] at h2⟩, by rw [vadd_eq_add, add_comm]⟩
  omega

theorem cd_negd (X : Finset G) (d : G) : (X + {0, -d}).card = (X + {0, d}).card := by
  have : X + {0, -d} = (-d) +ᵥ (X + {0, d}) := by
    ext z; rw [mem_pair, mem_vadd_finset]; constructor
    · rintro (h | h)
      · exact ⟨z + d, mem_pair.2 (Or.inr (by simpa using h)), by rw [vadd_eq_add]; abel⟩
      · exact ⟨z + d, mem_pair.2 (Or.inl (by simpa [sub_neg_eq_add] using h)), by rw [vadd_eq_add]; abel⟩
    · rintro ⟨u, hu, rfl⟩
      rcases mem_pair.1 hu with h | h
      · right; rw [vadd_eq_add, sub_neg_eq_add, neg_add_cancel_comm]; exact h
      · left; rwa [vadd_eq_add, show -d + u = u - d by abel]
  rw [this, card_vadd_finset]

/-- The total number of representations. -/
theorem sum_rep (A B : Finset G) : ∑ s ∈ A + B, rep A B s = A.card * B.card := by
  rw [← card_product]
  exact (card_eq_sum_card_fiberwise (fun p hp => add_mem_add (mem_product.1 hp).1
    (mem_product.1 hp).2)).symm

/-- Every element is represented exactly twice when each has two representations and
`|A||B| = 2|A + B|`. -/
theorem rep_two {A B : Finset G} (h2 : ∀ s ∈ A + B, 2 ≤ rep A B s)
    (hc : A.card * B.card = 2 * (A + B).card) : ∀ s ∈ A + B, rep A B s = 2 := by
  intro s hs
  by_contra hne
  have hlt : ∑ s' ∈ A + B, 2 < ∑ s' ∈ A + B, rep A B s' :=
    sum_lt_sum (fun s' hs' => h2 s' hs') ⟨s, hs, by have := h2 s hs; omega⟩
  rw [sum_rep, sum_const, smul_eq_mul] at hlt
  omega

/-- The pairs over the right ends: `E_A = {e, e + t}` with `2t = 0 ≠ t`. -/
theorem rend_shape {A B : Finset G} {d : G} (hEA : (rend d A).card = 2) (hEB : (rend d B).card = 2)
    (hES : (rend d (A + B)).card = 2) (hrep : ∀ s ∈ A + B, rep A B s = 2) :
    ∃ e t : G, t ≠ 0 ∧ t + t = 0 ∧ rend d A = {e, e + t} := by
  set P := (A ×ˢ B).filter (fun p => p.1 + p.2 ∈ rend d (A + B))
  have hPc : P.card = 4 := by
    have h := card_eq_sum_card_fiberwise (f := fun p : G × G => p.1 + p.2) (s := P)
      (t := rend d (A + B)) (fun p hp => (mem_filter.1 hp).2)
    rw [h]
    have : ∀ s ∈ rend d (A + B), (P.filter (fun p => p.1 + p.2 = s)).card = 2 := by
      intro s hs
      rw [← hrep s (mem_filter.1 hs).1]
      unfold rep; congr 1; ext p; simp only [mem_filter, P]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hs⟩, h2⟩
    rw [sum_congr rfl this, sum_const, hES, smul_eq_mul]
  have hPsub : P ⊆ rend d A ×ˢ rend d B := by
    intro p hp
    obtain ⟨hpAB, hps⟩ := mem_filter.1 hp
    obtain ⟨ha, hb⟩ := mem_product.1 hpAB
    obtain ⟨-, hsd⟩ := mem_filter.1 hps
    refine mem_product.2 ⟨mem_filter.2 ⟨ha, fun h => hsd ?_⟩, mem_filter.2 ⟨hb, fun h => hsd ?_⟩⟩
    · rw [show p.1 + p.2 + d = (p.1 + d) + p.2 by abel]; exact add_mem_add h hb
    · rw [show p.1 + p.2 + d = p.1 + (p.2 + d) by abel]; exact add_mem_add ha h
  have hPeq : P = rend d A ×ˢ rend d B := eq_of_subset_of_card_le hPsub
    (by rw [card_product, hEA, hEB, hPc])
  obtain ⟨e1, e2, he12, hEA'⟩ := card_eq_two.1 hEA
  obtain ⟨f1, f2, hf12, hEB'⟩ := card_eq_two.1 hEB
  have hin : ∀ e ∈ rend d A, ∀ f ∈ rend d B, e + f ∈ rend d (A + B) := by
    intro e he f hf
    have : (e, f) ∈ P := by rw [hPeq]; exact mem_product.2 ⟨he, hf⟩
    exact (mem_filter.1 this).2
  have m1 := hin e1 (by rw [hEA']; simp) f1 (by rw [hEB']; simp)
  have m2 := hin e1 (by rw [hEA']; simp) f2 (by rw [hEB']; simp)
  have m3 := hin e2 (by rw [hEA']; simp) f1 (by rw [hEB']; simp)
  have m4 := hin e2 (by rw [hEA']; simp) f2 (by rw [hEB']; simp)
  have hne : e1 + f1 ≠ e1 + f2 := fun h => hf12 (add_left_cancel h)
  have hES' : rend d (A + B) = {e1 + f1, e1 + f2} := by
    symm; apply eq_of_subset_of_card_le
    · intro z hz; rcases mem_insert.1 hz with rfl | hz
      · exact m1
      · rw [mem_singleton.1 hz]; exact m2
    · rw [hES, card_insert_of_notMem (by simpa using hne), card_singleton]
  rw [hES'] at m3 m4
  have k3 : e2 + f1 = e1 + f2 := by
    rcases mem_insert.1 m3 with h | h
    · exact absurd (add_right_cancel h) (Ne.symm he12)
    · exact mem_singleton.1 h
  have k4 : e2 + f2 = e1 + f1 := by
    rcases mem_insert.1 m4 with h | h
    · exact h
    · exact absurd (add_right_cancel (mem_singleton.1 h)) (Ne.symm he12)
  refine ⟨e1, e2 - e1, sub_ne_zero.2 (Ne.symm he12), ?_, by rw [hEA']; congr 1; simp⟩
  have h1 : e2 - e1 = f2 - f1 := by rw [sub_eq_sub_iff_add_eq_add, k3, add_comm]
  have h2 : e2 - e1 = f1 - f2 := by rw [sub_eq_sub_iff_add_eq_add, k4, add_comm]
  calc e2 - e1 + (e2 - e1) = (f2 - f1) + (f1 - f2) := by nth_rw 1 [h1]; rw [h2]
    _ = 0 := by abel

set_option maxHeartbeats 1600000 in
/-- **Walk**: right and left `d`-ends invariant under `t` (`2t = 0`), and no full backward orbit, give
`A + t ⊆ A`. -/
theorem walk {A : Finset G} {d t : G} (ht2 : t + t = 0)
    (hE : ∀ x ∈ A, x + d ∉ A → x + t ∈ A ∧ x + t + d ∉ A)
    (hL : ∀ x ∈ A, x - d ∉ A → x + t ∈ A ∧ x + t - d ∉ A)
    (hfin : ∀ x ∈ A, ∃ j : ℕ, x - (j + 1) • d ∉ A) : ∀ x ∈ A, x + t ∈ A := by
  intro x hx
  by_contra hxt
  classical
  set J := Nat.find (hfin x hx) with hJdef
  have hJ : x - (J + 1) • d ∉ A := Nat.find_spec (hfin x hx)
  have hJmin : ∀ j < J, x - (j + 1) • d ∈ A := fun j hj => by
    have := Nat.find_min (hfin x hx) hj; push Not at this; exact this
  have memb : ∀ i ≤ J, x - i • d ∈ A := by
    intro i hi
    rcases i with _ | j
    · simpa using hx
    · exact hJmin j (by omega)
  have hl : (x - J • d) ∈ A := memb J le_rfl
  have hl1 : (x - J • d) - d ∉ A := by rwa [show (x - J • d) - d = x - (J + 1) • d by rw [add_nsmul, one_nsmul]; abel]
  obtain ⟨hlt, -⟩ := hL (x - J • d) hl hl1
  rcases Nat.eq_zero_or_pos J with hJ0 | hJpos
  · apply hxt; rw [hJ0, zero_nsmul, sub_zero] at hlt; exact hlt
  have hex : ∃ k : ℕ, (x - J • d) + t + (k + 1) • d ∉ A := ⟨J - 1, by
    rwa [show (x - J • d) + t + (J - 1 + 1) • d = x + t by rw [Nat.sub_add_cancel hJpos]; abel]⟩
  set K := Nat.find hex
  have hK : (x - J • d) + t + (K + 1) • d ∉ A := Nat.find_spec hex
  have hKmin : ∀ k < K, (x - J • d) + t + (k + 1) • d ∈ A := fun k hk => by
    have := Nat.find_min hex hk; push Not at this; exact this
  have hKJ : K + 1 ≤ J := by
    have := Nat.find_min' hex (show (x - J • d) + t + (J - 1 + 1) • d ∉ A by
      rwa [show (x - J • d) + t + (J - 1 + 1) • d = x + t by rw [Nat.sub_add_cancel hJpos]; abel])
    omega
  have he : (x - J • d) + t + K • d ∈ A := by
    rcases K with _ | k
    · simpa using hlt
    · exact hKmin k (by omega)
  obtain ⟨-, he2⟩ := hE _ he (by rwa [add_assoc, ← succ_nsmul])
  apply he2
  rw [show (x - J • d) + t + K • d + t + d = x - (J - (K + 1)) • d by
    rw [show J • d = (J - (K + 1)) • d + (K + 1) • d by rw [← add_nsmul, Nat.sub_add_cancel hKJ]]
    rw [succ_nsmul]
    have : t + t = 0 := ht2
    calc x - ((J - (K + 1)) • d + (K • d + d)) + t + K • d + t + d
        = x - (J - (K + 1)) • d + (t + t) := by abel
      _ = x - (J - (K + 1)) • d := by rw [this, add_zero]]
  exact memb _ (by omega)

set_option maxHeartbeats 1600000 in
/-- From a pair with `|X + Y| = |X| + |Y|` whose non-extendible case gives (16) when `DP3` holds, `X` is
near-structured (Kemperman for an extendible pair, `near_one_qstab`, `near2`, step T3). -/
theorem ns_of_pair [IsAddCyclic G] {X Y : Finset G} (hc : (X + Y).card = X.card + Y.card)
    (hap : Ape (X + Y)) (hC3 : 3 ≤ (X + Y)ᶜ.card) (hX2 : 2 ≤ X.card) (hY2 : 2 ≤ Y.card)
    (hgX : Gen X) (hqX : ¬ QP X) (hY : NonExt X Y → NonExt Y X → Gen Y ∧ ¬ QP Y)
    (hE : NonExt X Y → NonExt Y X → DP3 (X + Y) → E16 X Y) : NS X := by
  have hCc : (X + Y)ᶜ.card = Fintype.card G - (X + Y).card := card_compl _
  have hSle : (X + Y).card ≤ Fintype.card G := card_le_univ _
  have hG : (X + Y).card + 2 ≤ Fintype.card G := by omega
  have hXn : X.Nonempty := card_pos.1 (by omega)
  have hYn : Y.Nonempty := card_pos.1 (by omega)
  obtain ⟨x0, hx0⟩ := hXn
  by_cases hnX : NonExt X Y
  swap
  · unfold NonExt at hnX; push Not at hnX
    obtain ⟨α, hα, hαY⟩ := hnX
    have e1 : insert α X + Y = X + Y := by
      apply Subset.antisymm _ (add_subset_add_right (subset_insert _ _))
      intro z hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
      rcases mem_insert.1 hx with rfl | hx
      · exact hαY y hy
      · exact add_mem_add hx hy
    exact ns_of_crit' (X' := insert α X) rfl (by rw [card_insert_of_notMem hα]; omega) hY2
      (by rw [e1, card_insert_of_notMem hα]; omega) (by rw [e1]; exact hG) (by rw [e1]; exact hap) hgX
  by_cases hnY : NonExt Y X
  swap
  · unfold NonExt at hnY; push Not at hnY
    obtain ⟨β, hβ, hβX⟩ := hnY
    have e1 : X + insert β Y = X + Y := by
      apply Subset.antisymm _ (add_subset_add_left (subset_insert _ _))
      intro z hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
      rcases mem_insert.1 hy with rfl | hy
      · have := hβX x hx; rwa [add_comm Y X, add_comm y x] at this
      · exact add_mem_add hx hy
    exact ns_of_crit' (X' := X) (x0 := x0) (insert_eq_of_mem hx0).symm (by omega)
      (by rw [card_insert_of_notMem hβ]; omega) (by rw [e1, card_insert_of_notMem hβ]; omega)
      (by rw [e1]; exact hG) (by rw [e1]; exact hap) hgX
  obtain ⟨hgY, hqY⟩ := hY hnX hnY
  have fromE16 : (∀ γ, Ape (insert γ (X + Y))) → E16 X Y → NS X := fun h1 h16 =>
    ns_of_e16' hc hnX hnY hgX h1 hC3 hX2 hY2 h16
  by_cases h1 : ∀ γ, Ape (insert γ (X + Y))
  · by_cases h2 : DP3 (X + Y)
    · exact fromE16 h1 (hE hnX hnY h2)
    · unfold DP3 at h2; push Not at h2
      obtain ⟨T, hST, hT2, hTa⟩ := h2
      have hTeq : T = (X + Y) ∪ (T \ (X + Y)) := (union_sdiff_of_subset hST).symm
      interval_cases hk : (T \ (X + Y)).card
      · rw [card_eq_zero] at hk; rw [hk, union_empty] at hTeq
        exact absurd (hTeq ▸ hap) hTa
      · obtain ⟨γ, hγ⟩ := card_eq_one.1 hk
        exfalso; apply hTa
        have : T = insert γ (X + Y) := by rw [hTeq, hγ, union_comm, ← insert_eq]
        rw [this]; exact h1 γ
      · obtain ⟨γ1, γ2, h12', hγ⟩ := card_eq_two.1 hk
        have hm : ∀ z, z ∈ T \ (X + Y) → z ∉ X + Y := fun z hz => (mem_sdiff.1 hz).2
        have g1 : γ1 ∉ X + Y := hm γ1 (by rw [hγ]; simp)
        have g2 : γ2 ∉ X + Y := hm γ2 (by rw [hγ]; simp)
        refine fromE16 h1 (near2 hc hap hnX hnY hgX hgY hqX hqY ⟨x0, hx0⟩ hYn g1 g2 h12' ?_)
        have : T = insert γ1 (insert γ2 (X + Y)) := by
          rw [hTeq, hγ]; ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
        rwa [this] at hTa
  · push Not at h1
    obtain ⟨γ, hγT⟩ := h1
    have hγ : γ ∉ X + Y := fun h => hγT (by rw [insert_eq_of_mem h]; exact hap)
    obtain ⟨K, hK0, hKX, -, hTK⟩ := near_one_qstab hc hap hnX hnY hγ hγT ⟨x0, hx0⟩ hYn
    obtain ⟨w, hw⟩ := inCoset_of_notqp hK0 hKX hqX
    have hKt := top_of_gen hgX hw
    have hu : insert γ (X + Y) = univ :=
      univ_of_top (insert_nonempty _ _) (by rw [← hKt]; exact hTK)
    have := congrArg card hu
    rw [card_insert_of_notMem hγ, card_univ] at this
    omega

set_option maxHeartbeats 4000000 in
/-- **`FinalStmt`** (source p. 39). -/
theorem final_case (hL : LstarStmt) (h410 : L410Stmt) (hS3 : Small3Stmt) : FinalStmt := by
  intro G _ _ _ _ A B d hcore hadm hA4 hB4 hd hAd hBd hSd
  by_contra hn
  obtain ⟨hnsA, hnsB, hdA, hdB, hnsC, hqS, -, hNUb⟩ := facts hL h410 hcore hadm hn
  obtain ⟨hA3, hB3, hC3, -⟩ := id hadm
  obtain ⟨hc, hap, hnA, hnB, hgA, hqA, hdp⟩ := id hcore
  obtain ⟨hgB, hqB, hgC, hqC, -, hG2⟩ := core_facts hcore hA3 hB3
  have hAn : A.Nonempty := card_pos.1 (by omega)
  have hBn : B.Nonempty := card_pos.1 (by omega)
  have hSn : (A + B).Nonempty := hAn.add hBn
  have hCc : (A + B)ᶜ.card = Fintype.card G - (A + B).card := card_compl _
  have hSle : (A + B).card ≤ Fintype.card G := card_le_univ _
  by_cases hU : ∃ b ∈ B, 1 ≤ NU B A b
  · obtain ⟨b, hb, hb1⟩ := hU
    have hb1' : NU B A b = 1 := le_antisymm (hNUb b hb) hb1
    obtain ⟨a0, hU0⟩ := card_eq_one.1 hb1'
    have ha0 : a0 ∈ A.filter (fun a => ∀ b' ∈ B, ∀ a' ∈ A, b' + a' = b + a → b' = b) := by
      rw [hU0]; exact mem_singleton_self _
    obtain ⟨ha0A, ha0u⟩ := mem_filter.1 ha0
    set B' := B.erase b
    have hB'c : B'.card + 1 = B.card := card_erase_add_one hb
    have hsum : A + B' = (A + B).erase (a0 + b) := by
      ext z; rw [mem_erase]; constructor
      · intro hz; obtain ⟨a, ha, b', hb', rfl⟩ := mem_add.1 hz
        obtain ⟨hbb, hb'B⟩ := mem_erase.1 hb'
        refine ⟨fun e => hbb ?_, add_mem_add ha hb'B⟩
        exact ha0u b' hb'B a ha (by rw [add_comm b' a, e, add_comm])
      · rintro ⟨hz, hzS⟩
        obtain ⟨a, ha, b', hb', rfl⟩ := mem_add.1 hzS
        by_cases hbb : b' = b
        · subst hbb
          have haU : a ∉ A.filter (fun a => ∀ b'' ∈ B, ∀ a' ∈ A, b'' + a' = b' + a → b'' = b') := by
            intro h; rw [hU0, mem_singleton] at h; exact hz (by rw [h])
          have : ¬ (∀ b'' ∈ B, ∀ a'' ∈ A, b'' + a'' = b' + a → b'' = b') :=
            fun h => haU (mem_filter.2 ⟨ha, h⟩)
          push Not at this
          obtain ⟨b'', hb'', a'', ha'', e, hne⟩ := this
          exact mem_add.2 ⟨a'', ha'', b'', mem_erase.2 ⟨hne, hb''⟩, by rw [add_comm a'' b'', e, add_comm]⟩
        · exact add_mem_add ha (mem_erase.2 ⟨hbb, hb'⟩)
    have hu : a0 + b ∈ A + B := add_mem_add ha0A hb
    have hcer : ((A + B).erase (a0 + b)).card + 1 = (A + B).card := card_erase_add_one hu
    have hc' : (A + B').card = A.card + B'.card := by rw [hsum]; omega
    have hap' : Ape (A + B') := by
      rw [hsum]; intro k hk; by_contra hk0
      have hEn : ((A + B).erase (a0 + b)).Nonempty := card_pos.1 (by omega)
      set H := ((A + B).erase (a0 + b)).addStabSubgroup hEn
      apply hqS
      obtain ⟨s, hs⟩ := id hEn
      have hper : ∀ x ∈ (A + B).erase (a0 + b), ∀ h ∈ H, x + h ∈ (A + B).erase (a0 + b) :=
        fun x hx h hh => by rw [add_comm x h]; exact (mem_addStab' hEn).1 ((mem_addStabSubgroup _).1 hh) x hx
      refine ⟨H, ?_, a0 + b, fun x hx hxu h hh => ?_, s, mem_of_mem_erase hs, ?_⟩
      · intro hb0; apply hk0
        have : k ∈ H := (mem_addStabSubgroup _).2 hk
        rw [hb0] at this; exact this
      · have : x ∈ (A + B).erase (a0 + b) :=
          mem_erase.2 ⟨fun e => hxu (by rw [e, sub_self]; exact H.zero_mem), hx⟩
        exact mem_of_mem_erase (hper x this h hh)
      · intro hsu
        have := hper s hs (a0 + b - s) (by have := H.neg_mem hsu; rwa [neg_sub] at this)
        rw [show s + (a0 + b - s) = a0 + b by abel] at this
        exact (notMem_erase _ _) this
    have hC3' : 3 ≤ (A + B')ᶜ.card := by rw [card_compl, hsum]; omega
    apply hnsA
    refine ns_of_pair hc' hap' hC3' (by omega) (by omega) hgA hqA
      (fun hnX hnY => ⟨gen_of hc' hap' hnX (by omega) hgA hqA, notqp_of hc' hap' hnX hnY hgA hqA⟩)
      (fun hnX hnY hdp' => ?_)
    have hgB' := gen_of hc' hap' hnX (by omega) hgA hqA
    have hqB' := notqp_of hc' hap' hnX hnY hgA hqA
    have hcore' : Core B' A :=
      ⟨by rw [add_comm]; omega, by rwa [add_comm], hnY, hnX, hgB', hqB', by rwa [add_comm]⟩
    exact e16_symm (hS3 G B' A hcore' (by omega) (by omega) (by rw [add_comm B' A, card_compl, hsum]; omega))
  · push Not at hU
    have h2 : ∀ s ∈ A + B, 2 ≤ rep A B s := by
      intro s hs
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
      have h0 : NU B A b = 0 := by have := hU b hb; omega
      have hnot : a ∉ A.filter (fun a => ∀ b' ∈ B, ∀ a' ∈ A, b' + a' = b + a → b' = b) := by
        intro h
        have := card_pos.2 ⟨a, h⟩
        unfold NU at h0; omega
      rw [mem_filter] at hnot; push Not at hnot
      obtain ⟨b', hb', a', ha', e, hne⟩ := hnot ha
      unfold rep
      apply one_lt_card.2
      refine ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, rfl⟩, (a', b'),
        mem_filter.2 ⟨mem_product.2 ⟨ha', hb'⟩, ?_⟩, fun h => hne (congrArg Prod.snd h).symm⟩
      simp only; rw [add_comm a' b', e, add_comm]
    have hrep := rep_two h2 (by rw [hc, hA4, hB4])
    have cr : ∀ (X : Finset G) (d' : G), (X + {0, d'}).card = X.card + 2 → (rend d' X).card = 2 :=
      fun X d' h => by have := card_rend d' X; omega
    obtain ⟨e, t, ht0, ht2, hEA⟩ := rend_shape (cr A d hAd) (cr B d hBd) (cr _ d hSd) hrep
    obtain ⟨l, t', ht0', ht2', hLA⟩ := rend_shape (cr A (-d) (by rw [cd_negd]; exact hAd))
      (cr B (-d) (by rw [cd_negd]; exact hBd)) (cr _ (-d) (by rw [cd_negd]; exact hSd)) hrep
    have htt : t' = t := two_order_two ht0' ht0 ht2' ht2
    rw [htt] at hLA
    have inv : ∀ {X : Finset G} {u : G}, X = {u, u + t} → ∀ x ∈ X, x + t ∈ X := by
      intro X u hX x hx; rw [hX] at hx ⊢
      rcases mem_insert.1 hx with rfl | hx
      · simp
      · rw [mem_singleton.1 hx, add_assoc, ht2, add_zero]; simp
    have hE : ∀ x ∈ A, x + d ∉ A → x + t ∈ A ∧ x + t + d ∉ A := by
      intro x hx hxd
      exact mem_filter.1 (inv hEA x (mem_filter.2 ⟨hx, hxd⟩))
    have hLe : ∀ x ∈ A, x - d ∉ A → x + t ∈ A ∧ x + t - d ∉ A := by
      intro x hx hxd
      obtain ⟨h1, h2⟩ := mem_filter.1 (inv hLA x (mem_filter.2 ⟨hx, by rwa [← sub_eq_add_neg]⟩))
      exact ⟨h1, by rwa [sub_eq_add_neg]⟩
    have hfin : ∀ x ∈ A, ∃ j : ℕ, x - (j + 1) • d ∉ A := by
      intro x hx; by_contra hall; push Not at hall
      have hm := addOrderOf_pos d
      have hmd : (addOrderOf d - 1) • d + d = 0 := by
        rw [← succ_nsmul, Nat.sub_add_cancel hm]; exact addOrderOf_nsmul_eq_zero d
      have stp : ∀ y, (∀ j : ℕ, y - j • d ∈ A) → (∀ j : ℕ, (y + d) - j • d ∈ A) := by
        intro y hy j
        rcases j with _ | j
        · have := hy (addOrderOf d - 1)
          rwa [show y - (addOrderOf d - 1) • d = y + d - 0 • d by
            rw [zero_nsmul, sub_zero, ← sub_eq_zero,
              show y - (addOrderOf d - 1) • d - (y + d) = -((addOrderOf d - 1) • d + d) by abel, hmd,
              neg_zero]] at this
        · rw [show y + d - (j + 1) • d = y - j • d by rw [succ_nsmul]; abel]; exact hy j
      have h0 : ∀ j : ℕ, x - j • d ∈ A := fun j => by
        rcases j with _ | j
        · simpa using hx
        · exact hall j
      have h1 := stp x h0
      have h2' := stp _ h1
      have m1 : x + d ∈ A := by simpa using h1 0
      have m2 : x + d + d ∈ A := by simpa using h2' 0
      have m3 : x + d + d + d ∈ A := by simpa using stp _ h2' 0
      have hne1 : x ∉ rend d A := fun h => (mem_filter.1 h).2 m1
      have hne2 : x + d ∉ rend d A := fun h => (mem_filter.1 h).2 m2
      have hne3 : x + d + d ∉ rend d A := fun h => (mem_filter.1 h).2 m3
      by_cases h2d : d + d = 0
      · have hdt : d = t := two_order_two hd ht0 h2d ht2
        have he : e ∈ rend d A := by rw [hEA]; simp
        obtain ⟨heA, hed⟩ := mem_filter.1 he
        obtain ⟨het, -⟩ := hE e heA hed
        exact hed (by rw [hdt]; exact het)
      · have hsub : insert x (insert (x + d) (insert (x + d + d) (rend d A))) ⊆ A := by
          intro z hz; simp only [mem_insert] at hz
          rcases hz with rfl | rfl | rfl | hz
          · exact hx
          · exact m1
          · exact m2
          · exact (mem_filter.1 hz).1
        have n12 : x + d ≠ x + d + d := fun h => hd (add_left_cancel (h.symm.trans (add_zero _).symm))
        have n01 : x ≠ x + d := fun h => hd (add_left_cancel ((add_zero x).trans h)).symm
        have n02 : x ≠ x + d + d := fun h =>
          h2d (add_left_cancel ((add_zero x).trans (h.trans (add_assoc _ _ _)))).symm
        have := card_le_card hsub
        rw [card_insert_of_notMem (by simp only [mem_insert, not_or]; exact ⟨n01, n02, hne1⟩),
          card_insert_of_notMem (by simp only [mem_insert, not_or]; exact ⟨n12, hne2⟩),
          card_insert_of_notMem hne3, cr A d hAd, hA4] at this
        omega
    have hAt := walk ht2 hE hLe hfin
    apply ht0; apply hap t
    rw [mem_addStab' hSn]; intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    rw [show t + (a + b) = (a + t) + b by abel]; exact add_mem_add (hAt a ha) hb

end BridgePlan.Cited.G41
