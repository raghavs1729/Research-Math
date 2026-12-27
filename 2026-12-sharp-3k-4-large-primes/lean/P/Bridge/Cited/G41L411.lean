import P.Bridge.Cited.G41L411a
import P.Bridge.Cited.G41L410
import P.Bridge.Cited.G41Near1q

/-!
# Lemma 4.11 of the source: `L411Stmt`

`A ∪ {x}` quasi-periodic. If a full coset of `A ∪ {x}` other than that of `x` lies in `A`, Lemma 4.10
applies. Otherwise `A = ((x + H) ∖ {x}) ∪ A₀` with `A₀` in one other coset (`l411_special`). With
`c` = number of singleton `H`-cosets of `B`, `ρ` = holes of the other cosets of `B`, and
`R = |(A + B) ∖ (A₁ + B)|`: `R + c|H| + ρ = |H| − 1 + |A₀| + 2c` (`A₁ + B` misses exactly `x + sng`).
Case 1 (a coset `x₀ + b` outside `x + B + H`): `R ≥ |A₀|`, so `c(|H| − 2) + ρ ≤ |H| − 1`: `B` has the shape of
Lemma 4.10, or `B = ((y + H) ∖ {y'}) ∪ {b₁}`, where `(A ∪ {x}) + (B ∪ {y'}) = (A + B) ∪ {x + b₁}` gives (16).
Case 2: `B + H = G` (`A` generates), then `|(A + B)ᶜ| ≥ 3` forces `R = 0`, all cosets of `B`
singletons, `|A₀| = |H| − 1`, and `B` is periodic.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio
open scoped Classical

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem disj_sng (H : AddSubgroup G) (B : Finset G) :
    Disjoint (sng H B + fs H) ((B \ sng H B) + fs H) := by
  rw [disjoint_left]; intro z hz hz'
  obtain ⟨b, hb, h, hh, rfl⟩ := mem_add.1 hz
  obtain ⟨b', hb', h', hh', e⟩ := mem_add.1 hz'
  obtain ⟨hb'B, hb'n⟩ := mem_sdiff.1 hb'
  have := (mem_sng.1 hb).2 b' hb'B (by
    have : b' - b = h - h' := by rw [sub_eq_sub_iff_add_eq_add, e]; abel
    rw [this]; exact H.sub_mem (mem_fs.1 hh) (mem_fs.1 hh'))
  exact hb'n (this ▸ hb)

/-- A set periodic under `H` and under `g`, with `A` inside `(x + H) ∪ (x + g + H)` generating, is
everything. -/
theorem univ_of_two {T A : Finset G} {H : AddSubgroup G} {x g : G} (hT : T.Nonempty)
    (hH : ∀ t ∈ T, ∀ h ∈ H, t + h ∈ T) (hg : ∀ t ∈ T, t + g ∈ T) (hgA : Gen A)
    (hcov : ∀ a ∈ A, a - x ∈ H ∨ a - (x + g) ∈ H) : T = univ := by
  set K := T.addStabSubgroup hT
  have hHK : ∀ h ∈ H, h ∈ K := fun h hh => by
    rw [mem_addStabSubgroup, mem_addStab' hT]; intro t ht; rw [add_comm]; exact hH t ht h hh
  have hgK : g ∈ K := by
    rw [mem_addStabSubgroup, mem_addStab' hT]; intro t ht; rw [add_comm]; exact hg t ht
  have hKt : K = ⊤ := by
    rw [eq_top_iff, ← hgA]
    apply clo_le; intro a ha a' ha'
    have key : ∀ a ∈ A, a - x ∈ K := fun a ha => by
      rcases hcov a ha with h | h
      · exact hHK _ h
      · have := K.add_mem (hHK _ h) hgK; rwa [show a - (x + g) + g = a - x by abel] at this
    have := K.sub_mem (key a' ha') (key a ha); rwa [show a' - x - (a - x) = a' - a by abel] at this
  apply univ_of_top hT
  intro t ht h _
  have : h ∈ K := by rw [hKt]; trivial
  rw [mem_addStabSubgroup, mem_addStab' hT] at this
  rw [add_comm]; exact this t ht

set_option maxHeartbeats 8000000 in
/-- **Lemma 4.11**, the case `A = ((x + H) ∖ {x}) ∪ A₀`. -/
theorem l411_special {A B : Finset G} {H : AddSubgroup G} {x x0 : G} (hcore : Core A B)
    (hA3 : 3 ≤ A.card) (hB3 : 3 ≤ B.card) (h4 : 4 ≤ A.card ∨ 4 ≤ B.card) (hH : H ≠ ⊥) (hxA : x ∉ A)
    (hA1 : ∀ h ∈ H, h ≠ 0 → x + h ∈ A) (hxx0 : x0 - x ∉ H)
    (hcov : ∀ a ∈ A, a - x ∈ H ∨ a - x0 ∈ H) : E16 A B ∧ NS B := by
  obtain ⟨hc, hap, hnA, hnB, hgA, hqA, hdp⟩ := id hcore
  obtain ⟨hgB, hqB, hgC, hqC, hC3, hG2⟩ := core_facts hcore hA3 hB3
  obtain ⟨k, hk⟩ : ∃ k, (fs H).card = k := ⟨_, rfl⟩
  have hk2 : 2 ≤ k := hk ▸ two_le_fs hH
  have hAn : A.Nonempty := card_pos.1 (by omega)
  have hBn : B.Nonempty := card_pos.1 (by omega)
  have hSn : (A + B).Nonempty := hAn.add hBn
  have hCc : (A + B)ᶜ.card = Fintype.card G - (A + B).card := card_compl _
  have hSle : (A + B).card ≤ Fintype.card G := card_le_univ _
  set A1 := cos H x A
  set A0 := cos H x0 A
  have hA1m : ∀ z, z ∈ A1 ↔ z - x ∈ H ∧ z ≠ x := by
    intro z; rw [mem_cos]; constructor
    · rintro ⟨hz, hzx⟩; exact ⟨hzx, fun e => hxA (e ▸ hz)⟩
    · rintro ⟨hzx, hne⟩
      have := hA1 (z - x) hzx (sub_ne_zero.2 hne); rw [add_sub_cancel] at this; exact ⟨this, hzx⟩
  have hA1c : A1.card + 1 = k := by
    have e : insert x A1 = x +ᵥ fs H := by
      ext z; rw [mem_insert, mem_coset, hA1m]; constructor
      · rintro (rfl | ⟨h, -⟩)
        · simp
        · exact h
      · intro h; by_cases hz : z = x
        · exact Or.inl hz
        · exact Or.inr ⟨h, hz⟩
    have := congrArg card e
    rwa [card_insert_of_notMem (fun h => hxA (mem_cos.1 h).1), card_coset, hk] at this
  have hAsplit : A.card = A1.card + A0.card := by
    have hcA := card_A (P := ∅) (A := A) (H := H) (a1 := x) (a2 := x0) (empty_subset _)
      (fun a ha _ => hcov a ha) (by simp) (by simp) (fun h => hxx0 h)
    simpa using hcA
  have hA0n : A0.Nonempty := by
    by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
    have hall : ∀ a ∈ A, a - x ∈ H := fun a ha => by
      rcases hcov a ha with h | h
      · exact h
      · have : a ∈ A0 := mem_cos.2 ⟨ha, h⟩
        rw [h0] at this; exact absurd this (notMem_empty a)
    have hHt := top_of_gen hgA hall
    exact hxx0 (by rw [hHt]; trivial)
  have hA0p : A0.card + 1 ≤ k := by
    have hle : A0.card ≤ k := by
      have := card_le_card (show A0 ⊆ x0 +ᵥ fs H from fun z hz => mem_coset.2 (mem_cos.1 hz).2)
      rwa [card_coset, hk] at this
    by_contra hk'; push Not at hk'
    have heq : A0 = x0 +ᵥ fs H := eq_of_subset_of_card_le
      (fun z hz => mem_coset.2 (mem_cos.1 hz).2) (by rw [card_coset, hk]; omega)
    have hfull : ∀ z, z - x0 ∈ H → z ∈ A := by
      intro z hz
      have : z ∈ A0 := by rw [heq]; exact mem_coset.2 hz
      exact (mem_cos.1 this).1
    obtain ⟨a0, ha0⟩ := hA0n
    apply hqA
    refine ⟨H, hH, x, fun a ha hax h hh => ?_, a0, (mem_cos.1 ha0).1, fun h => hxx0 ?_⟩
    · have hax0 := (hcov a ha).resolve_left hax
      exact hfull _ (by rw [show a + h - x0 = a - x0 + h by abel]; exact H.add_mem hax0 hh)
    · have := H.sub_mem h (mem_cos.1 ha0).2
      rwa [show a0 - x - (a0 - x0) = x0 - x by abel] at this
  have hk3 : 3 ≤ k := by omega
  -- bookkeeping for `B`
  set Bs := sng H B
  set Bn := B \ Bs
  have cs : (B + fs H).card = Bs.card * k + (Bn + fs H).card := by rw [← hk]; exact card_add_split H B
  have cb : B.card = Bs.card + Bn.card := card_B_split H B
  have cp : (A1 + B).card + Bs.card = (B + fs H).card := card_punct_add (B := B) hA1m
  have hBnH : Bn.card ≤ (Bn + fs H).card := card_le_card (subset_add_fs H Bn)
  have hsubS : A1 + B ⊆ A + B := add_subset_add_right cos_subset
  have hR : ((A + B) \ (A1 + B)).card + (A1 + B).card = (A + B).card :=
    card_sdiff_add_card_eq_card hsubS
  obtain ⟨c, hcd⟩ : ∃ c, Bs.card = c := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, ((A + B) \ (A1 + B)).card = R := ⟨_, rfl⟩
  obtain ⟨a0, ha0d⟩ : ∃ a0, A0.card = a0 := ⟨_, rfl⟩
  obtain ⟨nb, hnbd⟩ : ∃ nb, Bn.card = nb := ⟨_, rfl⟩
  obtain ⟨nh, hnhd⟩ : ∃ nh, (Bn + fs H).card = nh := ⟨_, rfl⟩
  obtain ⟨ck, hckd⟩ : ∃ ck, c * k = ck := ⟨_, rfl⟩
  rw [hcd, hnhd, hckd] at cs
  rw [hcd, hnbd] at cb
  rw [hcd] at cp
  rw [hnbd, hnhd] at hBnH
  rw [hRd] at hR
  rw [ha0d] at hAsplit hA0p
  have key : R + ck + nh = k - 1 + a0 + 2 * c + nb := by omega
  have m3 : 3 * c ≤ ck := by rw [← hckd, mul_comm 3]; exact Nat.mul_le_mul_left _ hk3
  have mk : ∀ j, j ≤ c → j * k ≤ ck := fun j hj => by rw [← hckd]; exact Nat.mul_le_mul_right _ hj
  -- `c ≥ 1`
  have hc1 : 1 ≤ c := by
    obtain ⟨b, hb, hxb⟩ := hnA x hxA
    by_contra h0; push Not at h0
    have hbs : b ∉ Bs := fun h => by have := card_pos.2 ⟨b, h⟩; omega
    apply hxb
    apply hsubS
    rw [punct_add hA1m]
    refine mem_sdiff.2 ⟨vadd_mem_vadd_finset (subset_add_fs H B hb), ?_⟩
    rintro hm; obtain ⟨b', hb', e⟩ := mem_vadd_finset.1 hm
    rw [vadd_eq_add] at e
    exact hbs ((add_left_cancel e) ▸ hb')
  have hpig : ∀ {X Y : Finset G} {a b z : G}, (∀ u ∈ X, u - a ∈ H) → (∀ v ∈ Y, v - b ∈ H) →
      z - (a + b) ∈ H → k < X.card + Y.card → X + Y ⊆ A + B → z ∈ A + B := by
    intro X Y a b z hX hY hz hlt hXY
    obtain ⟨u, hu, v, hv, e⟩ := pigeon hX hY hz (by rw [hk]; exact hlt)
    exact hXY (e ▸ add_mem_add hu hv)
  have hcard1 : ∀ b : G, (A0 + {b}).card = a0 := fun b => by
    rw [← ha0d, add_singleton]; exact card_image_of_injective _ (add_left_injective b)
  by_cases hC1 : ∃ b ∈ B, ∀ b' ∈ B, x0 + b - (x + b') ∉ H
  · ---------------- Case 1
    obtain ⟨b, hb, hbout⟩ := hC1
    have hA0b : A0 + {b} ⊆ (A + B) \ (A1 + B) := by
      intro z hz
      obtain ⟨a, ha, b'', hb'', rfl⟩ := mem_add.1 hz
      rw [mem_singleton.1 hb'']
      refine mem_sdiff.2 ⟨add_mem_add (mem_cos.1 ha).1 hb, fun hm => ?_⟩
      rw [punct_add hA1m] at hm
      obtain ⟨w, hw, e⟩ := mem_vadd_finset.1 (mem_sdiff.1 hm).1
      obtain ⟨b', hb', h, hh, rfl⟩ := mem_add.1 hw
      rw [vadd_eq_add] at e
      apply hbout b' hb'
      have := H.sub_mem (mem_fs.1 hh) (mem_cos.1 ha).2
      rwa [show h - (a - x0) = x0 + b - (x + b') by
        rw [sub_eq_iff_eq_add, show x0 + b - (x + b') + (a - x0) = a + b - x - b' by abel, ← e]; abel]
        at this
    have hR0 : a0 ≤ R := by have := card_le_card hA0b; rwa [hcard1, hRd] at this
    have hρ : ck + (nh - nb) ≤ k - 1 + 2 * c := by omega
    have hcle : c ≤ 2 := by
      by_contra hc3; push Not at hc3
      have := mk 3 hc3; omega
    have viaL410 : ∀ (P : Finset G) (b1 b2 : G), P.Nonempty → P ⊆ B → (∀ z ∈ P, ∀ h ∈ H, z + h ∈ P) →
        (∀ z ∈ B, z ∉ P → z - b1 ∈ H ∨ z - b2 ∈ H) → E16 A B ∧ NS B := by
      intro P b1 b2 hPn hPB hP hcovB
      obtain ⟨h1, h2, -⟩ := l410 G B A P H b1 b2 (core_swap hcore hA3 hB3) hB3 hA3 hH hPn hPB hP hcovB
      exact ⟨e16_symm h1, h2⟩
    obtain ⟨s1, s2, hs⟩ : ∃ s1 s2 : G, Bs ⊆ {s1, s2} := by
      rcases Nat.lt_or_ge c 2 with h | h
      · obtain ⟨s, hs⟩ := card_eq_one.1 (show Bs.card = 1 by omega)
        exact ⟨s, s, by rw [hs]; intro z hz; simp [mem_singleton.1 hz]⟩
      · obtain ⟨s, t, -, hst⟩ := card_eq_two.1 (show Bs.card = 2 by omega)
        exact ⟨s, t, by rw [hst]⟩
    have covBs : ∀ z ∈ B, z ∉ Bn → z - s1 ∈ H ∨ z - s2 ∈ H := by
      intro z hz hzn
      have : z ∈ Bs := by by_contra h; exact hzn (mem_sdiff.2 ⟨hz, h⟩)
      rcases mem_insert.1 (hs this) with rfl | h
      · left; simp
      · rw [mem_singleton.1 h]; right; simp
    by_cases hρ0 : nh = nb
    · have hBnper : ∀ z ∈ Bn, ∀ h ∈ H, z + h ∈ Bn := by
        have heq : Bn + fs H = Bn := (eq_of_subset_of_card_le (subset_add_fs H Bn) (by omega)).symm
        intro z hz h hh; rw [← heq]; exact mem_add.2 ⟨z, hz, h, mem_fs.2 hh, rfl⟩
      have hBnn : Bn.Nonempty := card_pos.1 (by omega)
      exact viaL410 Bn s1 s2 hBnn sdiff_subset hBnper covBs
    · have hc1' : c = 1 := by
        by_contra h; have := mk 2 (by omega); omega
      have hck : ck = k := by rw [← hckd, hc1', one_mul]
      have hρ1 : nh = nb + 1 := by omega
      obtain ⟨b1, hb1⟩ := card_eq_one.1 (show Bs.card = 1 by omega)
      have hb1m : b1 ∈ Bs := by rw [hb1]; exact mem_singleton_self _
      obtain ⟨y', hy'⟩ := card_eq_one.1 (show ((Bn + fs H) \ Bn).card = 1 by
        rw [card_sdiff_of_subset (subset_add_fs H Bn)]; omega)
      have hy'm : y' ∈ (Bn + fs H) \ Bn := by rw [hy']; exact mem_singleton_self _
      obtain ⟨hy'1, hy'2⟩ := mem_sdiff.1 hy'm
      have hBnH' : Bn + fs H = insert y' Bn := by
        rw [← union_sdiff_of_subset (subset_add_fs H Bn), hy', union_comm, ← insert_eq]
      set P := Bn.filter (fun z => z - y' ∉ H)
      by_cases hPn : P.Nonempty
      · refine viaL410 P b1 y' hPn (fun z hz => (mem_sdiff.1 (mem_filter.1 hz).1).1) ?_ ?_
        · intro z hz h hh
          obtain ⟨hzn, hzy⟩ := mem_filter.1 hz
          have h1 : z + h ∈ insert y' Bn := by rw [← hBnH']; exact mem_add.2 ⟨z, hzn, h, mem_fs.2 hh, rfl⟩
          have h2 : z + h - y' ∉ H := fun h' => hzy (by
            have := H.sub_mem h' hh; rwa [show z + h - y' - h = z - y' by abel] at this)
          rcases mem_insert.1 h1 with e | e
          · exact absurd (by rw [e, sub_self]; exact H.zero_mem) h2
          · exact mem_filter.2 ⟨e, h2⟩
        · intro z hz hzP
          by_cases hzn : z ∈ Bn
          · right; by_contra h; exact hzP (mem_filter.2 ⟨hzn, h⟩)
          · left
            have : z ∈ Bs := by by_contra h; exact hzn (mem_sdiff.2 ⟨hz, h⟩)
            rw [hb1, mem_singleton] at this; rw [this, sub_self]; exact H.zero_mem
      · rw [not_nonempty_iff_eq_empty] at hPn
        have hBny : ∀ z ∈ Bn, z - y' ∈ H := by
          intro z hz; by_contra h
          have : z ∈ P := mem_filter.2 ⟨hz, h⟩
          rw [hPn] at this; exact absurd this (notMem_empty z)
        have hBnne : Bn.Nonempty := card_pos.1 (by omega)
        have hcosy : ∀ z, z - y' ∈ H → z ∈ insert y' Bn := by
          intro z hz
          obtain ⟨z0, hz0⟩ := hBnne
          rw [← hBnH']
          exact mem_add.2 ⟨z0, hz0, z - z0, mem_fs.2 (by
            have := H.sub_mem hz (hBny z0 hz0); rwa [show z - y' - (z0 - y') = z - z0 by abel] at this),
            by abel⟩
        have hBnc : nb + 1 = k := by
          have : insert y' Bn = y' +ᵥ fs H := by
            ext z; rw [mem_coset]; constructor
            · intro hz; rcases mem_insert.1 hz with rfl | hz
              · simp
              · exact hBny z hz
            · exact hcosy z
          have := congrArg card this
          rwa [card_insert_of_notMem hy'2, card_coset, hk, hnbd] at this
        have hb1B : b1 ∈ B := (mem_sng.1 hb1m).1
        have hb1y : b1 - y' ∉ H := by
          intro h
          obtain ⟨z0, hz0⟩ := hBnne
          have hz0B := (mem_sdiff.1 hz0).1
          have := (mem_sng.1 hb1m).2 z0 hz0B (by
            have := H.sub_mem (hBny z0 hz0) h; rwa [show z0 - y' - (b1 - y') = z0 - b1 by abel] at this)
          exact (mem_sdiff.1 hz0).2 (this ▸ hb1m)
        have hy'B : y' ∉ B := by
          intro h
          by_cases hys : y' ∈ Bs
          · rw [hb1, mem_singleton] at hys; exact hb1y (by rw [hys, sub_self]; exact H.zero_mem)
          · exact hy'2 (mem_sdiff.2 ⟨h, hys⟩)
        have hBeq : ∀ z ∈ B, z = b1 ∨ z ∈ Bn := by
          intro z hz
          by_cases hzs : z ∈ Bs
          · rw [hb1, mem_singleton] at hzs; exact Or.inl hzs
          · exact Or.inr (mem_sdiff.2 ⟨hz, hzs⟩)
        have hNSB : NS B := by
          refine ⟨y', Or.inl ⟨H, hH, b1, fun z hz hzb h hh => ?_, y', mem_insert_self _ _,
            fun h => hb1y (by have := H.neg_mem h; rwa [neg_sub] at this)⟩⟩
          have hzy : z - y' ∈ H := by
            rcases mem_insert.1 hz with rfl | hz
            · simp
            · rcases hBeq z hz with rfl | hz'
              · exact absurd (by simp) hzb
              · exact hBny z hz'
          have := hcosy (z + h) (by rw [show z + h - y' = z - y' + h by abel]; exact H.add_mem hzy hh)
          rcases mem_insert.1 this with e | e
          · rw [e]; exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_sdiff.1 e).1
        have hfull1 : ∀ z, z - (x + y') ∈ H → z ∈ A + B := fun z hz =>
          hpig (X := A1) (Y := Bn) (a := x) (b := y') (fun u hu => ((hA1m u).1 hu).1) hBny hz
            (by omega) (add_subset_add cos_subset sdiff_subset)
        have hRA0 : R = a0 := by omega
        have hc23 : x0 + y' - (x + b1) ∈ H := by
          by_contra hne
          have hsub2 : A0 + Bn ⊆ (A + B) \ (A1 + B) := by
            intro z hz
            obtain ⟨a, ha, b', hb', rfl⟩ := mem_add.1 hz
            refine mem_sdiff.2 ⟨add_mem_add (mem_cos.1 ha).1 (mem_sdiff.1 hb').1, fun hm => ?_⟩
            rw [punct_add hA1m] at hm
            obtain ⟨w, hw, e⟩ := mem_vadd_finset.1 (mem_sdiff.1 hm).1
            obtain ⟨b'', hb'', h, hh, rfl⟩ := mem_add.1 hw
            rw [vadd_eq_add] at e
            have hcoset : a + b' - (x + b'') ∈ H := by
              rw [← e, show x + (b'' + h) - (x + b'') = h by abel]; exact mem_fs.1 hh
            rcases hBeq b'' hb'' with hbe | hb''n
            · rw [hbe] at hcoset
              apply hne
              have := H.sub_mem (H.sub_mem hcoset (mem_cos.1 ha).2) (hBny b' hb')
              rwa [show a + b' - (x + b1) - (a - x0) - (b' - y') = x0 + y' - (x + b1) by abel] at this
            · apply hxx0
              have := H.add_mem (H.sub_mem (H.sub_mem hcoset (mem_cos.1 ha).2) (hBny b' hb'))
                (hBny b'' hb''n)
              rwa [show a + b' - (x + b'') - (a - x0) - (b' - y') + (b'' - y') = x0 - x by abel] at this
          have hc2 := card_le_card hsub2
          rw [hRd, hRA0] at hc2
          have hA0Bn : Bn.card ≤ (A0 + Bn).card := card_le_card_add_left hA0n
          rw [hnbd] at hA0Bn
          have hfull3 : ∀ z, z - (x0 + y') ∈ H → z ∈ A0 + Bn := fun z hz => by
            obtain ⟨u, hu, v, hv, e⟩ := pigeon (X := A0) (Y := Bn) (a := x0) (b := y') (z := z)
              (fun u hu => (mem_cos.1 hu).2) hBny hz (by rw [hk, ha0d, hnbd]; omega)
            exact e ▸ add_mem_add hu hv
          have := card_le_card (show (x0 + y') +ᵥ fs H ⊆ A0 + Bn from fun z hz => hfull3 z (mem_coset.1 hz))
          rw [card_coset, hk] at this
          omega
        have hxb1 : x + b1 ∉ A + B := by
          intro hm
          have hn1 : x + b1 ∉ A1 + B := by
            rw [punct_add hA1m]; intro h
            exact (mem_sdiff.1 h).2 (vadd_mem_vadd_finset hb1m)
          have hmem : x + b1 ∈ (A + B) \ (A1 + B) := mem_sdiff.2 ⟨hm, hn1⟩
          have hsub3 : A0 + {b} = (A + B) \ (A1 + B) := eq_of_subset_of_card_le hA0b (by
            rw [hcard1, hRd]; omega)
          rw [← hsub3] at hmem
          obtain ⟨a, ha, b'', hb'', e⟩ := mem_add.1 hmem
          rw [mem_singleton.1 hb''] at e
          rcases hBeq b hb with hbe | hbn
          · rw [hbe] at e; exact hxA (add_right_cancel e ▸ (mem_cos.1 ha).1)
          · apply hbout b1 hb1B
            have := H.add_mem hc23 (hBny b hbn)
            rwa [show x0 + y' - (x + b1) + (b - y') = x0 + b - (x + b1) by abel] at this
        have hnew : insert x A + insert y' B = insert (x + b1) (A + B) := by
          apply Subset.antisymm
          · intro z hz
            obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
            have hux : u - x ∈ H ∨ (u ∈ A0) := by
              rcases mem_insert.1 hu with rfl | hu
              · left; simp
              · rcases hcov u hu with h | h
                · exact Or.inl h
                · exact Or.inr (mem_cos.2 ⟨hu, h⟩)
            have hvy : v - y' ∈ H ∨ v = b1 := by
              rcases mem_insert.1 hv with rfl | hv
              · left; simp
              · rcases hBeq v hv with hve | hv'
                · exact Or.inr hve
                · exact Or.inl (hBny v hv')
            rcases hux with hux | hu0 <;> rcases hvy with hvy | hve
            · exact mem_insert_of_mem (hfull1 _ (by
                rw [show u + v - (x + y') = u - x + (v - y') by abel]; exact H.add_mem hux hvy))
            · rw [hve]
              by_cases hue : u = x
              · rw [hue]; exact mem_insert_self _ _
              · exact mem_insert_of_mem (add_mem_add (mem_cos.1 ((hA1m u).2 ⟨hux, hue⟩)).1 hb1B)
            · have hcz : u + v - (x + b1) ∈ H := by
                have := H.add_mem (H.add_mem (mem_cos.1 hu0).2 hvy) hc23
                rwa [show u - x0 + (v - y') + (x0 + y' - (x + b1)) = u + v - (x + b1) by abel] at this
              by_cases he : u + v = x + b1
              · rw [he]; exact mem_insert_self _ _
              · apply mem_insert_of_mem
                have h1 := (hA1m (u + v - b1)).2 ⟨by rwa [show u + v - b1 - x = u + v - (x + b1) by abel],
                  fun e => he (by rw [← e]; abel)⟩
                have := add_mem_add (mem_cos.1 h1).1 hb1B
                rwa [sub_add_cancel] at this
            · rw [hve]; exact mem_insert_of_mem (add_mem_add (mem_cos.1 hu0).1 hb1B)
          · intro z hz
            rcases mem_insert.1 hz with rfl | hz
            · exact add_mem_add (mem_insert_self _ _) (mem_insert_of_mem hb1B)
            · exact add_subset_add (subset_insert _ _) (subset_insert _ _) hz
        refine ⟨⟨x, y', ?_⟩, hNSB⟩
        rw [hnew, card_insert_of_notMem hxb1, card_insert_of_notMem hxA, card_insert_of_notMem hy'B]
        omega
  · ---------------- Case 2: `B + H = G`
    push Not at hC1
    have hgen : ∀ (T : Finset G) (y g : G), T.Nonempty → (∀ t ∈ T, ∀ h ∈ H, t + h ∈ T) →
        (∀ t ∈ T, t + g ∈ T) → (∀ a ∈ A, a - y ∈ H ∨ a - (y + g) ∈ H) → T = univ :=
      fun T y g hT hTH hTg hc' => univ_of_two hT hTH hTg hgA hc'
    have hBH : B + fs H = univ := by
      refine hgen _ x (x0 - x) (hBn.add ⟨0, mem_fs.2 H.zero_mem⟩) ?_ ?_ ?_
      · intro t ht h hh
        obtain ⟨b, hb, h', hh', rfl⟩ := mem_add.1 ht
        exact mem_add.2 ⟨b, hb, h' + h, mem_fs.2 (H.add_mem (mem_fs.1 hh') hh), by abel⟩
      · intro t ht
        obtain ⟨b, hb, h', hh', rfl⟩ := mem_add.1 ht
        obtain ⟨b', hb', hbb⟩ := hC1 b hb
        exact mem_add.2 ⟨b', hb', x0 + b - (x + b') + h', mem_fs.2 (H.add_mem hbb (mem_fs.1 hh')), by abel⟩
      · intro a ha
        rcases hcov a ha with h | h
        · exact Or.inl h
        · right; rwa [show x + (x0 - x) = x0 by abel]
    have hn : ck + nh = Fintype.card G := by rw [← cs, hBH, card_univ]
    have hRc : R ≤ c := by
      have hsub : (A + B) \ (A1 + B) ⊆ x +ᵥ Bs := by
        intro z hz
        obtain ⟨hzS, hzn⟩ := mem_sdiff.1 hz
        by_contra hzb; apply hzn
        rw [punct_add hA1m, hBH]
        exact mem_sdiff.2 ⟨mem_vadd_finset.2 ⟨z - x, mem_univ _, by rw [vadd_eq_add]; abel⟩, hzb⟩
      have := card_le_card hsub; rwa [card_vadd_finset, hRd, hcd] at this
    have hR3 : R + 3 ≤ c := by omega
    have ha01 : 1 ≤ a0 := by rw [← ha0d]; exact card_pos.2 hA0n
    have hcle : c ≤ 4 := by
      by_contra h; push Not at h
      have h1 : (c - 5) * 3 ≤ (c - 5) * k := Nat.mul_le_mul_left _ hk3
      have h2 : (c - 5) * k + 5 * k = ck := by rw [← hckd, ← add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hkle : k ≤ 4 := by
      by_contra h; push Not at h
      have h1 : (k - 5) * 3 ≤ (k - 5) * c := Nat.mul_le_mul_left _ (by omega)
      have h2 : (k - 5) * c + 5 * c = ck := by
        rw [← hckd, ← add_mul, Nat.sub_add_cancel (by omega), mul_comm]
      omega
    have hR0 : R = 0 ∧ (a0 + 1 = k ∨ (k = 3 ∧ a0 = 1 + (nh - nb))) ∧ nh - nb ≤ 1 ∧
        (a0 ≥ nh - nb + 1) := by
      have hc34 : c = 3 ∨ c = 4 := by omega
      have hk34 : k = 3 ∨ k = 4 := by omega
      have hck' : ck = c * k := hckd.symm
      rcases hc34 with hc' | hc' <;> rcases hk34 with hk' | hk' <;> rw [hc', hk'] at hck' <;> omega
    obtain ⟨hR0, ha0, hρ1, ha0ρ⟩ := hR0
    have hS0 : (A + B) \ (A1 + B) = ∅ := card_eq_zero.1 (by omega)
    have hnotS : ∀ b ∈ Bs, x + b ∉ A + B := by
      intro b hb hm
      have hn1 : x + b ∉ A1 + B := by
        rw [punct_add hA1m]; intro h; exact (mem_sdiff.1 h).2 (vadd_mem_vadd_finset hb)
      have : x + b ∈ (A + B) \ (A1 + B) := mem_sdiff.2 ⟨hm, hn1⟩
      rw [hS0] at this; exact notMem_empty _ this
    -- `Bn = ∅`
    have hBn0 : Bn = ∅ := by
      by_contra hne; rw [← Ne, ← nonempty_iff_ne_empty] at hne
      obtain ⟨b'', hb''⟩ := hne
      have hex : ∃ b ∈ Bs, b - (x0 - x) ∈ Bn + fs H := by
        by_contra hall; push Not at hall
        have hBsH : Bs + fs H = univ := by
          refine hgen _ x0 (x - x0) ?_ ?_ ?_ ?_
          · obtain ⟨s, hs⟩ : Bs.Nonempty := card_pos.1 (by omega)
            exact ⟨s + 0, add_mem_add hs (mem_fs.2 H.zero_mem)⟩
          · intro t ht h hh
            obtain ⟨b, hb, h', hh', rfl⟩ := mem_add.1 ht
            exact mem_add.2 ⟨b, hb, h' + h, mem_fs.2 (H.add_mem (mem_fs.1 hh') hh), by abel⟩
          · intro t ht
            obtain ⟨b, hb, h', hh', rfl⟩ := mem_add.1 ht
            have hm : b - (x0 - x) ∈ B + fs H := by rw [hBH]; exact mem_univ _
            have hm' : b - (x0 - x) ∈ (Bs + fs H) ∪ (Bn + fs H) := by
              rwa [← union_add, union_sdiff_of_subset (show Bs ⊆ B from filter_subset _ _)]
            rcases mem_union.1 hm' with h1 | h1
            · obtain ⟨b2, hb2, h2, hh2, e⟩ := mem_add.1 h1
              exact mem_add.2 ⟨b2, hb2, h2 + h', mem_fs.2 (H.add_mem (mem_fs.1 hh2) (mem_fs.1 hh')),
                by rw [← add_assoc, e]; abel⟩
            · exact absurd h1 (hall b hb)
          · intro a ha
            rcases hcov a ha with h | h
            · right; rwa [show x0 + (x - x0) = x by abel]
            · exact Or.inl h
        have hd := disj_sng H B
        rw [hBsH] at hd
        exact disjoint_left.1 hd (mem_univ (b'' + 0)) (add_mem_add hb'' (mem_fs.2 H.zero_mem))
      obtain ⟨b, hb, hbn⟩ := hex
      obtain ⟨b2, hb2, h2, hh2, e2⟩ := mem_add.1 hbn
      -- the coset `B ∩ (b₂ + H)` has at least `|H| − ρ` elements
      have hco : (Bn.card - (cos H b2 Bn).card) + k + 0 ≤ nh := by
        have := card_one_cos (H := H) (a := b2) (X := Bn) hb2 0 (Or.inl rfl)
        rwa [hk, hnhd] at this
      have hcoc : (cos H b2 Bn).card ≤ Bn.card := card_le_card cos_subset
      rw [hnbd] at hco hcoc
      apply hnotS b hb
      refine hpig (X := A0) (Y := cos H b2 Bn) (a := x0) (b := b2) (fun u hu => (mem_cos.1 hu).2)
        (fun v hv => (mem_cos.1 hv).2) ?_ (by rw [ha0d]; omega)
        (add_subset_add cos_subset (cos_subset.trans sdiff_subset))
      have : b2 + h2 = b - (x0 - x) := e2
      rw [show x + b - (x0 + b2) = h2 by rw [show b = b2 + h2 + (x0 - x) by rw [this]; abel]; abel]
      exact mem_fs.1 hh2
    have hnb0 : nb = 0 := by rw [← hnbd, hBn0, card_empty]
    have hnh0 : nh = 0 := by rw [← hnhd, hBn0, empty_add, card_empty]
    have ha0' : a0 + 1 = k := by
      rcases ha0 with h | ⟨hk3', ha01⟩
      · exact h
      · exfalso
        rw [hnh0, hnb0] at ha01
        have hc3' : c = 3 := by
          rw [hk3'] at hckd
          omega
        rcases h4 with h | h <;> omega
    -- `A₀` misses exactly one point `z` of its coset, and `B + (x − z) = B`
    obtain ⟨z, hzc, hzA, hzfill⟩ := fill_cos (X := A) (H := H) (c := x0) (by rw [ha0d, hk]; exact ha0')
    have hBper : ∀ b ∈ B, b + (x - z) ∈ B := by
      intro b hb
      have hbs : b ∈ Bs := by
        by_contra h
        have : b ∈ Bn := mem_sdiff.2 ⟨hb, h⟩
        rw [hBn0] at this; exact notMem_empty _ this
      have hm : x + b - x0 ∈ B + fs H := by rw [hBH]; exact mem_univ _
      obtain ⟨b', hb', h', hh', e'⟩ := mem_add.1 hm
      have hw := hzfill (x + b - b') (by
        rw [show x + b - b' - x0 = h' by rw [← sub_eq_zero]; rw [show x + b - b' - x0 - h' = x + b - x0 - (b' + h') by abel, e', sub_self]]
        exact mem_fs.1 hh')
      rcases mem_insert.1 hw with hwz | hwA
      · rw [show b + (x - z) = b' by rw [← hwz]; abel]; exact hb'
      · exfalso; apply hnotS b hbs
        have := add_mem_add hwA hb'; rwa [sub_add_cancel] at this
    have h0 : x - z = 0 := hap (x - z) (by
      rw [mem_addStab' hSn]; intro w hw
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hw
      rw [show x - z + (a + b) = a + (b + (x - z)) by abel]; exact add_mem_add ha (hBper b hb))
    have : x = z := sub_eq_zero.1 h0
    exact (hxx0 (by rw [this]; have := H.neg_mem hzc; rwa [neg_sub] at this)).elim

set_option maxHeartbeats 1600000 in
/-- **Lemma 4.11**. -/
theorem l411 : L411Stmt := by
  intro G _ _ _ A B x hcore hA3 hB3 h4 hq
  obtain ⟨hc, hap, hnA, hnB, hgA, hqA, hdp⟩ := id hcore
  obtain ⟨H, hH, x0, hfull, w, hw, hwx⟩ := hq
  have hxA : x ∉ A := fun h => hqA (by rw [insert_eq_of_mem h] at *; exact ⟨H, hH, x0, hfull, w, hw, hwx⟩)
  by_cases hx0 : x - x0 ∈ H
  · exfalso; apply hqA
    refine ⟨H, hH, x0, fun a ha hax h hh => ?_, w, ?_, hwx⟩
    · have := hfull a (mem_insert_of_mem ha) hax h hh
      rcases mem_insert.1 this with e | e
      · exfalso; apply hax
        have := H.sub_mem hx0 hh; rwa [← e, show a + h - x0 - h = a - x0 by abel] at this
      · exact e
    · rcases mem_insert.1 hw with rfl | hw
      · exact absurd hx0 hwx
      · exact hw
  set P := A.filter (fun a => a - x0 ∉ H ∧ a - x ∉ H)
  by_cases hP : P.Nonempty
  · obtain ⟨h1, -, h3⟩ := l410 G A B P H x x0 hcore hA3 hB3 hH hP (filter_subset _ _) (by
      intro a ha h hh
      obtain ⟨haA, hax0, hax⟩ := mem_filter.1 ha
      have hm := hfull a (mem_insert_of_mem haA) hax0 h hh
      have h1 : a + h - x0 ∉ H := fun h' => hax0 (by
        have := H.sub_mem h' hh; rwa [show a + h - x0 - h = a - x0 by abel] at this)
      have h2 : a + h - x ∉ H := fun h' => hax (by
        have := H.sub_mem h' hh; rwa [show a + h - x - h = a - x by abel] at this)
      rcases mem_insert.1 hm with e | e
      · exact absurd (by rw [e, sub_self]; exact H.zero_mem) h2
      · exact mem_filter.2 ⟨e, h1, h2⟩) (by
      intro a ha haP
      by_contra hn; push Not at hn
      exact haP (mem_filter.2 ⟨ha, hn.2, hn.1⟩))
    exact ⟨h1, h3⟩
  · rw [not_nonempty_iff_eq_empty] at hP
    have hcov : ∀ a ∈ A, a - x ∈ H ∨ a - x0 ∈ H := by
      intro a ha; by_contra hn; push Not at hn
      have : a ∈ P := mem_filter.2 ⟨ha, hn.2, hn.1⟩
      rw [hP] at this; exact notMem_empty _ this
    have hA1 : ∀ h ∈ H, h ≠ 0 → x + h ∈ A := by
      intro h hh h0
      have := hfull x (mem_insert_self _ _) hx0 h hh
      rcases mem_insert.1 this with e | e
      · exact absurd (by simpa using e) h0
      · exact e
    exact l411_special hcore hA3 hB3 h4 hH hxA hA1
      (fun h => hx0 (by have := H.neg_mem h; rwa [neg_sub] at this)) hcov

end BridgePlan.Cited.G41
