import P.Bridge.Cited.G41L410a

/-!
# Lemma 4.10 of the source, part 2: the first case is impossible

`l410_case1`: with `A = P ∪ A₁ ∪ A₂` (`P` periodic, `Aᵢ = A ∩ (aᵢ + H)`), the bound (30) and two pairs
`(a₁, y)`, `(a₂, y')` of different `B`-cosets with sums in different partial cosets of `A + B`, the
counting forces equality, and then `d⊆(A + B, P) ≤ 2` or `A + B` periodic.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio
open scoped Classical

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A superset with at most two new points and a nonzero period contradicts `DP3`. -/
theorem not_dp3 {S T : Finset G} (hST : S ⊆ T) (hcard : (T \ S).card ≤ 2) {k : G} (hk : k ≠ 0)
    (hper : ∀ t ∈ T, t + k ∈ T) (hdp : DP3 S) (hS : S.Nonempty) : False := by
  have hT : T.Nonempty := hS.mono hST
  exact hk (hdp T hST hcard k ((mem_addStab' hT).2 fun t ht => by rw [add_comm]; exact hper t ht))

/-- Kneser with equality inside a coset. -/
theorem tight_stab {X Y : Finset G} {H : AddSubgroup G} {c : G} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hc : ∀ t ∈ X + Y, t - c ∈ H) (hnf : ∃ t ∈ X + Y, ∃ k ∈ H, t + k ∉ X + Y)
    (ht : 2 * X.card + 2 * Y.card ≥ 2 * (X + Y).card + (fs H).card) :
    2 * (X + Y).addStab.card = (fs H).card ∧ X + (X + Y).addStab = X ∧
      Y + (X + Y).addStab = Y ∧ (X + Y).addStab ⊆ fs H ∧ (X + Y).addStab.card ≤ X.card ∧
      (X + Y).addStab.card ≤ Y.card := by
  have hT : (X + Y).Nonempty := hX.add hY
  have h1 := stab_half hT hc hnf
  have h2 := add_kneser X Y
  have h3 := card_le_card (subset_add_addStab (X := X) hT)
  have h4 := card_le_card (subset_add_addStab (X := Y) hT)
  have eX : X + (X + Y).addStab = X :=
    (eq_of_subset_of_card_le (subset_add_addStab (X := X) hT) (by omega)).symm
  have eY : Y + (X + Y).addStab = Y :=
    (eq_of_subset_of_card_le (subset_add_addStab (X := Y) hT) (by omega)).symm
  have hsub : (X + Y).addStab ⊆ fs H := fun g hg => mem_fs.2 (stab_le_coset hT hc g hg)
  have hle : ∀ {Z : Finset G}, Z.Nonempty → Z + (X + Y).addStab = Z → (X + Y).addStab.card ≤ Z.card := by
    intro Z hZ e
    obtain ⟨z, hz⟩ := hZ
    have : z +ᵥ (X + Y).addStab ⊆ Z := by
      intro w hw; obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.1 hw
      rw [← e]; exact add_mem_add hz hg
    have := card_le_card this; rwa [card_vadd_finset] at this
  exact ⟨by omega, eX, eY, hsub, hle hX eX, hle hY eY⟩

/-- Periodicity of `A` under a common period of `P`, `A₁`, `A₂`. -/
theorem per_A {A P : Finset G} {H : AddSubgroup G} {a1 a2 k : G} (hk : k ∈ H)
    (hP : ∀ x ∈ P, ∀ h ∈ H, x + h ∈ P) (hPA : P ⊆ A)
    (hA : ∀ x ∈ A, x ∉ P → x - a1 ∈ H ∨ x - a2 ∈ H)
    (h1 : ∀ x ∈ cos H a1 A, x + k ∈ cos H a1 A) (h2 : ∀ x ∈ cos H a2 A, x + k ∈ cos H a2 A) :
    ∀ x ∈ A, x + k ∈ A := by
  intro x hx
  by_cases hxP : x ∈ P
  · exact hPA (hP x hxP k hk)
  rcases hA x hx hxP with h | h
  · exact (mem_cos.1 (h1 x (mem_cos.2 ⟨hx, h⟩))).1
  · exact (mem_cos.1 (h2 x (mem_cos.2 ⟨hx, h⟩))).1

theorem card_A {A P : Finset G} {H : AddSubgroup G} {a1 a2 : G} (hPA : P ⊆ A)
    (hA : ∀ x ∈ A, x ∉ P → x - a1 ∈ H ∨ x - a2 ∈ H)
    (hd1 : ∀ x ∈ P, x - a1 ∉ H) (hd2 : ∀ x ∈ P, x - a2 ∉ H) (ha12 : a2 - a1 ∉ H) :
    A.card = P.card + (cos H a1 A).card + (cos H a2 A).card := by
  have e : A = P ∪ cos H a1 A ∪ cos H a2 A := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxP : x ∈ P
      · simp [hxP]
      rcases hA x hx hxP with h | h
      · exact mem_union_left _ (mem_union_right _ (mem_cos.2 ⟨hx, h⟩))
      · exact mem_union_right _ (mem_cos.2 ⟨hx, h⟩)
    · exact union_subset (union_subset hPA cos_subset) cos_subset
  have d1 : Disjoint P (cos H a1 A) := by
    rw [disjoint_left]; intro x hx hx'; exact hd1 x hx (mem_cos.1 hx').2
  have d2 : Disjoint (P ∪ cos H a1 A) (cos H a2 A) := by
    rw [disjoint_union_left]; refine ⟨?_, disj_cos ha12⟩
    rw [disjoint_left]; intro x hx hx'; exact hd2 x hx (mem_cos.1 hx').2
  conv_lhs => rw [e]
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1]

/-- Holes of a coset beyond a part: `|(c + H) ∖ C| = |H| − |C|`. -/
theorem card_coset_sdiff {H : AddSubgroup G} {c : G} {S : Finset G} :
    ((c +ᵥ fs H) \ cos H c S).card + (cos H c S).card = (fs H).card := by
  have : cos H c S ⊆ c +ᵥ fs H := fun z hz => mem_coset.2 (mem_cos.1 hz).2
  rw [card_sdiff_of_subset this, card_coset]; have := card_le_card this; rw [card_coset] at this; omega

section Case1

variable {A B P : Finset G} {H : AddSubgroup G} {a1 a2 : G}

set_option maxHeartbeats 1600000 in
/-- **Case 1** of the proof of Lemma 4.10 is impossible. -/
theorem l410_case1 (hc : (A + B).card = A.card + B.card) (hap : Ape (A + B)) (hdp : DP3 (A + B))
    (hH : H ≠ ⊥) (hP : ∀ x ∈ P, ∀ h ∈ H, x + h ∈ P) (hPA : P ⊆ A)
    (hA : ∀ x ∈ A, x ∉ P → x - a1 ∈ H ∨ x - a2 ∈ H)
    (hd1 : ∀ x ∈ P, x - a1 ∉ H) (hd2 : ∀ x ∈ P, x - a2 ∉ H) (ha12 : a2 - a1 ∉ H)
    (ha1 : a1 ∈ A) (ha2 : a2 ∈ A)
    (h30 : P.card + (B + fs H).card ≤ (P + B).card + (fs H).card)
    {y y' : G} (hy : y ∈ B) (hy' : y' ∈ B) (hyy : y' - y ∉ H)
    (hp1 : ∃ h ∈ H, a1 + y + h ∉ A + B) (hp2 : ∃ h ∈ H, a2 + y' + h ∉ A + B)
    (hcc : a2 + y' - (a1 + y) ∉ H) : False := by
  set S := A + B with hSdef
  set Q := P + B
  set A1 := cos H a1 A; set A2 := cos H a2 A; set By := cos H y B; set By' := cos H y' B
  set C := cos H (a1 + y) S; set C' := cos H (a2 + y') S
  have hQS : Q ⊆ S := add_subset_add_right hPA
  have hQp : ∀ z ∈ Q, ∀ h ∈ H, z + h ∈ Q := per_add hP
  have d1 := disj_par hQS hQp hp1
  have d2 := disj_par hQS hQp hp2
  have d3 : Disjoint C C' := disj_cos hcc
  have k1 : 2 * A1.card + 2 * By.card ≤ 2 * (A1 + By).card + (fs H).card :=
    kn_cos (H := H) ha1 hy (subset_refl S) hp1
  have k2 : 2 * A2.card + 2 * By'.card ≤ 2 * (A2 + By').card + (fs H).card :=
    kn_cos (H := H) ha2 hy' (subset_refl S) hp2
  have s1 : A1 + By ⊆ C := add_cos_sub (subset_refl S)
  have s2 : A2 + By' ⊆ C' := add_cos_sub (subset_refl S)
  have c1 : (A1 + By).card ≤ C.card := card_le_card s1
  have c2 : (A2 + By').card ≤ C'.card := card_le_card s2
  have cnt : Q.card + C.card + C'.card + 0 ≤ S.card :=
    card_three hQS cos_subset cos_subset d1 d2 d3 0 (Or.inl rfl)
  have cb : (B.filter (fun x => x - y ∉ H ∧ x - y' ∉ H)).card + 2 * (fs H).card + 0 ≤
      (B + fs H).card := card_two_cos hy hy' hyy 0 (Or.inl rfl)
  have sp : B.card = (B.filter (fun x => x - y ∉ H ∧ x - y' ∉ H)).card + By.card + By'.card :=
    card_split_two B hyy
  have cA : A.card = P.card + A1.card + A2.card := card_A hPA hA hd1 hd2 ha12
  -- equality everywhere
  have hnoext : ∀ s ∈ S, s ∈ Q ∨ s ∈ C ∨ s ∈ C' := by
    intro s hs; by_contra hn; push Not at hn
    have : Q.card + C.card + C'.card + 1 ≤ S.card := card_three hQS cos_subset cos_subset d1 d2 d3 1
      (Or.inr ⟨rfl, s, hs, hn.1, hn.2.1, hn.2.2⟩)
    omega
  have eC : A1 + By = C := eq_of_subset_of_card_le s1 (by omega)
  have eC' : A2 + By' = C' := eq_of_subset_of_card_le s2 (by omega)
  have hA1n : A1.Nonempty := cos_nonempty ha1
  have hA2n : A2.Nonempty := cos_nonempty ha2
  have hByn : By.Nonempty := cos_nonempty hy
  have hBy'n : By'.Nonempty := cos_nonempty hy'
  have hcos1 : ∀ t ∈ A1 + By, t - (a1 + y) ∈ H := fun t ht => (mem_cos.1 (s1 ht)).2
  have hcos2 : ∀ t ∈ A2 + By', t - (a2 + y') ∈ H := fun t ht => (mem_cos.1 (s2 ht)).2
  have hnf1 : ∃ t ∈ A1 + By, ∃ k ∈ H, t + k ∉ A1 + By := by
    obtain ⟨h, hh, hn⟩ := hp1
    exact ⟨a1 + y, add_mem_add (mem_cos.2 ⟨ha1, by simp⟩) (mem_cos.2 ⟨hy, by simp⟩), h, hh,
      fun hm => hn (mem_cos.1 (s1 hm)).1⟩
  have hnf2 : ∃ t ∈ A2 + By', ∃ k ∈ H, t + k ∉ A2 + By' := by
    obtain ⟨h, hh, hn⟩ := hp2
    exact ⟨a2 + y', add_mem_add (mem_cos.2 ⟨ha2, by simp⟩) (mem_cos.2 ⟨hy', by simp⟩), h, hh,
      fun hm => hn (mem_cos.1 (s2 hm)).1⟩
  obtain ⟨t1, eA1, eBy, sub1, le1, le1'⟩ := tight_stab hA1n hByn hcos1 hnf1 (by omega)
  obtain ⟨t2, eA2, eBy', sub2, le2, le2'⟩ := tight_stab hA2n hBy'n hcos2 hnf2 (by omega)
  set K1 := (A1 + By).addStab; set K2 := (A2 + By').addStab
  have hSn : S.Nonempty := ⟨a1 + y, add_mem_add ha1 hy⟩
  have hK1n : (A1 + By).Nonempty := hA1n.add hByn
  have hK2n : (A2 + By').Nonempty := hA2n.add hBy'n
  -- the two partial cosets are large
  have hCbig : (fs H).card ≤ 2 * C.card := by omega
  have hC'big : (fs H).card ≤ 2 * C'.card := by omega
  have hHpos : 2 ≤ (fs H).card := by
    obtain ⟨h, hh, h0⟩ : ∃ h ∈ H, h ≠ 0 := by
      by_contra hn; push Not at hn; exact hH (eq_bot_iff.2 fun h hh => hn h hh)
    exact one_lt_card.2 ⟨0, mem_fs.2 H.zero_mem, h, mem_fs.2 hh, fun e => h0 e.symm⟩
  rcases Nat.lt_or_ge K1.card 2 with hK1 | hK1
  · -- `|H| = 2`: fill both partial cosets
    have hH2 : (fs H).card = 2 := by omega
    obtain ⟨h, hh, h0⟩ : ∃ h ∈ H, h ≠ 0 := by
      by_contra hn; push Not at hn; exact hH (eq_bot_iff.2 fun h hh => hn h hh)
    set T := S ∪ ((a1 + y) +ᵥ fs H) ∪ ((a2 + y') +ᵥ fs H)
    have hTS : T \ S ⊆ ((a1 + y) +ᵥ fs H) \ C ∪ (((a2 + y') +ᵥ fs H) \ C') := by
      intro z hz
      obtain ⟨hzT, hzS⟩ := mem_sdiff.1 hz
      rcases mem_union.1 hzT with hz' | hz'
      · rcases mem_union.1 hz' with hz' | hz'
        · exact absurd hz' hzS
        · exact mem_union_left _ (mem_sdiff.2 ⟨hz', fun hm => hzS (mem_cos.1 hm).1⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨hz', fun hm => hzS (mem_cos.1 hm).1⟩)
    have e1 : (((a1 + y) +ᵥ fs H) \ C).card + C.card = (fs H).card := card_coset_sdiff
    have e2 : (((a2 + y') +ᵥ fs H) \ C').card + C'.card = (fs H).card := card_coset_sdiff
    have hcard : (T \ S).card ≤ 2 := by
      have := card_le_card hTS
      have := card_union_le (((a1 + y) +ᵥ fs H) \ C) (((a2 + y') +ᵥ fs H) \ C')
      omega
    refine not_dp3 (T := T) (subset_union_left.trans subset_union_left) hcard h0 ?_ hdp hSn
    intro t ht
    have hcos : ∀ {c t : G}, t ∈ c +ᵥ fs H → t + h ∈ c +ᵥ fs H := by
      intro c t ht'; rw [mem_coset] at ht' ⊢
      rw [show t + h - c = (t - c) + h by abel]; exact H.add_mem ht' hh
    rcases mem_union.1 ht with ht | ht
    · rcases mem_union.1 ht with ht | ht
      · rcases hnoext t ht with h' | h' | h'
        · exact mem_union_left _ (mem_union_left _ (hQS (hQp t h' h hh)))
        · exact mem_union_left _ (mem_union_right _ (hcos (mem_coset.2 (mem_cos.1 h').2)))
        · exact mem_union_right _ (hcos (mem_coset.2 (mem_cos.1 h').2))
      · exact mem_union_left _ (mem_union_right _ (hcos ht))
    · exact mem_union_right _ (hcos ht)
  rcases Nat.lt_or_ge K1.card 3 with hK1' | hK1'
  · -- `|H| = 4`: close the second partial coset under `K₁`
    have hK12 : K1.card = 2 := by omega
    obtain ⟨k, hk, k0⟩ : ∃ k ∈ K1, k ≠ 0 := by
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < K1.card by omega)
      by_cases hu0 : u = 0
      · exact ⟨v, hv, fun h => huv (hu0.trans h.symm)⟩
      · exact ⟨u, hu, hu0⟩
    set T := S ∪ (C' + K1)
    have hsubc : C' + K1 ⊆ (a2 + y') +ᵥ fs H := by
      intro z hz; obtain ⟨u, hu, g, hg, rfl⟩ := mem_add.1 hz
      rw [mem_coset, show u + g - (a2 + y') = (u - (a2 + y')) + g by abel]
      exact H.add_mem (mem_cos.1 hu).2 (mem_fs.1 (sub1 hg))
    have hTS : T \ S ⊆ (C' + K1) \ C' := by
      intro z hz; obtain ⟨hzT, hzS⟩ := mem_sdiff.1 hz
      rcases mem_union.1 hzT with h' | h'
      · exact absurd h' hzS
      · exact mem_sdiff.2 ⟨h', fun hm => hzS (mem_cos.1 hm).1⟩
    have hcard : (T \ S).card ≤ 2 := by
      have := card_le_card hTS
      have hC'K : C' ⊆ C' + K1 := subset_add_addStab hK1n
      rw [card_sdiff_of_subset hC'K] at this
      have := card_le_card hsubc; rw [card_coset] at this
      omega
    refine not_dp3 (T := T) subset_union_left hcard k0 ?_ hdp hSn
    have hkH : k ∈ H := mem_fs.1 (sub1 hk)
    intro t ht
    rcases mem_union.1 ht with ht | ht
    · rcases hnoext t ht with h' | h' | h'
      · exact mem_union_left _ (hQS (hQp t h' k hkH))
      · rw [← eC] at h'
        have := (mem_addStab' hK1n).1 hk t h'
        rw [eC] at this
        exact mem_union_left _ (by rw [add_comm]; exact (mem_cos.1 this).1)
      · exact mem_union_right _ (mem_add.2 ⟨t, h', k, hk, rfl⟩)
    · obtain ⟨u, hu, g, hg, rfl⟩ := mem_add.1 ht
      exact mem_union_right _ (mem_add.2 ⟨u, hu, g + k, add_mem_addStab hK1n hg hk, by abel⟩)
  · -- `|H| ≥ 6`: `K₁ ∩ K₂ = 0` and `|K₁||K₂| ≤ |H|`
    by_cases hint : ∃ k ∈ K1, k ∈ K2 ∧ k ≠ 0
    · obtain ⟨k, hk1, hk2, k0⟩ := hint
      have hkH : k ∈ H := mem_fs.1 (sub1 hk1)
      have hAk := per_A hkH hP hPA hA
        (fun x hx => by
          have : x + k ∈ A1 + K1 := add_mem_add hx hk1
          rwa [eA1] at this)
        (fun x hx => by
          have : x + k ∈ A2 + K2 := add_mem_add hx hk2
          rwa [eA2] at this)
      apply k0; apply hap
      rw [mem_addStab' hSn]; intro s hs
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
      rw [show k + (a + b) = (a + k) + b by abel]; exact add_mem_add (hAk a ha) hb
    · push Not at hint
      have hinj : (K1 ×ˢ K2).card ≤ (fs H).card := by
        apply card_le_card_of_injOn (fun z => z.1 + z.2)
        · intro z hz
          obtain ⟨h1, h2⟩ := mem_product.1 hz
          exact mem_fs.2 (H.add_mem (mem_fs.1 (sub1 h1)) (mem_fs.1 (sub2 h2)))
        · intro z hz w hw e
          obtain ⟨hz1, hz2⟩ := mem_product.1 (mem_coe.1 hz)
          obtain ⟨hw1, hw2⟩ := mem_product.1 (mem_coe.1 hw)
          simp only at e
          have e1 : z.1 - w.1 = 0 := hint _ (sub_mem_addStab hK1n hz1 hw1)
            (by rw [show z.1 - w.1 = w.2 - z.2 by
                  calc z.1 - w.1 = (z.1 + z.2) - (w.1 + z.2) := by abel
                    _ = (w.1 + w.2) - (w.1 + z.2) := by rw [e]
                    _ = w.2 - z.2 := by abel]
                exact sub_mem_addStab hK2n hw2 hz2)
          have e2 : z.2 = w.2 := by
            have : z.1 = w.1 := sub_eq_zero.1 e1
            rw [this] at e; exact add_left_cancel e
          exact Prod.ext (sub_eq_zero.1 e1) e2
      rw [card_product] at hinj
      have : K1.card * K2.card ≥ K1.card * 3 := Nat.mul_le_mul_left _ (by omega)
      omega

end Case1

end BridgePlan.Cited.G41
