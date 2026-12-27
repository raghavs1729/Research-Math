import P.Bridge.Cited.G41L410b
import P.Bridge.Cited.G41Near

/-!
# Lemma 4.10 of the source, part 3: the second case gives (16)

`l410_case2`: with `A = P ∪ A₁ ∪ A₂`, the bound (30), and `y₁, y₂` in different `B`-cosets with
`a₁ + y₁`, `a₁ + y₂ ≡ a₂ + y₁` in partial cosets of `A + B`, the counting forces `|A₁| = |B_{y₁}| = 1`,
`|A₂| = |B_{y₂}| = |H| − 1`, and the two holes give (16); `A`, `B` are then near-structured.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio
open scoped Classical

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem cos_congr {H : AddSubgroup G} {c c' : G} (X : Finset G) (h : c' - c ∈ H) :
    cos H c X = cos H c' X := by
  ext x; simp only [mem_cos]; constructor
  · rintro ⟨hx, h'⟩; refine ⟨hx, ?_⟩
    have := H.sub_mem h' h; rwa [show x - c - (c' - c) = x - c' by abel] at this
  · rintro ⟨hx, h'⟩; refine ⟨hx, ?_⟩
    have := H.add_mem h' h; rwa [show x - c' + (c' - c) = x - c by abel] at this

theorem nonzero_of_ne_bot {H : AddSubgroup G} (hH : H ≠ ⊥) : ∃ h ∈ H, h ≠ 0 := by
  by_contra hn; push Not at hn; exact hH (eq_bot_iff.2 fun h hh => hn h hh)

theorem two_le_fs {H : AddSubgroup G} (hH : H ≠ ⊥) : 2 ≤ (fs H).card := by
  obtain ⟨h, hh, h0⟩ := nonzero_of_ne_bot hH
  exact one_lt_card.2 ⟨0, mem_fs.2 H.zero_mem, h, mem_fs.2 hh, fun e => h0 e.symm⟩

/-- Filling two partial cosets with at most two holes in all contradicts `DP3`. -/
theorem fill_two {S Q : Finset G} {H : AddSubgroup G} {c c' : G} (hH : H ≠ ⊥) (hQS : Q ⊆ S)
    (hQp : ∀ z ∈ Q, ∀ h ∈ H, z + h ∈ Q)
    (hno : ∀ s ∈ S, s ∈ Q ∨ s ∈ cos H c S ∨ s ∈ cos H c' S)
    (hcard : 2 * (fs H).card ≤ (cos H c S).card + (cos H c' S).card + 2) (hdp : DP3 S)
    (hS : S.Nonempty) : False := by
  obtain ⟨h, hh, h0⟩ := nonzero_of_ne_bot hH
  set T := S ∪ (c +ᵥ fs H) ∪ (c' +ᵥ fs H)
  have hTS : T \ S ⊆ (c +ᵥ fs H) \ cos H c S ∪ ((c' +ᵥ fs H) \ cos H c' S) := by
    intro z hz
    obtain ⟨hzT, hzS⟩ := mem_sdiff.1 hz
    rcases mem_union.1 hzT with hz' | hz'
    · rcases mem_union.1 hz' with hz' | hz'
      · exact absurd hz' hzS
      · exact mem_union_left _ (mem_sdiff.2 ⟨hz', fun hm => hzS (mem_cos.1 hm).1⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨hz', fun hm => hzS (mem_cos.1 hm).1⟩)
  have e1 : ((c +ᵥ fs H) \ cos H c S).card + (cos H c S).card = (fs H).card := card_coset_sdiff
  have e2 : ((c' +ᵥ fs H) \ cos H c' S).card + (cos H c' S).card = (fs H).card := card_coset_sdiff
  have hc2 : (T \ S).card ≤ 2 := by
    have := card_le_card hTS
    have := card_union_le ((c +ᵥ fs H) \ cos H c S) ((c' +ᵥ fs H) \ cos H c' S)
    omega
  refine not_dp3 (T := T) (subset_union_left.trans subset_union_left) hc2 h0 ?_ hdp hS
  intro t ht
  have hcos : ∀ {c t : G}, t ∈ c +ᵥ fs H → t + h ∈ c +ᵥ fs H := by
    intro c t ht'; rw [mem_coset] at ht' ⊢
    rw [show t + h - c = (t - c) + h by abel]; exact H.add_mem ht' hh
  rcases mem_union.1 ht with ht | ht
  · rcases mem_union.1 ht with ht | ht
    · rcases hno t ht with h' | h' | h'
      · exact mem_union_left _ (mem_union_left _ (hQS (hQp t h' h hh)))
      · exact mem_union_left _ (mem_union_right _ (hcos (mem_coset.2 (mem_cos.1 h').2)))
      · exact mem_union_right _ (hcos (mem_coset.2 (mem_cos.1 h').2))
    · exact mem_union_left _ (mem_union_right _ (hcos ht))
  · exact mem_union_right _ (hcos ht)

/-- A partial coset part of size `|H| − 1` plus its hole is the coset. -/
theorem fill_cos {H : AddSubgroup G} {c : G} {X : Finset G} (hX : (cos H c X).card + 1 = (fs H).card) :
    ∃ α, α - c ∈ H ∧ α ∉ X ∧ ∀ z, z - c ∈ H → z ∈ insert α X := by
  have hsub : cos H c X ⊆ c +ᵥ fs H := fun z hz => mem_coset.2 (mem_cos.1 hz).2
  obtain ⟨α, hα, hαn⟩ : ∃ α ∈ c +ᵥ fs H, α ∉ cos H c X := by
    by_contra hn; push Not at hn
    have := card_le_card (show c +ᵥ fs H ⊆ cos H c X from hn); rw [card_coset] at this; omega
  have hαX : α ∉ X := fun h => hαn (mem_cos.2 ⟨h, mem_coset.1 hα⟩)
  refine ⟨α, mem_coset.1 hα, hαX, fun z hz => ?_⟩
  have heq : insert α (cos H c X) = c +ᵥ fs H := eq_of_subset_of_card_le (insert_subset hα hsub)
    (by rw [card_insert_of_notMem hαn, card_coset]; omega)
  have : z ∈ insert α (cos H c X) := by rw [heq]; exact mem_coset.2 hz
  rcases mem_insert.1 this with h | h
  · exact mem_insert.2 (Or.inl h)
  · exact mem_insert_of_mem (mem_cos.1 h).1

section Case2

variable {A B P : Finset G} {H : AddSubgroup G} {a1 a2 : G}

set_option maxHeartbeats 3200000 in
/-- **Case 2** of the proof of Lemma 4.10: (16), `NS A`, `NS B`. -/
theorem l410_case2 (hc : (A + B).card = A.card + B.card) (hap : Ape (A + B)) (hdp : DP3 (A + B))
    (hH : H ≠ ⊥) (hP : ∀ x ∈ P, ∀ h ∈ H, x + h ∈ P) (hPA : P ⊆ A)
    (hA : ∀ x ∈ A, x ∉ P → x - a1 ∈ H ∨ x - a2 ∈ H)
    (hd1 : ∀ x ∈ P, x - a1 ∉ H) (hd2 : ∀ x ∈ P, x - a2 ∉ H) (ha12 : a2 - a1 ∉ H)
    (ha1 : a1 ∈ A) (ha2 : a2 ∈ A)
    (h30 : P.card + (B + fs H).card ≤ (P + B).card + (fs H).card)
    {y1 y2 : G} (hy1 : y1 ∈ B) (hy2 : y2 ∈ B) (hyy : y2 - y1 ∉ H)
    (hp1 : ∃ h ∈ H, a1 + y1 + h ∉ A + B) (hp2 : ∃ h ∈ H, a1 + y2 + h ∉ A + B)
    (hcc : a2 + y1 - (a1 + y2) ∈ H) : E16 A B ∧ NS A ∧ NS B ∧ NS (A + B)ᶜ := by
  set S := A + B with hSdef
  set Q := P + B
  set A1 := cos H a1 A; set A2 := cos H a2 A; set B1 := cos H y1 B; set B2 := cos H y2 B
  set C1 := cos H (a1 + y1) S; set C2 := cos H (a1 + y2) S
  have hQS : Q ⊆ S := add_subset_add_right hPA
  have hQp : ∀ z ∈ Q, ∀ h ∈ H, z + h ∈ Q := per_add hP
  have d1 := disj_par hQS hQp hp1
  have d2 := disj_par hQS hQp hp2
  have d3 : Disjoint C1 C2 := disj_cos (by rwa [show a1 + y2 - (a1 + y1) = y2 - y1 by abel])
  have s1 : A1 + B1 ⊆ C1 := add_cos_sub (subset_refl S)
  have s2 : A1 + B2 ⊆ C2 := add_cos_sub (subset_refl S)
  have s3 : A2 + B1 ⊆ C2 := by
    rw [show C2 = cos H (a2 + y1) S from cos_congr S hcc]
    exact add_cos_sub (subset_refl S)
  have hA1n : A1.Nonempty := cos_nonempty ha1
  have hA2n : A2.Nonempty := cos_nonempty ha2
  have hB1n : B1.Nonempty := cos_nonempty hy1
  have hB2n : B2.Nonempty := cos_nonempty hy2
  have l1 : B1.card ≤ (A1 + B1).card := card_le_card_add_left hA1n
  have l2 : A1.card ≤ (A1 + B1).card := card_le_card_add_right hB1n
  have l3 : A2.card ≤ (A2 + B1).card := card_le_card_add_right hB1n
  have l4 : B2.card ≤ (A1 + B2).card := card_le_card_add_left hA1n
  have c1 : (A1 + B1).card ≤ C1.card := card_le_card s1
  have c2 : (A1 + B2).card ≤ C2.card := card_le_card s2
  have c3 : (A2 + B1).card ≤ C2.card := card_le_card s3
  -- pigeonhole bounds
  have pg1 : A1.card + B2.card ≤ (fs H).card := by
    by_contra hlt; push Not at hlt
    obtain ⟨h, hh, hn⟩ := hp2
    obtain ⟨u, hu, v, hv, e⟩ := pigeon (X := A1) (Y := B2) (a := a1) (b := y2) (z := a1 + y2 + h)
      (fun u hu => (mem_cos.1 hu).2) (fun v hv => (mem_cos.1 hv).2) (by simpa using hh) hlt
    exact hn (e ▸ add_mem_add (mem_cos.1 hu).1 (mem_cos.1 hv).1)
  have pg2 : A2.card + B1.card ≤ (fs H).card := by
    by_contra hlt; push Not at hlt
    obtain ⟨h, hh, hn⟩ := hp2
    obtain ⟨u, hu, v, hv, e⟩ := pigeon (X := A2) (Y := B1) (a := a2) (b := y1) (z := a1 + y2 + h)
      (fun u hu => (mem_cos.1 hu).2) (fun v hv => (mem_cos.1 hv).2) (by
        have := H.sub_mem hh hcc; rwa [show h - (a2 + y1 - (a1 + y2)) = a1 + y2 + h - (a2 + y1) by abel]
          at this) hlt
    exact hn (e ▸ add_mem_add (mem_cos.1 hu).1 (mem_cos.1 hv).1)
  have cnt : Q.card + C1.card + C2.card + 0 ≤ S.card :=
    card_three hQS cos_subset cos_subset d1 d2 d3 0 (Or.inl rfl)
  have cb : (B.filter (fun x => x - y1 ∉ H ∧ x - y2 ∉ H)).card + 2 * (fs H).card + 0 ≤
      (B + fs H).card := card_two_cos hy1 hy2 hyy 0 (Or.inl rfl)
  have sp : B.card = (B.filter (fun x => x - y1 ∉ H ∧ x - y2 ∉ H)).card + B1.card + B2.card :=
    card_split_two B hyy
  have cA : A.card = P.card + A1.card + A2.card := card_A hPA hA hd1 hd2 ha12
  have hnoS : ∀ s ∈ S, s ∈ Q ∨ s ∈ C1 ∨ s ∈ C2 := by
    intro s hs; by_contra hn; push Not at hn
    have : Q.card + C1.card + C2.card + 1 ≤ S.card := card_three hQS cos_subset cos_subset d1 d2 d3 1
      (Or.inr ⟨rfl, s, hs, hn.1, hn.2.1, hn.2.2⟩)
    omega
  have hnoB : ∀ b ∈ B, b - y1 ∉ H → b - y2 ∉ H → ∀ h ∈ H, b + h ∈ B := by
    intro b hb h1 h2 h hh; by_contra hn
    have : (B.filter (fun x => x - y1 ∉ H ∧ x - y2 ∉ H)).card + 2 * (fs H).card + 1 ≤
      (B + fs H).card := card_two_cos hy1 hy2 hyy 1 (Or.inr ⟨rfl, b, hb, h1, h2, h, hh, hn⟩)
    omega
  have hSn : S.Nonempty := ⟨a1 + y1, add_mem_add ha1 hy1⟩
  -- `|A₁| = 1`
  have hA1one : A1.card = 1 := by
    by_contra hne
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < A1.card by
      have := card_pos.2 hA1n; omega)
    have ek : u +ᵥ B1 = A1 + B1 := eq_of_subset_of_card_le
      (fun z hz => by obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.1 hz; exact add_mem_add hu hb)
      (by rw [card_vadd_finset]; omega)
    have hB1k : ∀ b ∈ B1, b + (v - u) ∈ B1 := by
      intro b hb
      have : v + b ∈ u +ᵥ B1 := by rw [ek]; exact add_mem_add hv hb
      obtain ⟨b', hb', e⟩ := mem_vadd_finset.1 this
      rw [vadd_eq_add] at e
      rwa [show b + (v - u) = b' by rw [show b' = u + b' - u by abel, e]; abel]
    have eC1 : A1 + B1 = C1 := eq_of_subset_of_card_le s1 (by omega)
    have eC2 : A2 + B1 = C2 := eq_of_subset_of_card_le s3 (by omega)
    have hk0 : v - u ≠ 0 := fun h => huv (sub_eq_zero.1 h).symm
    have hkH : v - u ∈ H := by
      have := H.sub_mem (mem_cos.1 hv).2 (mem_cos.1 hu).2
      rwa [show v - a1 - (u - a1) = v - u by abel] at this
    apply hk0; apply hap
    rw [mem_addStab' hSn]; intro s hs
    rw [add_comm]
    rcases hnoS s hs with h' | h' | h'
    · exact hQS (hQp s h' _ hkH)
    · rw [← eC1, ← ek] at h'
      obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.1 h'
      have : u + (b + (v - u)) ∈ A1 + B1 := add_mem_add hu (hB1k b hb)
      rw [eC1] at this; rw [vadd_eq_add, add_assoc]; exact (mem_cos.1 this).1
    · rw [← eC2] at h'
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 h'
      have : a + (b + (v - u)) ∈ A2 + B1 := add_mem_add ha (hB1k b hb)
      rw [eC2] at this; rw [add_assoc]; exact (mem_cos.1 this).1
  have hB1one : B1.card = 1 := by omega
  have hA2c : A2.card + 1 = (fs H).card := by omega
  have hB2c : B2.card + 1 = (fs H).card := by omega
  have hC2c : C2.card + 1 = (fs H).card := by omega
  have hC1c : C1.card = 1 := by omega
  -- `|H| ≥ 3`
  have hH3 : 3 ≤ (fs H).card := by
    have := two_le_fs hH
    by_contra hlt
    exact fill_two hH hQS hQp hnoS (show 2 * (fs H).card ≤ C1.card + C2.card + 2 by omega) hdp hSn
  -- the coset `a₂ + y₂ + H` is full in `A + B`
  have hfull : ∀ z, z - (a2 + y2) ∈ H → z ∈ S := by
    intro z hz
    obtain ⟨u, hu, v, hv, e⟩ := pigeon (X := A2) (Y := B2) (a := a2) (b := y2) (z := z)
      (fun u hu => (mem_cos.1 hu).2) (fun v hv => (mem_cos.1 hv).2) hz (by omega)
    exact e ▸ add_mem_add (mem_cos.1 hu).1 (mem_cos.1 hv).1
  obtain ⟨α, hαc, hαA, hαfill⟩ := fill_cos (X := A) hA2c
  obtain ⟨β, hβc, hβB, hβfill⟩ := fill_cos (X := B) hB2c
  -- the new sum
  have hsubN : insert α A + insert β B ⊆ S ∪ ((a1 + y2) +ᵥ fs H) := by
    intro z hz
    obtain ⟨x, hx, w, hw, rfl⟩ := mem_add.1 hz
    have inS : x + w ∈ S → x + w ∈ S ∪ ((a1 + y2) +ᵥ fs H) := fun h => mem_union_left _ h
    have inC : x + w - (a1 + y2) ∈ H → x + w ∈ S ∪ ((a1 + y2) +ᵥ fs H) := fun h => mem_union_right _ (mem_coset.2 h)
    rcases mem_insert.1 hx with rfl | hx
    · rcases mem_insert.1 hw with rfl | hw
      · apply inS; apply hfull
        have := H.add_mem hαc hβc; rwa [show x - a2 + (w - y2) = x + w - (a2 + y2) by abel] at this
      · by_cases h1 : w - y1 ∈ H
        · apply inC
          have := H.add_mem (H.add_mem hαc h1) hcc
          rwa [show x - a2 + (w - y1) + (a2 + y1 - (a1 + y2)) = x + w - (a1 + y2) by abel] at this
        by_cases h2 : w - y2 ∈ H
        · apply inS; apply hfull
          have := H.add_mem hαc h2; rwa [show x - a2 + (w - y2) = x + w - (a2 + y2) by abel] at this
        · apply inS
          have := add_mem_add ha2 (hnoB w hw h1 h2 _ hαc)
          rwa [show a2 + (w + (x - a2)) = x + w by abel] at this
    · rcases mem_insert.1 hw with rfl | hw
      · by_cases hxP : x ∈ P
        · apply inS; apply hQS
          have := add_mem_add (hP x hxP _ hβc) hy2
          rwa [show x + (w - y2) + y2 = x + w by abel] at this
        rcases hA x hx hxP with h1 | h1
        · apply inC
          have := H.add_mem h1 hβc; rwa [show x - a1 + (w - y2) = x + w - (a1 + y2) by abel] at this
        · apply inS; apply hfull
          have := H.add_mem h1 hβc; rwa [show x - a2 + (w - y2) = x + w - (a2 + y2) by abel] at this
      · exact inS (add_mem_add hx hw)
  have hsupN : S ∪ ((a1 + y2) +ᵥ fs H) ⊆ insert α A + insert β B := by
    intro z hz
    rcases mem_union.1 hz with hz | hz
    · exact add_subset_add (subset_insert _ _) (subset_insert _ _) hz
    · have hz' := mem_coset.1 hz
      have := hβfill (z - a1) (by rwa [show z - a1 - y2 = z - (a1 + y2) by abel])
      exact mem_add.2 ⟨a1, mem_insert_of_mem ha1, z - a1, this, by abel⟩
  have eN : insert α A + insert β B = S ∪ ((a1 + y2) +ᵥ fs H) := Subset.antisymm hsubN hsupN
  have hcardN : (S ∪ ((a1 + y2) +ᵥ fs H)).card = S.card + 1 := by
    have e1 : (((a1 + y2) +ᵥ fs H) \ C2).card + C2.card = (fs H).card := card_coset_sdiff
    have e2 : S ∪ ((a1 + y2) +ᵥ fs H) = S ∪ (((a1 + y2) +ᵥ fs H) \ C2) := by
      ext z; simp only [mem_union, mem_sdiff]; constructor
      · rintro (h | h)
        · exact Or.inl h
        · by_cases hzS : z ∈ S
          · exact Or.inl hzS
          · exact Or.inr ⟨h, fun hm => hzS (mem_cos.1 hm).1⟩
      · rintro (h | ⟨h, -⟩)
        · exact Or.inl h
        · exact Or.inr h
    have hd : Disjoint S (((a1 + y2) +ᵥ fs H) \ C2) := by
      rw [disjoint_left]; intro z hz hz'
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hz'
      exact h2 (mem_cos.2 ⟨hz, mem_coset.1 h1⟩)
    rw [e2, card_union_of_disjoint hd]; omega
  have hz1 : a1 + y1 ∈ C1 := mem_cos.2 ⟨add_mem_add ha1 hy1, by simp⟩
  have hC1u : ∀ w ∈ S, w - (a1 + y1) ∈ H → w = a1 + y1 := by
    intro w hw hwc
    obtain ⟨z, hz⟩ := card_eq_one.1 hC1c
    have h1 : w ∈ C1 := mem_cos.2 ⟨hw, hwc⟩
    rw [hz] at h1 hz1; rw [mem_singleton] at h1 hz1; rw [h1, hz1]
  have hNSC : NS Sᶜ := by
    refine ⟨a1 + y1, Or.inl ⟨H, hH, a1 + y2, fun w hw hwc h hh => ?_, a1 + y1, mem_insert_self _ _, ?_⟩⟩
    · have hc1 : ∀ w', w' - (a1 + y1) ∈ H → w' ∈ insert (a1 + y1) Sᶜ := by
        intro w' hw'
        by_cases hwS : w' ∈ S
        · exact mem_insert.2 (Or.inl (hC1u w' hwS hw'))
        · exact mem_insert_of_mem (mem_compl.2 hwS)
      rcases mem_insert.1 hw with rfl | hw
      · exact hc1 _ (by simpa using hh)
      by_cases hw1 : w - (a1 + y1) ∈ H
      · exact hc1 _ (by
          have := H.add_mem hw1 hh; rwa [show w - (a1 + y1) + h = w + h - (a1 + y1) by abel] at this)
      apply mem_insert_of_mem; rw [mem_compl]; intro hwh
      have hwS := mem_compl.1 hw
      rcases hnoS _ hwh with h' | h' | h'
      · apply hwS; have := hQp _ h' (-h) (H.neg_mem hh); rw [add_neg_cancel_right] at this
        exact hQS this
      · apply hw1; have := H.sub_mem (mem_cos.1 h').2 hh
        rwa [show w + h - (a1 + y1) - h = w - (a1 + y1) by abel] at this
      · apply hwc; have := H.sub_mem (mem_cos.1 h').2 hh
        rwa [show w + h - (a1 + y2) - h = w - (a1 + y2) by abel] at this
    · rwa [show a1 + y1 - (a1 + y2) = -(y2 - y1) by abel, neg_mem_iff]
  refine ⟨⟨α, β, ?_⟩, ⟨α, Or.inl ⟨H, hH, a1, ?_, α, mem_insert_self _ _, ?_⟩⟩,
    ⟨β, Or.inl ⟨H, hH, y1, ?_, β, mem_insert_self _ _, ?_⟩⟩, hNSC⟩
  · rw [eN, hcardN, card_insert_of_notMem hαA, card_insert_of_notMem hβB]; omega
  · intro x hx hxa h hh
    rcases mem_insert.1 hx with rfl | hx
    · exact hαfill (x + h) (by
        have := H.add_mem hαc hh; rwa [show x - a2 + h = x + h - a2 by abel] at this)
    by_cases hxP : x ∈ P
    · exact mem_insert_of_mem (hPA (hP x hxP h hh))
    · have h2 := (hA x hx hxP).resolve_left hxa
      exact hαfill (x + h) (by
        have := H.add_mem h2 hh; rwa [show x - a2 + h = x + h - a2 by abel] at this)
  · intro h; apply ha12
    have := H.sub_mem hαc h; rwa [show α - a2 - (α - a1) = a1 - a2 by abel, ← neg_sub, neg_mem_iff]
      at this
  · intro x hx hxy h hh
    rcases mem_insert.1 hx with rfl | hx
    · exact hβfill (x + h) (by
        have := H.add_mem hβc hh; rwa [show x - y2 + h = x + h - y2 by abel] at this)
    by_cases h2 : x - y2 ∈ H
    · exact hβfill (x + h) (by
        have := H.add_mem h2 hh; rwa [show x - y2 + h = x + h - y2 by abel] at this)
    · exact mem_insert_of_mem (hnoB x hx hxy h2 h hh)
  · intro h; apply hyy
    have := H.sub_mem hβc h; rwa [show β - y2 - (β - y1) = y1 - y2 by abel, ← neg_sub, neg_mem_iff]
      at this

end Case2

end BridgePlan.Cited.G41
