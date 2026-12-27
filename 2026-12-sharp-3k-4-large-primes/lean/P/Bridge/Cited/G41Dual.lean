import P.Bridge.Cited.G41Basic

/-!
# Grynkiewicz's Theorem 4.1: duality, generation, near-structure

* negation and translation invariance of the notions of `G41Basic`;
* `dual_pair` (Proposition 2.4, second part): for a non-extendible pair with `|A + B| = |A| + |B|` and
  aperiodic sum, the pair `(−A, (A + B)ᶜ)` has the same properties, with sum `Bᶜ`;
* `lem45` (Lemma 4.5), `gen_of` (Lemma 4.7 in the form used), `notqp_of` (Lemma 4.8, first part);
* `NS X` ("near-structured"): one point added to `X` gives a quasi-periodic set or an arithmetic
  progression with a generating difference (the image of an interval under an isomorphism with `ℤ/N`);
* `DP3 S`: adding at most two points never makes `S` periodic (`d⊆(S, P) ≥ 3`);
* `ns_of_e16` (step T3 of the plan): if (16) holds for a non-extendible pair with `A` generating and not
  quasi-periodic and `DP3 (A + B)`, then `NS A`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ### Arithmetic progressions with a generating difference, near-structure, `d⊆(S, P) ≥ 3` -/

/-- `Y` is an arithmetic progression with a generating difference. -/
def IsAP (Y : Finset G) : Prop :=
  ∃ (N : ℕ) (_ : NeZero N) (φ : G →+ ZMod N) (x : ZMod N), Function.Bijective φ ∧
    Y.image φ = I x Y.card

/-- Near-structured: one added point gives a quasi-periodic set or a progression. -/
def NS (X : Finset G) : Prop := ∃ x : G, QP (insert x X) ∨ IsAP (insert x X)

/-- `d⊆(S, P) ≥ 3`. -/
def DP3 (S : Finset G) : Prop := ∀ T : Finset G, S ⊆ T → (T \ S).card ≤ 2 → Ape T

/-! ### Negation and translation -/

theorem mem_neg' {X : Finset G} {x : G} : x ∈ -X ↔ -x ∈ X := by
  rw [mem_neg]; constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨-x, h, neg_neg x⟩

theorem card_neg' (X : Finset G) : (-X).card = X.card := card_neg X

theorem neg_insert' (x : G) (X : Finset G) : -(insert x X) = insert (-x) (-X) := by
  ext y; simp only [mem_neg', mem_insert]; constructor
  · rintro (h | h)
    · left; rw [← h, neg_neg]
    · right; exact h
  · rintro (h | h)
    · left; rw [h, neg_neg]
    · right; exact h

theorem neg_add' (X Y : Finset G) : -(X + Y) = -X + -Y := by
  ext z; simp only [mem_neg', mem_add]; constructor
  · rintro ⟨x, hx, y, hy, e⟩
    exact ⟨-x, by simpa using hx, -y, by simpa using hy, by rw [← neg_add, e, neg_neg]⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨-x, hx, -y, hy, by abel⟩

theorem qp_neg {X : Finset G} (h : QP X) : QP (-X) := by
  obtain ⟨H, hH, x0, hq, a, ha, hax⟩ := h
  refine ⟨H, hH, -x0, fun y hy hyx g hg => ?_, -a, by simpa using ha, ?_⟩
  · rw [mem_neg'] at hy ⊢
    have h1 : -y - x0 ∉ H := fun hc => hyx (by
      have := H.neg_mem hc; rwa [show -(-y - x0) = y - -x0 by abel] at this)
    have := hq _ hy h1 (-g) (H.neg_mem hg)
    rwa [show -y + -g = -(y + g) by abel] at this
  · intro hc; apply hax
    have := H.neg_mem hc; rwa [show -(-a - -x0) = a - x0 by abel] at this

theorem qp_neg_iff {X : Finset G} : QP (-X) ↔ QP X :=
  ⟨fun h => by have := qp_neg h; rwa [neg_neg] at this, qp_neg⟩

theorem isAP_neg {Y : Finset G} (h : IsAP Y) : IsAP (-Y) := by
  obtain ⟨N, i, φ, x, hφ, e⟩ := h
  refine ⟨N, i, -φ, x, ⟨fun a b hab => hφ.1 (by simpa using hab), fun z => ?_⟩, ?_⟩
  · obtain ⟨a, ha⟩ := hφ.2 (-z); exact ⟨a, by simp [ha]⟩
  · rw [card_neg', ← e]; ext z; simp only [mem_image, mem_neg', AddMonoidHom.neg_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨-y, hy, by simp⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨-y, by simpa using hy, by simp⟩

theorem ns_neg {X : Finset G} (h : NS X) : NS (-X) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨-x, ?_⟩
  rw [← neg_insert']
  rcases hx with hx | hx
  · exact Or.inl (qp_neg hx)
  · exact Or.inr (isAP_neg hx)

theorem ns_neg_iff {X : Finset G} : NS (-X) ↔ NS X :=
  ⟨fun h => by have := ns_neg h; rwa [neg_neg] at this, ns_neg⟩

theorem vadd_insert' (t x : G) (X : Finset G) : t +ᵥ insert x X = insert (t + x) (t +ᵥ X) := by
  rw [vadd_finset_insert]; rfl

theorem qp_vadd {X : Finset G} (t : G) (h : QP X) : QP (t +ᵥ X) := by
  obtain ⟨H, hH, x0, hq, a, ha, hax⟩ := h
  refine ⟨H, hH, t + x0, fun y hy hyx g hg => ?_, t + a, mem_vadd_finset.2 ⟨a, ha, rfl⟩, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_vadd_finset.1 hy
    have h1 : z - x0 ∉ H := fun hc => hyx (by
      rw [vadd_eq_add, show t + z - (t + x0) = z - x0 by abel]; exact hc)
    exact mem_vadd_finset.2 ⟨z + g, hq z hz h1 g hg, by rw [vadd_eq_add, vadd_eq_add]; abel⟩
  · rwa [show t + a - (t + x0) = a - x0 by abel]

theorem isAP_vadd {Y : Finset G} (t : G) (h : IsAP Y) : IsAP (t +ᵥ Y) := by
  obtain ⟨N, i, φ, x, hφ, e⟩ := h
  refine ⟨N, i, φ, φ t + x, hφ, ?_⟩
  rw [card_vadd_finset]
  ext z; simp only [mem_image, mem_vadd_finset, I, mem_range]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have : φ y ∈ Y.image φ := mem_image_of_mem φ hy
    rw [e] at this
    obtain ⟨j, hj, hjy⟩ := mem_image.1 this
    exact ⟨j, mem_range.1 hj, by rw [vadd_eq_add, map_add, ← hjy]; abel⟩
  · rintro ⟨j, hj, rfl⟩
    have : x + (j : ZMod N) ∈ Y.image φ := by rw [e]; exact mem_image.2 ⟨j, mem_range.2 hj, rfl⟩
    obtain ⟨y, hy, hyz⟩ := mem_image.1 this
    exact ⟨t + y, ⟨y, hy, rfl⟩, by rw [map_add, hyz]; abel⟩

theorem ns_vadd {X : Finset G} (t : G) (h : NS X) : NS (t +ᵥ X) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨t + x, ?_⟩
  rw [← vadd_insert']
  rcases hx with hx | hx
  · exact Or.inl (qp_vadd t hx)
  · exact Or.inr (isAP_vadd t hx)

theorem ns_vadd_iff {X : Finset G} (t : G) : NS (t +ᵥ X) ↔ NS X := by
  constructor
  · intro h; have := ns_vadd (-t) h; rwa [neg_vadd_vadd] at this
  · exact ns_vadd t

theorem clo_neg (X : Finset G) : clo (-X) = clo X := by
  apply le_antisymm
  · apply clo_le; intro a ha a' ha'
    rw [mem_neg'] at ha ha'
    have := sub_mem_clo ha' ha
    rwa [show -a - -a' = a' - a by abel] at this
  · apply clo_le; intro a ha a' ha'
    have := sub_mem_clo (show -a' ∈ -X by rw [mem_neg', neg_neg]; exact ha')
      (show -a ∈ -X by rw [mem_neg', neg_neg]; exact ha)
    rwa [show -a - -a' = a' - a by abel] at this

theorem clo_vadd (t : G) (X : Finset G) : clo (t +ᵥ X) = clo X := by
  apply le_antisymm
  · apply clo_le; intro a ha a' ha'
    obtain ⟨u, hu, rfl⟩ := mem_vadd_finset.1 ha
    obtain ⟨v, hv, rfl⟩ := mem_vadd_finset.1 ha'
    have := sub_mem_clo hu hv
    rwa [vadd_eq_add, vadd_eq_add, show t + v - (t + u) = v - u by abel]
  · apply clo_le; intro a ha a' ha'
    have := sub_mem_clo (mem_vadd_finset.2 ⟨a, ha, rfl⟩ : t + a ∈ t +ᵥ X)
      (mem_vadd_finset.2 ⟨a', ha', rfl⟩ : t + a' ∈ t +ᵥ X)
    rwa [show t + a' - (t + a) = a' - a by abel] at this

/-! ### Aperiodicity of complements -/

theorem stab_neg_of {T : Finset G} {g : G} (h : ∀ y ∈ T, g + y ∈ T) : ∀ y ∈ T, -g + y ∈ T := by
  have hsurj : T.image (g + ·) = T := eq_of_subset_of_card_le
    (fun z hz => by obtain ⟨y, hy, rfl⟩ := mem_image.1 hz; exact h y hy)
    (by rw [card_image_of_injective _ (add_right_injective g)])
  intro y hy
  rw [← hsurj] at hy
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
  rwa [show -g + (g + z) = z by abel]

theorem addStab_compl {S : Finset G} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) :
    Sᶜ.addStab = S.addStab := by
  ext g
  rw [mem_addStab' hS', mem_addStab' hS]
  constructor
  · intro h x hx
    by_contra hn
    have := stab_neg_of h (g + x) (mem_compl.2 hn)
    rw [show -g + (g + x) = x by abel] at this
    exact (mem_compl.1 this) hx
  · intro h x hx
    rw [mem_compl] at hx ⊢
    intro hgx
    have := stab_neg_of h (g + x) hgx
    rw [show -g + (g + x) = x by abel] at this
    exact hx this

theorem ape_compl {S : Finset G} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) (h : Ape S) : Ape Sᶜ := by
  intro g hg; rw [addStab_compl hS hS'] at hg; exact h g hg

theorem ape_neg {S : Finset G} (h : Ape S) : Ape (-S) := by
  intro g hg
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS] at hg; simp at hg
  have hS' : (-S).Nonempty := hS.neg
  rw [mem_addStab' hS'] at hg
  have : -g = 0 := h (-g) ((mem_addStab' hS).2 fun x hx => by
    have := hg (-x) (by rw [mem_neg', neg_neg]; exact hx)
    rw [mem_neg'] at this; rwa [show -(g + -x) = -g + x by abel] at this)
  simpa using this

/-- A summand of an aperiodic sum is aperiodic. -/
theorem ape_right {A B : Finset G} (hA : A.Nonempty) (h : Ape (A + B)) : Ape B := by
  intro g hg
  rcases B.eq_empty_or_nonempty with hB | hB
  · rw [hB] at hg; simp at hg
  apply h g
  rw [mem_addStab' (hA.add hB)]
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hz
  rw [show g + (a + b) = a + (g + b) by abel]
  exact add_mem_add ha ((mem_addStab' hB).1 hg b hb)

/-! ### The dual pair -/

section DualPair

variable {A B : Finset G}

theorem compl_card (S : Finset G) : Sᶜ.card = Fintype.card G - S.card := card_compl S

/-- **Proposition 2.4** (second part): the dual pair `(−A, (A + B)ᶜ)`. -/
theorem dual_pair (hc : (A + B).card = A.card + B.card) (hap : Ape (A + B))
    (hnA : NonExt A B) (hnB : NonExt B A) (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : (A + B)ᶜ.Nonempty) :
    -A + (A + B)ᶜ = Bᶜ ∧ (-A + (A + B)ᶜ).card = (-A).card + (A + B)ᶜ.card ∧
      Ape (-A + (A + B)ᶜ) ∧ NonExt (-A) (A + B)ᶜ ∧ NonExt (A + B)ᶜ (-A) ∧
      (-A + (A + B)ᶜ)ᶜ = B := by
  have e1 : -A + (A + B)ᶜ = Bᶜ := by
    have := dual hnB; rwa [add_comm B A] at this
  have hBc : Bᶜ.Nonempty := by rw [← e1]; exact hA.neg.add hC
  refine ⟨e1, ?_, ?_, ?_, ?_, by rw [e1, compl_compl]⟩
  · rw [e1, compl_card, compl_card, card_neg', hc]
    have := card_le_univ (A + B); omega
  · rw [e1]; exact ape_compl hB hBc (ape_right hA hap)
  · intro x hx
    rw [mem_neg'] at hx
    obtain ⟨b, hb, hxb⟩ := hnA _ hx
    refine ⟨-x + b, mem_compl.2 hxb, ?_⟩
    rw [e1, mem_compl, not_not, show x + (-x + b) = b by abel]; exact hb
  · intro y hy
    rw [mem_compl, not_not] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hy
    refine ⟨-a, by rw [mem_neg', neg_neg]; exact ha, ?_⟩
    rw [add_comm (A + B)ᶜ (-A), e1, mem_compl, not_not, show a + b + -a = b by abel]; exact hb

end DualPair

/-! ### Lemmas 4.5, 4.7, 4.8 -/

section Gen

variable {A B : Finset G}

theorem inCoset_of_notqp {H : AddSubgroup G} {X : Finset G} (hH : H ≠ ⊥) (hq : QStab H X)
    (hn : ¬ QP X) : ∃ w, ∀ x ∈ X, x - w ∈ H := by
  obtain ⟨w, hw⟩ := hq
  refine ⟨w, fun x hx => ?_⟩
  by_contra hxw
  exact hn ⟨H, hH, w, hw, x, hx, hxw⟩

/-- **Lemma 4.8** (first part): `A` generating and not quasi-periodic ⇒ `B` not quasi-periodic. -/
theorem notqp_of (hc : (A + B).card = A.card + B.card) (hap : Ape (A + B))
    (hnA : NonExt A B) (hnB : NonExt B A) (hgA : Gen A) (hqA : ¬ QP A) : ¬ QP B := by
  intro hqB
  obtain ⟨K, hK0, hKt, hKB, hKA⟩ := qp_reduce (A := B) (B := A) (by rw [add_comm]; omega)
    (by rwa [add_comm]) hnB hnA hqB
  obtain ⟨w, hw⟩ := inCoset_of_notqp hK0 hKA hqA
  apply hKt
  rw [eq_top_iff, ← hgA]
  apply clo_le; intro a ha a' ha'
  have := K.sub_mem (hw a' ha') (hw a ha)
  rwa [show a' - w - (a - w) = a' - a by abel] at this

set_option maxHeartbeats 800000 in
/-- **Lemma 4.5**: with `|A| ≥ 3`, `B` is full outside one coset of `⟨A − A⟩`. -/
theorem lem45 (hc : (A + B).card = A.card + B.card) (hap : Ape (A + B)) (hnB : NonExt B A)
    (hA3 : 3 ≤ A.card) : QStab (clo A) B := by
  classical
  set H := clo A with hHdef
  obtain ⟨a0, ha0⟩ : A.Nonempty := card_pos.1 (by omega)
  have hAH : ∀ a ∈ A, a - a0 ∈ H := fun a ha => sub_mem_clo ha0 ha
  have hBne : B.Nonempty := by
    rcases B.eq_empty_or_nonempty with h | h
    · rw [h, add_empty, card_empty] at hc; omega
    · exact h
  have hSne : (A + B).Nonempty := ⟨a0 + hBne.choose, add_mem_add ha0 hBne.choose_spec⟩
  -- partial cosets of `B`
  have hfull_or : ∀ b ∈ B, (∃ k ∈ H, b + k ∉ B) →
      ∃ t ∈ A + B.filter (fun y => y - b ∈ H), ∃ k ∈ H, t + k ∉ A + B.filter (fun y => y - b ∈ H) := by
    intro b hb ⟨k, hk, hbk⟩
    by_contra hall; push Not at hall
    obtain ⟨a, ha, hab⟩ := hnB _ hbk
    apply hab
    have hm : a0 + b ∈ A + B.filter (fun y => y - b ∈ H) := add_mem_add ha0 (mem_filter.2 ⟨hb, by simp⟩)
    have := hall _ hm ((a - a0) + k) (H.add_mem (hAH a ha) hk)
    rw [show a0 + b + ((a - a0) + k) = b + k + a by abel] at this
    rw [add_comm B A]
    obtain ⟨u, hu, v, hv, e⟩ := mem_add.1 this
    rw [← e]; exact add_mem_add hu (mem_filter.1 hv).1
  -- two distinct partial cosets are impossible
  have hone : ∀ b1 ∈ B, (∃ k ∈ H, b1 + k ∉ B) → ∀ b2 ∈ B, (∃ k ∈ H, b2 + k ∉ B) → b2 - b1 ∈ H := by
    intro b1 hb1 hp1 b2 hb2 hp2
    by_contra hne
    set B1 := B.filter (fun y => y - b1 ∈ H)
    set B2 := B.filter (fun y => y - b2 ∈ H)
    set Br := B.filter (fun y => y - b1 ∉ H ∧ y - b2 ∉ H)
    have hB1ne : B1.Nonempty := ⟨b1, mem_filter.2 ⟨hb1, by simp⟩⟩
    have hB2ne : B2.Nonempty := ⟨b2, mem_filter.2 ⟨hb2, by simp⟩⟩
    have hA : A.Nonempty := ⟨a0, ha0⟩
    -- Kneser for `A + B1`, `A + B2` with their stabilizers
    have hT1 : (A + B1).Nonempty := hA.add hB1ne
    have hT2 : (A + B2).Nonempty := hA.add hB2ne
    have kn1 := add_kneser A B1
    have kn2 := add_kneser A B2
    -- the stabilizers lie in `H` and are proper there
    have hcos : ∀ (bi : G) (Bi : Finset G), (∀ y ∈ Bi, y - bi ∈ H) →
        ∀ t ∈ A + Bi, t - (a0 + bi) ∈ H := by
      intro bi Bi hBi t ht
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 ht
      have := H.add_mem (hAH u hu) (hBi v hv)
      rwa [show u - a0 + (v - bi) = u + v - (a0 + bi) by abel] at this
    have hs1 := stab_half hT1 (hcos b1 B1 (fun y hy => (mem_filter.1 hy).2)) (hfull_or b1 hb1 hp1)
    have hs2 := stab_half hT2 (hcos b2 B2 (fun y hy => (mem_filter.1 hy).2)) (hfull_or b2 hb2 hp2)
    -- `A` is not inside one coset of `K_i`, so `|A + K_i| ≥ 2 |K_i|`
    have hAK : ∀ (Bi : Finset G) (hBi : Bi.Nonempty), (A + Bi).addStab.card * 2 ≤ (fs H).card →
        2 * (A + Bi).addStab.card ≤ (A + (A + Bi).addStab).card := by
      intro Bi hBi hsm
      have hT : (A + Bi).Nonempty := hA.add hBi
      set K := (A + Bi).addStab
      set KS := (A + Bi).addStabSubgroup hT
      -- some `a ∈ A` lies outside `a0 + K`
      have hout : ∃ a ∈ A, a - a0 ∉ KS := by
        by_contra hall; push Not at hall
        have hle : H ≤ KS := clo_le (fun a ha a' ha' => by
          have := KS.sub_mem (hall a' ha') (hall a ha)
          rwa [show a' - a0 - (a - a0) = a' - a by abel] at this)
        have hsub : fs H ⊆ K := fun g hg => (mem_addStabSubgroup hT).1 (hle (mem_fs.1 hg))
        have := card_le_card hsub
        have hpos := fs_pos H
        omega
      obtain ⟨a, ha, haK⟩ := hout
      have hd : Disjoint (a0 +ᵥ K) (a +ᵥ K) := by
        rw [disjoint_left]; intro z hz hz'
        obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.1 hz
        obtain ⟨g', hg', e⟩ := mem_vadd_finset.1 hz'
        apply haK
        rw [mem_addStabSubgroup]
        rw [vadd_eq_add, vadd_eq_add] at e
        rw [show a - a0 = g - g' by rw [← sub_eq_zero]; rw [show a - a0 - (g - g') = (a + g') - (a0 + g) by abel, e, sub_self]]
        exact sub_mem_addStab hT hg hg'
      have hsub : (a0 +ᵥ K) ∪ (a +ᵥ K) ⊆ A + K := by
        intro z hz
        rcases mem_union.1 hz with hz | hz
        · obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.1 hz; exact add_mem_add ha0 hg
        · obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.1 hz; exact add_mem_add ha hg
      have := card_le_card hsub
      rw [card_union_of_disjoint hd, card_vadd_finset, card_vadd_finset] at this
      omega
    have h1 := hAK B1 hB1ne (by omega)
    have h2 := hAK B2 hB2ne (by omega)
    have h1' := card_le_card (subset_add_addStab (X := B1) hT1)
    have h2' := card_le_card (subset_add_addStab (X := B2) hT2)
    have h1'' := card_le_card (subset_add_addStab (X := A) hT1)
    have h2'' := card_le_card (subset_add_addStab (X := A) hT2)
    -- disjointness inside `A + B`
    have hBsplit : B.card ≤ Br.card + B1.card + B2.card := by
      have : B ⊆ Br ∪ B1 ∪ B2 := by
        intro b hb
        by_cases h1 : b - b1 ∈ H
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hb, h1⟩))
        · by_cases h2 : b - b2 ∈ H
          · exact mem_union_right _ (mem_filter.2 ⟨hb, h2⟩)
          · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hb, h1, h2⟩))
      calc B.card ≤ (Br ∪ B1 ∪ B2).card := card_le_card this
        _ ≤ (Br ∪ B1).card + B2.card := card_union_le _ _
        _ ≤ Br.card + B1.card + B2.card := by have := card_union_le Br B1; omega
    have hdis1 : Disjoint (a0 +ᵥ Br) (A + B1) := by
      rw [disjoint_left]; intro z hz hz'
      obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 hz
      have := hcos b1 B1 (fun y hy => (mem_filter.1 hy).2) _ hz'
      apply (mem_filter.1 hy).2.1
      rwa [vadd_eq_add, show a0 + y - (a0 + b1) = y - b1 by abel] at this
    have hdis2 : Disjoint ((a0 +ᵥ Br) ∪ (A + B1)) (A + B2) := by
      rw [disjoint_left]; intro z hz hz'
      have h2c := hcos b2 B2 (fun y hy => (mem_filter.1 hy).2) _ hz'
      rcases mem_union.1 hz with hz | hz
      · obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 hz
        apply (mem_filter.1 hy).2.2
        rwa [vadd_eq_add, show a0 + y - (a0 + b2) = y - b2 by abel] at h2c
      · have h1c := hcos b1 B1 (fun y hy => (mem_filter.1 hy).2) _ hz
        apply hne
        have := H.sub_mem h1c h2c
        rwa [show z - (a0 + b1) - (z - (a0 + b2)) = b2 - b1 by abel] at this
    have hsubS : (a0 +ᵥ Br) ∪ (A + B1) ∪ (A + B2) ⊆ A + B := by
      intro z hz
      rcases mem_union.1 hz with hz | hz
      · rcases mem_union.1 hz with hz | hz
        · obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 hz
          exact add_mem_add ha0 (mem_filter.1 hy).1
        · exact add_subset_add_left (filter_subset _ _) hz
      · exact add_subset_add_left (filter_subset _ _) hz
    have hS := card_le_card hsubS
    rw [card_union_of_disjoint hdis2, card_union_of_disjoint hdis1, card_vadd_finset] at hS
    -- aperiodicity of `A`: some stabilizer is trivial would follow; we use `A`-periodicity instead
    -- combine: `|A + B_i| ≥ |A + K_i| + |B_i| − |K_i|`
    by_cases hKK : (A + B2).addStab.card ≤ (A + B1).addStab.card
    · -- then `A` is `(A + B2).addStab`-periodic, so `(A + B2).addStab` is trivial
      have hAeq : (A + (A + B2).addStab).card = A.card := by omega
      have hAfix : A + (A + B2).addStab = A := (eq_of_subset_of_card_le (subset_add_addStab (X := A) hT2)
        (by omega)).symm
      have hK2x : ∀ g ∈ (A + B2).addStab, g = 0 := by
        intro g hg
        apply hap g
        rw [mem_addStab' hSne]
        intro z hz
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hz
        have : a + g ∈ A := by rw [← hAfix]; exact add_mem_add ha hg
        rw [show g + (a + b) = (a + g) + b by abel]; exact add_mem_add this hb
      have hK2xc : (A + B2).addStab.card = 1 := by
        rw [card_eq_one]; exact ⟨0, eq_singleton_iff_unique_mem.2 ⟨zero_mem_addStab hT2, hK2x⟩⟩
      omega
    · have hAeq : (A + (A + B1).addStab).card = A.card := by omega
      have hAfix : A + (A + B1).addStab = A := (eq_of_subset_of_card_le (subset_add_addStab (X := A) hT1)
        (by omega)).symm
      have hK1x : ∀ g ∈ (A + B1).addStab, g = 0 := by
        intro g hg
        apply hap g
        rw [mem_addStab' hSne]
        intro z hz
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hz
        have : a + g ∈ A := by rw [← hAfix]; exact add_mem_add ha hg
        rw [show g + (a + b) = (a + g) + b by abel]; exact add_mem_add this hb
      have hK1xc : (A + B1).addStab.card = 1 := by
        rw [card_eq_one]; exact ⟨0, eq_singleton_iff_unique_mem.2 ⟨zero_mem_addStab hT1, hK1x⟩⟩
      omega
  by_cases hex : ∃ b ∈ B, ∃ k ∈ H, b + k ∉ B
  · obtain ⟨b1, hb1, hp1⟩ := hex
    refine ⟨b1, fun b hb hbb k hk => ?_⟩
    by_contra hn
    exact hbb (hone b1 hb1 hp1 b hb ⟨k, hk, hn⟩)
  · push Not at hex
    exact ⟨0, fun b hb _ k hk => hex b hb k hk⟩

/-- **Lemma 4.7** (form used): `A` generating and not quasi-periodic, `|B| ≥ 3` ⇒ `B` generating. -/
theorem gen_of (hc : (A + B).card = A.card + B.card) (hap : Ape (A + B)) (hnA : NonExt A B)
    (hB3 : 3 ≤ B.card) (hgA : Gen A) (hqA : ¬ QP A) : Gen B := by
  have h45 := lem45 (A := B) (B := A) (by rw [add_comm]; omega) (by rwa [add_comm]) hnA hB3
  have hB0 : clo B ≠ ⊥ := by
    intro hb
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < B.card by omega)
    have := sub_mem_clo hx hy
    rw [hb, AddSubgroup.mem_bot, sub_eq_zero] at this
    exact hxy this.symm
  obtain ⟨w, hw⟩ := inCoset_of_notqp hB0 h45 hqA
  have hAle : clo A ≤ clo B := clo_le fun a ha a' ha' => by
    have := (clo B).sub_mem (hw a' ha') (hw a ha)
    rwa [show a' - w - (a - w) = a' - a by abel] at this
  rw [Gen, eq_top_iff, ← hgA]; exact hAle

end Gen

end BridgePlan.Cited.G41
