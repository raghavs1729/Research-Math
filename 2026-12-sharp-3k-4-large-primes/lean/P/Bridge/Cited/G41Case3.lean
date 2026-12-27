import P.Bridge.Cited.G41Basic
import P.Bridge.Cited.G41T31

/-!
# Theorem 4.1, Case 3 of the e-transform induction (`|B(e)| = 1`; arXiv:0710.1041v1, p. 37)

`case3`: `|B| ≥ 4`, `|A + B| = |A| + |B|`, and `|(e + B) ∩ A| ≤ 1` for every `e` with `e + B ⊄ A` (Case 3:
the e-transform has `|B(e)| = 1`), together with the facts of the core used there: `A + B` aperiodic, `A`
not quasi-periodic, no one-point extension of `A` quasi-periodic (`d⊆(A, QP) ≥ 2`), `A + B` not
quasi-periodic, and removing a point of `A` loses at most one sum (`|N₁ᵃ(B, A)| ≤ 1`). Then `False`.

Proof (source, with a shortcut). `T = {e : e + B ⊆ A}`; Theorem 3.1 (`t_ge`) gives `|T| ≥ |A| − |B|`.
Every `a' + b` with `a' ∈ A' = A ∖ (T + B)` is uniquely represented, so `|A'| ≤ 1`; hence `T + B` is
aperiodic (else `A` or `A ∪ {x}` is quasi-periodic); then `B` is a Sidon set (`(β + B) ∩ B` has at most one
point for `β ≠ 0`, else `β + T ⊆ T`), so `2|2B| ≥ |B|(|B| + 1)`; `T + 2B ⊇ (A ∖ α) + B` misses at most one point
of `A + B`, so it is aperiodic (else `A + B` is quasi-periodic), and Kneser gives
`|A| + |B| + 1 ≥ |T| + |2B| ≥ |A| − |B| + |B|(|B| + 1)/2`, false for `|B| ≥ 4`. (With `t_ge` the source's
separate treatment of `|T| = |A| − |B| − 1` by (49) and Theorem 3.1(iii) is not needed.)
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A nonempty non-aperiodic set plus one outside point is quasi-periodic. -/
theorem qp_insert_of_not_ape {X : Finset G} (hX : X.Nonempty) (hnp : ¬ Ape X) {γ : G} (hγ : γ ∉ X) :
    QP (insert γ X) := by
  unfold Ape at hnp; push Not at hnp
  obtain ⟨g, hg, hg0⟩ := hnp
  let H := addStabSubgroup X hX
  have hmem : ∀ h, h ∈ H ↔ h ∈ X.addStab := fun h => Iff.rfl
  have hper : ∀ s ∈ X, ∀ h ∈ H, s + h ∈ X := by
    intro s hs h hh
    rw [add_comm]; exact (mem_addStab' hX).1 ((hmem h).1 hh) s hs
  have hHb : H ≠ ⊥ := by
    intro e
    have : g ∈ H := (hmem g).2 hg
    rw [e, AddSubgroup.mem_bot] at this
    exact hg0 this
  refine ⟨H, hHb, γ, ?_, ?_⟩
  · intro y hy hyγ h hh
    rcases mem_insert.1 hy with rfl | hy
    · exact absurd (by simpa using H.zero_mem) hyγ
    · exact mem_insert_of_mem (hper y hy h hh)
  · obtain ⟨s, hs⟩ := hX
    refine ⟨s, mem_insert_of_mem hs, fun hsγ => hγ ?_⟩
    have := hper s hs _ (H.neg_mem hsγ)
    rwa [show s + -(s - γ) = γ by abel] at this

/-- **Case 3** of the proof of Theorem 4.1. -/
theorem case3 {A B : Finset G} (hB4 : 4 ≤ B.card) (hc : (A + B).card = A.card + B.card)
    (h3 : ∀ e : G, ¬ (∀ b ∈ B, e + b ∈ A) → (B.filter (fun b => e + b ∈ A)).card ≤ 1)
    (hS : Ape (A + B)) (hqA : ¬ QP A) (hqA' : ∀ x, ¬ QP (insert x A)) (hqS : ¬ QP (A + B))
    (hrem : ∀ α ∈ A, (A + B).card ≤ ((A.erase α) + B).card + 1) : False := by
  classical
  have hBn : B.Nonempty := card_pos.1 (by omega)
  set T := (univ : Finset G).filter (fun e => ∀ b ∈ B, e + b ∈ A) with hTdef
  have hT : ∀ d, d ∉ T → (B.filter (fun b => d + b ∈ A)).card ≤ 1 := by
    intro d hd
    exact h3 d (fun h => hd (mem_filter.2 ⟨mem_univ _, h⟩))
  have hmT : ∀ e, e ∈ T ↔ ∀ b ∈ B, e + b ∈ A := fun e => by simp [hTdef]
  have ht := t_ge A B T hT (by omega)
  rw [hc] at ht
  push_cast at ht
  have hTB : T + B ⊆ A := by
    intro z hz
    obtain ⟨e, he, b, hb, rfl⟩ := mem_add.1 hz
    exact (hmT e).1 he b hb
  -- `|(e + B) ∩ A| ≥ 2` forces `e ∈ T`
  have two : ∀ e y y', y ∈ B → y' ∈ B → y ≠ y' → e + y ∈ A → e + y' ∈ A → e ∈ T := by
    intro e y y' hy hy' hne h1 h2
    by_contra heT
    have := h3 e (fun h => heT ((hmT e).2 h))
    have hsub : ({y, y'} : Finset G) ⊆ B.filter (fun b => e + b ∈ A) := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_filter.2 ⟨hy, h1⟩
      · rw [mem_singleton] at hz; subst hz; exact mem_filter.2 ⟨hy', h2⟩
    have := card_le_card hsub
    rw [card_pair hne] at this
    omega
  -- unique representation of the sums `a' + b`, `a' ∈ A' = A ∖ (T + B)`
  set A' := A \ (T + B) with hA'
  have uniq : ∀ a' ∈ A', ∀ b' ∈ B, ∀ a ∈ A, ∀ b ∈ B, a' + b' = a + b → a = a' := by
    intro a' ha' b' hb' a ha b hb e
    by_contra hne
    have hbb : b ≠ b' := fun h => hne (by subst h; exact (add_right_cancel e).symm)
    have heT := two (a' - b) b b' hb hb' hbb (by rw [sub_add_cancel]; exact (mem_sdiff.1 ha').1)
      (by rw [show a' - b + b' = a by rw [sub_add_eq_add_sub, e, add_sub_cancel_right]]; exact ha)
    exact (mem_sdiff.1 ha').2 (by rw [show a' = a' - b + b by abel]; exact add_mem_add heT hb)
  -- `|A'| ≤ 1`
  have hA'1 : A'.card ≤ 1 := by
    set P := (A' ×ˢ B).image (fun z => z.1 + z.2) with hP
    have hPc : P.card = A'.card * B.card := by
      rw [hP, card_image_of_injOn, card_product]
      rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 e
      simp only [coe_product, Set.mem_prod, mem_coe] at h1 h2
      simp only at e
      have := uniq a1 h1.1 b1 h1.2 a2 (mem_sdiff.1 h2.1).1 b2 h2.2 e
      subst this
      simp only [Prod.mk.injEq, true_and]
      exact add_left_cancel e
    have hdisj : Disjoint P ((A \ A') + B) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨⟨a', b'⟩, hab, rfl⟩ := mem_image.1 hx
      obtain ⟨a, ha, b, hb, e⟩ := mem_add.1 hx'
      rw [mem_product] at hab
      have := uniq a' hab.1 b' hab.2 a (mem_sdiff.1 ha).1 b hb e.symm
      exact (mem_sdiff.1 ha).2 (this ▸ hab.1)
    have hsub : P ∪ ((A \ A') + B) ⊆ A + B := by
      apply union_subset
      · intro x hx
        obtain ⟨⟨a', b'⟩, hab, rfl⟩ := mem_image.1 hx
        rw [mem_product] at hab
        exact add_mem_add (mem_sdiff.1 hab.1).1 hab.2
      · exact add_subset_add_right sdiff_subset
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hPc] at h1
    have h2 : (A \ A').card ≤ ((A \ A') + B).card := card_le_card_add_right hBn
    have h3' : (A \ A').card + A'.card = A.card := card_sdiff_add_card_eq_card sdiff_subset
    have : A'.card * B.card ≤ A'.card + B.card := by omega
    by_contra hc2
    push Not at hc2
    nlinarith
  -- `A = (T + B) ∪ A'`
  have hAeq : A = (T + B) ∪ A' := by
    ext x; simp only [mem_union, hA', mem_sdiff]
    constructor
    · intro hx; by_cases h : x ∈ T + B
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    · rintro (h | h)
      · exact hTB h
      · exact h.1
  have hAc : A.card ≤ (T + B).card + A'.card := by
    have := card_union_le (T + B) A'
    rwa [← hAeq] at this
  -- `|A| ≥ 2`
  have hA2 : 2 ≤ A.card := by
    rcases Nat.lt_or_ge A.card 2 with h | h
    · exfalso
      rcases (show A.card = 0 ∨ A.card = 1 by omega) with h0 | h1
      · rw [card_eq_zero.1 h0] at hc; simp at hc; omega
      · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
        rw [singleton_add, card_vadd_finset] at hc; simp at hc
    · exact h
  have hTBn : (T + B).Nonempty := card_pos.1 (by omega)
  have hTn : T.Nonempty := by
    obtain ⟨z, hz⟩ := hTBn; obtain ⟨e, he, -, -, -⟩ := mem_add.1 hz; exact ⟨e, he⟩
  -- the two shapes of `A`
  have hshape : (A = T + B) ∨ ∃ α, α ∉ T + B ∧ A = insert α (T + B) := by
    rcases (show A'.card = 0 ∨ A'.card = 1 by omega) with h0 | h1
    · left; rw [hAeq, card_eq_zero.1 h0, union_empty]
    · right
      obtain ⟨α, hα⟩ := card_eq_one.1 h1
      have hαA' : α ∈ A' := by rw [hα]; exact mem_singleton_self _
      refine ⟨α, (mem_sdiff.1 hαA').2, ?_⟩
      rw [hAeq, hα, union_comm]; rfl
  -- `A ≠ G`
  have hAne : ∃ x, x ∉ A := by
    by_contra h; push Not at h
    have hu : A = univ := eq_univ_of_forall h
    have := card_le_univ (A + B)
    rw [hc, hu, card_univ] at this
    omega
  -- `T + B` is aperiodic
  have hTBape : Ape (T + B) := by
    by_contra hnp
    rcases hshape with he | ⟨α, hα, he⟩
    · obtain ⟨x, hx⟩ := hAne
      exact hqA' x (by rw [he] at hx ⊢; exact qp_insert_of_not_ape hTBn hnp hx)
    · exact hqA (by rw [he]; exact qp_insert_of_not_ape hTBn hnp hα)
  -- `B` is a Sidon set
  have sidon : ∀ β, β ≠ 0 → ∀ y ∈ B, ∀ y' ∈ B, y ≠ y' → β + y ∈ B → β + y' ∈ B → False := by
    intro β hβ y hy y' hy' hne h1 h2
    have hstep : ∀ t ∈ T, β + t ∈ T := by
      intro t ht
      refine two (β + t) y y' hy hy' hne ?_ ?_
      · rw [show β + t + y = t + (β + y) by abel]; exact (hmT t).1 ht _ h1
      · rw [show β + t + y' = t + (β + y') by abel]; exact (hmT t).1 ht _ h2
    have hst : β ∈ (T + B).addStab := by
      rw [mem_addStab' hTBn]
      intro z hz
      obtain ⟨e, he, b, hb, rfl⟩ := mem_add.1 hz
      rw [← add_assoc]; exact add_mem_add (hstep e he) hb
    exact hβ (hTBape β hst)
  have key : ∀ y1 ∈ B, ∀ y2 ∈ B, ∀ y3 ∈ B, ∀ y4 ∈ B, y1 + y2 = y3 + y4 →
      (y1 = y3 ∧ y2 = y4) ∨ (y1 = y4 ∧ y2 = y3) := by
    intro y1 h1 y2 h2 y3 h3' y4 h4 e
    by_cases hb0 : y1 - y3 = 0
    · left
      have : y1 = y3 := sub_eq_zero.1 hb0
      subst this
      exact ⟨rfl, add_left_cancel e⟩
    · by_cases h32 : y3 = y2
      · right; subst h32
        exact ⟨(add_right_cancel (e.trans (add_comm _ _))), rfl⟩
      · exfalso
        exact sidon (y1 - y3) hb0 y3 h3' y2 h2 h32 (by rw [sub_add_cancel]; exact h1)
          (by rw [show y1 - y3 + y2 = y4 by rw [sub_add_eq_add_sub, e, add_sub_cancel_left]]; exact h4)
  -- `2|2B| ≥ |B|(|B| + 1)`
  have h2B : B.card * B.card + B.card ≤ 2 * (B + B).card := by
    set D := B.image (fun y => y + y) with hD
    have hDc : D.card = B.card := by
      rw [hD]; apply card_image_of_injOn
      intro y hy y' hy' e
      simp only at e
      rcases key y hy y hy y' hy' y' hy' e with h | h
      · exact h.1
      · exact h.1
    have hDsub : D ⊆ B + B := by
      intro z hz; obtain ⟨y, hy, rfl⟩ := mem_image.1 hz; exact add_mem_add hy hy
    have hr2 : ∀ s ∈ B + B, rS B B s ≤ 2 := by
      intro s hs
      obtain ⟨y1, h1, y2, h2, rfl⟩ := mem_add.1 hs
      have : (B ×ˢ B).filter (fun z => z.1 + z.2 = y1 + y2) ⊆ {(y1, y2), (y2, y1)} := by
        rintro ⟨u, v⟩ huv
        simp only [mem_filter, mem_product] at huv
        rcases key u huv.1.1 v huv.1.2 y1 h1 y2 h2 huv.2 with h | h
        · rw [h.1, h.2]; simp
        · rw [h.1, h.2]; simp
      exact le_trans (card_le_card this) (card_le_two)
    have hr1 : ∀ y ∈ B, rS B B (y + y) ≤ 1 := by
      intro y hy
      have : (B ×ˢ B).filter (fun z => z.1 + z.2 = y + y) ⊆ {(y, y)} := by
        rintro ⟨u, v⟩ huv
        simp only [mem_filter, mem_product] at huv
        rcases key u huv.1.1 v huv.1.2 y hy y hy huv.2 with h | h
        · rw [h.1, h.2]; simp
        · rw [h.1, h.2]; simp
      exact le_trans (card_le_card this) (by simp)
    have hsum := sum_rS B B
    have hle : ∑ s ∈ B + B, (rS B B s + if s ∈ D then 1 else 0) ≤ ∑ s ∈ B + B, 2 := by
      apply sum_le_sum
      intro s hs
      split_ifs with hsD
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hsD
        have := hr1 y hy; omega
      · have := hr2 s hs; omega
    rw [sum_add_distrib, hsum, sum_boole, sum_const, smul_eq_mul] at hle
    have : ((B + B).filter (· ∈ D)).card = D.card := by
      congr 1; ext z; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hDsub h, h⟩⟩
    simp only [Nat.cast_id] at hle
    rw [this, hDc] at hle
    linarith
  -- `T + 2B` misses at most one point of `A + B`
  have hTBB : T + (B + B) ⊆ A + B := by
    rw [← add_assoc]; exact add_subset_add_right hTB
  have hTBBc : (A + B).card ≤ (T + (B + B)).card + 1 := by
    rw [← add_assoc]
    rcases hshape with he | ⟨α, hα, he⟩
    · rw [← he]; omega
    · have hαA : α ∈ A := by rw [he]; exact mem_insert_self _ _
      have hTBe : T + B = A.erase α := by rw [he, erase_insert hα]
      rw [hTBe]; exact hrem α hαA
  have hTBBn : (T + (B + B)).Nonempty := hTn.add (hBn.add hBn)
  have hape2 : Ape (T + (B + B)) := by
    by_contra hnp
    by_cases heq : T + (B + B) = A + B
    · exact hnp (heq ▸ hS)
    · obtain ⟨γ, hγS, hγ⟩ : ∃ γ ∈ A + B, γ ∉ T + (B + B) := by
        by_contra h; push Not at h; exact heq (Subset.antisymm hTBB h)
      have hSeq : A + B = insert γ (T + (B + B)) := by
        symm; apply eq_of_subset_of_card_le (insert_subset hγS hTBB)
        rw [card_insert_of_notMem hγ]; exact hTBBc
      exact hqS (by rw [hSeq]; exact qp_insert_of_not_ape hTBBn hnp hγ)
  -- Kneser
  have hK := kneser_ape hTn (hBn.add hBn) hape2
  have hcard := card_le_card hTBB
  have hb : (4 : ℤ) ≤ B.card := by exact_mod_cast hB4
  have hK' : (T.card : ℤ) + (B + B).card ≤ (A.card : ℤ) + B.card + 1 := by
    have : (T + (B + B)).card ≤ (A + B).card := hcard
    rw [hc] at this; push_cast; omega
  have h2B' : (B.card : ℤ) * B.card + B.card ≤ 2 * (B + B).card := by exact_mod_cast h2B
  nlinarith

end BridgePlan.Cited.G41
