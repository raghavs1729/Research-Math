import P.Linalg.MergeBound
import P.Linalg.Statements
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Linalg/Components — matroid components of tensor squares (B2.13, gradientoverlap.md l.292–316)

For nonzero vectors `a_s`, every finite set `P` of indices has a partition into nonempty disjoint
blocks such that (i) the spans of the tensor squares of the blocks form a direct sum
(`dim VQ P = Σ dim VQ Γ`) and (ii) on each block `2 dim VA Γ ≤ dim VQ Γ + 1` (`exists_good`).
Proof: insert the indices one by one, as in the source; a dependent square merges the blocks that
take part in its expression (`Merge.merge_bound`, `Merge.merge_mem`).
Consequence: `tensorSquare_rank_proof : TensorSquareRankStmt` (a connected family has one block).
-/

open Matrix Module

noncomputable section

namespace Circle

namespace Comp

open Merge

variable {F : Type*} [Field F] {n : ℕ} {ι : Type*}

/-- span of the values of `g` on `P` -/
def spanOf {V : Type*} [AddCommGroup V] [Module F V] (g : ι → V) (P : Finset ι) : Submodule F V :=
  Submodule.span F (g '' ↑P)

section spanOf

variable {V : Type*} [AddCommGroup V] [Module F V] (g : ι → V)

theorem spanOf_empty : spanOf (F := F) g ∅ = ⊥ := by simp [spanOf]

theorem spanOf_insert [DecidableEq ι] (s : ι) (P : Finset ι) :
    spanOf (F := F) g (insert s P) = Submodule.span F {g s} ⊔ spanOf g P := by
  simp only [spanOf, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert]

theorem spanOf_singleton (s : ι) : spanOf (F := F) g {s} = Submodule.span F {g s} := by
  simp [spanOf]

theorem spanOf_mono {P P' : Finset ι} (h : P ⊆ P') : spanOf (F := F) g P ≤ spanOf g P' :=
  Submodule.span_mono (Set.image_mono (by exact_mod_cast h))

theorem spanOf_le_iSup (P : Finset ι) (J : Finset (Finset ι)) (h : ∀ t ∈ P, ∃ k ∈ J, t ∈ k) :
    spanOf (F := F) g P ≤ ⨆ k ∈ J, spanOf g k := by
  rw [spanOf, Submodule.span_le]
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨k, hk, htk⟩ := h t ht
  exact (le_iSup₂ (f := fun k _ => spanOf (F := F) g k) k hk)
    (Submodule.subset_span ⟨t, htk, rfl⟩)

theorem iSup_le_spanOf (P : Finset ι) (J : Finset (Finset ι)) (h : ∀ k ∈ J, k ⊆ P) :
    (⨆ k ∈ J, spanOf (F := F) g k) ≤ spanOf g P :=
  iSup₂_le fun k hk => spanOf_mono g (h k hk)

end spanOf

variable [DecidableEq ι]

theorem finrank_biSup_le {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {κ : Type*} [DecidableEq κ] (p : κ → Submodule F V) (I : Finset κ) :
    finrank F (⨆ k ∈ I, p k : Submodule F V) ≤ ∑ k ∈ I, finrank F (p k) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.iSup_insert, Finset.sum_insert hk]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

variable (a : ι → Fin n → F)

/-- span of the vectors on a block -/
abbrev VA (P : Finset ι) : Submodule F (Fin n → F) := spanOf a P

/-- span of the tensor squares on a block -/
abbrev VQ (P : Finset ι) : Submodule F (Fin n × Fin n → F) := spanOf (fun s => sqv (a s)) P

/-- a good partition of `P` -/
structure Good (P : Finset ι) (Ps : Finset (Finset ι)) : Prop where
  nonempty : ∀ Γ ∈ Ps, Γ.Nonempty
  disj : ∀ Γ ∈ Ps, ∀ Γ' ∈ Ps, Γ ≠ Γ' → Disjoint Γ Γ'
  cover : ∀ s, s ∈ P ↔ ∃ Γ ∈ Ps, s ∈ Γ
  direct : finrank F (VQ a P) = ∑ Γ ∈ Ps, finrank F (VQ a Γ)
  bound : ∀ Γ ∈ Ps, 2 * finrank F (VA a Γ) ≤ finrank F (VQ a Γ) + 1

theorem sqv_ne_zero {x : Fin n → F} (hx : x ≠ 0) : sqv x ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  intro h0
  have := congrFun h0 (j, j)
  simp [sqv] at this
  exact hj this

theorem finrank_sup_span_singleton {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (W : Submodule F V) {x : V} (hx : x ∉ W) :
    finrank F (Submodule.span F {x} ⊔ W : Submodule F V) = finrank F W + 1 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ W.zero_mem)
  have hinf : Submodule.span F {x} ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hy1, hy2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy1
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [hc] using W.smul_mem c⁻¹ hy2) hx
  have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {x}) W
  rw [hinf, finrank_bot, finrank_span_singleton hx0] at this
  omega

omit [DecidableEq ι] in
theorem biSup_subtype {V : Type*} [AddCommGroup V] [Module F V] (f : Finset ι → Submodule F V)
    (I : Finset (Finset ι)) : (⨆ k : I, f k.1) = ⨆ Γ ∈ I, f Γ :=
  le_antisymm (iSup_le fun k => le_iSup₂ (f := fun Γ _ => f Γ) k.1 k.2)
    (iSup₂_le fun Γ hΓ => le_iSup (fun k : I => f k.1) ⟨Γ, hΓ⟩)

theorem exists_good (P : Finset ι) (ha : ∀ s ∈ P, a s ≠ 0) : ∃ Ps, Good a P Ps := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨∅, ⟨by simp, by simp, by simp, ?_, by simp⟩⟩
    simp [VQ, spanOf_empty]
  | insert s P hs ih =>
    obtain ⟨Ps, hG⟩ := ih fun t ht => ha t (Finset.mem_insert_of_mem ht)
    have has : a s ≠ 0 := ha s (Finset.mem_insert_self s P)
    set x := sqv (a s) with hxdef
    have hx0 : x ≠ 0 := sqv_ne_zero has
    have hVQins : VQ a (insert s P) = Submodule.span F {x} ⊔ VQ a P := spanOf_insert _ s P
    have hsΓ : ∀ Γ ∈ Ps, s ∉ Γ := fun Γ hΓ hsΓ => hs ((hG.cover s).2 ⟨Γ, hΓ, hsΓ⟩)
    have hPeq : VQ a P = ⨆ Γ ∈ Ps, VQ a Γ :=
      le_antisymm (spanOf_le_iSup _ P Ps fun t ht => (hG.cover t).1 ht)
        (iSup_le_spanOf _ P Ps fun Γ hΓ t ht => (hG.cover t).2 ⟨Γ, hΓ, ht⟩)
    by_cases hx : x ∈ VQ a P
    · -- the new square is dependent: merge the blocks taking part
      have hx' := hx
      rw [hPeq, Submodule.mem_iSup_finset_iff_exists_sum] at hx'
      obtain ⟨μ, hμ⟩ := hx'
      set I := Ps.filter (fun Γ => (μ Γ : Fin n × Fin n → F) ≠ 0) with hIdef
      have hIsub : I ⊆ Ps := Finset.filter_subset _ _
      have hμI : ∑ Γ ∈ I, (μ Γ : Fin n × Fin n → F) = x := by
        rw [hIdef, Finset.sum_filter_ne_zero, hμ]
      have hμmem : ∀ k : I, (μ k.1 : Fin n × Fin n → F) ∈
          Submodule.span F (sqv '' (a '' (k.1 : Set ι))) := fun k => by
        rw [Set.image_image]; exact (μ k.1).2
      have hsumI : ∑ k : I, (μ k.1 : Fin n × Fin n → F) = sqv (a s) := by
        rw [Finset.sum_coe_sort I (fun Γ => (μ Γ : Fin n × Fin n → F))]; exact hμI
      have hm := merge_bound (κ := I) (fun k => a '' (k.1 : Set ι)) (fun k => (μ k.1 : _)) hμmem
        (fun k => (Finset.mem_filter.1 k.2).2) (a s) hsumI
      have hmem := merge_mem (κ := I) (fun k => a '' (k.1 : Set ι)) (fun k => (μ k.1 : _)) hμmem
        (a s) has hsumI
      rw [show (⨆ k : I, Submodule.span F (a '' (k.1 : Set ι))) = ⨆ Γ ∈ I, VA a Γ from
        biSup_subtype (fun Γ => VA a Γ) I] at hm hmem
      rw [show (∑ k : I, finrank F (Submodule.span F (a '' (k.1 : Set ι)))) =
        ∑ Γ ∈ I, finrank F (VA a Γ) from Finset.sum_coe_sort I (fun Γ => finrank F (VA a Γ)),
        Fintype.card_coe] at hm
      set Γ' := insert s (I.biUnion id) with hΓ'def
      have hcovI : ∀ t ∈ I.biUnion id, ∃ k ∈ I, t ∈ k := fun t ht => by
        obtain ⟨k, hk, htk⟩ := Finset.mem_biUnion.1 ht; exact ⟨k, hk, htk⟩
      have hsubI : ∀ k ∈ I, k ⊆ I.biUnion id := fun k hk t ht =>
        Finset.mem_biUnion.2 ⟨k, hk, ht⟩
      have hbuA : spanOf (F := F) a (I.biUnion id) = ⨆ Γ ∈ I, VA a Γ :=
        le_antisymm (spanOf_le_iSup _ _ I hcovI) (iSup_le_spanOf _ _ I hsubI)
      have hVAΓ' : VA a Γ' = ⨆ Γ ∈ I, VA a Γ := by
        show spanOf a (insert s (I.biUnion id)) = _
        rw [spanOf_insert (F := F) a s, hbuA]
        exact sup_eq_right.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
      have hxI : x ∈ ⨆ Γ ∈ I, VQ a Γ := by
        rw [← hμI]
        exact Submodule.sum_mem _ fun Γ hΓ =>
          (le_iSup₂ (f := fun Γ _ => VQ a Γ) Γ hΓ) (μ Γ).2
      have hbuQ : spanOf (F := F) (fun s => sqv (a s)) (I.biUnion id) = ⨆ Γ ∈ I, VQ a Γ :=
        le_antisymm (spanOf_le_iSup _ _ I hcovI) (iSup_le_spanOf _ _ I hsubI)
      have hVQΓ' : VQ a Γ' = ⨆ Γ ∈ I, VQ a Γ := by
        show spanOf (fun s => sqv (a s)) (insert s (I.biUnion id)) = _
        rw [spanOf_insert (F := F) _ s, hbuQ]
        exact sup_eq_right.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hxI)
      have hΓ'notin : Γ' ∉ Ps \ I := fun h =>
        hsΓ Γ' (Finset.mem_sdiff.1 h).1 (Finset.mem_insert_self _ _)
      have hcov' : ∀ t, t ∈ insert s P ↔ ∃ Γ ∈ insert Γ' (Ps \ I), t ∈ Γ := by
        intro t
        constructor
        · intro ht
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact ⟨Γ', Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
          · obtain ⟨Γ, hΓ, htΓ⟩ := (hG.cover t).1 ht
            by_cases hΓI : Γ ∈ I
            · exact ⟨Γ', Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨Γ, hΓI, htΓ⟩)⟩
            · exact ⟨Γ, Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hΓ, hΓI⟩), htΓ⟩
        · rintro ⟨Γ, hΓ, htΓ⟩
          rcases Finset.mem_insert.1 hΓ with rfl | hΓ
          · rcases Finset.mem_insert.1 htΓ with rfl | htΓ
            · exact Finset.mem_insert_self _ _
            · obtain ⟨k, hk, htk⟩ := Finset.mem_biUnion.1 htΓ
              exact Finset.mem_insert_of_mem ((hG.cover t).2 ⟨k, hIsub hk, htk⟩)
          · exact Finset.mem_insert_of_mem ((hG.cover t).2 ⟨Γ, (Finset.mem_sdiff.1 hΓ).1, htΓ⟩)
      have hsum := Finset.sum_sdiff hIsub (f := fun Γ => finrank F (VQ a Γ))
      have hle1 : finrank F (VQ a Γ') ≤ ∑ Γ ∈ I, finrank F (VQ a Γ) := by
        rw [hVQΓ']; exact finrank_biSup_le _ I
      have hle2 : finrank F (VQ a (insert s P)) ≤
          finrank F (VQ a Γ') + ∑ Γ ∈ Ps \ I, finrank F (VQ a Γ) := by
        have h1 := spanOf_le_iSup (F := F) (fun s => sqv (a s)) (insert s P) (insert Γ' (Ps \ I))
          fun t ht => (hcov' t).1 ht
        have h2 := (Submodule.finrank_mono h1).trans (finrank_biSup_le _ (insert Γ' (Ps \ I)))
        rwa [Finset.sum_insert hΓ'notin] at h2
      have heq : finrank F (VQ a (insert s P)) = finrank F (VQ a P) := by
        rw [hVQins, sup_eq_right.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hx)]
      have hdirect := hG.direct
      have hbI : ∑ Γ ∈ I, 2 * finrank F (VA a Γ) ≤ ∑ Γ ∈ I, (finrank F (VQ a Γ) + 1) :=
        Finset.sum_le_sum fun Γ hΓ => hG.bound Γ (hIsub hΓ)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hbI
      have hVAΓ'r : finrank F (VA a Γ') = finrank F (⨆ Γ ∈ I, VA a Γ : Submodule F _) := by
        rw [hVAΓ']
      refine ⟨insert Γ' (Ps \ I), ⟨?_, ?_, hcov', ?_, ?_⟩⟩
      · intro Γ hΓ
        rcases Finset.mem_insert.1 hΓ with rfl | hΓ
        · exact ⟨s, Finset.mem_insert_self _ _⟩
        · exact hG.nonempty Γ (Finset.mem_sdiff.1 hΓ).1
      · have hdisjΓ' : ∀ Γ ∈ Ps \ I, Disjoint Γ' Γ := by
          intro Γ hΓ
          rw [Finset.disjoint_left]
          intro t htΓ' htΓ
          rcases Finset.mem_insert.1 htΓ' with rfl | ht
          · exact hsΓ Γ (Finset.mem_sdiff.1 hΓ).1 htΓ
          · obtain ⟨k, hk, htk⟩ := Finset.mem_biUnion.1 ht
            have hne : k ≠ Γ := fun h => (Finset.mem_sdiff.1 hΓ).2 (h ▸ hk)
            exact Finset.disjoint_left.1 (hG.disj k (hIsub hk) Γ (Finset.mem_sdiff.1 hΓ).1 hne)
              htk htΓ
        intro Γ₁ h₁ Γ₂ h₂ hne
        rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;> rcases Finset.mem_insert.1 h₂ with rfl | h₂
        · exact absurd rfl hne
        · exact hdisjΓ' Γ₂ h₂
        · exact (hdisjΓ' Γ₁ h₁).symm
        · exact hG.disj Γ₁ (Finset.mem_sdiff.1 h₁).1 Γ₂ (Finset.mem_sdiff.1 h₂).1 hne
      · rw [Finset.sum_insert hΓ'notin]
        omega
      · intro Γ hΓ
        rcases Finset.mem_insert.1 hΓ with rfl | hΓ
        · omega
        · exact hG.bound Γ (Finset.mem_sdiff.1 hΓ).1
    · -- the new square is independent: a new singleton block
      have hsnot : ({s} : Finset ι) ∉ Ps := fun h => hsΓ _ h (Finset.mem_singleton_self s)
      have hVQs : finrank F (VQ a {s}) = 1 := by
        rw [VQ, spanOf_singleton]; exact finrank_span_singleton hx0
      have hVAs : finrank F (VA a {s}) = 1 := by
        rw [VA, spanOf_singleton]; exact finrank_span_singleton has
      refine ⟨insert {s} Ps, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
      · intro Γ hΓ
        rcases Finset.mem_insert.1 hΓ with rfl | hΓ
        · exact Finset.singleton_nonempty s
        · exact hG.nonempty Γ hΓ
      · intro Γ₁ h₁ Γ₂ h₂ hne
        rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;> rcases Finset.mem_insert.1 h₂ with rfl | h₂
        · exact absurd rfl hne
        · exact Finset.disjoint_singleton_left.2 (hsΓ Γ₂ h₂)
        · exact Finset.disjoint_singleton_right.2 (hsΓ Γ₁ h₁)
        · exact hG.disj Γ₁ h₁ Γ₂ h₂ hne
      · intro t
        constructor
        · intro ht
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact ⟨{t}, Finset.mem_insert_self _ _, Finset.mem_singleton_self t⟩
          · obtain ⟨Γ, hΓ, htΓ⟩ := (hG.cover t).1 ht
            exact ⟨Γ, Finset.mem_insert_of_mem hΓ, htΓ⟩
        · rintro ⟨Γ, hΓ, htΓ⟩
          rcases Finset.mem_insert.1 hΓ with rfl | hΓ
          · rw [Finset.mem_singleton.1 htΓ]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem ((hG.cover t).2 ⟨Γ, hΓ, htΓ⟩)
      · rw [Finset.sum_insert hsnot, hVQins, finrank_sup_span_singleton _ hx, hG.direct, hVQs]
        ring
      · intro Γ hΓ
        rcases Finset.mem_insert.1 hΓ with rfl | hΓ
        · rw [hVAs, hVQs]
        · exact hG.bound Γ hΓ

/-- a good partition of a connected family has at most one block -/
theorem card_le_one_of_conn {S : ℕ} (a : Fin S → Fin n → F) (Ps : Finset (Finset (Fin S)))
    (hG : Good a Finset.univ Ps)
    (hconn : ∀ P : Finset (Fin S), P.Nonempty → P ≠ Finset.univ →
      VQ a P ⊓ VQ a Pᶜ ≠ ⊥) : Ps.card ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨Γ₁, h₁, Γ₂, h₂, hne⟩ := Finset.one_lt_card.1 hlt
  have hne₁ := hG.nonempty Γ₁ h₁
  have hne₂ := hG.nonempty Γ₂ h₂
  have hdisj := hG.disj Γ₁ h₁ Γ₂ h₂ hne
  have hnuniv : Γ₁ ≠ Finset.univ := by
    intro h
    obtain ⟨t, ht⟩ := hne₂
    exact Finset.disjoint_left.1 hdisj (h ▸ Finset.mem_univ t) ht
  have hinf := hconn Γ₁ hne₁ hnuniv
  have hinf1 : 1 ≤ finrank F (VQ a Γ₁ ⊓ VQ a Γ₁ᶜ : Submodule F _) := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    exact hinf (Submodule.finrank_eq_zero.1 h0)
  have hsup : VQ a Finset.univ = VQ a Γ₁ ⊔ VQ a Γ₁ᶜ := by
    simp only [VQ, spanOf, ← Submodule.span_union, ← Set.image_union, Finset.coe_compl,
      Set.union_compl_self, Finset.coe_univ]
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq (VQ a Γ₁) (VQ a Γ₁ᶜ)
  rw [← hsup] at hfr
  have hcompl : VQ a Γ₁ᶜ ≤ ⨆ Γ ∈ Ps.erase Γ₁, VQ a Γ := by
    apply spanOf_le_iSup
    intro t ht
    obtain ⟨Γ, hΓ, htΓ⟩ := (hG.cover t).1 (Finset.mem_univ t)
    refine ⟨Γ, Finset.mem_erase.2 ⟨?_, hΓ⟩, htΓ⟩
    rintro rfl
    exact (Finset.mem_compl.1 ht) htΓ
  have h3 := (Submodule.finrank_mono hcompl).trans (finrank_biSup_le _ (Ps.erase Γ₁))
  have h4 := Finset.add_sum_erase Ps (fun Γ => finrank F (VQ a Γ)) h₁
  have h5 := hG.direct
  omega

/-- **B2.13** as stated in `B2Statements.lean` -/
theorem tensorSquare_rank_proof : TensorSquareRankStmt := by
  intro F _ S n a ha hconn
  obtain ⟨Ps, hG⟩ := exists_good a Finset.univ fun s _ => ha s
  have hVA : Submodule.span F (Set.range a) = VA a Finset.univ := by
    simp [VA, spanOf, Set.image_univ]
  have hVQ : Submodule.span F (Set.range fun s => fun ij : Fin n × Fin n => a s ij.1 * a s ij.2) =
      VQ a Finset.univ := by
    simp only [VQ, spanOf, Finset.coe_univ, Set.image_univ]
    rfl
  rw [hVA, hVQ]
  have hcard := card_le_one_of_conn a Ps hG (fun P h1 h2 => hconn P h1 h2)
  rcases Finset.card_le_one_iff_subset_singleton.1 hcard with ⟨Γ, hΓ⟩
  rcases Finset.subset_singleton_iff.1 hΓ with rfl | rfl
  · have huniv : (Finset.univ : Finset (Fin S)) = ∅ := by
      ext t; simp only [Finset.mem_univ, true_iff, Finset.notMem_empty]
      obtain ⟨Γ, hΓ, -⟩ := (hG.cover t).1 (Finset.mem_univ t)
      simp at hΓ
    rw [huniv, VA, spanOf_empty, finrank_bot]
    omega
  · have hΓu : Γ = Finset.univ := by
      ext t
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨Γ', hΓ', htΓ'⟩ := (hG.cover t).1 (Finset.mem_univ t)
      rw [Finset.mem_singleton.1 hΓ'] at htΓ'
      exact htΓ'
    have := hG.bound Γ (Finset.mem_singleton_self Γ)
    rwa [hΓu] at this

end Comp

end Circle
