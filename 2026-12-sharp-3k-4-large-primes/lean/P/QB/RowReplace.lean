import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# QB/RowReplace — replacing marked rows by unmarked ones (quarter/roots.md, Lemma "unmarked")

The linear-algebra core of the proof of the unmarked-roots lemma (paper part w3-roots, Lemma
`lem:w3-unmarked`). Abstract setting: a finite-dimensional space `V` (tuples `Y` on the full digits of one
list), rows `ρ t ∈ V^*` indexed by roots `t ∈ rs` (evaluation rows `Y ↦ J_X(Y)(t)`), a phase map `ph`, and
marked roots `M ⊆ rs`. Hypotheses:
* the common kernel of all rows is `ℂX`, and every row kills `X` (`X ≠ 0`); `dim V ≤ |M| + e + 1`;
* the marked rows are independent;
* (monodromy) independence of the rows on a set of roots depends only on its phase counts;
* every phase that contains a root has at least `|M ∩ phase| + e` unmarked roots.
Conclusion: the common kernel of the **unmarked** rows is already `ℂX`.

Proof (as in the source): extend the marked rows to a basis of the row space by rows at roots; the row
space has dimension `≤ dim V − 1 = |M| + e`, so each phase receives at most `|M ∩ phase| + e` rows; choose
as many unmarked roots in each phase; by the monodromy hypothesis their rows are independent, hence a basis
of the row space; so their common kernel is that of all rows.
-/

open Module Submodule

set_option linter.unusedSectionVars false

namespace Circle.QB

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- the row space has dimension `< dim V` when all rows kill a nonzero vector -/
lemma finrank_span_lt_of_kill (S : Set (Dual ℂ V)) (X : V) (hX : X ≠ 0) (h : ∀ φ ∈ S, φ X = 0) :
    finrank ℂ (span ℂ S) < finrank ℂ V := by
  let evX : Dual ℂ V →ₗ[ℂ] ℂ := Dual.eval ℂ V X
  have hle : span ℂ S ≤ LinearMap.ker evX := span_le.2 fun φ hφ => by
    simp only [SetLike.mem_coe, LinearMap.mem_ker, evX, Dual.eval_apply]; exact h φ hφ
  have hlt : LinearMap.ker evX < ⊤ := by
    obtain ⟨φ, hφ⟩ := Projective.exists_dual_ne_zero ℂ hX
    refine lt_top_iff_ne_top.2 fun htop => hφ ?_
    have : φ ∈ LinearMap.ker evX := htop ▸ mem_top
    simpa [evX] using this
  calc finrank ℂ (span ℂ S) ≤ finrank ℂ (LinearMap.ker evX) := finrank_mono hle
    _ < finrank ℂ (Dual ℂ V) := finrank_lt hlt.ne
    _ = finrank ℂ V := Subspace.dual_finrank_eq

/-- a vector killed by a spanning set of rows is killed by the whole span -/
lemma apply_eq_zero_of_mem_span {S : Set (Dual ℂ V)} {Y : V} (h : ∀ φ ∈ S, φ Y = 0) {ψ : Dual ℂ V}
    (hψ : ψ ∈ span ℂ S) : ψ Y = 0 := by
  have hle : span ℂ S ≤ LinearMap.ker (Dual.eval ℂ V Y) := span_le.2 fun φ hφ => by
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Dual.eval_apply]; exact h φ hφ
  simpa using hle hψ

lemma finrank_span_image_finset (ρ : ι → Dual ℂ V) (S : Finset ι) (h : LinearIndepOn ℂ ρ (S : Set ι)) :
    finrank ℂ (span ℂ (ρ '' (S : Set ι))) = S.card := by
  classical
  rw [← Finset.coe_image, finrank_span_finset_eq_card (by rw [Finset.coe_image]; exact h.id_image)]
  exact Finset.card_image_of_injOn h.injOn

/-- choice of unmarked roots with prescribed phase counts -/
lemma exists_phase_selection (ph : ι → κ) (B U : Finset ι)
    (hc : ∀ k, (B.filter (ph · = k)).card ≤ (U.filter (ph · = k)).card) :
    ∃ S ⊆ U, ∀ k, (S.filter (ph · = k)).card = (B.filter (ph · = k)).card := by
  classical
  have hsel : ∀ k, ∃ s ⊆ U.filter (ph · = k), s.card = (B.filter (ph · = k)).card :=
    fun k => Finset.exists_subset_card_eq (hc k)
  choose sel hselU hselc using hsel
  refine ⟨(B.image ph).biUnion sel, ?_, fun k => ?_⟩
  · intro t ht
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 ht
    exact (Finset.mem_filter.1 (hselU k hk)).1
  · by_cases hk : k ∈ B.image ph
    · have : ((B.image ph).biUnion sel).filter (ph · = k) = sel k := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨k', -, ht⟩, rfl⟩
          have := (Finset.mem_filter.1 (hselU k' ht)).2
          rwa [this]
        · intro ht
          exact ⟨⟨k, hk, ht⟩, (Finset.mem_filter.1 (hselU k ht)).2⟩
      rw [this, hselc]
    · have hB : B.filter (ph · = k) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro ht rfl
        exact hk (Finset.mem_image_of_mem ph ht)
      have hS : ((B.image ph).biUnion sel).filter (ph · = k) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨k', hk', ht⟩ rfl
        have := (Finset.mem_filter.1 (hselU k' ht)).2
        rw [this] at hk
        exact hk hk'
      rw [hB, hS]

lemma card_eq_of_phase_counts (ph : ι → κ) (S B : Finset ι)
    (h : ∀ k, (S.filter (ph · = k)).card = (B.filter (ph · = k)).card) : S.card = B.card := by
  classical
  have hS : ∀ t ∈ S, ph t ∈ S.image ph ∪ B.image ph := fun t ht =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem ph ht)
  have hB : ∀ t ∈ B, ph t ∈ S.image ph ∪ B.image ph := fun t ht =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem ph ht)
  rw [Finset.card_eq_sum_card_fiberwise hS, Finset.card_eq_sum_card_fiberwise hB]
  exact Finset.sum_congr rfl fun k _ => h k

/-- **replacement of the marked rows** (core of `lem:w3-unmarked`): under the hypotheses of the module
docstring, a vector killed by every unmarked row is a multiple of `X`. -/
theorem kernel_of_unmarked (ρ : ι → Dual ℂ V) (rs M : Finset ι) (ph : ι → κ) (X : V) (hX : X ≠ 0)
    (e : ℕ) (hdim : finrank ℂ V ≤ M.card + e + 1) (hM : M ⊆ rs)
    (hMind : LinearIndepOn ℂ ρ (M : Set ι)) (hX0 : ∀ t ∈ rs, ρ t X = 0)
    (hall : ∀ Y, (∀ t ∈ rs, ρ t Y = 0) → ∃ a : ℂ, Y = a • X)
    (hsym : ∀ S S' : Finset ι, S ⊆ rs → S' ⊆ rs →
      (∀ k, (S.filter (ph · = k)).card = (S'.filter (ph · = k)).card) →
      LinearIndepOn ℂ ρ (S : Set ι) → LinearIndepOn ℂ ρ (S' : Set ι))
    (hcount : ∀ k, (∃ t ∈ rs, ph t = k) →
      (M.filter (ph · = k)).card + e ≤ ((rs \ M).filter (ph · = k)).card) :
    ∀ Y, (∀ t ∈ rs \ M, ρ t Y = 0) → ∃ a : ℂ, Y = a • X := by
  classical
  intro Y hY
  obtain ⟨b, hbrs, hMb, hspan, hbind⟩ :=
    exists_linearIndepOn_extension hMind (Finset.coe_subset.2 hM)
  have hbfin : b.Finite := (rs.finite_toSet).subset hbrs
  set B := hbfin.toFinset with hBdef
  have hBb : (B : Set ι) = b := hbfin.coe_toFinset
  have hBrs : B ⊆ rs := fun t ht => hbrs (by rw [← hBb]; exact ht)
  have hMB : M ⊆ B := fun t ht => by
    have : t ∈ (B : Set ι) := by rw [hBb]; exact hMb ht
    exact this
  -- the row space
  set W := span ℂ (ρ '' (rs : Set ι))
  have hWb : W = span ℂ (ρ '' b) :=
    le_antisymm (span_le.2 hspan) (span_mono (Set.image_mono hbrs))
  -- dimension of the row space
  have hcardB : B.card = finrank ℂ W := by
    rw [hWb, ← hBb]
    have hind : LinearIndepOn ℂ ρ (B : Set ι) := hBb ▸ hbind
    exact (finrank_span_image_finset ρ B hind).symm
  have hWlt : finrank ℂ W < finrank ℂ V := by
    refine finrank_span_lt_of_kill _ X hX ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hX0 t ht
  -- phase counts of the extended basis
  have hc : ∀ k, (B.filter (ph · = k)).card ≤ ((rs \ M).filter (ph · = k)).card := by
    intro k
    by_cases hk : ∃ t ∈ rs, ph t = k
    swap
    · have : B.filter (ph · = k) = ∅ := Finset.filter_eq_empty_iff.2 fun t ht h =>
        hk ⟨t, hBrs ht, h⟩
      rw [this, Finset.card_empty]; exact Nat.zero_le _
    have hsplit : B.filter (ph · = k) ⊆ M.filter (ph · = k) ∪ (B \ M) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      by_cases htM : t ∈ M
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨htM, ht.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨ht.1, htM⟩)
    have hBM : (B \ M).card ≤ e := by
      rw [Finset.card_sdiff_of_subset hMB]
      omega
    calc (B.filter (ph · = k)).card ≤ (M.filter (ph · = k) ∪ (B \ M)).card :=
          Finset.card_le_card hsplit
      _ ≤ (M.filter (ph · = k)).card + (B \ M).card := Finset.card_union_le _ _
      _ ≤ _ := by have := hcount k hk; omega
  obtain ⟨S, hSU, hSc⟩ := exists_phase_selection ph B (rs \ M) hc
  have hSrs : S ⊆ rs := fun t ht => (Finset.mem_sdiff.1 (hSU ht)).1
  have hSind : LinearIndepOn ℂ ρ (S : Set ι) :=
    hsym B S hBrs hSrs (fun k => (hSc k).symm) (hBb ▸ hbind)
  have hSW : span ℂ (ρ '' (S : Set ι)) = W := by
    refine eq_of_le_of_finrank_eq (span_mono (Set.image_mono (Finset.coe_subset.2 hSrs))) ?_
    rw [finrank_span_image_finset ρ S hSind, ← hcardB]
    exact card_eq_of_phase_counts ph S B hSc
  refine hall Y fun t ht => ?_
  have hmem : ρ t ∈ span ℂ (ρ '' (S : Set ι)) := by
    rw [hSW]; exact subset_span ⟨t, ht, rfl⟩
  refine apply_eq_zero_of_mem_span ?_ hmem
  rintro _ ⟨s, hs, rfl⟩
  exact hY s (hSU hs)

end Circle.QB
