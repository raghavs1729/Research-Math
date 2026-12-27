import P.Bridge.Cited.G41Blocks

/-!
# Grynkiewicz's Theorem 4.1: first consequences of `Core`

`core_facts`: for `Core A B` with `|A|, |B| ≥ 3`: `B` generating and not quasi-periodic (Lemmas 4.7, 4.8),
`(A + B)ᶜ` generating and not quasi-periodic (Lemma 4.8 via the dual pair), `|(A + B)ᶜ| ≥ 3`.
`top_of_gen`: a generating set inside one `H`-coset forces `H = ⊤`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem top_of_gen {X : Finset G} {H : AddSubgroup G} {w : G} (hg : Gen X)
    (h : ∀ x ∈ X, x - w ∈ H) : H = ⊤ := by
  rw [eq_top_iff, ← hg]
  apply clo_le; intro a ha a' ha'
  have := H.sub_mem (h a' ha') (h a ha)
  rwa [show a' - w - (a - w) = a' - a by abel] at this

/-- A nonempty `⊤`-periodic set is everything. -/
theorem univ_of_top {P : Finset G} (hP : P.Nonempty) (hper : ∀ x ∈ P, ∀ h ∈ (⊤ : AddSubgroup G), x + h ∈ P) :
    P = univ := by
  obtain ⟨p, hp⟩ := hP
  apply eq_univ_of_forall; intro g
  have := hper p hp (g - p) trivial; rwa [show p + (g - p) = g by abel] at this

theorem core_facts {A B : Finset G} (h : Core A B) (hA3 : 3 ≤ A.card) (hB3 : 3 ≤ B.card) :
    Gen B ∧ ¬ QP B ∧ Gen (A + B)ᶜ ∧ ¬ QP (A + B)ᶜ ∧ 3 ≤ (A + B)ᶜ.card ∧ 2 ≤ Fintype.card G := by
  obtain ⟨hc, hap, hnA, hnB, hgA, hqA, hdp⟩ := h
  have hG : 2 ≤ Fintype.card G := le_trans (by omega) (card_le_univ A)
  have hC3 := card_compl_of_dp3 hdp hG
  have hA : A.Nonempty := card_pos.1 (by omega)
  have hB : B.Nonempty := card_pos.1 (by omega)
  have hC : (A + B)ᶜ.Nonempty := card_pos.1 (by omega)
  obtain ⟨-, hc', hap', hnA', hnB', -⟩ := dual_pair hc hap hnA hnB hA hB hC
  have hgA' : Gen (-A) := by unfold Gen; rw [clo_neg]; exact hgA
  have hqA' : ¬ QP (-A) := by rwa [qp_neg_iff]
  exact ⟨gen_of hc hap hnA hB3 hgA hqA, notqp_of hc hap hnA hnB hgA hqA,
    gen_of hc' hap' hnA' hC3 hgA' hqA', notqp_of hc' hap' hnA' hnB' hgA' hqA', hC3, hG⟩

end BridgePlan.Cited.G41
