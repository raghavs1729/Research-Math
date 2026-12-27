import P.Bridge.Cited.G41Near2
import P.Bridge.Cited.G41Res

/-!
# Grynkiewicz's Theorem 4.1: the core with `d⊆(A + B, P) ≥ 3`

`G41Core3` is `G41Core` with the extra hypothesis `DP3 (A + B)` (no periodic superset of `A + B` with
at most two new points). `g41core_of_core3 : G41Core3 → G41Core`, by `near1` and `near2`
(pp. 29–32 of the source; `ℤ/N` is cyclic). Hence `Gry41Body` follows from `G41Core3`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

/-- **The core of Theorem 4.1 with `d⊆(A + B, P) ≥ 3`** (the remaining cited input). -/
def G41Core3 : Prop :=
  ∀ (N : ℕ) (_ : NeZero N) (A B : Finset (ZMod N)), 4 ≤ A.card → 4 ≤ B.card →
    (A + B).card = A.card + B.card → Ape (A + B) → NonExt A B → NonExt B A → Gen A → Gen B →
    ¬ QP A → ¬ QP B → DP3 (A + B) → E16 A B

theorem g41core_of_core3 (h : G41Core3) : G41Core := by
  intro N hN A B hA4 hB4 hc hap hnA hnB hgA hgB hqA hqB
  by_cases hd : DP3 (A + B)
  · exact h N hN A B hA4 hB4 hc hap hnA hnB hgA hgB hqA hqB hd
  have hAn : A.Nonempty := card_pos.1 (by omega)
  have hBn : B.Nonempty := card_pos.1 (by omega)
  unfold DP3 at hd; push Not at hd
  obtain ⟨T, hST, hD, hT⟩ := hd
  have hTeq : T = (A + B) ∪ (T \ (A + B)) := (union_sdiff_of_subset hST).symm
  interval_cases hk : (T \ (A + B)).card
  · rw [card_eq_zero] at hk
    rw [hk, union_empty] at hTeq
    exact absurd (hTeq ▸ hap) hT
  · obtain ⟨γ, hγ⟩ := card_eq_one.1 hk
    have hγS : γ ∉ A + B := by
      have : γ ∈ T \ (A + B) := by rw [hγ]; exact mem_singleton_self _
      exact (mem_sdiff.1 this).2
    refine near1 hc hγS ?_
    rwa [hTeq, hγ, union_comm, ← insert_eq] at hT
  · obtain ⟨γ1, γ2, h12, hγ⟩ := card_eq_two.1 hk
    have hm : ∀ z, z ∈ T \ (A + B) → z ∉ A + B := fun z hz => (mem_sdiff.1 hz).2
    have h1 : γ1 ∉ A + B := hm γ1 (by rw [hγ]; simp)
    have h2 : γ2 ∉ A + B := hm γ2 (by rw [hγ]; simp)
    refine near2 hc hap hnA hnB hgA hgB hqA hqB hAn hBn h1 h2 h12 ?_
    have : T = insert γ1 (insert γ2 (A + B)) := by
      rw [hTeq, hγ]; ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
    rwa [this] at hT

end BridgePlan.Cited.G41

namespace BridgePlan.Cited

/-- **`Finite.Gry41Hyp` (verbatim body) from `G41Core3`.** -/
theorem gry41Body_of_core3 (h : G41.G41Core3) : Gry41Body :=
  gry41Body_of_core (G41.g41core_of_core3 h)

end BridgePlan.Cited
