import P.Bridge.Finite2.Runs3.SatSys

/-!
# The disjunctions of part (b) hold at a point satisfying (B1), (B2), (B4) and the prime cases

`GoodB` states (B1) and (B2) of Lemma `w9-branch` in terms of the possible contacts `possB` and their
slacks, together with the prime cases and (B4) (alternatives of `disjB4`); `disjB_sat` gives every
disjunction of `disjB`.
-/

namespace BridgePlan.Finite2.SysB

open Cert

/-- The semantic facts behind the disjunctions of part (b). -/
structure GoodB (b c : ℕ) (F : Table) (x : List ℤ) : Prop where
  prime : ∃ A ∈ primeCases b c, Sat A x
  b1 : ∀ side t i, side < 2 → t < 3 → i < dim b c t →
    ∃ u ∈ possB b c F side, runOf u.1 t = i ∧ dot u.2 x ≤ 0
  b2 : ∀ side t i i', side < 2 → t < 3 → i < i' → i' < dim b c t →
    ∀ u₁ ∈ possB b c F side, runOf u₁.1 t = i → ∀ u₂ ∈ possB b c F side, runOf u₂.1 t = i' →
      (∃ s < 3, s ≠ t ∧ runOf u₁.1 s = runOf u₂.1 s) →
      ∃ u ∈ possB b c F side, (runOf u.1 t = i ∨ runOf u.1 t = i') ∧ u.1 ≠ u₁.1 ∧ u.1 ≠ u₂.1 ∧
        dot u.2 x ≤ 0
  b4 : ∀ d ∈ disjB4 b c, ∃ A ∈ d, Sat A x

theorem sat_single {f : Form} {x : List ℤ} (h : dot f x ≤ 0) : Sat [f] x := Sat.singleton h

theorem disjB_sat {b c : ℕ} {F : Table} {x : List ℤ} (h : GoodB b c F x) :
    ∀ d ∈ disjB b c F, ∃ A ∈ d, Sat A x := by
  intro d hd
  unfold disjB at hd
  simp only [List.mem_cons, List.mem_append] at hd
  rcases hd with rfl | (hd | hd) | hd
  · exact h.prime
  · -- (B1)
    unfold disjB1 at hd
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    obtain ⟨side, hside, t, ht, i, hi, rfl⟩ := hd
    obtain ⟨u, hu, hut, hux⟩ := h.b1 side t i (by omega) (by omega) hi
    exact ⟨[u.2], List.mem_map.2 ⟨u, List.mem_filter.2 ⟨hu, by simpa using hut⟩, rfl⟩,
      sat_single hux⟩
  · -- (B2)
    unfold disjB2 at hd
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    obtain ⟨side, hside, t, ht, i, hi, i', hi', hd⟩ := hd
    split_ifs at hd with hii
    · simp only [List.mem_flatMap, List.mem_filterMap, List.mem_filter] at hd
      obtain ⟨u₁, ⟨hu₁, hu₁t⟩, u₂, ⟨hu₂, hu₂t⟩, hd⟩ := hd
      split_ifs at hd with hsh
      · simp only [Option.some.injEq] at hd
        subst hd
        have hsh' : ∃ s < 3, s ≠ t ∧ runOf u₁.1 s = runOf u₂.1 s := by
          simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
            bne_iff_ne, ne_eq, beq_iff_eq] at hsh
          rcases hsh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨0, by omega, h1, h2⟩
          · exact ⟨1, by omega, h1, h2⟩
          · exact ⟨2, by omega, h1, h2⟩
        obtain ⟨u, hu, hut, hn1, hn2, hux⟩ := h.b2 side t i i' (by omega) (by omega) hii hi' u₁ hu₁
          (by simpa using hu₁t) u₂ hu₂ (by simpa using hu₂t) hsh'
        refine ⟨[u.2], List.mem_map.2 ⟨u, List.mem_filter.2 ⟨hu, ?_⟩, rfl⟩, sat_single hux⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
        exact ⟨⟨hut, hn1⟩, hn2⟩
    · simp at hd
  · exact h.b4 d hd

end BridgePlan.Finite2.SysB
