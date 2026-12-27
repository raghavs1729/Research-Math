import P.Bridge.Finite2.Runs3.SatB

/-!
# A model satisfies `S'(F)` (Lemma `w9-pair3-system`, realization, part (b))

`ModelB` lists (S1)–(S4), `e_A ≤ 5 - c` and the gap-table inequalities (S3) of a model; `sat_sysB` turns
them into `Sat (sysB b c F) (mpt …)`.
-/

open Finset

set_option linter.deprecated false

namespace BridgePlan.Finite2.SysB

open Cert

/-- The inequalities of a model of `S'(F)`. -/
structure ModelB (b c : ℕ) (F : Table) (st ln : ℕ → ℕ → ℤ) (p : ℤ) : Prop where
  r1 : 10 ≤ rv b c ln p
  e0 : ∀ t < 3, 0 ≤ ev b c ln p t
  eA : ev b c ln p 0 ≤ 5 - c
  pos : ∀ t < 3, ∀ i < dim b c t, 1 ≤ ln t i
  gap : ∀ t < 3, ∀ i, i + 1 < dim b c t → st t i + ln t i + 1 ≤ st t (i + 1)
  last : ∀ t < 3, ∀ i, i + 1 = dim b c t → st t i + ln t i + 1 ≤ st t 0 + p
  lo : ∀ j < b, ∀ l < c,
    st 0 ((tget b c F j l - 1) % 3).toNat + ln 0 ((tget b c F j l - 1) % 3).toNat +
      (tget b c F j l - 1) / 3 * p ≤ st 1 j + st 2 l
  hi : ∀ j < b, ∀ l < c,
    st 1 j + st 2 l + ln 1 j + ln 2 l ≤ st 0 (tget b c F j l % 3).toNat + tget b c F j l / 3 * p + 1

theorem emod3_lt (v : ℤ) : (v % 3).toNat < dim b c 0 := by
  simp only [dim]; have := Int.emod_lt_of_pos v (by norm_num : (0 : ℤ) < 3)
  have := Int.emod_nonneg v (by norm_num : (3 : ℤ) ≠ 0); omega

theorem sat_rowsRuns {b c : ℕ} {F : Table} {st ln : ℕ → ℕ → ℤ} {p Q P : ℤ}
    (h : ModelB b c F st ln p) {t : ℕ} (ht : t < 3) : Sat (rowsRuns b c t) (mpt b c st ln p Q P) := by
  intro f hf
  unfold rowsRuns at hf
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hf
  obtain ⟨i, hi, hf | hf⟩ := hf
  · rw [hf, dot_sub, dot_one, dot_vL ht hi]; linarith [h.pos t ht i hi]
  · rw [hf]
    split_ifs with hi1
    · rw [dot_sub, dot_addF, dot_addF, dot_vS ht hi, dot_vL ht hi, dot_one, dot_vS ht hi1]
      linarith [h.gap t ht i hi1]
    · rw [dot_sub, dot_addF, dot_addF, dot_vS ht hi, dot_vL ht hi, dot_one, dot_addF,
        dot_vS ht (by omega), dot_vP]
      linarith [h.last t ht i (by omega)]

theorem sat_sysB {b c : ℕ} {F : Table} {st ln : ℕ → ℕ → ℤ} {p Q P : ℤ}
    (h : ModelB b c F st ln p) : Sat (sysB b c F) (mpt b c st ln p Q P) := by
  intro f hf
  unfold sysB at hf
  simp only [List.mem_append] at hf
  rcases hf with (((hf | hf) | hf) | hf) | hf
  · -- (S4)
    simp only [rowsHead, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · rw [dot_sub, dot_cst, dot_rF]; linarith [h.r1]
    · rw [dot_smul, dot_eF (by omega)]; linarith [h.e0 0 (by omega)]
    · rw [dot_smul, dot_eF (by omega)]; linarith [h.e0 1 (by omega)]
    · rw [dot_smul, dot_eF (by omega)]; linarith [h.e0 2 (by omega)]
    · rw [dot_sub, dot_eF (by omega), dot_cst]; linarith [h.eA]
  · exact sat_rowsRuns h (by omega) f hf
  · exact sat_rowsRuns h (by omega) f hf
  · exact sat_rowsRuns h (by omega) f hf
  · -- (S3)
    unfold rowsTable cells at hf
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hf
    obtain ⟨_, ⟨j, hj, l, hl, rfl⟩, hf | hf⟩ := hf
    · rw [hf, dot_smul]
      unfold loF
      simp only
      rw [dot_sub, dot_sub, dot_sub, dot_addF, dot_vS (by omega) (show j < dim b c 1 from hj),
        dot_vS (by omega) (show l < dim b c 2 from hl), dot_vS (by omega) (emod3_lt _),
        dot_vL (by omega) (emod3_lt _), dot_smul, dot_vP]
      linarith [h.lo j hj l hl]
    · rw [hf, dot_smul]
      unfold hiF
      simp only
      rw [dot_sub, dot_sub, dot_sub, dot_addF, dot_addF, dot_addF, dot_smul, dot_vP, dot_one,
        dot_vS (by omega) (emod3_lt _), dot_vS (by omega) (show j < dim b c 1 from hj),
        dot_vS (by omega) (show l < dim b c 2 from hl), dot_vL (by omega) (show j < dim b c 1 from hj),
        dot_vL (by omega) (show l < dim b c 2 from hl)]
      linarith [h.hi j hj l hl]

end BridgePlan.Finite2.SysB
