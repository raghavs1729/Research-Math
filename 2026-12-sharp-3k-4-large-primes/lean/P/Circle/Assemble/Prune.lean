import P.Circle.S3Defs

/-!
# Circle/Assemble/Prune — eigenform data without the forms of multiplicity `0`

Copy of `S3.pruneED`, `S3.pruneED_d` (`P/S3/SpecField.lean`), renamed into this
folder's namespace: `SpecField` imports `P/S3/ProjKernel.lean`, which defines `S3.pderiv_eq_zero_of_onlyList`,
also defined in `P/S3/TanCalc.lean`; the two cannot be imported together. Body unchanged.
-/

open Circle

noncomputable section

namespace CirclePlan.Assemble

variable {m₁ m₂ m₃ : ℕ}

/-- **eigen data without the forms of multiplicity `0`** -/
def pruneED {T : Trio m₁ m₂ m₃} (ED : EigenData T) : EigenData T :=
  let e := Fintype.equivFin {s : Fin ED.n // 1 ≤ ED.d s}
  { n := Fintype.card {s : Fin ED.n // 1 ≤ ED.d s}
    lam := fun i => ED.lam (e.symm i).1
    d := fun i => ED.d (e.symm i).1
    distinct := fun i i' h => ED.distinct _ _ fun h' => h (e.symm.injective (Subtype.ext h'))
    at_x := fun i => ED.at_x _
    sum_d := by
      rw [← ED.sum_d, e.symm.sum_comp (fun s => 2 * ED.d s.1)]
      rw [← Finset.sum_subtype (Finset.univ.filter (fun s => 1 ≤ ED.d s)) (by simp) (fun s => 2 * ED.d s),
        Finset.sum_filter]
      · refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs with h
        · rfl
        · simp only [not_le, Nat.lt_one_iff] at h; rw [h]; rfl
    factor := fun J hJ h hh => by
      rw [ED.factor J hJ h hh]
      congr 1
      rw [e.symm.prod_comp (fun s => ED.lam s.1 (toBar h) ^ (2 * ED.d s.1))]
      rw [← Finset.prod_subtype (Finset.univ.filter (fun s => 1 ≤ ED.d s)) (by simp)
        (fun s => ED.lam s (toBar h) ^ (2 * ED.d s)), Finset.prod_filter]
      refine Finset.prod_congr rfl fun s _ => ?_
      split_ifs with h'
      · rfl
      · simp only [not_le, Nat.lt_one_iff] at h'; rw [h', mul_zero, pow_zero] }

theorem pruneED_d {T : Trio m₁ m₂ m₃} (ED : EigenData T) (i : Fin (pruneED ED).n) : 1 ≤ (pruneED ED).d i :=
  ((Fintype.equivFin {s : Fin ED.n // 1 ≤ ED.d s}).symm i).2

end CirclePlan.Assemble
