import P.S45.BranchLibPath
import P.S45.BranchLibDeriv

/-!
# S45/BranchLibHom — `HomExists`: branch homomorphisms exist off a proper algebraic set

`BranchLib.HomExists`: copy of `Circle.S45.HomExists` (
`P/S45/ChartOneBranchDefs.lean`). `homExists`: proved, with `c = d` the denominator of a `Model` of `f`: at a point
`q` with `d(q) ≠ 0`, a root `t` of the specialized monic minimal polynomial gives the ring map
(`Model.exists_hom`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace BranchLib

/-- copy of `Circle.S45.HomExists` -/
def HomExists (m₁ m₂ m₃ : ℕ) : Prop :=
  ∀ {k : ℕ} (f : Fin k → Kbar m₁ m₂ m₃), ∃ c : MvPolynomial (ZX m₁ m₂ m₃) ℂ, c ≠ 0 ∧
    ∀ q : ZX m₁ m₂ m₃ → ℂ, MvPolynomial.eval q c ≠ 0 →
      ∃ φ : specAlg f →ₐ[ℂ] ℂ, ∀ o, φ ⟨gco o, gco_mem f o⟩ = q o

variable {m₁ m₂ m₃ : ℕ}

theorem evK_eq_evL {k : ℕ} (f : Fin k → Kbar m₁ m₂ m₃) : evK f = evL (σ := ZX m₁ m₂ m₃) f := by
  apply MvPolynomial.algHom_ext
  intro o
  rcases o with o | i
  · simp only [evK, evL, aeval_X, Sum.elim_inl]; exact gco_eq o
  · simp [evK, evL]

/-- **`HomExists` holds** -/
theorem homExists (m₁ m₂ m₃ : ℕ) : HomExists m₁ m₂ m₃ := by
  intro k f
  obtain ⟨M⟩ := exists_model (σ := ZX m₁ m₂ m₃) (K := Kzx m₁ m₂ m₃) f
  refine ⟨M.d, M.d_ne, fun q hq => ?_⟩
  -- a root of the specialized minimal polynomial
  have hdeg : 0 < M.m.natDegree := by
    rcases Nat.eq_zero_or_pos M.m.natDegree with h | h
    · exfalso
      have h1 : M.m = 1 := Polynomial.eq_one_of_monic_natDegree_zero M.monic h
      have h2 := M.root
      rw [h1, map_one] at h2
      exact one_ne_zero h2
    · exact h
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (M.m.map (eval q)) (by
    rw [M.monic.degree_map]
    exact (Polynomial.natDegree_pos_iff_degree_pos.1 hdeg).ne')
  have ht' : M.m.eval₂ (eval q) t = 0 := by simpa [Polynomial.eval_map] using ht
  obtain ⟨φ, hφ⟩ := M.exists_hom ht' hq
  have hR : specAlg f = (evL (σ := ZX m₁ m₂ m₃) f).range := by rw [specAlg, evK_eq_evL]
  refine ⟨φ.comp (Subalgebra.equivOfEq _ _ hR).toAlgHom, fun o => ?_⟩
  have h1 : (Subalgebra.equivOfEq _ _ hR).toAlgHom ⟨gco o, gco_mem f o⟩ =
      (evL (σ := ZX m₁ m₂ m₃) f).rangeRestrict (X (Sum.inl o)) := by
    apply Subtype.ext
    show gco o = evL f (X (Sum.inl o))
    rw [← evK_eq_evL]; simp [evK]
  rw [AlgHom.comp_apply, h1, hφ]
  simp

end BranchLib

end S45

end Circle
