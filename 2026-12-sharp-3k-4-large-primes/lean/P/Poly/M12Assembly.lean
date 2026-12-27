import P.Poly.MatrixLie

/-!
# M12: assembly from the Lie algebra of the closure

Named hypothesis `SUExp n` (fact (M4) of the paper part `w3-mono.tex`: the spectral theorem writes
`W ∈ SU(n)` as `W = V diag(e^{iθ_l}) V*` with `Σ θ_l = 0` after shifting one `θ_l` by a multiple of `2π`):
every special unitary matrix is `exp X` with `X` traceless skew-Hermitian. It is not in mathlib at this
revision (mathlib has `Unitary.argSelfAdjoint` only for `‖u − 1‖ < 2`).

From `SUExp`: if the Lie algebra `lieOfClosure u v` of `G = closure ⟨u, v⟩` contains `su(n)`, then
`SU(n) ⊆ G` (`specialUnitaryGroup_subset_of_su`); with `MatrixLie.lieOfClosure_skewHermitian` it suffices that it
contains the generators `E₀ₖ − Eₖ₀`, `i(E₀ₖ + Eₖ₀)` (`specialUnitaryGroup_subset_of_generators`), and for
`U = diag(u)`, `V = U R_p` this is the conclusion of M12 (`m12_of_generators`).

The generator condition is Steps 1–4 of the proof of Theorem `thm:w3-onelist` in `w3-mono.tex`
(connectivity, the finite rotation groups in `PU(2) = SO(3)`, the `so₃` subalgebra and image lemma, the
induction over subspaces); it is NOT proved here.
-/

open Matrix

namespace CirclePlan.Poly

/-- **Named hypothesis (M4)**: `SU(n) = exp(su(n))`. -/
def SUExp (n : Type*) [Fintype n] [DecidableEq n] : Prop :=
  ∀ W ∈ specialUnitaryGroup n ℂ, ∃ X : Matrix n n ℂ, Xᴴ = -X ∧ X.trace = 0 ∧ NormedSpace.exp X = W

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem specialUnitaryGroup_subset_of_su (hexp : SUExp n) (u v : unitary (Matrix n n ℂ))
    (hsu : ∀ X : Matrix n n ℂ, Xᴴ = -X → X.trace = 0 → X ∈ lieOfClosure u v) :
    (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) ⊆ closureUV u v := by
  intro W hW
  obtain ⟨X, hX, htr, rfl⟩ := hexp W hW
  have := (mem_lieOfClosure u v X).mp (hsu X hX htr) 1
  rwa [one_smul] at this

theorem specialUnitaryGroup_subset_of_generators {b : ℕ} (hexp : SUExp (Fin (b + 1)))
    (u v : unitary (Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ))
    (hA : ∀ k : Fin (b + 1), k ≠ 0 → (E 0 k - E k 0 : Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ) ∈
      lieOfClosure u v)
    (hB : ∀ k : Fin (b + 1), k ≠ 0 →
      Complex.I • (E 0 k + E k 0 : Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ) ∈ lieOfClosure u v) :
    (specialUnitaryGroup (Fin (b + 1)) ℂ : Set (Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ)) ⊆
      closureUV u v :=
  specialUnitaryGroup_subset_of_su hexp u v fun X hX htr =>
    lieOfClosure_skewHermitian u v hA hB X hX htr

theorem closureUV_unitU_unitV {b : ℕ} (u : Fin b → ℂ) (hu : ∀ i, ‖u i‖ = 1) (p : Fin b → ℂ)
    (hp : ∑ i, ‖p i‖ ^ 2 = 1) :
    closureUV (unitU u hu) (unitV u hu p hp) =
      closure (Submonoid.closure {diagonal u, diagonal u * reflQuarter p} :
        Set (Matrix (Fin b) (Fin b) ℂ)) := rfl

/-- **M12 from (M4) and the generator condition**, for `U = diag(u)`, `V = U R_p`. -/
theorem m12_of_generators {b : ℕ} (hexp : SUExp (Fin (b + 1))) (u : Fin (b + 1) → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (p : Fin (b + 1) → ℂ) (hp : ∑ i, ‖p i‖ ^ 2 = 1)
    (hA : ∀ k : Fin (b + 1), k ≠ 0 → (E 0 k - E k 0 : Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ) ∈
      lieOfClosure (unitU u hu) (unitV u hu p hp))
    (hB : ∀ k : Fin (b + 1), k ≠ 0 →
      Complex.I • (E 0 k + E k 0 : Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ) ∈
        lieOfClosure (unitU u hu) (unitV u hu p hp)) :
    (specialUnitaryGroup (Fin (b + 1)) ℂ : Set (Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ)) ⊆
      closure (Submonoid.closure {diagonal u, diagonal u * reflQuarter p} :
        Set (Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ)) := by
  rw [← closureUV_unitU_unitV u hu p hp]
  exact specialUnitaryGroup_subset_of_generators hexp _ _ hA hB

end CirclePlan.Poly
