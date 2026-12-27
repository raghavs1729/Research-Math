import P.Mono.QGalSwap
import P.QE.PhaseTwo3

/-!
# Mono/QGalSwapQ — **`QE.Q36Swap`** (P/QE/PhaseTwo3.lean, unchanged) from the
source's simple tangency of each phase

Source: paper w3-roots.tex l.80–82, proof of `lem:w3-phases`: "the transposition
argument there (a double root of `P_l` at a point of `{F_l = 0}` with `d_x F_l ≠ 0` and no other phase vanishing,
split along a transverse line) exchanges two roots of `P_l` and fixes all other roots of all phases"; "there" is
w2-a89.tex l.117–125 ("Monodromy": impose `X(t) = v`, `P'(t) = 0`; for generic such coefficients `P''(t) ≠ 0`, the
extreme conditions hold, all other roots are simple, and `P(t)` has nonzero differential in the coefficients).

**Named input** `Q36SimplePoint`: for the cover data and all large admissible `Q` with `4d ∣ Q`, every phase has
such a point (`PhaseSimplePoint`, Mono/QGalSwap). **Proved**: `q36Swap_of_simplePoint : Q36SimplePoint → Q36Swap`
(the inertia transposition of Mono/QGalSwap fixes the roots of the other phases).
-/

noncomputable section

namespace Circle.Mono.QGal

open Circle Circle.QB Circle.QE

/-- **named input**: the source's simple tangency of each phase (w3-roots.tex l.80–82, w2-a89.tex l.117–125) -/
def Q36SimplePoint : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → 4 * d ∣ Q → Q₀ ≤ Q →
      ∀ j : Fin d, PhaseSimplePoint (redPh QM.T Q d F) j

/-- **`QE.Q36Swap` from the simple tangency of each phase** -/
theorem q36Swap_of_simplePoint (h : Q36SimplePoint) : Q36Swap := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD
  obtain ⟨q₀, Q₀, hq₀, hQ⟩ := h hQU QM S3 l hW d F hCD
  exact ⟨q₀, Q₀, hq₀, fun Q hadm hdQ hQ₀ => phaseSwap_of_simplePoint _ (hQ Q hadm hdQ hQ₀)⟩

/-! ### sanity test: `PhaseSimplePoint` holds for a toy phase (`d = 1`, `P = T² − ξ`, at `ξ₀ = 0`, `t₀ = 0`) -/

open Polynomial in
example : PhaseSimplePoint (m₁ := 1) (m₂ := 0) (m₃ := 0)
    (fun _ : Fin 1 => X ^ 2 - C (MvPolynomial.X (Sum.inl 0, 0))) 0 := by
  classical
  set p : (Circle.S5.Rξ 1 0 0)[X] := X ^ 2 - C (MvPolynomial.X (Sum.inl 0, 0))
  have hp : p.natDegree = 2 := natDegree_X_pow_sub_C _
  have hm : p.Monic := monic_X_pow_sub_C _ (by norm_num)
  have hmap : p.map (MvPolynomial.eval (fun _ => (0 : ℂ))) = X ^ 2 := by
    simp [p]
  refine ⟨fun _ => 0, 0, (Sum.inl 0, 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hm.leadingCoeff]
  · simp only [p] at hmap ⊢; rw [hmap]; simp
  · simp only [p] at hmap ⊢; rw [hmap]; simp
  · simp [p]
  · simp
  · simp only [Fin.prod_univ_one]; rw [hmap, hp]; simp
  · simp
