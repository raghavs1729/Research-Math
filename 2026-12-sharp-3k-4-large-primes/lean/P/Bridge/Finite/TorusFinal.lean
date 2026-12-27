import P.Bridge.Finite.TorusMain
import P.Bridge.Finite.W4bHyps

/-!
# TORUS: final forms, and `FourRunsHyp` from four runs at `r ≥ 10`

* `TorusR10` (the input of the same name of `Finite2.four_runs_r10`, restated here with the same
  body): proved from `rigid_rational` (`torusR10_of_planner`) or from its named inputs
  (`torusR10_proof`).
* Statement finding: the auxiliary `torus` has no hypothesis on `r`; the paper proves it for `r ≥ 1`
  (w9-torus.tex: "with `r = r(T) ≥ 1`"). `torus_of_r1` gives the auxiliary statement at a prime where
  every extremal failure has `r ≥ 1` (by Lemma `w9-small`, `r ≤ 0` is solved).
* `fourRunsHyp_of_r10`: all extremal failures at one prime have the same `r` (`Extremal.least`), so
  `FourRunsHyp p` (no hypothesis on `r`, as used in the chain) follows from four runs for `r ≥ 10`
  (`FourRunsR10`, the conclusion of `Finite2.four_runs_r10`) as soon as one extremal failure at `p`
  has `r ≥ 10`.
-/

open Finset

namespace BridgePlan.Finite.Torus

open LowDensity

set_option linter.unusedSectionVars false

/-- `torus` (2.2) for `10 ≤ r` (same body as `Finite2.TorusR10`). -/
def TorusR10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → 10 ≤ trioR A B C →
    ∀ d : ZMod p, d ≠ 0 → 3 ≤ BridgePlan.runs A d

/-- Four runs for `10 ≤ r`: the conclusion of `Finite2.four_runs_r10` (`four_runs_of_planner`). -/
def FourRunsR10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → 10 ≤ trioR A B C →
    ∀ d : ZMod p, d ≠ 0 → 4 ≤ BridgePlan.runs A d

/-- **TORUS, `r ≥ 10`**, from `rigid_rational`. -/
theorem torusR10_of_planner (hR : BridgePlan.rigid_rationalStatement) : TorusR10 :=
  fun _ _ _ _ _ h hr d hd => torus_r1 (rigidRatAt_of_planner hR) h (by omega) d hd

/-- **TORUS, `r ≥ 10`**, from the named inputs of `rigid_rational_proof`. -/
theorem torusR10_proof (hV : ∀ (p : ℕ) [Fact p.Prime], VosperHyp p) (hI : IntDiamHyp)
    (hN : ∀ (p : ℕ) [Fact p.Prime], NoIntIsoHyp p) : TorusR10 :=
  fun p _ _ _ _ h hr d hd => torus_r1_proof (hV p) hI (hN p) h (by omega) d hd

/-- The auxiliary `torus` at a prime where every extremal failure has `r ≥ 1`. -/
theorem torus_of_r1 {p : ℕ} [Fact p.Prime] (hR : RigidRatAt p)
    (h1 : ∀ A B C : Finset (ZMod p), Extremal A B C → 1 ≤ trioR A B C)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (d : ZMod p) (hd : d ≠ 0) :
    3 ≤ BridgePlan.runs A d :=
  torus_r1 hR h (h1 A B C h) d hd

/-- Two extremal failures at one prime have the same `r`. -/
theorem trioR_extremal_eq {p : ℕ} [Fact p.Prime] {A B C X Y Z : Finset (ZMod p)}
    (h : Extremal A B C) (h' : Extremal X Y Z) : trioR X Y Z = trioR A B C :=
  le_antisymm (h'.least A B C h.bad) (h.least X Y Z h'.bad)

/-- **`FourRunsHyp p` from four runs at `r ≥ 10`.** -/
theorem fourRunsHyp_of_r10 (hF : FourRunsR10) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (h : Extremal A B C) (hr : 10 ≤ trioR A B C) : FourRunsHyp p := by
  intro X Y Z h' d hd
  have e := trioR_extremal_eq h h'
  refine ⟨hF p X Y Z h' (by omega) d hd, hF p Y X Z h'.swap12 ?_ d hd⟩
  rw [trioR_swap12]; omega

end BridgePlan.Finite.Torus
