import P.S3.DegreeC5Main
import P.S45.AlgBranchDeg3

/-!
# S3/DegreeC5Glue — step 5 closed: `OrdLocal` and `OrdBound` for `ED` with all `d ≥ 1` (w2-a6 l.942–944)

This file needs block A's files `P/S45/AlgBranch{Charp,Deg1,Deg2a,Deg2,Deg2b,Deg3}.lean`
next to this tree; with them it compiles (standard axioms):
* `linkPsi_of`, `rootsLink_of`: the link `ι (fSec c sec) = e_j(Σ_a Y_a ψ̄(λ_t e_a))` (block A's `coeff_transfer` at the
  field of a section, as inside its `step3_core`) and the roots (`jac_core`);
* `ordLocal_of : (∀ s, 1 ≤ ED.d s) → OrdLocal MM S3 ED`;
* `ordBound_of : (∀ s, 1 ≤ ED.d s) → OrdBound MM S3 ED` (`C = 0`).

Statement finding (as for steps 2–3): `OrdLocal`, `OrdBound` quantify over every `ED`; for a form with `d = 0` the root is
unconstrained, so they are proved for `ED` with all `d ≥ 1`, which is how `StepsInput` uses them.
-/

open MvPolynomial Circle S3 S3.PV Matrix
open Circle.Trio (KT varT varX)

noncomputable section

namespace S3.O15.C5

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "D" => Idx m₁ m₂ m₃
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

/-- the link at one frame: `ι (fSec c sec)` is the elementary symmetric function of the orbit values -/
theorem link_core (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (Rsp : SeparatedResponse m₁ m₂ m₃) (L dF k : ℕ)
    (hQ : IK.QInt T Q) (hbal : T.Balanced) (hav : T.LiftAvoid) (hL : 2 * m₃ + 1 ≤ L) (hk : L ≤ k)
    (ED : EigenData T) (ψb : Kb →+* AlgebraicClosure (KT m₁ m₂ m₃))
    (hψ : ∀ y : K, ψb (algebraMap K Kb y) = algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)) (IK.psiQ Q y))
    (s : Fin ED.n) (j : ℕ) {c : MvPolynomial D K} (hc : CoeffPoly ED s j c) {sec : D → ℤ → Rp}
    (hsec : sec ∈ T.GammaSet Rsp Q clO L dF k) :
    algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)) (fSec T Q c sec) =
      ((orbitFinset ED s).val.map fun t => ∑ a, algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃))
        (T.fieldX Q clO sec a) * ψb (ED.lam t (Pi.single a 1))).esymm j := by
  classical
  set ι := algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃))
  set Y := T.fieldX Q clO sec
  set YF : D → AlgebraicClosure (KT m₁ m₂ m₃) := fun a => ι (Y a)
  have h := AlgB.coeff_transfer ψb ED (Y := YF) ?_ hc
  · rw [fSec, eval_map, hom_eval₂]
    refine Eq.trans ?_ h
    congr 1
    exact RingHom.ext fun y => (hψ y).symm
  · have h0 := IK.fieldX_mem_ker T Q Rsp L dF k hQ hbal hav hL hk hsec
    have hom : ((omegaGen T).map fun y => ψb (algebraMap K Kb y)) =
        (contract (T.tauZ ((varT : KT m₁ m₂ m₃) ^ Q)) varX).map ι := by
      ext v w'; rw [Matrix.map_apply, Matrix.map_apply, ← AlgB.psiQ_omega T Q, Matrix.map_apply]; exact hψ _
    rw [hom]
    funext v
    have := congrArg ι (congrFun h0 v)
    simpa [mulVec, dotProduct, map_sum, map_mul, YF, Y] using this

/-- **the link at every gap frame** -/
theorem linkPsi_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : LinkPsi MM S3 ED := by
  intro dF L q₀ _ hL η hη
  obtain ⟨Q₁, hQ₁⟩ := AlgB.frame_aux MM.T L hη
  refine ⟨Q₁, fun Q _ hQ _ hI k hk _ _ => ?_⟩
  obtain ⟨hLk, -⟩ := hQ₁ Q hQ hI k hk
  obtain ⟨ψb, hψ⟩ := AlgB.exists_psib (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q
  exact ⟨ψb, hψ, fun s j _ _ c hc sec hsec =>
    link_core MM.T Q S3.Rsp L dF k hI MM.balanced MM.liftAvoid hL hLk ED ψb hψ s j hc hsec⟩

theorem rootsLink_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (hd : ∀ s, 1 ≤ ED.d s) : RootsLink MM S3 ED :=
  rootsLink_of_jac (AlgB.jacDivides_of MM S3 ED hd) (linkPsi_of MM S3 ED)

/-- **step 5, local form**, for `ED` with all `d ≥ 1` -/
theorem ordLocal_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (hd : ∀ s, 1 ≤ ED.d s) : OrdLocal MM S3 ED :=
  ordLocal_of_roots (rootsLink_of MM S3 ED hd)

/-- **step 5** (`OrdBound`, with `C = 0`), for `ED` with all `d ≥ 1` -/
theorem ordBound_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (hd : ∀ s, 1 ≤ ED.d s) : OrdBound MM S3 ED :=
  ordBound_of_local (ordLocal_of MM S3 ED hd)

end S3.O15.C5

#print axioms S3.O15.C5.linkPsi_of
#print axioms S3.O15.C5.ordLocal_of
#print axioms S3.O15.C5.ordBound_of
