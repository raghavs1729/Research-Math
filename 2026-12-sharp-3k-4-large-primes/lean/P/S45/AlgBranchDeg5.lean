import P.S45.AlgBranchDeg4
import P.S3.DegreeC4

/-!
# S45/AlgBranchDeg5 — `Step4One` (pole order `≤ j` at `T = 1`) and the roots link for step 5

* `step4One_of : (∀ s, 1 ≤ ED.d s) → Step4One MM S3 ED` (statement of `P/S3/DegreeC4.lean`): the case
  `u = 1` of `step4B_core` (`T = 1` is a simple zero of `det G_l`, as every zero is: `rootMult_det_P0`).
* `roots_link`: the orbit coefficient at a section is `e_j` of a multiset of roots of `χ(JacX)` (the content of `hroot`,
  `hf` in `step3_core`), for the consumers of step 5.
-/

open MvPolynomial Circle S3 S3.PV Matrix
open Circle.Trio (KT varT varX)

noncomputable section

namespace S3.O15.AlgB

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "D" => Idx m₁ m₂ m₃
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

/-- **`Step4One`** for every `ED` with all `d ≥ 1` -/
theorem step4One_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (hd : ∀ s, 1 ≤ ED.d s) : Step4One MM S3 ED := by
  intro dF L q₀ _ hL η hη
  obtain ⟨Q₁, hQ₁⟩ := frame_aux MM.T L hη
  refine ⟨Q₁, fun Q _ hQ _ hI k hk _ _ s j _ _ c hc sec hsec => ?_⟩
  obtain ⟨hLk, hne⟩ := hQ₁ Q hQ hI k hk
  have h := step4B_core MM.T Q S3.Rsp L dF k hI MM.balanced MM.liftAvoid hL hLk hne ED hd s j hc hsec 1
  rwa [Units.val_one] at h

/-- **the roots link**: `ι(f) = e_j(μ)` for a multiset `μ` of roots of `χ(JacX)` (in `\overline{K_T}`) -/
theorem roots_link (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (Rsp : SeparatedResponse m₁ m₂ m₃) (L dF k : ℕ)
    (hQ : IK.QInt T Q) (hbal : T.Balanced) (hav : T.LiftAvoid) (hL : 2 * m₃ + 1 ≤ L) (hk : L ≤ k)
    (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty) (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) (s : Fin ED.n) (j : ℕ)
    {c : MvPolynomial D K} (hc : CoeffPoly ED s j c) {sec : D → ℤ → Rp} (hsec : sec ∈ T.GammaSet Rsp Q clO L dF k) :
    ∃ μ : Multiset (AlgebraicClosure (KT m₁ m₂ m₃)),
      (∀ x ∈ μ, ((JacX T Q sec).charpoly.map (algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)))).eval x = 0) ∧
      algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)) (fSec T Q c sec) = μ.esymm j := by
  classical
  obtain ⟨ψb, hψ⟩ := exists_psib (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q
  have hdvd := jac_core T Q Rsp L dF k hQ hbal hav hL hk hne ED hd ψb hψ s hsec
  set ι := algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃))
  set Y := T.fieldX Q clO sec
  set YF : D → AlgebraicClosure (KT m₁ m₂ m₃) := fun a => ι (Y a)
  set μ : Fin ED.n → AlgebraicClosure (KT m₁ m₂ m₃) := fun t => mu ψb ED t YF
  refine ⟨(orbitFinset ED s).val.map μ, fun x hx => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨g, hg⟩ := dvd_trans (Finset.dvd_prod_of_mem _ ht) hdvd
    rw [hg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    simp [μ, mu, YF, ι]
  · rw [← coeff_transfer ψb ED (Y := YF) ?_ hc]
    · rw [fSec, eval_map, hom_eval₂]
      congr 1
      exact RingHom.ext fun y => (hψ y).symm
    · have h0 := IK.fieldX_mem_ker T Q Rsp L dF k hQ hbal hav hL hk hsec
      have hom : ((omegaGen T).map fun y => ψb (algebraMap K Kb y)) =
          (contract (T.tauZ ((varT : KT m₁ m₂ m₃) ^ Q)) varX).map ι := by
        ext v w'; rw [Matrix.map_apply, Matrix.map_apply, ← psiQ_omega T Q, Matrix.map_apply]; exact hψ _
      rw [hom]
      funext v
      have := congrArg ι (congrFun h0 v)
      simpa [mulVec, dotProduct, map_sum, map_mul, YF, Y] using this

end S3.O15.AlgB
