import P.S45.ChartOneBranch
import P.S45.BranchLibHom
import P.S45.BranchLibResidue

/-!
# S45/ChartOneFinal — `ChartAtOne N` and `DistOne N Dx` from `GraphPt`, `PathBranch`, `HomExists`, (A), (B)

`famAll N b`: the canonical family (`chartFam N b`) with the coefficients `λ_s(e_a)` of all eigenforms appended.
`chartAtOne_of_graphPt`, `distOne_of_graphPt`: the final reductions.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- the canonical family with all eigenform coefficients -/
def famAll {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {r : ℕ}
    (b : Fin r → Idx m₁ m₂ m₃ → 𝕂) : List 𝕂 :=
  chartFam N b ++ ((Finset.univ : Finset (Fin ED.n × Idx m₁ m₂ m₃)).toList.map fun sa => lamC ED sa.1 sa.2)

section Mem

variable {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)

theorem famAll_left {x : 𝕂} (hx : x ∈ chartFam N b) : x ∈ specAlg (listFam (famAll N b)) :=
  mem_specAlg_listFam (List.mem_append_left _ hx)

theorem famAll_lam (s : Fin ED.n) (a : Idx m₁ m₂ m₃) : lamC ED s a ∈ specAlg (listFam (famAll N b)) :=
  mem_specAlg_listFam (List.mem_append_right _
    (List.mem_map.2 ⟨(s, a), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩))

end Mem

/-- **`ChartAtOne N` from `GraphPt`, `PathBranch`, `HomExists`, `CurveKerMax` and `PtJointSpan`** -/
theorem chartAtOne_of_graphPt (hU : UnitaryRankBound) (hstrip : StripTheorem) (hHom : HomExists m₁ m₂ m₃)
    (hPath : PathBranch m₁ m₂ m₃) (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ) (hA : CurveKerMax MM.T G)
    (N : DistNormal ED s₀) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hbK : ∀ j, b j ∈ jointSpace 𝕂 MM.T (ED.lam s₀))
    (hB : PtJointSpan MM.T G ED s₀ (listFam (famAll N b)) (famAll_lam N b) b
      (fun j a => famAll_left N b (b_mem_chartFam N b j a))) :
    ChartAtOne N :=
  chartAtOne_of_branch' hU hstrip MM S3d.Rsp G hG hsep N (listFam (famAll N b))
    (famAll_left N b (head_mem_chartFam N b (by simp))) (famAll_left N b (head_mem_chartFam N b (by simp)))
    (fun i a => famAll_left N b (nu_mem_chartFam N b i a)) (famAll_left N b (head_mem_chartFam N b (by simp)))
    b _ hbK
    (chartCurveBranch_of AlgBranch.holFDeriv hHom hPath MM S3d G hG hsep ED sℓ hGP s₀ hs₀ hA _
      (famAll_left N b (head_mem_chartFam N b (by simp))) (famAll_lam N b) b _ hB)

/-- **`DistOne N Dx` from `PuiseuxAtOne`, `ResidueBridge`, `GraphPt`, `PathBranch`, `HomExists`, (A), (B)** -/
theorem distOne_of_graphPt (hU : UnitaryRankBound) (hstrip : StripTheorem) (hHom : HomExists m₁ m₂ m₃)
    (hPath : PathBranch m₁ m₂ m₃) (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ) (hA : CurveKerMax MM.T G)
    (N : DistNormal ED s₀) {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx)
    (hP : PuiseuxAtOne m₁ m₂ m₃) (hR : ResidueBridge m₁ m₂ m₃) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hbK : ∀ j, b j ∈ jointSpace 𝕂 MM.T (ED.lam s₀))
    (hB : PtJointSpan MM.T G ED s₀ (listFam (famAll N b)) (famAll_lam N b) b
      (fun j a => famAll_left N b (b_mem_chartFam N b j a))) :
    Nonempty (DistOne N Dx) :=
  distOne_of_bridges N hDx hP hR
    (chartAtOne_of_graphPt hU hstrip hHom hPath MM S3d G hG hsep hGP hs₀ hA N b hbK hB)

end S45

end Circle

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

theorem homExists_c1 (m₁ m₂ m₃ : ℕ) : HomExists m₁ m₂ m₃ := BranchLib.homExists m₁ m₂ m₃

/-- **`DistOne N Dx` with `HomExists` and `PathBranch` discharged** -/
theorem distOne_of_graphPt' (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ) (hA : CurveKerMax MM.T G)
    (N : DistNormal ED s₀) {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    (hP : PuiseuxAtOne m₁ m₂ m₃) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)
    (hbK : ∀ j, b j ∈ jointSpace (Kbar m₁ m₂ m₃) MM.T (ED.lam s₀))
    (hB : PtJointSpan MM.T G ED s₀ (listFam (famAll N b)) (famAll_lam N b) b
      (fun j a => famAll_left N b (b_mem_chartFam N b j a))) :
    Nonempty (DistOne N Dx) :=
  distOne_of_graphPt hU hstrip (homExists_c1 m₁ m₂ m₃) (pathBranch m₁ m₂ m₃) MM S3d G hG hsep hGP hs₀ hA N hDx hP
    (BranchLib.residueBridge_of_puiseux hP) b hbK hB

end S45

end Circle

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- **`DistOne N Dx` from `GraphPt`, (A) and (B) for curves inside generic sub-charts** (`Φ` on generic
sub-charts; `HomExists`, `PathBranch`, `ResidueBridge` discharged) -/
theorem distOne_of_graphPtG {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hΦG : OnGenSub G Φ)
    {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ) (hA : CurveKerMaxG Φ MM.T G)
    (N : DistNormal ED s₀) {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    (hP : PuiseuxAtOne m₁ m₂ m₃) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)
    (hbK : ∀ j, b j ∈ jointSpace (Kbar m₁ m₂ m₃) MM.T (ED.lam s₀))
    (hB : PtJointSpanG Φ MM.T G ED s₀ (listFam (famAll N b)) (famAll_lam N b) b
      (fun j a => famAll_left N b (b_mem_chartFam N b j a))) :
    Nonempty (DistOne N Dx) :=
  distOne_of_bridges N hDx hP (BranchLib.residueBridge_of_puiseux hP)
    (chartAtOne_of_branchG AlgBranch.holFDeriv hU hstrip MM S3d.Rsp G hG hsep N (listFam (famAll N b))
      (famAll_left N b (head_mem_chartFam N b (by simp))) (famAll_left N b (head_mem_chartFam N b (by simp)))
      (fun i a => famAll_left N b (nu_mem_chartFam N b i a)) (famAll_left N b (head_mem_chartFam N b (by simp)))
      b _ hbK hΦG
      (chartCurveBranchG_of AlgBranch.holFDeriv (homExists_c1 m₁ m₂ m₃) (pathBranch m₁ m₂ m₃) MM S3d G hG hsep
        ED sℓ hGP s₀ hs₀ hA _ (famAll_left N b (head_mem_chartFam N b (by simp))) (famAll_lam N b) b _ hB))

end S45

end Circle
