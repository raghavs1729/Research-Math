import P.S45.QPBRam
import P.S45.OnePoleGrid0

/-!
# S45/QPerBranch — **`QPerBranchK` proved**

the frozen statement `Sep.QPerBranchK` (`P/S45/QOnePoleGlue.lean`): part (a) is `perBranch_a`, part (b) is
`perBranch_b` (both in this folder), at every admissible `Q` for which the closed list grids exist
(`QC.exists_listGrid`) and the closed grid matrix is nondegenerate (`gridNondeg_trio`).
-/

noncomputable section

namespace Circle

namespace S45

namespace Sep

/-- **`QPerBranchK`** -/
theorem qPerBranchK : QPerBranchK := by
  intro m₁ m₂ m₃ QM S3 ED hd i₀ _hd1 hpol _hΔ
  obtain ⟨q₁, hq₁, HG⟩ := QC.exists_listGrid QM
  obtain ⟨Q₅, H5⟩ := gridNondeg_trio QM.T clC
  refine ⟨q₁, Q₅, hq₁, fun Q _ hadm hQ kQ c hU _hK s _hs => ?_⟩
  have hG : ∀ l, QC.ListGrid QM Q l := HG Q hadm
  have hdet : (GA QM.T Q clC).det ≠ 0 := (H5 Q hQ).1
  have hQ4 : ⌊QM.T.A.mass * Q⌋₊ = Q / 4 := by
    rw [QM.massA, show (1 / 4 : ℝ) * Q = (Q : ℝ) / 4 by ring]
    exact Nat.floor_div_eq_div Q 4
  set lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉
  set hi : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + (kQ : ℤ)
  have hY : qWinField QM.T Q kQ c = fieldXRange QM.T Q lo hi c := rfl
  rw [hY] at hU ⊢
  refine ⟨?_, ?_⟩
  · intro κ Ω _ ι ψb Γ _ w hD hp κ' Ω' _ ι' ψb' Γ' _ w' hD' hp' x
    exact perBranch_a QM S3 ED hd i₀ hpol _ Q hG hQ4 hdet lo hi c hU s hD hp hD' hp' x
  · intro κ Ω _ ι ψb Γ _ w hD hp x hx
    exact perBranch_b QM S3 ED hd i₀ hpol _ Q hG hQ4 hdet lo hi c hU hD s hp x hx

end Sep

end S45

end Circle

#print axioms Circle.S45.Sep.qPerBranchK
