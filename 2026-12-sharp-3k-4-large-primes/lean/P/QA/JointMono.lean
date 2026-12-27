import P.QA.MonoFrame
import P.QA.SU
import P.Poly.MatrixLie

/-!
# QA/JointMono — the joint monodromy generators of three lists

`jU`, `jR`: the block-diagonal monodromies at `0` and `1` of the three lists (`Fuchs.Dm`, `Fuchs.Rm`); `gU`, `gV` the
generators `U` and `V = U R` as unitary matrices. At mass `1/4`, `Rm` is the quarter reflection of the unit vector
`Fuchs.sv` (`QA.Rm_eq_refl`).
-/

open Matrix Circle CirclePlan.Poly

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ : ℕ}

theorem interlacing_of (X : ArcList m₁) : Interlacing X.b X.e :=
  ⟨X.pos, X.ordered, fun i j => X.wrap j i⟩

/-- the joint monodromy at `0` -/
def jU (T : Trio m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  blk3 (Dm T.A.b) (Dm T.B.b) (Dm T.C.b)

/-- the joint monodromy at `1` -/
def jR (T : Trio m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  blk3 (Rm T.A.b T.A.e) (Rm T.B.b T.B.e) (Rm T.C.b T.C.e)

theorem jU_mem (T : Trio m₁ m₂ m₃) : jU T ∈ unitaryGroup (Idx m₁ m₂ m₃) ℂ :=
  blk3_mem_unitaryGroup (diagonal_mem_unitaryGroup _) (diagonal_mem_unitaryGroup _)
    (diagonal_mem_unitaryGroup _)

theorem jR_mem (T : Trio m₁ m₂ m₃) : jR T ∈ unitaryGroup (Idx m₁ m₂ m₃) ℂ :=
  blk3_mem_unitaryGroup (Rm_mem_unitaryGroup (interlacing_of _)) (Rm_mem_unitaryGroup (interlacing_of _))
    (Rm_mem_unitaryGroup (interlacing_of _))

/-- the generators of the joint monodromy group: `U` and `V = U R` -/
def gU (T : Trio m₁ m₂ m₃) : unitary (Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) := ⟨jU T, jU_mem T⟩
def gV (T : Trio m₁ m₂ m₃) : unitary (Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) :=
  ⟨jU T * jR T, mul_mem (jU_mem T) (jR_mem T)⟩

/-- `σ_z = (z − 1)⁻¹ τ_z` -/
def sig (T : Trio m₁ m₂ m₃) (z : ℂ) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ :=
  (z - 1)⁻¹ • T.tauZ z

section forms

variable {T : Trio m₁ m₂ m₃}

variable (FA : MonoFrame T.A.b T.A.e) (FB : MonoFrame T.B.b T.B.e) (FC : MonoFrame T.C.b T.C.e)

/-- the forms on the two half-planes and across the real point `s` -/
def Fp (z : ℂ) := transform (sig T z) (blk3 (FA.Ψp z) (FB.Ψp z) (FC.Ψp z))
def Fm (z : ℂ) := transform (sig T z) (blk3 (FA.Ψm z) (FB.Ψm z) (FC.Ψm z))
def Fθ (s : ℝ) (z : ℂ) := transform (sig T z) (blk3 (FA.Θ s z) (FB.Θ s z) (FC.Θ s z))

end forms

end Fuchs

namespace QA

open Fuchs

variable {m : ℕ}

theorem ee_quarter : ee (1 / 4) = Complex.I := by
  rw [ee, show (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I]
  simp

theorem star_sv (x y : Fin m → ℝ) : star (sv x y) = sv x y := by ext i; simp [sv]

theorem sum_norm_sv {x y : Fin m → ℝ} (h : Interlacing x y) (hm : 0 < m) : ∑ i, ‖sv x y i‖ ^ 2 = 1 := by
  rw [← h.sum_weight hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (h.weight_pos i).le

theorem Rm_eq_refl {x y : Fin m → ℝ} (hmass : Fuchs.mass x y = 1 / 4) : Rm x y = reflQuarter (sv x y) := by
  rw [Rm, reflQuarter, star_sv, hmass, ee_quarter]

variable {m₁ m₂ m₃ : ℕ}

/-- two lists identified by a unitary map that intertwines the conjugations by `U` and by `V` -/
def Twin {m m' : ℕ} (X : ArcList m) (Y : ArcList m') : Prop :=
  ∃ P : Matrix (Fin m') (Fin m) ℂ, Pᴴ * P = 1 ∧
    (∀ A ∈ suSet m, Dm Y.b * (P * A * Pᴴ) * (Dm Y.b)ᴴ = P * (Dm X.b * A * (Dm X.b)ᴴ) * Pᴴ) ∧
    ∀ A ∈ suSet m, (Dm Y.b * Rm Y.b Y.e) * (P * A * Pᴴ) * (Dm Y.b * Rm Y.b Y.e)ᴴ =
      P * ((Dm X.b * Rm X.b X.e) * A * (Dm X.b * Rm X.b X.e)ᴴ) * Pᴴ

/-- the conclusion of `thm:w3-onelist` for the list `W` -/
def ListSU {m : ℕ} (W : ArcList m) : Prop :=
  (specialUnitaryGroup (Fin m) ℂ : Set (Matrix (Fin m) (Fin m) ℂ)) ⊆
    closure (Submonoid.closure {Dm W.b, Dm W.b * Rm W.b W.e} : Set (Matrix (Fin m) (Fin m) ℂ))

variable (T : Trio m₁ m₂ m₃) in
/-- the standing hypotheses on the three lists -/
structure ListsOK : Prop where
  counts : 3 ≤ m₁ ∧ 3 ≤ m₂ ∧ 3 ≤ m₃
  mA : T.A.mass = 1 / 4
  mB : T.B.mass = 1 / 4
  mC : T.C.mass = 1 / 4
  pA : ListSU T.A
  pB : ListSU T.B
  pC : ListSU T.C

end QA
