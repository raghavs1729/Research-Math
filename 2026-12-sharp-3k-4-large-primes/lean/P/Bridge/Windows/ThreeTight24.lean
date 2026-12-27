import P.Bridge.Windows.ThreeTight23

/-!
# Three tight cores, case B: reduction to constant profiles and a remote statement (w5 Step 9)

`bigL_of_strict`, `bigU_of_strict`: a strictly end-dense part has a large end fibre.
`caseB1`: if one of the six exterior parts is strictly end-dense, all six are full (propagation), the
sides contain the `χ`-bands `(0,s/2)`, `(1/4+s/2,1/2)`, and the traces lie in closed semicircles of `χ`
(no remote point) or of `3χ` (`s ∈ [1/6,1/3]`), unless a trace has a remote point (`RemoteStmtB1`).
`extStmt2_of`: case B from `RemoteStmtB1` and `ConstExtStmt` (all six profiles constant).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

attribute [local instance] compact_kerIn

/-- Lower strictness. -/
def SL (q : Amb) (P : Set Amb) : Prop :=
  ∀ e, 0 < e → e < theta χ q - 1 / 2 → e < 2 * hm hG χ P (Icc 0 e)

/-- Upper strictness. -/
def SU (q : Amb) (P : Set Amb) : Prop :=
  ∀ e, 0 < e → e < 1 - theta χ q → e < 2 * hm hG χ P (Icc (1 / 2 - e) (1 / 2))

/-- Lower constancy. -/
def CL (q : Amb) (P : Set Amb) : Prop :=
  ∀ a b, 0 ≤ a → a ≤ b → b ≤ theta χ q - 1 / 2 → hm hG χ P (Icc a b) = (b - a) / 2

/-- Upper constancy. -/
def CU (q : Amb) (P : Set Amb) : Prop :=
  ∀ a b, theta χ q - 1 / 2 ≤ a → a ≤ b → b ≤ 1 / 2 → hm hG χ P (Icc a b) = (b - a) / 2

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- **Strict lower part ⇒ large fibre over `0`.** -/
lemma bigL_of_strict (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP)
    (hNreg : N ⊆ closure (gint hG.L.G N)) (hNb : ∀ x ∈ N, theta χ x ∈ Icc 0 (1 / 2))
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L) {u : Amb} (hu : u ∈ N)
    (huθ : theta χ u = 1 / 2)
    (hmP : hm hG χ P (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hmL : hm hG χ L (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hs : SL (hG := hG) (χ := χ) q P) :
    ENNReal.ofReal (1 / 2) < haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) 0 P) := by
  have hH := D.hyp_low_ext ht hP hL hPG hNG hPK hNreg hNb hLn hT hu huθ hmP hmL
  have h1 := theta_lt_one χ q
  have hθ0 : theta χ (0 : Amb) = 0 := theta_eq_of_chi χ le_rfl one_pos (by rw [map_zero]; simp)
  refine D.big_end_fibre hP hH (by linarith) hG.L.G.zero_mem (fun e he heD => ?_) (fun e he heD => ?_)
  · refine ⟨0, e, le_rfl, he, by linarith, by ring, fun φ hφ => ?_, ?_⟩
    · rw [hθ0, sub_zero, abs_lt]; constructor <;> linarith [hφ.1, hφ.2]
    · rw [sub_sub_cancel, sub_self, ← hm_Ioo_eq_Icc hG D.surj P hP.measurableSet he]
      unfold hm; rw [inter_comm]
  · rw [sub_sub_cancel, sub_self]; exact hs e he heD

/-- **Strict upper part ⇒ large fibre over `u`.** -/
lemma bigU_of_strict (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP) (hN0 : (0 : Amb) ∈ N)
    (hNreg : N ⊆ closure (gint hG.L.G N)) (hNb : ∀ x ∈ N, theta χ x ∈ Icc 0 (1 / 2))
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L)
    (hmP : hm hG χ P (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hmL : hm hG χ L (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    {uP : Amb} (huP : uP ∈ hG.L.G) (huPθ : theta χ uP = 1 / 2)
    (hs : SU (hG := hG) (χ := χ) q P) :
    ENNReal.ofReal (1 / 2) < haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) uP P) := by
  have hH := D.hyp_up_ext ht hP hL hPG hNG hPK hN0 hNreg hNb hLn hT hmP hmL
  have h1 := theta_lt_one χ q
  refine D.big_end_fibre hP hH (by linarith) huP (fun e he heD => ?_) (fun e he heD => ?_)
  · refine ⟨1 / 2 - e, 1 / 2, by linarith, by linarith, by norm_num, by ring, fun φ hφ => ?_, ?_⟩
    · rw [huPθ, abs_lt]; constructor <;> linarith [hφ.1, hφ.2]
    · rw [show theta χ q - 1 / 2 + (1 / 2 - (theta χ q - 1 / 2) - e) = 1 / 2 - e by ring,
        show theta χ q - 1 / 2 + (1 / 2 - (theta χ q - 1 / 2)) = 1 / 2 by ring,
        ← hm_Ioo_eq_Icc hG D.surj P hP.measurableSet (by linarith)]
      unfold hm; rw [inter_comm]
  · rw [show theta χ q - 1 / 2 + (1 / 2 - (theta χ q - 1 / 2) - e) = 1 / 2 - e by ring,
      show theta χ q - 1 / 2 + (1 / 2 - (theta χ q - 1 / 2)) = 1 / 2 by ring]
    exact hs e he (by linarith)

end T3Data

end BridgePlan.Windows
