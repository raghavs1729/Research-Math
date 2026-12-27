import P.Claim4.Leaf

/-!
# Claim (4) from `Claim4Data`
-/

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the inputs of `Assembly.lean` from the refined data -/
def Claim4Data.toInputs {T : Trio m₁ m₂ m₃} (I : Claim4Data T) : Claim4Inputs T where
  b := T.bGen
  hb := rfl
  bE := T.bEGen
  hbE := rfl
  g := T.gGen
  N := I.N
  N_pos := I.N_pos
  S := I.S
  S_unbounded := I.S_unbounded
  n := I.n
  bE_le_g := T.bE_le_gGen I.leaf
  g_le_b := I.g_le_b
  six := I.six
  upper := I.upper
  count := I.count

/-- **claim (4)** from the refined data -/
theorem claim4_of_data (T : Trio m₁ m₂ m₃) (ha : 1 / 4 < T.A.mass) (I : Claim4Data T) :
    Claim4Stmt T :=
  claim4_of_inputs T ha I.toInputs

end Circle
