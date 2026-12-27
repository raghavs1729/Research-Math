import P.QC.QC2CPMain
import P.QC.CP1Check
import P.QC.QIntFinal
import P.QPol.Main

/-!
# QC/QC2CPJoin — `lem:w3-cp` (`QuarterCP`), join of the branches

Proved here (compiles, standard axioms): `quarterCP_proved` (`QuarterCP` from `Nonempty (S3Data QM.T)` alone, with
`S3.QP.quarterPolarExists`, `S3.QP.quarterPolarB`) and `quarterCP_join` — `QuarterCP` from `QC2.QuarterPolarExists`,
`QC2.QuarterPolarB` (the two inputs of `lem:w3-integral`, `QInt.quarterIntegral_of`) and `Nonempty (S3Data QM.T)`.
Step 1 is `CP1.cpStep1`; steps 2, 2h, 3, 4a, the block-`SL` step and the group closure are in `QC2CPMain.lean`.
-/

namespace Circle.QC2.CP

/-- **`lem:w3-cp`** -/
theorem quarterCP_join (hE : QC2.QuarterPolarExists) (hb : QC2.QuarterPolarB)
    (hSD : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), Nonempty (S3Data QM.T)) : QuarterCP :=
  quarterCP_of_1 CP1.cpStep1 (QInt.quarterIntegral_of hE hb) hSD

/-- **`lem:w3-cp`**, with `Nonempty (S3Data QM.T)` as the only hypothesis -/
theorem quarterCP_proved
    (hSD : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), Nonempty (S3Data QM.T)) : QuarterCP :=
  quarterCP_join S3.QP.quarterPolarExists S3.QP.quarterPolarB hSD

end Circle.QC2.CP

#print axioms Circle.QC2.CP.quarterCP_join
#print axioms Circle.QC2.CP.quarterCP_proved
