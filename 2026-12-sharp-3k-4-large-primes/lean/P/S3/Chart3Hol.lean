import P.S3.Chart0Holo2
import P.S3.ChartNormalGen

/-!
# S3/Chart3Hol — the library fact `S3.HolFDeriv` (Hörmander §2.2), proved

`S3.HolFDeriv` (P/S3/ChartNormalGen.lean, a hypothesis of `normalMaps_sub`, `normalMaps_generic`, `GoodPt.hess2`, …)
is `holo_fderiv_differentiableOn` (P/S3/Chart0Holo2.lean) on `Fin n → ℂ`.
-/

namespace S3.CZ

theorem holFDeriv_proof : S3.HolFDeriv := fun _ _ _ hU hf => holo_fderiv_differentiableOn hU hf

end S3.CZ
