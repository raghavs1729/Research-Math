import P.Bridge.Triple3.Data.All33

/-!
# `Pair3R10` without the named input `Triple3R10`

`Finite2.pair3R10_of_data` with `Triple3R10` discharged by `Triple3.triple3R10`: the statement
`pair3` for `10 ≤ r` from `rigid_rational`, `diam_pair`, `torus` (for `10 ≤ r`) and the certificate data
`AllVerdictsB 3 4`, `AllVerdictsB 3 5` (proved in `Finite2/Data/All34.lean`, `All35.lean`).
-/

namespace BridgePlan.Triple3

open BridgePlan.Finite2

theorem pair3R10_of_data34_35 (hR : RigidH) (hD : DiamPairH) (hT : TorusR10)
    (h34 : AllVerdictsB 3 4) (h35 : AllVerdictsB 3 5) : Pair3R10 :=
  pair3R10_of_data hR hD hT (triple3R10 hR hD) h34 h35

end BridgePlan.Triple3
