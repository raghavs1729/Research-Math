import P.Bridge.Cited.G41Assm
import P.Bridge.Cited.G41Case1

/-!
# Grynkiewicz's Theorem 4.1: the core and the body of `Finite.Gry41Hyp`, with no hypothesis

* `G41.g41core3 : G41.G41Core3`: from `g41core3_of_blocks` with all blocks proved (`l411`, `l412`,
  `l413 l410`, `l414 l410`, `small3`, `case1s` (file `G41Case1`), `case3s`);
* `gry41Body : Gry41Body` (the body of `Finite.Gry41Hyp`, verbatim), through `gry41Body_of_core3`.
-/

namespace BridgePlan.Cited

/-- **`G41Core3`** (the core of Grynkiewicz's Theorem 4.1), proved. -/
theorem G41.g41core3 : G41.G41Core3 :=
  G41.g41core3_of_blocks G41.l411 G41.l412 (G41.l413 G41.l410) (G41.l414 G41.l410) G41.small3
    G41.case1s G41.case3s

/-- **The body of `Finite.Gry41Hyp`**, proved. -/
theorem gry41Body : Gry41Body := gry41Body_of_core3 G41.g41core3

/-- The same through the last open-block form. -/
example : Gry41Body := gry41Body_of_one G41.case1s

end BridgePlan.Cited
