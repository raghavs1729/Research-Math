/-
Shared definitions for the small-excess development (smallexcess/notes/lean-plan.md).

* `ov X t = |X ∩ (X + t)|` (the same set as in `Extremal.overlap_le`);
* `runs X d = |(X + d) \ X|`, the number of maximal progressions of difference `d` in `X`
  when `X ≠ G` (each run contributes exactly one element of `(X + d) \ X`, its successor end).
-/
import LowDensity.Extremal

open Finset
open scoped Pointwise

namespace LowDensity.SmallExcess

variable {p : ℕ} [Fact p.Prime]

/-- `|X ∩ (X + t)|`. -/
def ov (X : Finset (ZMod p)) (t : ZMod p) : ℕ := (X ∩ X.image (fun x => x + t)).card

/-- `|(X + d) \ X|`: the number of runs of `X` in step `d` (for `X ≠ G`). -/
def runs (X : Finset (ZMod p)) (d : ZMod p) : ℕ := ((X.image (fun x => x + d)) \ X).card

theorem ov_add_runs (X : Finset (ZMod p)) (d : ZMod p) : ov X d + runs X d = X.card := by
  classical
  unfold ov runs
  have himg : (X.image (fun x => x + d)).card = X.card :=
    Finset.card_image_of_injective _ (add_left_injective d)
  have h := Finset.card_sdiff_add_card_inter (X.image (fun x => x + d)) X
  rw [himg] at h
  rw [Finset.inter_comm] at h
  omega

end LowDensity.SmallExcess

#print axioms LowDensity.SmallExcess.ov_add_runs
