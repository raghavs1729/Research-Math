import P.Bridge.Finite.Runs
import P.Bridge.Finite.UnitLoss
import P.Bridge.Finite.W4bDefs

/-!
# Transfer between integer lifts and sets of `ZMod p`

* runs are invariant under `x ↦ u⁻¹(x − t)` with the direction scaled by `u⁻¹`;
* the residues `T mod p` (integers in `[0, p)`) and the image of `T` in `ZMod p` have the same size;
* lifts of `u⁻¹(X − t)`, `u⁻¹(Y − t')` sum to a lift-image of `u⁻¹(X + Y − t − t')`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- The affine map `x ↦ u⁻¹ (x − t)`. -/
def aff (u t : ZMod p) (x : ZMod p) : ZMod p := u⁻¹ * (x - t)

theorem aff_injective {u : ZMod p} (hu : u ≠ 0) (t : ZMod p) : Function.Injective (aff u t) := by
  intro x y h
  unfold aff at h
  have := mul_left_cancel₀ (inv_ne_zero hu) h
  exact sub_left_injective this

theorem aff_sub (u t x d : ZMod p) (hu : u ≠ 0) : aff u t (x - u * d) = aff u t x - d := by
  unfold aff; field_simp; ring

/-- Runs of `u⁻¹(X − t)` in direction `d` are runs of `X` in direction `u d`. -/
theorem runs_aff (X : Finset (ZMod p)) {u : ZMod p} (hu : u ≠ 0) (t d : ZMod p) :
    runs (X.image (aff u t)) d = runs X (u * d) := by
  unfold runs
  rw [← card_image_of_injective (X.filter (fun x => x - u * d ∉ X)) (aff_injective hu t)]
  congr 1
  ext y
  constructor
  · intro hy
    obtain ⟨hy1, hn⟩ := mem_filter.1 hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy1
    exact mem_image.2 ⟨x, mem_filter.2 ⟨hx, fun h' => hn (mem_image.2 ⟨x - u * d, h',
      aff_sub u t x d hu⟩)⟩, rfl⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨hx, hn⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨mem_image.2 ⟨x, hx, rfl⟩, fun h' => hn ?_⟩
    obtain ⟨x', hx', e⟩ := mem_image.1 h'
    have : x' = x - u * d := aff_injective hu t (by rw [e, aff_sub u t x d hu])
    rw [← this]; exact hx'

/-- Residues modulo `p` versus the image in `ZMod p`. -/
theorem card_resid_eq (T : Finset ℤ) :
    (T.image (· % (p : ℤ))).card = (T.image (fun z : ℤ => (z : ZMod p))).card := by
  have h1 : (T.image (· % (p : ℤ))).image (fun z : ℤ => (z : ZMod p)) =
      T.image (fun z : ℤ => (z : ZMod p)) := by
    rw [image_image]; congr 1; funext z; simp
  rw [← h1]; symm
  apply card_image_of_injOn
  intro x hx y hy e
  simp only [coe_image, Set.mem_image] at hx hy
  obtain ⟨x', -, rfl⟩ := hx; obtain ⟨y', -, rfl⟩ := hy
  simp only at e
  have := (ZMod.intCast_eq_intCast_iff' _ _ p).1 e
  rwa [Int.emod_emod_of_dvd _ (dvd_refl _), Int.emod_emod_of_dvd _ (dvd_refl _)] at this

/-- Sums of lifts of affine images. -/
theorem image_add_aff (A B : Finset ℤ) (X Y : Finset (ZMod p)) (u t t' : ZMod p)
    (hA : A.image (fun z : ℤ => (z : ZMod p)) = X.image (aff u t))
    (hB : B.image (fun z : ℤ => (z : ZMod p)) = Y.image (aff u t')) :
    (A + B).image (fun z : ℤ => (z : ZMod p)) = (X + Y).image (aff u (t + t')) := by
  have h1 : (A + B).image (fun z : ℤ => (z : ZMod p)) =
      A.image (fun z : ℤ => (z : ZMod p)) + B.image (fun z : ℤ => (z : ZMod p)) :=
    image_add (Int.castAddHom (ZMod p))
  rw [h1, hA, hB]
  ext z
  simp only [mem_add, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by unfold aff; ring⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by unfold aff; ring⟩

end BridgePlan.Finite
