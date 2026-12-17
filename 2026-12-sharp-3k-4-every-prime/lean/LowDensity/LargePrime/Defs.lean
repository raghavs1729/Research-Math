/-
Shared definitions for the large-prime theorem (T63): overlap counts, Fourier coefficients of sets,
and the three polynomials of `largeprime/T63-fourier.md` §1.
-/
import LowDensity.Covariance

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- The overlap count `ρ_X(t) = |X ∩ (X + t)|` (the quantity bounded by `Extremal.overlap_le`). -/
def ovl (X : Finset (ZMod p)) (t : ZMod p) : ℕ := (X ∩ X.image (fun x => x + t)).card

/-- The Fourier coefficient `X̂(k) = ∑_{x ∈ X} e(kx/p)`. -/
noncomputable def fhat (X : Finset (ZMod p)) (k : ZMod p) : ℂ := ∑ x ∈ X, chi k x

theorem ovl_zero (X : Finset (ZMod p)) : ovl X 0 = X.card := by
  unfold ovl
  have : X.image (fun x => x + (0 : ZMod p)) = X := by ext x; simp
  rw [this, Finset.inter_self]

theorem ovl_le_card (X : Finset (ZMod p)) (t : ZMod p) : ovl X t ≤ X.card :=
  Finset.card_le_card Finset.inter_subset_left

/-- `ovl X t` counts the pairs `(x, x') ∈ X × X` with `x - x' = t`. -/
theorem ovl_eq_card_pairs (X : Finset (ZMod p)) (t : ZMod p) :
    ovl X t = ((X ×ˢ X).filter (fun w => w.1 - w.2 = t)).card := by
  classical
  unfold ovl
  refine (Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_).symm
  · intro w hw
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hw
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp h1
    exact Finset.mem_inter.mpr ⟨hx, Finset.mem_image.mpr ⟨w.2, hy, by rw [← h2]; ring⟩⟩
  · intro w hw w' hw' he
    have h2 := (Finset.mem_filter.mp hw).2
    have h2' := (Finset.mem_filter.mp hw').2
    refine Prod.ext he ?_
    have e1 : w.2 = w.1 - t := by rw [← h2]; ring
    have e2 : w'.2 = w'.1 - t := by rw [← h2']; ring
    rw [e1, e2, he]
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
    exact ⟨(y + t, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1, hy⟩, by ring⟩, rfl⟩

theorem sum_ovl (X : Finset (ZMod p)) : ∑ t : ZMod p, ovl X t = X.card ^ 2 := by
  classical
  simp only [ovl_eq_card_pairs]
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _), Finset.card_product, sq]

theorem ovl_pos_iff (X : Finset (ZMod p)) (t : ZMod p) : 0 < ovl X t ↔ t ∈ X - X := by
  classical
  rw [ovl_eq_card_pairs, Finset.card_pos, Finset.mem_sub]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hw
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp h1
    exact ⟨w.1, hx, w.2, hy, h2⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h⟩⟩

theorem norm_fhat_le (X : Finset (ZMod p)) (k : ZMod p) : ‖fhat X k‖ ≤ X.card :=
  norm_sum_chi_le k X

theorem fhat_zero (X : Finset (ZMod p)) : fhat X 0 = X.card := by
  unfold fhat chi
  simp

/-- `F(t)`: the number of triples `(a, b, c) ∈ A × B × C` with `a + b + c = t`. -/
def trip (A B C : Finset (ZMod p)) (t : ZMod p) : ℕ :=
  ((A ×ˢ B ×ˢ C).filter (fun x => x.1 + x.2.1 + x.2.2 = t)).card

/-- The shifted union `X ∪ (X + d)`. -/
def shU (X : Finset (ZMod p)) (d : ZMod p) : Finset (ZMod p) := X ∪ X.image (fun x => x + d)

/-! ### The polynomials of T63-fourier §1 (with `s = a + b + r`, `ℓ = a - 3`, `c₀ = 1/50`) -/

/-- `Λ(a, b, r)`. -/
noncomputable def lam63 (a b r : ℝ) : ℝ :=
  (a + b + r) ^ 2 - 2 * a ^ 2 - 2 * b ^ 2 + 2 * (a - 3) / 3 * ((a + b + r) ^ 2 - (a + b + r))
    + 10 * (a - 3) / 3 * (a ^ 2 - a + b ^ 2 - b) - (a - 3) ^ 2 / 3 * (b - a + r + 1)
    + 2 * (a + b + r) * (a + b) - 4 * a ^ 2 - 4 * b ^ 2 - 3 * (a - b) ^ 2

/-- `K(a, b, r) = Λ + (13/2) a b² - (9/2 - c₀) b² s`. -/
noncomputable def K63 (a b r : ℝ) : ℝ :=
  lam63 a b r + 13 / 2 * a * b ^ 2 - (9 / 2 - 1 / 50) * b ^ 2 * (a + b + r)

/-- `Q₀(a, b, r)`. -/
noncomputable def Q63 (a b r : ℝ) : ℝ :=
  (a + b + r) ^ 4 + 2 * (a + b + r) ^ 2 * (a ^ 2 + b ^ 2) - 6 * (a ^ 4 + b ^ 4)
    - 3 * (a ^ 2 - b ^ 2) ^ 2 + 13 / 2 * a * b ^ 2 * (a + b + r) - 9 / 2 * b ^ 2 * (a + b + r) ^ 2

end LowDensity
