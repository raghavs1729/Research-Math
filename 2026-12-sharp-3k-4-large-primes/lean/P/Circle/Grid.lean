import P.Circle.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic

/-!
# Circle/Grid — the order-`Q` grid of §2 (BLUEPRINT B2.5, minimuminputs.md l.27–49)

## Conventions fixed here

* `Q` is a positive integer (in PROOF.md §2 a multiple of the endpoint denominator; in §5 a prime —
  UNCLEAR U13); frequencies and digits both live in `ZMod Q`; `ζ = exp(2πi/Q)`.
* `R = aQ − L` is passed as a natural number parameter `R`; the frequency run is `Srun R = {1,…,R}`
  and `Ω` its complement.
* **Digits.** For an arc `[b,e]` with `Qb, Qe ∈ ℤ`: closed digits `Qb ≤ u ≤ Qe`, open digits
  `Qb < u < Qe`. PROOF.md uses closed digits on `A, B` and open digits on `C` (minimuminputs.md l.30–31);
  QUARTER.md uses closed digits on all lists (BLUEPRINT-QUARTER Q21). The choice is a `Bool` per list.
* `V_X` = Fourier transforms of vectors supported on the digit set; `W_X` = those vanishing on the run.
* The multiplier space `P` (minimuminputs.md l.51–54) is represented by functions on all of `ZMod Q`
  vanishing on the run, i.e. functions on `Ω`.
-/

noncomputable section

namespace Circle

open Complex

variable (Q : ℕ) [NeZero Q]

/-- `ζ = exp(2πi/Q)` -/
def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / Q)

/-- the frequency run `{1,…,R}` -/
def Srun (R : ℕ) : Set (ZMod Q) := {s | 1 ≤ s.val ∧ s.val ≤ R}

/-- its complement `Ω` -/
def Omega (R : ℕ) : Set (ZMod Q) := (Srun Q R)ᶜ

/-- digits of one arc `[b,e]` on the grid `(1/Q)ℤ`; `closed = false` gives the open digits -/
def arcDigits (b e : ℝ) (closed : Bool) : Finset (ZMod Q) :=
  if closed then (Finset.Icc ⌈(Q : ℝ) * b⌉ ⌊(Q : ℝ) * e⌋).image ((↑) : ℤ → ZMod Q)
  else (Finset.Ioo ⌊(Q : ℝ) * b⌋ ⌈(Q : ℝ) * e⌉).image ((↑) : ℤ → ZMod Q)

/-- digits of a whole arc list -/
def listDigits {m : ℕ} (X : ArcList m) (closed : Bool) : Finset (ZMod Q) :=
  Finset.univ.biUnion fun i => arcDigits Q (X.b i) (X.e i) closed

/-- Fourier transform of a vector supported on a digit set -/
def fourierOn (X0 : Finset (ZMod Q)) : (X0 → ℂ) →ₗ[ℂ] (ZMod Q → ℂ) where
  toFun x s := ∑ u : X0, x u * zeta Q ^ (s.val * u.1.val)
  map_add' x y := by funext s; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by funext s; simp [Finset.mul_sum, mul_assoc]

/-- `V_X` -/
def Vspace (X0 : Finset (ZMod Q)) : Submodule ℂ (ZMod Q → ℂ) := LinearMap.range (fourierOn Q X0)

/-- vectors vanishing on a set of frequencies -/
def vanishOn (T : Set (ZMod Q)) : Submodule ℂ (ZMod Q → ℂ) where
  carrier := {f | ∀ s ∈ T, f s = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb s hs => by simp [ha s hs, hb s hs]
  smul_mem' := fun c f hf s hs => by simp [hf s hs]

/-- `W_X = V_X ∩ {vanish on the run}` -/
def Wspace (X0 : Finset (ZMod Q)) (R : ℕ) : Submodule ℂ (ZMod Q → ℂ) :=
  Vspace Q X0 ⊓ vanishOn Q (Srun Q R)

/-- the multiplier space `P` for inputs `x : Fin 3 → (ZMod Q → ℂ)` and digit sets `X0` -/
def multipliers (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (x : Fin 3 → ZMod Q → ℂ) :
    Submodule ℂ (ZMod Q → ℂ) where
  carrier := {f | (∀ s ∈ Srun Q R, f s = 0) ∧
    ∀ l, ∃ y ∈ Vspace Q (X0 l), ∀ s ∈ Omega Q R, f s * x l s = y s}
  zero_mem' := ⟨fun _ _ => rfl, fun l => ⟨0, (Vspace Q (X0 l)).zero_mem, fun s _ => by simp⟩⟩
  add_mem' := by
    rintro f g ⟨hf0, hf⟩ ⟨hg0, hg⟩
    refine ⟨fun s hs => by simp [hf0 s hs, hg0 s hs], fun l => ?_⟩
    obtain ⟨y, hy, hfy⟩ := hf l
    obtain ⟨y', hy', hgy⟩ := hg l
    exact ⟨y + y', add_mem hy hy', fun s hs => by simp [add_mul, hfy s hs, hgy s hs]⟩
  smul_mem' := by
    rintro c f ⟨hf0, hf⟩
    refine ⟨fun s hs => by simp [hf0 s hs], fun l => ?_⟩
    obtain ⟨y, hy, hfy⟩ := hf l
    exact ⟨c • y, Submodule.smul_mem _ c hy, fun s hs => by simp [mul_assoc, hfy s hs]⟩

end Circle
