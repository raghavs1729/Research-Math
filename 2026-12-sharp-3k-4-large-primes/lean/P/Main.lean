import P.Corollaries.Equal
import P.Corollaries.Circle

/-! # Statements for independent inspection

All project-specific predicates used below are defined in this namespace.
Each comparison at the end is by definitional equality.
-/

open MeasureTheory
open scoped Pointwise

namespace Audit

section Finite
variable {p : ℕ} [Fact p.Prime]

def translate (X Y : Finset (ZMod p)) : Prop :=
  ∃ t : ZMod p, X = Y.image (fun y => y + t)

def progression (d : ZMod p) (L : ℤ) (X : Finset (ZMod p)) : Prop :=
  ∃ (a : ZMod p) (n : ℕ), (n : ℤ) ≤ L ∧
    X ⊆ (Finset.range n).image (fun i : ℕ => a + (i : ZMod p) * d)

open Classical in
noncomputable def correction (r : ℤ) (X Y Z : Finset (ZMod p)) : ℤ :=
  if (0 ≤ r ∧ (translate X Y ∨ translate X Z)) ∨
     (2 ≤ r ∧ translate Y Z ∧ (Y.card : ℤ) = r + 4 ∧ (Z.card : ℤ) = r + 4)
  then 1 else 0

/-- Conjecture 1.2 at a prime p. All size inequalities use signed integers. -/
def atPrime (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ A B : Finset (ZMod p),
    let C := ((A + B)ᶜ).image (fun x => -x)
    let r := ((A + B).card : ℤ) - A.card - B.card
    (A.Nonempty ∧ B.Nonempty ∧ A + B ≠ Finset.univ ∧ B.card ≤ A.card ∧
      ((A + B).card : ℤ) ≤ A.card + 2 * B.card - 3 - correction r B A C ∧
      ((A + B).card : ℤ) ≤ p - r - 3 - correction r C A B) →
    ∃ d : ZMod p, d ≠ 0 ∧ progression d (A.card + r + 1) A ∧
      progression d (B.card + r + 1) B ∧ progression d (C.card + r + 1) C

def largePrimes : Prop :=
  ∃ p₀ : ℕ, ∀ (p : ℕ) (hp : p.Prime), p₀ ≤ p → @atPrime p ⟨hp⟩

def doubling : Prop :=
  ∃ p₀ : ℕ, ∀ (p : ℕ) (hp : p.Prime), p₀ ≤ p →
    letI : Fact p.Prime := ⟨hp⟩
    ∀ A : Finset (ZMod p),
      ((A + A).card : ℤ) ≤ 3 * A.card - 4 → 4 * (A.card : ℤ) ≤ p + 4 →
      ∃ d : ZMod p, d ≠ 0 ∧ progression d ((A + A).card - A.card + 1) A ∧
        ∃ a : ZMod p, ∀ i : ℕ, i < 2 * A.card - 1 → a + (i : ZMod p) * d ∈ A + A
end Finite

/-- A common integer multiplier is used, but the arc origins can differ. -/
def fits {N : ℝ} (h : ℕ) (X : Set (AddCircle N)) (w : ℝ) : Prop :=
  ∃ c : ℝ, (fun x => h • x) '' X ⊆ ((↑) : ℝ → AddCircle N) '' Set.Icc c (c + w)

def equalMass : Prop :=
  ∀ (N : ℝ) [Fact (0 < N)] (A B : Set (AddCircle N)), IsCompact A → IsCompact B →
    volume.real A = volume.real B →
    volume.real (A + B) < min (3 * volume.real A) (3 * N / 4) →
    ∃ h : ℕ, 0 < h ∧ fits h A (volume.real (A + B) - volume.real A) ∧
      fits h B (volume.real (A + B) - volume.real B)

def jingMeng : Prop :=
  ∀ A : Set (AddCircle (1 : ℝ)), IsCompact A → volume.real A ≤ 1 / 4 →
    volume.real (A + A) < 3 * volume.real A →
    ∃ h : ℕ, 0 < h ∧ fits h A (volume.real (A + A) - volume.real A)

theorem atPrime_iff (p : ℕ) [Fact p.Prime] : atPrime p ↔ LowDensity.Conjecture12 p := Iff.rfl
theorem largePrimes_iff : largePrimes ↔ BridgePlan.LargePrimeTheorem := Iff.rfl
theorem doubling_iff : doubling ↔ BridgePlan.CorollaryAA := Iff.rfl
theorem equalMass_iff : equalMass ↔ CirclePlan.EqualMass := Iff.rfl
theorem jingMeng_iff : jingMeng ↔ CirclePlan.JingMeng := Iff.rfl

theorem largePrimes_proof : largePrimes := BridgePlan.Assemble.largePrimeTheorem_final
theorem doubling_proof : doubling := BridgePlan.Assemble.corollaryAA_final
theorem equalMass_proof : equalMass := CirclePlan.equalMass
theorem jingMeng_proof : jingMeng := CirclePlan.jingMeng

end Audit
