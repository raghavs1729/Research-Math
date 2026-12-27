import P.S45.OnePoleDefs0
import P.S45.PIntDefs

/-!
# S45/QOnePoleDefs — FROZEN statements: the quarter section class and blocks I, S0 on it

Source: w3-norm.tex `prop:w3-cover`, proof l.176–184 (paper): "Fix `0 < ε < min(η₀, 1/(8d))`,
a large `Q`, and the section `Y_0` of Lemma w3-section (a), (b) … The evaluation `ℓ(Y_0)` is a polynomial in `p`
whose coefficients are rational functions on `C_Q`; by the Jacobian argument of Lemma w3-norm they are regular over
`T = 0` and over the finite nonzero `T ∉ 𝒮`, and have pole order at most `k_Q` in the base parameter `T` over
`T = ∞` … Over each `ξ ∈ 𝒮` only one branch can have a pole, at most simple (Lemma w3-polar (c))"; lem:w3-norm,
proof "Poles of N" (l.139–146): "at `∞` the entries of the Jacobian in the frame at `∞` have poles of order
`≤ k_Q + O_ε(1)`".

The circle's blocks (`PInt.IntegralOffS0`, `Sep.SimplePoleS0`, PIntDefs / OnePoleDefs0) are stated for sections
whose frame coordinates `Y_a(T^Q, G(T)ᵗ p) = Σ_u c_{a,u}(p) T^u` have their digits `u` in the arc (`IsSectionField`).
At the quarter the band is widened at the top by `k_Q ≤ εQ + C` (`hi = ⌊Q e_a⌋ + ⌊εQ⌋ + C`). Frozen here,
new names, the circle's untouched:

* `digitsK T Q cl kQ a` = the arc digits of `a` and up to `k_Q` above them; **`IsSectionFieldK`** — the quarter
  section class: `Y_a(T^Q, Gᵗp) = Σ_{u ∈ digitsK} c_{a,u}(p) T^u` (with `PolyKernelField`, the class of the blocks).
* **`QIntegralOffSK`** (block I at the quarter): for the class with `k_Q ≤ εQ + C`, every `λ_s(Y)` (`d_s ≠ 0`) is
  integral at every valuation trivial on `ℂ(p)` with `w(T) < 1` (over `T = 0`), or `w(T) = 1` and not centred at a
  point `ζ^n`, `n ≤ ⌊aQ⌋` (finite nonzero `T ∉ 𝒮`); and has `w(λ_s(Y)) ≤ w(T)^{k_Q}` when `w(T) > 1` (over `∞`).
* **`QSimplePoleSK`** (block S0 at the quarter): at a valuation centred at `ζ^n`, `n ≤ ⌊aQ⌋`:
  `w((T − ζ^n) λ_s(Y)) ≤ 1`.
The excluded points are all `n ≤ ⌊aQ⌋` (a superset of the circle's `n ≤ ⌊aQ⌋ − L` and of `k < Q/4`), so the
integrality claim is the weaker one. Which further conditions of the circle's `GammaSet`/`BandVanish` the port
needs is for the audit 3; they can only be added as hypotheses (weakening).
Sanity: the class is non-empty (`Y = 0`, `c = 0`: `isSectionFieldK_zero`, `polyKernelField_zero`); at `k_Q = 0` the
digits are the arc's (`digitsK_zero`), so the class is the circle's `IsSectionField`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

section grid

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)

/-- the arc digits of `a` and the `k_Q` digits above them (`u + j`, `u` an arc digit, `0 ≤ j ≤ k_Q`) -/
def digitsK (kQ : ℕ) (a : Idx m₁ m₂ m₃) : Finset ℤ :=
  (T.digitsOfArc Q cl a ×ˢ Finset.range (kQ + 1)).image fun p => p.1 + (p.2 : ℤ)

/-- **the quarter section class** (frame coordinates with digits widened by `k_Q` at the top) -/
def IsSectionFieldK (kQ : ℕ) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) : Prop :=
  ∀ a, substA T Q cl (Y a) = ∑ u ∈ digitsK T Q cl kQ a, cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * TF ^ u

theorem digitsK_zero (a : Idx m₁ m₂ m₃) : digitsK T Q cl 0 a = T.digitsOfArc Q cl a := by
  ext u
  simp [digitsK]

/-- sanity: the zero section is in the class -/
theorem isSectionFieldK_zero (kQ : ℕ) : IsSectionFieldK T Q cl kQ (fun _ => 0) (fun _ _ => 0) := by
  intro a
  simp

end grid

theorem polyKernelField_zero (T : Trio m₁ m₂ m₃) : PolyKernelField T (fun _ => 0) := by
  have : (fun a : Idx m₁ m₂ m₃ => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) 0) = 0 := by
    funext a; simp
  unfold PolyKernelField
  rw [this]
  exact (Hgen T).zero_mem

/-- **FROZEN STATEMENT (block I at the quarter)** — see the module doc (w3-norm.tex l.178–181, l.139–146) -/
def QIntegralOffSK : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (ε : ℝ) (C : ℕ),
    0 < ε → ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∀ (kQ : ℕ), (kQ : ℝ) ≤ ε * Q + C →
    ∀ (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
      PolyKernelField QM.T Y → IsSectionFieldK QM.T Q clA kQ Y c →
    ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA QM.T Q clA f)) →
    ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
      (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      ∀ s : Fin ED.n, ED.d s ≠ 0 →
        ((w (ι TF) < 1 ∨ (w (ι TF) = 1 ∧
            ∀ n ∈ Finset.range (⌊QM.T.A.mass * Q⌋₊ + 1), w (ι (TF - cC (zeta Q ^ n))) = 1)) →
          w (ψb (lamHat ED s Y)) ≤ 1) ∧
        (1 < w (ι TF) → w (ψb (lamHat ED s Y)) ≤ w (ι TF) ^ kQ)

/-- **FROZEN STATEMENT (block S0 at the quarter)** — at most simple poles at the points `ζ^n`, `n ≤ ⌊aQ⌋`
(w3-norm.tex l.181–184, lem:w3-polar (c)) -/
def QSimplePoleSK : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (ε : ℝ) (C : ℕ),
    0 < ε → ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∀ (kQ : ℕ), (kQ : ℝ) ≤ ε * Q + C →
    ∀ (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
      PolyKernelField QM.T Y → IsSectionFieldK QM.T Q clA kQ Y c →
    ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA QM.T Q clA f)) →
    ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
      (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      ∀ n ∈ Finset.range (⌊QM.T.A.mass * Q⌋₊ + 1), w (ι (TF - cC (zeta Q ^ n))) < 1 →
      ∀ s : Fin ED.n, ED.d s ≠ 0 → w (ι (TF - cC (zeta Q ^ n)) * ψb (lamHat ED s Y)) ≤ 1

end Sep

end S45

end Circle
