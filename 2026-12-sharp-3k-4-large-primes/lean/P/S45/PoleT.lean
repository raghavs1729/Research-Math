import P.S45.PoleAtS0
import P.S3.InKernel

/-!
# S45/PoleT — block P in the paper's form: the section's field over `ℂ(T,x)`, `T = z^{1/Q}` (FROZEN here)

**Statement finding (exact difference).** `PolarPairVal0` and `PoleAtS0` (`OnePoleDefs.lean`, `PoleAtS0.lean`, left
untouched) ask for a POLYNOMIAL field `Y(z,x)` with `IsSectionField Y c`, i.e. `Y(T^Q, Gᵀp) = Σ_u c_{a,u}(p) T^u`
for one section `c`. The source uses the section's own field over `ℂ(T,x)`: w2-a6.tex `lem:w2-posfields` (the
generic fibre of `𝓕` in the variables `x` is `P(z) ⊗ ℂ(T)`, so a section's field is a `ℂ(T)`-combination of fields
over `ℂ(z,x)`, not one of them), w2-a7.tex `prop:w2-cover` l.649–652 ("take a generic global section of `𝓕` vanishing on
the band and evaluate `λ(Y)` at `z = T^Q`, `x = Gᵀp` as a function on the normalization `C_Q` of `C ×_{ℙ¹} ℙ¹_T`").
For `dF ≥ 1` the substitution of a bounded-degree polynomial `Y` has `T`-exponents far outside `digits(a)`, so the
frozen form can hold only through exact cancellation; for `dF = 0` the visible section fields are linear (`x`,
`λ_s(x) = 1`, no pole). The forms below replace `Y` by the section's field `fieldX c` (in the variables `T, x`),
read in `K̄` through an embedding `κ : ℂ(T,x) → K̄` over `z ↦ T^Q` (`IsRootEmb`; `κ(T)` is a `Q`-th root of `z`).

* `substT`: `f(T, x) ↦ f(T, Gᵀp)`; a datum `(Ω, ι, ψb)` is compatible with `κ` if `ψb ∘ κ = ι ∘ substT` on
  polynomials (`CompatT`); this implies the old compatibility `ψb ∘ polyBar = ι ∘ substA` (`compat_of_compatT`).
* `lamT ED s κ Y = λ_s(κ ∘ Y)`.
* `PolarPairVal0T` (named input) and `PoleAtS0T` (block P output): as `PolarPairVal0`/`PoleAtS0` with `fieldX c` for
  `Y`, the kernel clause `KernelT` for `PolyKernelField`, `CompatT` for the compatibility, and every embedding `κ`.
-/

open MvPolynomial
open scoped Matrix

noncomputable section

namespace Circle

namespace S45

namespace Sep

open CirclePlan.Curve

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- `κ : ℂ(T,x) → K̄` over `z ↦ T^Q` (so `κ T` is a `Q`-th root of `z`) -/
def IsRootEmb (Q : ℕ) [NeZero Q] (κ : Trio.KT m₁ m₂ m₃ →+* 𝕂) : Prop :=
  ∀ y : Kzx m₁ m₂ m₃, κ (S3.IK.psiQ Q y) = algebraMap (Kzx m₁ m₂ m₃) 𝕂 y

/-- the substitution `f(T, x) ↦ f(T, Gᵀp)` -/
def substT (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) :
    MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* FTA m₁ m₂ m₃ :=
  eval₂Hom cC fun o => Option.elim o TF (xA T Q cl)

/-- a datum compatible with the embedding `κ` -/
def CompatT (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (κ : Trio.KT m₁ m₂ m₃ →+* 𝕂) {Ω : Type} [Field Ω]
    (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : 𝕂 →+* Ω) : Prop :=
  ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (κ (algebraMap _ (Trio.KT m₁ m₂ m₃) f)) = ι (substT T Q clA f)

theorem substT_substTQ (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    substT T Q clA (substTQ Q f) = substA T Q clA f := by
  have : (substT T Q clA).comp (aeval (R := ℂ) fun o : ZX m₁ m₂ m₃ =>
      Option.elim o (X none ^ Q) (fun a => X (some a)) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] _).toRingHom =
      substA T Q clA := by
    refine MvPolynomial.ringHom_ext (fun z => ?_) (fun o => ?_)
    · simp [substT, substA]
    · rcases o with _ | a <;> simp [substT, substA]
  exact congrArg (fun F : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* FTA m₁ m₂ m₃ => F f) this

/-- `λ_s` of a field over `ℂ(T,x)`, read in `K̄` through `κ` -/
def lamT {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (κ : Trio.KT m₁ m₂ m₃ →+* 𝕂)
    (Y : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃) : 𝕂 :=
  ED.lam s fun a => κ (Y a)

/-- the field over `ℂ(T,x)` is a kernel field: `τ_{T^Q}(x, Y, ·) = 0` (w2-a6 `lem:w2-inker`) -/
def KernelT (T : Trio m₁ m₂ m₃) (Q : ℕ) (Y : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃) : Prop :=
  contract (T.tauZ (Trio.varT ^ Q : Trio.KT m₁ m₂ m₃)) Trio.varX *ᵥ Y = 0

/-- **named input of block P, paper's form** (`lem:w2-polar` (a), (b) as used in w2-a7 l.655–659, for the field
over `ℂ(T,x)` of one section) -/
def PolarPairVal0T : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
    ∃ L dF q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ChartCoincideAt0 MM.T Q L ∧
    ∃ (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ),
      c ∈ MM.T.GammaSet S3.Rsp Q clA L dF k ∧ BandVanish MM.T Q clA L c ∧
      KernelT MM.T Q (MM.T.fieldX Q clA c) ∧
      (∀ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), ∃ l : Fin 3,
        ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
          ∑ u ∈ MM.T.digitsOfArc Q clA a, c a u * MvPolynomial.C ((zeta Q ^ (n : ℤ)) ^ u) ≠ 0) ∧
      ∀ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃), IsRootEmb Q κ →
      ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω), CompatT MM.T Q κ ι ψb →
        ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
        (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
        (∃ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1) →
        ∃ s ∈ Δ, w (ψb (lamT ED s κ (MM.T.fieldX Q clA c))) * w (ι (TF ^ Q - 1)) = 1 ∧
          ∀ s' ∈ Δ, s' ≠ s → w (ψb (lamT ED s' κ (MM.T.fieldX Q clA c))) ≤ 1

/-- **block P output, paper's form**: as `PoleAtS0`, for the field over `ℂ(T,x)` of one section and every root
embedding `κ` -/
def PoleAtS0T : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → ∀ s₀ ∈ Δ,
    (∀ Y, PolyKernelField MM.T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃) →
    ∃ L dF q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∃ Ps : CirclePlan.Curve.Place (LField ED s₀), Ps.ord (zL ED s₀ - 1) = 1 ∧
    ∃ (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ),
      c ∈ MM.T.GammaSet S3.Rsp Q clA L dF k ∧ BandVanish MM.T Q clA L c ∧
      KernelT MM.T Q (MM.T.fieldX Q clA c) ∧
      (∀ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃), IsRootEmb Q κ →
        ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω), CompatT MM.T Q κ ι ψb →
        ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
        (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
        (∃ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1) →
        (∃ x : LField ED s₀, x ∈ Ps.1 ∧ 1 < w (ψb (x : Kbar m₁ m₂ m₃))) →
        w (ψb (lamT ED s₀ κ (MM.T.fieldX Q clA c))) ≤ 1) ∧
      ∃ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) (_ : IsRootEmb Q κ)
        (Ω : Type) (_ : Field Ω) (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
        (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (w : Valuation Ω Γ),
        CompatT MM.T Q κ ι ψb ∧
        (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) ∧
        (∀ x : LField ED s₀, x ∈ Ps.1 → w (ψb (x : Kbar m₁ m₂ m₃)) ≤ 1) ∧
        1 < w (ψb (lamT ED s₀ κ (MM.T.fieldX Q clA c)))

/-- a `κ`-compatible datum is compatible in the old sense -/
theorem compat_of_compatT {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {κ : Trio.KT m₁ m₂ m₃ →+* 𝕂}
    (hκ : IsRootEmb Q κ) {Ω : Type} [Field Ω] {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : 𝕂 →+* Ω}
    (h : CompatT T Q κ ι ψb) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : ψb (polyBar f) = ι (substA T Q clA f) := by
  rw [← substT_substTQ, ← h, polyBar, ← hκ, S3.IK.psiQ_algebraMap]

end Sep

end S45

end Circle
