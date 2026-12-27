import P.Circle.PolarStatements

/-!
# S3/PolarCorrected — Statement finding on B3.14 `polarPair`, and the corrected statement `PolarPairE`

**Finding.** `polarSub` (`x_a = v_a + s t_{list a} e_{list a}(a)`) leaves `v` free in all of `D`, while the
source (w2-a6.tex, eq. `w2-sz`, Lemma `lem:w2-polar`) takes `v_i ∈ E_i`. With `v` free, conclusion (ii) of `polarPair`
cannot hold: every vector of `𝒰_Q ⊆ H` (proved, `S3.IK.posPlane_le_Hgen`, for `k ≥ L`) is killed by `ι_x τ_z`; for a
regular section `Y'` the reduction at `s = 0` gives `J(v, e_c, Y'₀) = 0` for all `c`, i.e. `u(v) × u(Y'₀) = 0` in
`ℂ(v,t)³`. If the sums of `Y'` reduce to `r g` with `g ≠ 0` (`r_l = t_l + α_l(v)`), then `r × u(v) = 0`; the coefficient
of `t₀` in `r₀ u₁(v) − r₁ u₀(v)` is `u₁(v) = Σ_{b ∈ list 1} v_b ≠ 0`, a contradiction. This uses `𝒰 ⊆ H`, proved for bands
`L ≥ 2m₃ + 1` (the source's `L > 3s`); the original statement leaves `L` to the prover, so it is impossible for the
source's bands and is not the source's lemma for small ones.

**Correction.** Replace `v` by its projection `π v = v − u_l(v) e_l` to `E_l` in the substitution and in the response
(`polarSubE`, `rRespE`): `x_a = v_a − u_l(v) e_l(a) + s t_l e_l(a)`, `l = list a`. This is the source's chart. The rest
of the statement is unchanged (`PolarPairE`, a `Prop`; not proved here).
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- `z = 1 + s`, `x_a = (π v)_a + s t_l e_l(a)` with `π v = v − u_l(v) e_l ∈ E_l` -/
def polarSubE : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (SV m₁ m₂ m₃) ℂ :=
  aeval fun o => match o with
    | none => 1 + X none
    | some a => X (some (Sum.inl a)) +
        (X none * X (some (Sum.inr (listOf a))) -
          ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), X (some (Sum.inl b))) *
            C (eVec (listOf a) a)

/-- `t_l + α_l(π v)` in `ℂ(v,t)` -/
def rRespE (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (l : Fin 3) : Kvt m₁ m₂ m₃ :=
  let vv : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ := fun a =>
    X (Sum.inl a) - (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), X (Sum.inl b)) *
      C (eVec (listOf a) a)
  let alg := algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)
  alg (X (Sum.inr l)) + alg (aeval vv (Rsp.num l)) / alg (aeval vv (Rsp.den l)) -
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
      alg (C ((T.startOf a : ℝ) : ℂ)) * alg (vv a)

/-- substituted vector -/
def subVecE (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃ :=
  fun a => algebraMap _ _ (polarSubE (Y a))

/-- **B3.14, corrected** (`polarPair` with `v` projected to `E`) -/
def PolarPairE (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    : Prop :=
    ∃ (dF L q₀ Q₀ : ℕ) (η : ℝ), 0 < η ∧ 0 < q₀ ∧
      ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q → ∃ k : ℕ, η * Q ≤ k ∧
        let 𝒰 := MM.T.posPlane Rsp Q ![true, true, false] L dF k
        let Pf : Set (Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) :=
          {Y' | ∃ Y, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 ∧ Y' = subVecE Y}
        let RegSec : (Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) → Prop := fun Y' =>
          Y' ∈ Submodule.span (Kst m₁ m₂ m₃) Pf ∧ ∀ a, ∃ g, RegRed (Y' a) g
        let usum : (Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) → Fin 3 → Kst m₁ m₂ m₃ := fun Y' l =>
          ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), Y' a
        let zs : Kst m₁ m₂ m₃ := algebraMap _ _ (polarSubE (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ))
        let xs : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃ := subVecE fun a => (X (some a) : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
        let sv : Kst m₁ m₂ m₃ := algebraMap _ _ (X none : MvPolynomial (SV m₁ m₂ m₃) ℂ)
        -- (i)
        (∀ Y', RegSec Y' → ∃ g : Kvt m₁ m₂ m₃, ∀ l, RegRed (usum Y' l) (rRespE MM.T Rsp l * g)) ∧
        -- (ii), (iii)
        ∃ Y', RegSec Y' ∧ ∃ g : Kvt m₁ m₂ m₃, g ≠ 0 ∧ (∀ l, RegRed (usum Y' l) (rRespE MM.T Rsp l * g)) ∧
          ∃ J : Finset (Idx m₁ m₂ m₃),
            let ωJ : Matrix J J (Kst m₁ m₂ m₃) := fun a b => contract (MM.T.tauZ zs) xs a.1 b.1
            let τJ : Matrix J J (Kst m₁ m₂ m₃) := fun a b => contract (MM.T.tauZ zs) Y' a.1 b.1
            J.card = (contract (MM.T.tauZ zs) xs).rank ∧ ωJ.det ≠ 0 ∧
            let χ : Polynomial (Kst m₁ m₂ m₃) :=
              (Matrix.of fun a b : J => Polynomial.C (ωJ a b) * Polynomial.X - Polynomial.C (τJ a b)).det
            let ref : Polynomial (Kvt m₁ m₂ m₃) :=
              Polynomial.X ^ (J.card - 2) * (Polynomial.X - Polynomial.C g) ^ 2
            2 ≤ J.card ∧ ∀ i ≤ J.card,
              RegRed (sv ^ (J.card - i) * χ.coeff i / ωJ.det) (ref.coeff i)

end Circle
