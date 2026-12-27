import P.Circle.ActiveStatements
import P.Circle.QStatements

/-!
# Circle/QActiveStatements — QUARTER intermediates Q21(b), Q22, Q23/Q25/Q26, Q27, Q28, Q31

* **`quarterU`** is `𝒰 = ⋂_{inactive ℓ} ker ℓ ⊂ H` (QUARTER Q23(c), orbit.md l.18–55): the
  `ℂ(z,x)`-span of the kernel vectors killed by every eigenform outside `Δ`. (The span of that set is
  the set itself, which is a subspace; the span avoids proving closure here.)
* **`quarterUQ`** is the generic fibre of `𝒰_Q` (Q24): the `K_T`-span of `Y(T^Q, x)` for polynomial
  fields `Y ∈ 𝒰`. The bundle structure (orders at `0`, `∞` and the saturation) needed for
  `deg 𝒰_Q ≥ 0` (Q24) and for Q29–Q30 is not defined: it needs vector bundles on `ℙ¹` (MISSING).
* All digits are closed (`fun _ => true`), `R = Q/4`. With `gAt`'s row indexing (one step of `T` off the
  source's, the quarter chart and the grid findings) the singular points are `s ∈ {0, …, R − 1}` and the run `Ω` is
  `{R, …, Q − 1}` (Q22 uses this `Ω`).
* §4 at one quarter (Q27, Q28, Q31) reuses `ActiveForm`, `Sval`, `alphaLog` from
  `Circle/Active.lean`, with `Δ` from `quarter_orbit` (`IsQuarterActive`) instead of B3.17.
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- `𝒰 = ⋂_{s ∉ Δ} ker ℓ_s ⊂ H` -/
def quarterU {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) :
    Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) :=
  Submodule.span _ {h | h ∈ Hgen T ∧ ∀ s ∉ Δ, ED.lam s (toBar h) = 0}

/-- generic fibre of `𝒰_Q`: `K_T`-span of `Y(T^Q, x)`, `Y ∈ 𝒰` polynomial -/
def quarterUQ {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) (Q : ℕ) :
    Submodule (Trio.KT m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃) :=
  Submodule.span _ {Y' | ∃ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
    (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ quarterU ED Δ ∧
    Y' = fun a => algebraMap _ (Trio.KT m₁ m₂ m₃) (substTQ Q (Y a))}

/-- the arcs of list `l` -/
abbrev ListIdx (m₁ m₂ m₃ : ℕ) (l : Fin 3) := {a : Idx m₁ m₂ m₃ // listOf a = l}

/-- **Q21 (b)** (closed grid, orbit.md l.59–72): `det G_l(T_s) = 0` exactly for `0 ≤ s < Q/4`. Corrected
 (the quarter chart finding, `QC.quarter_grid_det_planner_false`): `gAt` uses the row exponent `j·u` with `j` the
0-based position, one step of `T` off the source's rows, so the zero set is `{0, …, Q/4 − 1}` and not
`{1, …, Q/4}`; this is the proved `quarter_grid_det'` (the simple-zero part is not stated). -/
abbrev quarter_grid_detStatement : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃),
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → ∀ l : Fin 3, ∀ s < Q,
      (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => QM.T.gAt Q (fun _ => true) s a'.1 a.1).det = 0 ↔
        s < Q / 4

/-- `h_l(T_s) = G_l(T_s) 𝟙`, entry `a'` -/
def hVec (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (s : ℕ) (a' : Idx m₁ m₂ m₃) : ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = listOf a'), T.gAt Q (fun _ => true) s a' a

/-- `ℂ(p)` -/
abbrev Fp (m₁ m₂ m₃ : ℕ) := FractionRing (MvPolynomial (Idx m₁ m₂ m₃) ℂ)

/-- **Q22** short polynomial test (QUARTER mixednorm (2), l.124–226): columns `c ∈ ℂ(p)[T]` of degree
`≤ ηQ` satisfying the proportionality relations on `Ω` are multiples `g · p`. -/
abbrev quarter_shortTestStatement : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (hQU : QuarterUnitaryRankBound) (QM : QuarterModel m₁ m₂ m₃),
    ∃ (η : ℝ) (q₀ Q₀ : ℕ), 0 < η ∧ 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      ∀ c : Idx m₁ m₂ m₃ → Polynomial (Fp m₁ m₂ m₃), (∀ a, ((c a).natDegree : ℝ) ≤ η * Q) →
      (∀ s ∈ Finset.Ico (Q / 4) Q, ∀ i j : Fin 3, i ≠ j →
        let ev := fun a => (c a).eval (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ (s : ℤ)))
        let pv := fun a : Idx m₁ m₂ m₃ => algebraMap _ (Fp m₁ m₂ m₃) (MvPolynomial.X a : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
        let hv := fun a => algebraMap ℂ (Fp m₁ m₂ m₃) (hVec QM.T Q s a)
        let ls := fun (l : Fin 3) (w : Idx m₁ m₂ m₃ → Fp m₁ m₂ m₃) =>
          ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), hv a * w a
        ls i ev * ls j pv = ls i pv * ls j ev) →
      ∃ g : Polynomial (Fp m₁ m₂ m₃), ∀ a,
        c a = g * Polynomial.C (algebraMap _ (Fp m₁ m₂ m₃) (MvPolynomial.X a : MvPolynomial (Idx m₁ m₂ m₃) ℂ))

/-- the orbit conclusions at one quarter (Q23 (c), Q25, Q26 (a)–(c), (e)) -/
def IsQuarterActive (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ED.IsOrbit ↑Δ ∧ (∀ s ∈ Δ, ED.d s = 1) ∧ quarterU ED Δ ≠ ⊥ ∧ ED.active (quarterU ED Δ) = ↑Δ ∧
    ∀ Y, PolyKernelField QM.T Y →
      (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ quarterU ED Δ → ∀ l,
      algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃)
          (∑ a ∈ Finset.univ.filter (fun a => listOf a = l),
            MvPolynomial.pderiv (some a) (S3.f l) * Y a)) =
        algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) (S3.f l)) *
          ∑ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))

/-- **Q27** triangularization (minimal output) and active leaves at one quarter -/
abbrev quarter_activeLeavesStatement : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (hQU : QuarterUnitaryRankBound) (QM : QuarterModel m₁ m₂ m₃)
    (S3 : S3Data QM.T) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n)) (hΔ : IsQuarterActive QM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx),
    ⨆ s, jointSpace (Kbar m₁ m₂ m₃) QM.T (ED.lam s) = ⊤ ∧
    ∃ AF : ∀ s : Δ, ActiveForm ED Δ Dx s, ∀ g ∈ Gsp ED Δ, ∀ h ∈ Gsp ED Δ, ∀ p,
      tauF (Kbar m₁ m₂ m₃) QM.T g h p =
        ∑ s : Δ, simpleForm (Kbar m₁ m₂ m₃) (AF s).ρ (AF s).nv g h p

/-- **Q28** (activelog (1) part) logarithmic equations at one quarter, for **some** active form of `s`
(from "every `AF`", the quarter chart finding: an `ActiveForm` need not carry the true conormals, since
the conormal space of `(s, i)` is not forced to be a line by the definition) -/
abbrev quarter_logEquationsStatement : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (hQU : QuarterUnitaryRankBound) (QM : QuarterModel m₁ m₂ m₃)
    (S3 : S3Data QM.T) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n)) (hΔ : IsQuarterActive QM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    (s : Fin ED.n) (hs : s ∈ Δ),
    ∃ AF : ActiveForm ED Δ Dx s,
    let S := Sval (Kbar m₁ m₂ m₃) QM.T AF.ρ AF.nv
    let α := alphaLog (Kbar m₁ m₂ m₃) QM.T AF.nv
    S ≠ 0 ∧
    (∀ i a, listOf a = i → α i a * S = Dx a S) ∧
    (∀ i v, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx v (α i a) * g a + (∑ a, α i a * v a) * (∑ a, α i a * g a) = 0) ∧
    (∀ i, ∀ g ∈ kerF (Kbar m₁ m₂ m₃) QM.T, ∑ a, α i a * g a = ED.lam s g)

/-- **Q31** mixed derivatives vanish, and `α_i` is algebraic over `ℂ(z, x_i)` (QUARTER mixednorm
l.409–455) -/
abbrev quarter_mixed_zeroStatement : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (hQU : QuarterUnitaryRankBound) (QM : QuarterModel m₁ m₂ m₃)
    (S3 : S3Data QM.T) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n)) (hΔ : IsQuarterActive QM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    (AF : ∀ s : Δ, ActiveForm ED Δ Dx s),
    (∀ u v : Idx m₁ m₂ m₃, listOf u ≠ listOf v →
      ∏ s : Δ, (let S := Sval (Kbar m₁ m₂ m₃) QM.T (AF s).ρ (AF s).nv
                Dx u (Dx v S / S)) = 0) ∧
    ∀ s : Δ, ∀ i a, IsAlgebraic
      (Algebra.adjoin ℂ (insert (zBar m₁ m₂ m₃) (xBar '' {b | listOf b = i})))
      (alphaLog (Kbar m₁ m₂ m₃) QM.T (AF s).nv i a)

end Circle
