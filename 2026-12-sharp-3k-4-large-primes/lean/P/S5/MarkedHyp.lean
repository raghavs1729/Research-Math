import P.Circle.S5Statements

/-!
# S5/MarkedHyp — section 5 endgame: the data of B5.7, corrected B5.8, B5.9 as named hypotheses

graphroots.md l.45–217; paper part w2-a89.tex, proof of the upper step.

* `MarkedNbhd`: the conclusion of `markedPoints` (B5.7) for fixed data (
  statement is `∃ Q₀, ∀ Q ξs, … → ∃ ξ0 ε, MarkedNbhd …`, see `MarkedPointsHyp`).
* `GoodPoint`: what `unmarkedTangency` (B5.8) claims, **plus** the root count and the
  independence of any `M` unmarked roots at the chosen point (B5.8(iii) of BLUEPRINT-35 says "P satisfies
  B5.4 and B5.5"; Lean (iii) keeps only the simplicity of the roots, which is not what B5.9
  uses).
* `TangencyHyp`: the **corrected** B5.8: the good point is found near the initial solution of B5.7
  (`MarkedNbhd` is a hypothesis). `unmarkedTangency` assumes only that `(ξs, ξ0)` solves (3)
  for arbitrary `m`, `ξs`, `ξ0`; the source's argument (graphroots.md l.124–174) uses the submersions
  (a), (b) of B5.7 at that point, and does not apply to an arbitrary solution.
* `KernelSectionHyp`: the first half of B5.9 (the positive kernel bundle), in the form used.
* `SaturatedSection`: its minimal library content (degree `≥ 0` of a subbundle of a split bundle on
  `P¹` gives a nonzero global section), in elementary terms.
-/

open Polynomial Matrix

noncomputable section

namespace Circle.S5c

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the conclusion of B5.7 `markedPoints` (outline) for fixed `Q, ξs`: the initial solution `ξ0`, the
radius `ε`, and the local properties (a), (b), (c) -/
def MarkedNbhd (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (Q m : ℕ) (ξs : Fin m → ℂ)
    (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (ε : ℝ) : Prop :=
  0 < ε ∧
    MarkedSystem S3.f Q m (loW MM.T Q) (hiW MM.T Q) ξs ξ0 ∧
    (∀ j s, listSum j (evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ0) (ξs s)) = 0) ∧
    -- (a)
    (∀ j : Fin 3, ∃ δ > 0, ∀ η : Idx m₁ m₂ m₃ → ℤ → ℂ,
      (∀ a u, listOf a = j → ‖η a u - ξ0 a u‖ < δ) →
      ∃ (t : Fin m → ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ),
        MarkedSystem S3.f Q m (loW MM.T Q) (hiW MM.T Q) t ξ ∧
        (∀ a u, listOf a = j → ξ a u = η a u) ∧ (∀ s, ‖t s - ξs s‖ < ε) ∧
        ∀ a u, ‖ξ a u - ξ0 a u‖ < ε) ∧
    -- (b)
    (∀ (j : Fin 3) (t₀ : ℂ), t₀ ≠ 0 → (∀ s, t₀ ≠ ξs s) → ∃ δ > 0, ∀ w : Idx m₁ m₂ m₃ → ℂ,
      (∀ a, listOf a = j →
        ‖w a - (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ0 a).eval t₀‖ < δ) →
      ∃ ξ : Idx m₁ m₂ m₃ → ℤ → ℂ,
        MarkedSystem S3.f Q m (loW MM.T Q) (hiW MM.T Q) ξs ξ ∧
        (∀ a, listOf a = j → (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ a).eval t₀ = w a) ∧
        ∀ a u, ‖ξ a u - ξ0 a u‖ < ε) ∧
    -- (c)
    (∀ (t : Fin m → ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ),
      MarkedSystem S3.f Q m (loW MM.T Q) (hiW MM.T Q) t ξ → (∀ s, ‖t s - ξs s‖ < ε) →
      (∀ a u, ‖ξ a u - ξ0 a u‖ < ε) → ∀ s, t s ^ Q ≠ 1 →
      (omegaAt MM.T (t s ^ Q) (evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ) (t s))).rank
        ≤ twoR MM.T - 2)

/-- the window condition of B5.7: `1 − 3a < D' < min(a, w(f_i) − a)` -/
def DWindow (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (i : Fin 3) (D' : ℝ) : Prop :=
  1 - 3 * MM.T.A.mass < D' ∧ D' < MM.T.A.mass ∧ D' < width MM.T 1 (S3.f i) - MM.T.A.mass

/-- **B5.7** (outline `markedPoints`, same statement, conclusion packaged as `MarkedNbhd`) -/
def MarkedPointsHyp (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : Prop :=
  ∀ (i : Fin 3) (D' : ℝ), DWindow MM S3 i D' →
    ∃ Q₀ : ℕ, ∀ Q, Q.Prime → Q₀ ≤ Q → ∀ ξs : Fin ⌊Q * D'⌋₊ → ℂ, Function.Injective ξs →
      (∀ s, ξs s ^ Q = 1) → ∃ (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (ε : ℝ), MarkedNbhd MM S3 Q _ ξs ξ0 ε

/-- the number `M = Σ_{a ∈ l} (U_a − L_a)` of trimmed digits of list `l` -/
def trimCount (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) : ℤ :=
  ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (hiW MM.T Q a - loW MM.T Q a)

/-- the point of B5.8: a solution of (3) within `ε` of `(ξs, ξ0)`, marked points off the grid, with
(i)–(iv) in the outline and (iii') the root count `N ≥ m + M` and the independence of any `M` nonzero
roots (B5.5 at this point); the marked points are distinct and nonzero (automatic for small `ε`) -/
def GoodPoint (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (i : Fin 3) (Q m : ℕ)
    (ξs : Fin m → ℂ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (ε : ℝ) (t : Fin m → ℂ)
    (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ) : Prop :=
  MarkedSystem S3.f Q m (loW MM.T Q) (hiW MM.T Q) t ξ ∧ (∀ s, ‖t s - ξs s‖ < ε) ∧
    (∀ a u, ‖ξ a u - ξ0 a u‖ < ε) ∧ (∀ s, t s ^ Q ≠ 1) ∧
    Function.Injective t ∧ (∀ s, t s ≠ 0) ∧
    let Xf := digitFamily (loW MM.T Q) (hiW MM.T Q) ξ
    let P := rootPoly Q (S3.f i) Xf
    -- (i)
    (∀ (j : Fin 3) (ζ' : ℂ), ζ' ^ Q = 1 → listSum j (evalFamily Xf ζ') ≠ 0) ∧
    -- (ii)
    (contract (MM.T.tauZ ((RatFunc.X : RatFunc ℂ) ^ Q))
        (fun a => algebraMap ℂ[X] (RatFunc ℂ) (Xf a))).rank = twoR MM.T ∧
    -- (iii)
    (∀ r ∈ nzRoots P, P.rootMultiplicity r = 1) ∧
    -- (iii') count and B5.5 at this point
    ((m : ℤ) + trimCount MM Q i ≤ (nzRoots P).card) ∧
    (∀ R ⊆ nzRoots P, (R.card : ℤ) = trimCount MM Q i →
      ∀ Y : Idx m₁ m₂ m₃ → ℂ[X], (∀ a, listOf a ≠ i → Y a = 0) →
        (∀ a n, (Y a).coeff n ≠ 0 → loW MM.T Q a ≤ n ∧ (n : ℤ) ≤ hiW MM.T Q a - 1) →
        (∀ r ∈ R, (jacPoly Q (S3.f i) i Xf Y).eval r = 0) → ∀ a, Y a = 0) ∧
    -- (iv)
    ∀ r ∈ nzRoots P, (∀ s, r ≠ t s) →
      (omegaAt MM.T (r ^ Q) (evalFamily Xf r)).rank = twoR MM.T ∧
      ∀ h : Idx m₁ m₂ m₃ → ℂ, omegaAt MM.T (r ^ Q) (evalFamily Xf r) *ᵥ h = 0 →
        ∑ a ∈ Finset.univ.filter (fun a => listOf a = i),
          evalZX (r ^ Q, evalFamily Xf r) (MvPolynomial.pderiv (some a) (S3.f i)) * h a = 0

/-- **B5.8, corrected**: near the initial solution of B5.7 (hypothesis `MarkedNbhd`), within any
smaller radius, there is a good point -/
def TangencyHyp (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : Prop :=
  ∀ (i : Fin 3) (D' : ℝ), DWindow MM S3 i D' →
    ∃ Q₀ : ℕ, ∀ Q, Q.Prime → Q₀ ≤ Q → ∀ ξs : Fin ⌊Q * D'⌋₊ → ℂ, Function.Injective ξs →
      (∀ s, ξs s ^ Q = 1) → ∀ ξ0 ε, MarkedNbhd MM S3 Q _ ξs ξ0 ε →
        ∀ ε', 0 < ε' → ε' ≤ ε → ∃ t ξ, GoodPoint MM S3 i Q _ ξs ξ0 ε' t ξ

/-- **B5.9, first half** (graphroots.md l.176–207; w2-a89.tex "A kernel section"), in the form used:
for `D' > 1 − 3a`, large `Q`, at least `Q D' − 1` distinct nonzero marked points off the grid
(`t_s^Q ≠ 1`, added by the width argument: the source's marked points are off the grid) where the contraction
drops rank, and full generic rank `2r` of `ω(T^Q, X(T))`, there is a nonzero kernel field `Y` of
polynomials on the trimmed windows `[L_a, U_a − 1]`. (Its proof: `Ψ(T^Q,X(T)) T^{b_*} / ∏(T − t_s)` is a
section of `det 𝓗` by `psi_window` (B5.6), then `SaturatedSection`.) -/
def KernelSectionHyp (MM : MatchedMinimum m₁ m₂ m₃) : Prop :=
  ∀ D' : ℝ, 1 - 3 * MM.T.A.mass < D' → ∃ Q₀ : ℕ, ∀ Q, Q.Prime → Q₀ ≤ Q → ∀ (m : ℕ),
    (Q : ℝ) * D' - 1 ≤ m → ∀ (t : Fin m → ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ),
      Function.Injective t → (∀ s, t s ≠ 0) → (∀ s, t s ^ Q ≠ 1) →
      (∀ s, (omegaAt MM.T (t s ^ Q)
          (evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ) (t s))).rank ≤ twoR MM.T - 2) →
      (contract (MM.T.tauZ ((RatFunc.X : RatFunc ℂ) ^ Q))
          (fun a => algebraMap ℂ[X] (RatFunc ℂ) (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ a))).rank =
        twoR MM.T →
      ∃ Y : Idx m₁ m₂ m₃ → ℂ[X], (∃ a, Y a ≠ 0) ∧
        (∀ a n, (Y a).coeff n ≠ 0 → loW MM.T Q a ≤ n ∧ (n : ℤ) ≤ hiW MM.T Q a - 1) ∧
        ∀ τ : ℂ, τ ≠ 0 → omegaAt MM.T (τ ^ Q)
          (evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ) τ) *ᵥ evalFamily Y τ = 0

/-- **The library content of B5.9** (vector bundles on `P¹`, absent from mathlib), in elementary terms.
Let `V ⊆ K^n`, `K = ℂ(T)`, have dimension `p` with basis matrix `B` (`n × p`), and let `L ≤ U` be
windows. If a nonzero multiple `w = c · (p-minors of B)` of the Plücker vector of `V` has polynomial
coordinates with `w_I` supported in `[Σ_{v∈I} L_v, Σ_{v∈I} U_v]`, then `V` contains a nonzero vector of
polynomials, coordinate `v` supported in `[L_v, U_v]`. (Geometrically: `w` is a section of `det 𝓗`
for the saturation `𝓗` of `V` in `⊕ O(L_v·[0] + U_v·[∞])`-type bundle, so `deg 𝓗 ≥ 0`, and by
Grothendieck's splitting some summand `O(d)`, `d ≥ 0`, has a section.) -/
def SaturatedSection : Prop :=
  ∀ (n p : ℕ) (B : Matrix (Fin n) (Fin p) (RatFunc ℂ)), LinearIndependent (RatFunc ℂ) Bᵀ →
    ∀ (L U : Fin n → ℕ) (c : RatFunc ℂ), c ≠ 0 →
      (∀ I : Fin p ↪o Fin n, ∃ g : ℂ[X], c * (B.submatrix I id).det = algebraMap ℂ[X] _ g ∧
        ∀ k, g.coeff k ≠ 0 → ∑ j, L (I j) ≤ k ∧ k ≤ ∑ j, U (I j)) →
      0 < p →
      ∃ y : Fin n → ℂ[X], (∃ v, y v ≠ 0) ∧ (∀ v k, (y v).coeff k ≠ 0 → L v ≤ k ∧ k ≤ U v) ∧
        (fun v => algebraMap ℂ[X] (RatFunc ℂ) (y v)) ∈ Submodule.span (RatFunc ℂ) (Set.range Bᵀ)

end Circle.S5c
