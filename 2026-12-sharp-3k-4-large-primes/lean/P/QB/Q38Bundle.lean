import P.QB.Q38Reduce

/-!
# QB/Q38Bundle — `Q38Section` from a library fact on bundles over `ℙ¹` and the section `Σ` of `det ℋ`

**Library fact (`BundleSections`).** Let `A(t)` be a square matrix of Laurent polynomials in `t` whose kernel has
dimension `p` for all but finitely many `t ≠ 0`, and `[lo_i, hi_i]` integer windows. Suppose a family
`Σ_I(t)` (`|I| = p`), not identically zero, with `Σ_I` a Laurent polynomial with exponents in
`[Σ_{i ∈ I} lo_i, Σ_{i ∈ I} hi_i]`, is at all but finitely many `t ≠ 0` the Plücker vector of a basis of
`ker A(t)` (for some fixed orderings of the `p`-subsets). Then the tuples `y` with exponents of `y_i` in
`[lo_i, hi_i]` and `A(t) y(t) = 0` form a space of dimension `≥ p`.

Proof in the source (paper part w3-roots, proof of `thm:w3-roots`, and `lem:w3-detH`): `ℋ`, the saturation of
`ker A` in `𝒟 = ⊕ 𝒪(hi_i − lo_i)` (twisted), has `det ℋ` saturated in `Λ^p 𝒟`, so `Σ` is a nonzero section of
`det ℋ` and `deg ℋ ≥ 0`; by Grothendieck's splitting theorem `ℋ ≅ ⊕ 𝒪(d_j)` and
`h⁰(ℋ) = Σ max(0, d_j + 1) ≥ deg ℋ + p ≥ p`. References: Okonek–Schneider–Spindler, *Vector bundles on complex
projective spaces*, Ch. I, Thm. 2.1.1 (splitting), and `h⁰(𝒪(d)) = d + 1`; mathlib has neither.

**Quarter input (`Q38Det`)** (`lem:w3-detH` with `lem:w2-window` at `ϰ = 1/4` and the rank drop at the marked
points): for data of Q37, `A(t) = ω(t^Q, X(t))` with windows the full digits, `p = p_H ≥ 2`, and such a `Σ`
(the source's `T^{Q B₀} Ψ(T^Q, X(T)) / ∏_ξ (T − t_ξ)`).

`q38Section_of : BundleSections → Q38Det → Q38Section`.
-/

open MvPolynomial Matrix Module

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- `g` is, on `ℂ^×`, a Laurent polynomial with exponents in `[a, b]` -/
def LaurentOn (g : ℂ → ℂ) (a b : ℤ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ t : ℂ, t ≠ 0 → g t = ∑ k ∈ Finset.Icc a b, c k * t ^ k

/-- window index set -/
def winIdx {ι : Type} [Fintype ι] (lo hi : ι → ℤ) : Finset (Σ _ : ι, ℤ) :=
  Finset.univ.sigma fun i => Finset.Icc (lo i) (hi i)

/-- the tuple of Laurent polynomials with coefficients `y` on the windows, at `t` -/
def winEval {ι : Type} [Fintype ι] {lo hi : ι → ℤ} (y : winIdx lo hi → ℂ) (t : ℂ) : ι → ℂ :=
  fun i => ∑ u ∈ (Finset.Icc (lo i) (hi i)).attach,
    y ⟨⟨i, u.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ i, u.2⟩⟩ * t ^ u.1

/-- window tuples in the kernel of `A(t)` for all `t ≠ 0` -/
def winKer {ι : Type} [Fintype ι] [DecidableEq ι] (A : ℂ → Matrix ι ι ℂ) (lo hi : ι → ℤ) :
    Submodule ℂ (winIdx lo hi → ℂ) where
  carrier := {y | ∀ t : ℂ, t ≠ 0 → A t *ᵥ winEval y t = 0}
  zero_mem' := fun t _ => by
    have : winEval (0 : winIdx lo hi → ℂ) t = 0 := by funext i; simp [winEval]
    rw [this, mulVec_zero]
  add_mem' := fun {y y'} hy hy' t ht => by
    have : winEval (y + y') t = winEval y t + winEval y' t := by
      funext i; simp [winEval, add_mul, Finset.sum_add_distrib]
    rw [this, mulVec_add, hy t ht, hy' t ht, add_zero]
  smul_mem' := fun c y hy t ht => by
    have : winEval (c • y) t = c • winEval y t := by
      funext i; simp [winEval, Finset.mul_sum, mul_assoc]
    rw [this, mulVec_smul, hy t ht, smul_zero]

/-- **library fact**: a Laurent matrix with a nonzero window Plücker section of its kernel has at least
`p` window kernel tuples (Grothendieck's splitting theorem on `ℙ¹` and `h⁰(𝒪(d)) = d + 1`) -/
def BundleSections : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : ℂ → Matrix ι ι ℂ) (lo hi : ι → ℤ) (p : ℕ)
    (ord : ∀ I : Finset ι, I.card = p → Fin p ≃ I) (Sig : Finset ι → ℂ → ℂ),
    (∃ a b : ℤ, ∀ i j, LaurentOn (fun t => A t i j) a b) →
    (∃ S : Finset ℂ, ∀ t, t ≠ 0 → t ∉ S → finrank ℂ (LinearMap.ker (A t).mulVecLin) = p) →
    (∀ I, I.card = p → LaurentOn (Sig I) (∑ i ∈ I, lo i) (∑ i ∈ I, hi i)) →
    (∃ I t, I.card = p ∧ t ≠ 0 ∧ Sig I t ≠ 0) →
    (∃ S : Finset ℂ, ∀ t, t ≠ 0 → t ∉ S → ∃ B : Matrix ι (Fin p) ℂ,
      (∀ k, A t *ᵥ (fun i => B i k) = 0) ∧
      ∀ I (hI : I.card = p), Sig I t = (Matrix.of fun a b => B (ord I hI a) b).det) →
    p ≤ finrank ℂ (winKer A lo hi)

/-- the contraction along `X(T)` as a function of `t` -/
def omegaT (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  omegaAt T (t ^ Q) (evalArr T Q x t)

/-- **the section `Σ` of `det ℋ` at the quarter** (`lem:w3-detH`), with the generic kernel dimension
`p_H ≥ 2` and the Laurent form of `ω(T^Q, X(T))` -/
def Q38Det : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → Q₀ ≤ Q →
      ∀ (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (tm : Fin (Q / 4) → ℂ), QuarterMarkedData QM S3 l Q x tm →
        ∃ (p : ℕ) (ord : ∀ I : Finset (Idx m₁ m₂ m₃), I.card = p → Fin p ≃ I)
          (Sig : Finset (Idx m₁ m₂ m₃) → ℂ → ℂ), 2 ≤ p ∧
          (∃ a b : ℤ, ∀ i j, LaurentOn (fun t => omegaT QM.T Q x t i j) a b) ∧
          (∃ S : Finset ℂ, ∀ t, t ≠ 0 → t ∉ S →
            finrank ℂ (LinearMap.ker (omegaT QM.T Q x t).mulVecLin) = p) ∧
          (∀ I, I.card = p → LaurentOn (Sig I) (∑ i ∈ I, ⌈(Q : ℝ) * QM.T.startOf i⌉)
            (∑ i ∈ I, ⌊(Q : ℝ) * QM.T.endOf i⌋)) ∧
          (∃ I t, I.card = p ∧ t ≠ 0 ∧ Sig I t ≠ 0) ∧
          (∃ S : Finset ℂ, ∀ t, t ≠ 0 → t ∉ S → ∃ B : Matrix (Idx m₁ m₂ m₃) (Fin p) ℂ,
            (∀ k, omegaT QM.T Q x t *ᵥ (fun i => B i k) = 0) ∧
            ∀ I (hI : I.card = p), Sig I t = (Matrix.of fun a b => B (ord I hI a) b).det)

/-- **`Q38Section` from the library fact and the section `Σ`** -/
theorem q38Section_of (hB : BundleSections) (hD : Q38Det) : Q38Section := by
  intro hQU m₁ m₂ m₃ QM S3 l hW
  obtain ⟨q₀, Q₀, hq₀, h⟩ := hD hQU QM S3 l hW
  refine ⟨q₀, Q₀, hq₀, fun Q hQ hQ0 x tm hmd => ?_⟩
  obtain ⟨p, ord, Sig, h2, hA, hK, hS, hne, hP⟩ := h Q hQ hQ0 x tm hmd
  set lo : Idx m₁ m₂ m₃ → ℤ := fun i => ⌈(Q : ℝ) * QM.T.startOf i⌉
  set hi : Idx m₁ m₂ m₃ → ℤ := fun i => ⌊(Q : ℝ) * QM.T.endOf i⌋
  have hdim := hB (omegaT QM.T Q x) lo hi p ord Sig hA hK hS hne hP
  -- arrays versus window tuples
  have heval : ∀ (z : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ),
      winEval (lo := lo) (hi := hi) (fun q => z q.1.1 q.1.2) t = evalArr QM.T Q z t := by
    intro z t; funext i
    simp only [winEval, evalArr, fullDigits]
    exact Finset.sum_attach (Finset.Icc (lo i) (hi i)) (fun u => z i u * t ^ u)
  set rx : winIdx lo hi → ℂ := fun q => x q.1.1 q.1.2
  have hrx : rx ∈ winKer (omegaT QM.T Q x) lo hi := fun t _ => by
    rw [heval, omegaT, omegaAt, Trio.tauZ, contract_mulVec_self]
  -- a kernel tuple off the line `ℂ rx`
  obtain ⟨y, hy, hny⟩ : ∃ y ∈ winKer (omegaT QM.T Q x) lo hi, ∀ c : ℂ, y ≠ c • rx := by
    by_contra hcon
    push_neg at hcon
    have hle : winKer (omegaT QM.T Q x) lo hi ≤ Submodule.span ℂ {rx} := fun y hy => by
      obtain ⟨c, hc⟩ := hcon y hy
      rw [hc]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have h1 := Submodule.finrank_mono hle
    have h3 : finrank ℂ (Submodule.span ℂ ({rx} : Set (winIdx lo hi → ℂ))) ≤ 1 := by
      simpa using finrank_span_le_card ({rx} : Set (winIdx lo hi → ℂ))
    omega
  set yarr : Idx m₁ m₂ m₃ → ℤ → ℂ := fun v u =>
    if hu : u ∈ fullDigits QM.T Q v then y ⟨⟨v, u⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ v, hu⟩⟩ else 0
  have hyy : (fun q : winIdx lo hi => yarr q.1.1 q.1.2) = y := by
    funext q
    have hq : q.1.2 ∈ fullDigits QM.T Q q.1.1 := (Finset.mem_sigma.1 q.2).2
    simp only [yarr, dif_pos hq]
  refine ⟨yarr, fun t ht => ?_, fun ⟨c, hc⟩ => hny c ?_⟩
  · have := hy t ht
    rw [← hyy, heval] at this
    exact this
  · rw [← hyy]
    funext q
    have hq : q.1.2 ∈ fullDigits QM.T Q q.1.1 := (Finset.mem_sigma.1 q.2).2
    simp only [Pi.smul_apply, smul_eq_mul, rx]
    exact hc q.1.1 q.1.2 hq

end Circle.QB
