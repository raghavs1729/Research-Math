import P.S5.MarkedPoints

/-!
# S5/B58Parts — B5.8 (corrected): its parts, and the tangency step

graphroots.md l.124–174; w2-a89.tex "Tangency at the unmarked roots". The corrected B5.8 is
`TangencyHyp` (MarkedHyp.lean). Its proof splits as follows.

* `RankPoint`: a `GoodPoint` without (ii) and with only the rank half of (iv) (rank `2r` at every
  unmarked nonzero root of `P = f_i(T^Q, X_i(T))`).
* `tangency_of_rank` (proved here): with `tangency` (B3.9(b)), the rank half of (iv) gives
  the tangency half: `d_{x_i} f_i` kills the kernel at those roots.
* `MovedEvalOnto` (strengthened B5.7(b), not in the original statement): at any solution of (3) near
  the initial one, with the marked points `t_s` kept (off the grid), the values of one list at an
  unmarked `t₀ ≠ 0` are locally free. (b) only allows `t = ξs` (on the grid), but
  B5.8 needs the marked points off the grid (`t_s^Q ≠ 1`) while the other lists are made generic at the
  unmarked roots ("The other two lists can still vary independently and have submersive evaluation at
  each unmarked root", l.169–171). Provable with `local_onto` as in `marked_b`, with the derivative at
  the moved point close to the one at the initial point.
* `CylinderRank` (section 3 input, B3.9(a) with gausstangent.md / positiveorbit.md): off a proper
  closed subset `g = 0` of the cylinder `f_i(z, x_i) = 0`, some values of the other two lists give
  the contraction rank `2r`.
* `RootAvoid` (algebra, from `irreducible_reduced` of the width argument): for generic coefficients of list `i`,
  no nonzero root `r` of `P` has `g(r^Q, X_i(r)) = 0` when `f_i ∤ g` (l.161–168: "for generic
  single-list coefficients every root avoids that exception"; algebraically: `P̃` is irreducible
  over `ℂ(ξ)` and does not divide `g(T^Q, X_i(T))`, so their resultant is a nonzero polynomial in `ξ`).
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- **B3.9(b)** `tangency` for the §3 data, as a hypothesis -/
def TangencyB39 (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : Prop :=
  ∀ (l : Fin 3) (z : ℂ), z ≠ 0 → ∀ x : Idx m₁ m₂ m₃ → ℂ, evalZX (z, x) (S3.f l) = 0 →
    (contract (MM.T.tauZ z) x).rank = twoR MM.T → ∀ h : Idx m₁ m₂ m₃ → ℂ,
      contract (MM.T.tauZ z) x *ᵥ h = 0 →
      ∑ a ∈ Finset.univ.filter (fun a => listOf a = l),
        evalZX (z, x) (MvPolynomial.pderiv (some a) (S3.f l)) * h a = 0

/-- **tangency at the unmarked roots from the rank** (the second half of B5.8(iv)) -/
theorem tangency_of_rank (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (htang : TangencyB39 MM S3) (i : Fin 3) (Q : ℕ) (Xf : Idx m₁ m₂ m₃ → ℂ[X]) (r : ℂ)
    (hr : r ∈ nzRoots (rootPoly Q (S3.f i) Xf))
    (hrank : (omegaAt MM.T (r ^ Q) (evalFamily Xf r)).rank = twoR MM.T)
    (h : Idx m₁ m₂ m₃ → ℂ) (hh : omegaAt MM.T (r ^ Q) (evalFamily Xf r) *ᵥ h = 0) :
    ∑ a ∈ Finset.univ.filter (fun a => listOf a = i),
      evalZX (r ^ Q, evalFamily Xf r) (MvPolynomial.pderiv (some a) (S3.f i)) * h a = 0 := by
  have hr' := Finset.mem_filter.mp hr
  have hr0 : r ≠ 0 := hr'.2
  have hroot : (rootPoly Q (S3.f i) Xf).eval r = 0 := by
    have hm := Multiset.mem_toFinset.mp hr'.1
    exact (mem_roots'.mp hm).2
  rw [eval_rootPoly] at hroot
  exact htang i (r ^ Q) (pow_ne_zero _ hr0) _ hroot hrank h hh

/-- a `GoodPoint` without (ii) and with only the rank half of (iv) -/
def RankPoint (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (i : Fin 3) (Q m : ℕ)
    (ξs : Fin m → ℂ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (ε : ℝ) (t : Fin m → ℂ)
    (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ) : Prop :=
  MarkedSystem S3.f Q m (loW MM.T Q) (hiW MM.T Q) t ξ ∧ (∀ s, ‖t s - ξs s‖ < ε) ∧
    (∀ a u, ‖ξ a u - ξ0 a u‖ < ε) ∧ (∀ s, t s ^ Q ≠ 1) ∧
    Function.Injective t ∧ (∀ s, t s ≠ 0) ∧
    let Xf := digitFamily (loW MM.T Q) (hiW MM.T Q) ξ
    let P := rootPoly Q (S3.f i) Xf
    (∀ (j : Fin 3) (ζ' : ℂ), ζ' ^ Q = 1 → listSum j (evalFamily Xf ζ') ≠ 0) ∧
    (∀ r ∈ nzRoots P, P.rootMultiplicity r = 1) ∧
    ((m : ℤ) + trimCount MM Q i ≤ (nzRoots P).card) ∧
    (∀ R ⊆ nzRoots P, (R.card : ℤ) = trimCount MM Q i →
      ∀ Y : Idx m₁ m₂ m₃ → ℂ[X], (∀ a, listOf a ≠ i → Y a = 0) →
        (∀ a n, (Y a).coeff n ≠ 0 → loW MM.T Q a ≤ n ∧ (n : ℤ) ≤ hiW MM.T Q a - 1) →
        (∀ r ∈ R, (jacPoly Q (S3.f i) i Xf Y).eval r = 0) → ∀ a, Y a = 0) ∧
    ∀ r ∈ nzRoots P, (∀ s, r ≠ t s) →
      (omegaAt MM.T (r ^ Q) (evalFamily Xf r)).rank = twoR MM.T

/-- **from `RankPoint` to `GoodPoint`**, given (ii) -/
theorem goodPoint_of_rankPoint (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (htang : TangencyB39 MM S3) (i : Fin 3) (Q m : ℕ) (ξs : Fin m → ℂ)
    (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (ε : ℝ) (t : Fin m → ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (hp : RankPoint MM S3 i Q m ξs ξ0 ε t ξ)
    (hii : (contract (MM.T.tauZ ((RatFunc.X : RatFunc ℂ) ^ Q))
        (fun a => algebraMap ℂ[X] (RatFunc ℂ) (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ a))).rank =
      twoR MM.T) :
    GoodPoint MM S3 i Q m ξs ξ0 ε t ξ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, hi, hiii, hc, hind, hiv⟩ := hp
  refine ⟨h0, h1, h2, h3, h4, h5, hi, hii, hiii, hc, hind, fun r hr hrs => ⟨hiv r hr hrs, ?_⟩⟩
  exact fun h hh => tangency_of_rank MM S3 htang i Q _ r hr (hiv r hr hrs) h hh

/-- **strengthened B5.7(b)**: at any solution near the initial one, with the marked points kept,
the values of one list at an unmarked `t₀ ≠ 0` are locally free, the other lists unchanged -/
def MovedEvalOnto (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (Q m : ℕ) (ξs : Fin m → ℂ)
    (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (ε : ℝ) : Prop :=
  ∀ (t : Fin m → ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ),
    MarkedSystem S3.f Q m (loW MM.T Q) (hiW MM.T Q) t ξ → (∀ s, ‖t s - ξs s‖ < ε) →
    (∀ a u, ‖ξ a u - ξ0 a u‖ < ε) →
    ∀ (j : Fin 3) (t₀ : ℂ), t₀ ≠ 0 → (∀ s, t₀ ≠ t s) → ∀ ε' > 0, ∃ δ > 0,
      ∀ w : Idx m₁ m₂ m₃ → ℂ,
        (∀ a, listOf a = j → ‖w a - (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ a).eval t₀‖ < δ) →
        ∃ ξ' : Idx m₁ m₂ m₃ → ℤ → ℂ,
          MarkedSystem S3.f Q m (loW MM.T Q) (hiW MM.T Q) t ξ' ∧
          (∀ a u, listOf a ≠ j → ξ' a u = ξ a u) ∧
          (∀ a, listOf a = j → (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ' a).eval t₀ = w a) ∧
          ∀ a u, ‖ξ' a u - ξ a u‖ < ε'

/-- **section 3 input**: off a proper closed subset of the cylinder `f_i = 0`, some values of the
other lists give rank `2r` -/
def CylinderRank (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (i : Fin 3) : Prop :=
  ∃ g : MvPolynomial (ZX m₁ m₂ m₃) ℂ, OnlyList i g ∧ ¬ (S3.f i ∣ g) ∧
    ∀ (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ), z ≠ 0 → evalZX (z, x) (S3.f i) = 0 → evalZX (z, x) g ≠ 0 →
      ∃ y : Idx m₁ m₂ m₃ → ℂ, (∀ a, listOf a = i → y a = x a) ∧
        (omegaAt MM.T z y).rank = twoR MM.T

/-- **root avoidance** (algebra): for generic coefficients, no nonzero root of `f(T^Q, X(T))` lies on
`g = 0` when `f ∤ g` (both on list `l`) -/
def RootAvoid (f g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ) : Prop :=
  Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
    ∀ r ∈ nzRoots (rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u)))),
      evalZX (r ^ Q, evalFamily (digitFamily lo hi (fun a u => ξ (a, u))) r) g ≠ 0

end Circle.S5c
