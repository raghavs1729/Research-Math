import P.Circle.Active
import P.Circle.S45Statements

/-!
# Circle/ActiveStatements — B4.2 (minimal output), B4.3, B4.4, B4.11, B4.12 (i)–(ii)

Conventions (see `Circle/Active.lean`):
* the field is `K̄ = AlgebraicClosure ℂ(z,x)`; the eigenforms are those of an `EigenData` (B3.10);
* `Dx a` is a derivation of `K̄` extending `∂/∂x_a` (`PdExt`; it exists and is unique since `K̄` is
  algebraic over `ℂ(z,x)` in characteristic `0` — stated as a hypothesis, not proved);
* `IsPositiveActive MM S3 ED Δ` says `Δ` is the active orbit of B3.17 (the conclusion of
  `positivePlane_orbit` after `Δ`), so every §4 statement takes `Δ` from B3.17 and not an arbitrary
  orbit;
* `Gsp ED Δ = ⨆_{s∈Δ} K_s` is the space `G_x` of all active planes (it contains `H`).
Deferred with reasons (DONE.md): B4.1 (Lie identities on the graph chart, needs the chart Hessians and
Gabber–Kac), B4.5 (valuations on the Galois closure, needs Puiseux: poly argument), B4.6 (constant rank),
B4.7–B4.9 (saturated lattices at a divisor), B4.10 (Puiseux), B4.12 (iii) (degree of the field of
coefficients).
-/

open Matrix

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- `Dx a` extends `∂/∂x_a` from `ℂ[z,x]` -/
def PdExt (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) : Prop :=
  ∀ a (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    Dx a (algebraMap (Kzx m₁ m₂ m₃) _ (algebraMap _ _ f)) =
      algebraMap (Kzx m₁ m₂ m₃) _ (algebraMap _ _ (MvPolynomial.pderiv (some a) f))

/-- directional derivative `d_v c = Σ v_b ∂_b c` -/
def dDir (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃))
    (v : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (c : Kbar m₁ m₂ m₃) : Kbar m₁ m₂ m₃ :=
  ∑ b, v b * Dx b c

/-- `Δ` is the active orbit produced by B3.17 -/
def IsPositiveActive (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ (dF L q₀ Q₀ : ℕ) (η : ℝ), 0 < η ∧ 0 < q₀ ∧ ED.IsOrbit ↑Δ ∧ (∀ s ∈ Δ, ED.d s = 1) ∧
    ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q → ∃ k : ℕ, η * Q ≤ k ∧
      let cl : Fin 3 → Bool := ![true, true, false]
      let 𝒰 := MM.T.posPlane S3.Rsp Q cl L dF k
      MM.T.GammaSpan S3.Rsp Q cl L dF (k - ⌈η * Q⌉₊) = MM.T.GammaSpan S3.Rsp Q cl L dF k ∧
      𝒰 ≠ ⊥ ∧ 𝒰 ≤ Hgen MM.T ∧ ED.active 𝒰 = ↑Δ ∧
      ∀ Y, PolyKernelField MM.T Y →
        (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 → ∀ l,
        algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃)
            (∑ a ∈ Finset.univ.filter (fun a => listOf a = l),
              MvPolynomial.pderiv (some a) (S3.f l) * Y a)) =
          algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) (S3.f l)) *
            ∑ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))

/-- `G = ⨆_{s∈Δ} K_s` -/
def Gsp {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) :
    Submodule (Kbar m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) :=
  ⨆ s ∈ Δ, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s)

/-- the output of B4.3 for one active eigenform: normalized conormals `nv i` (with `nv i (e i) = 1`),
`ρ ≠ 0` normalizing `σ` against `τ_z` on `K_s × K_s × D`, all constant along `G` -/
structure ActiveForm {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n))
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (s : Fin ED.n) where
  ρ : Kbar m₁ m₂ m₃
  nv : Fin 3 → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃
  e : Fin 3 → Idx m₁ m₂ m₃
  e_list : ∀ i, listOf (e i) = i
  conormal : ∀ i, IsConormal (Kbar m₁ m₂ m₃) T ED.lam i s (nv i)
  normed : ∀ i, nv i (e i) = 1
  ρ_ne : ρ ≠ 0
  normalized : Normalized (Kbar m₁ m₂ m₃) T ED.lam s ρ nv
  const_nv : ∀ g ∈ Gsp ED Δ, ∀ i a, dDir Dx g (nv i a) = 0
  const_ρ : ∀ g ∈ Gsp ED Δ, dDir Dx g ρ = 0

variable (hU : UnitaryRankBound) (hstrip : StripTheorem)

/-- the image of `z` and `x_a` in `K̄` -/
def zBar (m₁ m₂ m₃ : ℕ) : Kbar m₁ m₂ m₃ := algebraMap (Kzx m₁ m₂ m₃) _ (genPt none)
def xBar (a : Idx m₁ m₂ m₃) : Kbar m₁ m₂ m₃ := algebraMap (Kzx m₁ m₂ m₃) _ (genPt (some a))

/-- `\overline{ℂ(z)}[x]` inside `K̄` -/
def CzbarX (m₁ m₂ m₃ : ℕ) : Subalgebra ℂ (Kbar m₁ m₂ m₃) :=
  Algebra.adjoin ℂ ({c | IsAlgebraic (Algebra.adjoin ℂ {zBar m₁ m₂ m₃}) c} ∪ Set.range xBar)


/-- list-`i` part of a vector -/
def listPart (i : Fin 3) (g : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃ :=
  fun a => if listOf a = i then g a else 0

/-- `L_i = ker R_i`, `R_i(p) = (d n_i)(p − α_i(p) x_i)`: the differential of `n_i` (a matrix
`∂_b n_i(a)`) paired with `q = p − α_i(p) x_i` in the index `a` (activepotential.md l.60–68). Corrected
 (the cover argument argument, finding 4; earlier form differentiated `n_i` along `q`); equals `S45.potKer`. -/
def potentialKer {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s : Fin ED.n}
    (AF : ActiveForm ED Δ Dx s) (i : Fin 3) : Set (Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) :=
  {p | p = listPart i p ∧
    let α := alphaLog (Kbar m₁ m₂ m₃) T AF.nv i
    let q := p - (∑ a, α a * p a) • listPart i (fun a => xBar a)
    ∀ b, ∑ a, Dx b (AF.nv i a) * q a = 0}

end Circle
