import P.S3.GraphPtSpec

/-!
# S3/GraphPtCut — the named statements of the cut (blocks B, C, D)

* `RootR ED sℓ p g β` — **(R)** at a point, free of branch values and of any parametrisation: for every polynomial
  kernel field `Y` with `Y(p) = g` and every presentation `D · Q = N` of the orbit polynomial
  `Q = ∏_{u ∈ orbit(sℓ)} (X − λ_u(Y))` (`orbitPoly_exists`), `N(p)(β) = 0`.
* `RootSeed MM S3 ED sℓ` — **output of B, input of C**: for every chart, (R) at `p = (e^t, Z_t(y + w))`,
  `g = Z_t(h₀ + β w)`, for all `(t, v, w)` of the kernel bundle in a ball around one bundle point
  `(t₀, v₀, w₀)` with all `ν(w₀)_i ≠ 0` (so the set is not empty), `h₀ ∈ H₀`, `β ∈ ℂ`.
* `RootAll MM S3 ED sℓ` — **output of C**: the same for every `(t, v, w)` with `G.Pt t v`, `w ∈ K_y`, all
  `ν(w)_i ≠ 0`. No hypothesis on the rank at `x` (not needed: `Y(p) = Z_t(h₀ + βw)` is the hypothesis).
* `ContInput` — **block C**: `RootSeed → RootAll`.
* `BranchValExists` — **block D1**: values of the eigenform coefficients exist at every point off a proper
  algebraic set.
* `rootAll_prod` (proved): `RootAll` and `branchVal_orbit_eval` give `D(p) · ∏_{u}(β − Lam_u(Y(p))) = 0`.
-/

open Circle

noncomputable section

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- **(R)** at the point `p`, for the kernel vector `g` (full coordinates) and the root `β` -/
def RootR {T : Trio m₁ m₂ m₃} (ED : EigenData T) (sℓ : Fin ED.n) (p : ZX m₁ m₂ m₃ → ℂ)
    (g : Idx m₁ m₂ m₃ → ℂ) (β : ℂ) : Prop :=
  ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, PolyKernelField T Y →
    (∀ a, MvPolynomial.eval p (Y a) = g a) →
    ∀ (Q : Polynomial K) (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (N : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ)),
      Q.map (algebraMap K Kb) = ∏ u ∈ orbitFinset ED sℓ,
        (Polynomial.X - Polynomial.C (ED.lam u (toBar fun a => algebraMap _ K (Y a)))) →
      N.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D) * Q →
      (N.map (MvPolynomial.eval p)).eval β = 0

/-- **the seed** (output of block B, input of block C) -/
def RootSeed (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
    ∃ (t₀ : ℂ) (v₀ w₀ : Idx m₁ m₂ m₃ → ℂ) (r : ℝ), 0 < r ∧ G.Pt t₀ v₀ ∧ w₀ ∈ G.Kker MM.T t₀ v₀ ∧
      (∀ i, G.nu t₀ v₀ w₀ i ≠ 0) ∧
      ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), ‖t - t₀‖ < r → ‖v - v₀‖ < r → ‖w - w₀‖ < r → G.Pt t v →
        w ∈ G.Kker MM.T t v → (∀ i, G.nu t v w i ≠ 0) → ∀ h₀ ∈ G.H0 MM.T t v, ∀ β : ℂ,
          RootR ED sℓ (ptOf MM.T t (G.y t v + w)) (Zt MM.T t (h₀ + β • w)) β

/-- **(R) everywhere** (output of block C) -/
def RootAll (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker MM.T t v → (∀ i, G.nu t v w i ≠ 0) →
      ∀ h₀ ∈ G.H0 MM.T t v, ∀ β : ℂ,
        RootR ED sℓ (ptOf MM.T t (G.y t v + w)) (Zt MM.T t (h₀ + β • w)) β

/-- **block C** (continuation) -/
def ContInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n),
    RootSeed MM S3 ED sℓ → RootAll MM S3 ED sℓ

/-- **block D1**: branch values exist off a proper algebraic set -/
def BranchValExists : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (ED : EigenData T),
    ∃ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, D ≠ 0 ∧
      ∀ p : ZX m₁ m₂ m₃ → ℂ, MvPolynomial.eval p D ≠ 0 → ∃ Lam, BranchVal ED p Lam

/-- (R) with branch values: the orbit product vanishes, up to the denominator -/
theorem rootR_prod {T : Trio m₁ m₂ m₃} {ED : EigenData T} {sℓ : Fin ED.n} {p : ZX m₁ m₂ m₃ → ℂ}
    {g : Idx m₁ m₂ m₃ → ℂ} {β : ℂ} (h : RootR ED sℓ p g β)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hY : PolyKernelField T Y)
    (hg : ∀ a, MvPolynomial.eval p (Y a) = g a) (Q : Polynomial K) (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (N : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ))
    (hQ : Q.map (algebraMap K Kb) = ∏ u ∈ orbitFinset ED sℓ,
      (Polynomial.X - Polynomial.C (ED.lam u (toBar fun a => algebraMap _ K (Y a)))))
    (hN : N.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D) * Q)
    (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) (hLam : BranchVal ED p Lam) :
    MvPolynomial.eval p D * ∏ u ∈ orbitFinset ED sℓ, (β - ∑ a, Lam u a * g a) = 0 := by
  have e := branchVal_orbit_eval ED (orbitFinset ED sℓ) Y Q hQ D N hN p Lam hLam β
  rw [h Y hY hg Q D N hQ hN] at e
  rw [← e]
  congr 1
  exact Finset.prod_congr rfl fun u _ => by simp only [hg]

end S3.GPt
