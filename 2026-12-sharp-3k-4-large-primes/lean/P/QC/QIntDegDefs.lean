import P.QC.QIntDefs
import P.QC.QBStep2
import P.QC.DegKernel

/-!
# QC/QIntDegDefs — frozen sub-statements for `lem:w3-degU` (`QBun.QuarterDegU0`)

Source: `w3-orbit.tex` l.207–222. Route (elementary form of the source's norm argument, in the Plücker encoding of
`DegNonneg`): let `w^H`, `w^U` be saturated Laurent bases of the substituted `H ⊇ 𝒰`, `y_1..y_c ∈ H` a complement of
`𝒰` and `λ_1..λ_c` inactive forms with `δ = det λ_i(y_j) ≠ 0` (`InactiveComplement`), `(w^U; y) = R · w^H`.
At every valuation `v` of `FT̄` trivial on `ℂ(P)`, `lem:w3-integral` and `LocalCmp` (applied in the frame of the
place) bound `v(δ / det R)` by `1`, `v(T)^{a_H − a_U}`, `v(T)^{b_U − b_H}` according to `v(T) = 1`, `< 1`, `> 1`
(`a`, `b` the two halves of the degree of `DegNonneg`). `NoSmall` then gives `a_U + b_U ≥ a_H + b_H ≥ 0`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace Circle.QInt

open QC2

/-- **(D1)** a complement of `𝒰` in `H` on which inactive forms have a nonzero determinant (Galois descent of the
common kernel of the inactive forms) -/
def InactiveComplement : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (ED : EigenData T), (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n,
    ∃ (c : ℕ) (y : Fin c → Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) (σ : Fin c → Fin ED.n),
      (∀ j, y j ∈ Hgen T) ∧ (∀ i, σ i ∉ galOrbit ED i₀) ∧
      (Matrix.of fun i j => ED.lam (σ i) (toBar (y j))).det ≠ 0 ∧
      ∀ h ∈ Hgen T, ∃ a : Fin c → Kzx m₁ m₂ m₃, h - ∑ j, a j • y j ∈ quarterU ED (galOrbit ED i₀)

/-- **(D2)** a nonzero element of `FT̄` cannot be integral at all places trivial on `ℂ(P)` and small at `T = ∞` -/
def NoSmall : Prop :=
  ∀ (m₁ m₂ m₃ : ℕ) (ε : AlgebraicClosure (FT m₁ m₂ m₃)), ε ≠ 0 →
    (∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation (AlgebraicClosure (FT m₁ m₂ m₃)) Γ),
      (∀ c : Fp m₁ m₂ m₃, v (algebraMap (FT m₁ m₂ m₃) _ (cF c)) ≤ 1) → v ε ≤ 1) →
    (∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation (AlgebraicClosure (FT m₁ m₂ m₃)) Γ),
      (∀ c : Fp m₁ m₂ m₃, v (algebraMap (FT m₁ m₂ m₃) _ (cF c)) ≤ 1) →
      1 < v (algebraMap (FT m₁ m₂ m₃) _ TF) → v ε < 1) → False

/-- **(D3)** local comparison of lattices: `K ⊆ L` fields, `vL` a valuation of `L`; rows `w^U` (`r`), `y` (`c`),
`w^H` (`r + c`) in `Kⁿ` with `(w^U; y) = R · w^H`; `L`-valued forms `λ_i` on `Kⁿ` killing `w^U` and integral on the
integral vectors of the span of `w^H`. Then `v(det λ_i(y_j)) · v(minor of w^U) ≤ v(det R) · max v(minors of w^H)`. -/
def LocalCmp : Prop :=
  ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (vL : Valuation L Γ) {n : Type} [Fintype n] [DecidableEq n] (r c : ℕ)
    (wU : Fin r → n → K) (y : Fin c → n → K) (wH : Fin (r + c) → n → K)
    (R : Matrix (Fin (r + c)) (Fin (r + c)) K),
    (∀ j, Fin.append wU y j = ∑ k, R j k • wH k) →
    ∀ lam : Fin c → (n → K) →ₗ[K] L, (∀ i j, lam i (wU j) = 0) →
    (∀ h ∈ Submodule.span K (Set.range wH), (∀ α, vL (algebraMap K L (h α)) ≤ 1) → ∀ i, vL (lam i h) ≤ 1) →
    ∀ MH : Γ, (∀ g : Fin (r + c) → n, vL (algebraMap K L (Matrix.of fun j k => wH j (g k)).det) ≤ MH) →
    ∀ g : Fin r → n,
      vL (Matrix.of fun i j => lam i (y j)).det * vL (algebraMap K L (Matrix.of fun j k => wU j (g k)).det) ≤
        vL (algebraMap K L R.det) * MH

end Circle.QInt
