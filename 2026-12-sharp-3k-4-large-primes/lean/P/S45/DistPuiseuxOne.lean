import P.S45.DistOne

/-!
# S45/DistPuiseuxOne — the library statement "Puiseux at `z − 1`" needed by `DistOne`

`PuiseuxAtOne m₁ m₂ m₃`: (i) some valuation of `K̄` extends the `(z − 1)`-adic order of `ℂ[z,x]`
(`IsPadicExt (z − 1)`), and (ii) for **every** such valuation and every family `Dx` of derivations of `K̄` extending
`∂/∂x_a` (`PdExt`), `x`-logarithmic derivatives are regular: `v(∂_a f / f) ≤ 1` for `f ≠ 0`.

Proof route (library): embed `K̄` over `ℂ(z,x)` into Puiseux series in `t = z − 1` with coefficients in
`L = \overline{ℂ(x)}` (Newton–Puiseux, `newton_puiseux` in `P/Poly/Puiseux.lean`); `v` = order in `t`; the
coefficientwise extensions of `∂/∂x_a` to `L` restrict on `K̄` to `Dx a` (uniqueness of extensions of derivations
to algebraic extensions, `derivation_eq_zero` in `S45/DualPotential.lean`); a series `f = c t^q (1 + h)`,
`c ∈ L^×`, `v(h) < 1`, has `∂f/f = ∂c/c + ∂h/(1+h)`, regular. (ii) for every `v`: extensions of a valuation to the
normal extension `K̄` are conjugate, and `Dx` commutes with the Galois group (`pd_galois`).

With it, `DistOne` reduces to its chart field `at_one` (`DistOne.ofPuiseux`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

/-- **Puiseux at `z − 1`: the needed statement** -/
def PuiseuxAtOne (m₁ m₂ m₃ : ℕ) : Prop :=
  (∃ v : Valuation (Kbar m₁ m₂ m₃) Γq, IsPadicExt (X none - 1) v) ∧
  ∀ v : Valuation (Kbar m₁ m₂ m₃) Γq, IsPadicExt (X none - 1) v →
    ∀ Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃), PdExt Dx →
      ∀ (a : Idx m₁ m₂ m₃) (f : Kbar m₁ m₂ m₃), f ≠ 0 → v (Dx a f / f) ≤ 1

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {ED : EigenData T}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- `DistOne` from `PuiseuxAtOne` and the chart value at `z = 1` on one extension `v` -/
def DistOne.ofPuiseux {s₀ : Fin ED.n} (N : DistNormal ED s₀) (hP : PuiseuxAtOne m₁ m₂ m₃) (hDx : PdExt Dx)
    (v : Valuation (Kbar m₁ m₂ m₃) Γq) (hv : IsPadicExt (X none - 1) v)
    (hone : v (Sval (Kbar m₁ m₂ m₃) T N.ρ N.ν / uProd m₁ m₂ m₃ - 1) < 1) : DistOne N Dx where
  v := v
  padic := hv
  logreg := hP.2 v hv Dx hDx
  at_one := hone

end S45

end Circle
