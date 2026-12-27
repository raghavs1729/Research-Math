import P.Circle.S3Statements

/-!
# Circle/PolarStatements — B3.14 simultaneous-zero lattice and the polar pair (positiveorbit.md l.90–195)

Conventions:
* local substitution `z = 1 + s`, `x_a = v_a + s · t_{list a} · e_{list a}(a)` (`polarSub`), a ring map
  `ℂ[z,x] → ℂ[s,v,t]` (variables `SV = Option (Idx ⊕ Fin 3)`, `none = s`); `Kst` is `ℂ(s,v,t)`,
  `Kvt = ℂ(v,t)` the residue field of the DVR at `s = 0`;
* `RegRed f g`: `f ∈ Kst` is regular at `s = 0` with reduction `g` (written `f = N/D`, `s ∤ D`);
* a *regular section* is a vector in the `Kst`-span of the substituted polynomial fields of `𝒰_Q` whose
  entries are regular (this is the saturated lattice);
* `rResp X = t_X + α_X(v_X)`, `α_X = F_X − Σ_{a∈X} b_a v_a` (response of the line structure);
* eigenvalues of `A_Y` on `D/H` are encoded by `χ(μ) = det(μ ω_J − τ(Y)_J)` for an index set `J` of
  size `rank ω` with `det ω_J ≠ 0` (then `e_J` spans a complement of `H` and
  `χ = det ω_J · charpoly(A_Y on D/H)`); "two eigenvalues of valuation `−1` with leading coefficient `g`, all
  others `≥ 0`" is: `s^{|J|} χ(μ/s) / det ω_J` is regular with reduction `μ^{|J|−2} (μ − g)²`.
* (iii) is stated for one section with `g ≠ 0` (existential), not for a generic one.
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- variables `s`, `v`, `t` -/
abbrev SV (m₁ m₂ m₃ : ℕ) := Option (Idx m₁ m₂ m₃ ⊕ Fin 3)
abbrev Kst (m₁ m₂ m₃ : ℕ) := FractionRing (MvPolynomial (SV m₁ m₂ m₃) ℂ)
abbrev Kvt (m₁ m₂ m₃ : ℕ) := FractionRing (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ)

/-- `z = 1 + s`, `x = v + s t e` -/
def polarSub : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (SV m₁ m₂ m₃) ℂ :=
  aeval fun o => match o with
    | none => 1 + X none
    | some a => X (some (Sum.inl a)) + X none * X (some (Sum.inr (listOf a))) * C (eVec (listOf a) a)

/-- reduction `s = 0` on polynomials -/
def red0 : MvPolynomial (SV m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ :=
  aeval fun o => Option.elim o 0 X

/-- `f` is regular at `s = 0` with reduction `g` -/
def RegRed (f : Kst m₁ m₂ m₃) (g : Kvt m₁ m₂ m₃) : Prop :=
  ∃ N Dn : MvPolynomial (SV m₁ m₂ m₃) ℂ, red0 Dn ≠ 0 ∧ f * algebraMap _ _ Dn = algebraMap _ _ N ∧
    g * algebraMap _ _ (red0 Dn) = algebraMap _ _ (red0 N)

/-- `t_X + α_X(v_X)` in `ℂ(v,t)` -/
def rResp (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (l : Fin 3) : Kvt m₁ m₂ m₃ :=
  let vv : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ := fun a => X (Sum.inl a)
  let alg := algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)
  alg (X (Sum.inr l)) + alg (aeval vv (Rsp.num l)) / alg (aeval vv (Rsp.den l)) -
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
      alg (C ((T.startOf a : ℝ) : ℂ)) * alg (vv a)

/-- substituted vector -/
def subVec (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃ :=
  fun a => algebraMap _ _ (polarSub (Y a))

end Circle
