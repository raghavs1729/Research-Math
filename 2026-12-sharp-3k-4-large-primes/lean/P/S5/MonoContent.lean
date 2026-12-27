import P.S5.GenIrred
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.GroupAction.Jordan

/-!
# S5/MonoContent — the minimal library content of `MonodromyTransfer` (B5.5)

focalroots.md l.106–167; w2-a89.tex, proof of the focal roots lemma, "Monodromy" and "Choosing the rows".

The named hypothesis `Circle.S5.MonodromyTransfer` (RootsIndep) splits into:
* **(G) symmetric Galois group**: `GaloisSymmetric P̃` — the Galois group of the reduced generic polynomial
  `𝒫̃ = T^{−L} f(T^Q, X_ξ(T))` over `ℂ(ξ)` acts on its roots as the full symmetric group. By Jordan's
  theorem (in mathlib: `Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem`,
  `MulAction.isPreprimitive_of_is_two_pretransitive`) it follows from
  (G1) `GaloisTwoTransitive` and (G2) `GaloisHasSwap`: proved here, `galoisSymmetric_of`.
* **(S) specialization**: (G) ⇒ `MonodromyTransfer` (`monodromyTransfer_of_galoisSymmetric`, statement
  only). Paper proof (pure algebra): `Π = ∏_S det(E_i(θ_k))_{i, k∈S}^2` over the
  `#ι`-subsets `S` of roots is Galois invariant, so `Π ∈ ℂ(ξ)`; one `det ≠ 0` (from the generic
  all-roots hypothesis, by specialization through lying-over) gives all `det ≠ 0` (Galois moves `S` to
  any `S'`), so `Π ≠ 0`; where its numerator, `lc(𝒫̃)` and `Res(𝒫̃, 𝒫̃')` do not vanish, every `#ι`
  specialized roots give an invertible matrix.
-/

open Polynomial

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- `ℂ(ξ)` -/
abbrev Kξ (m₁ m₂ m₃ : ℕ) := FractionRing (Rξ m₁ m₂ m₃)

instance factSplitsSF (p : (Kξ m₁ m₂ m₃)[X]) :
    Fact ((p.map (algebraMap _ p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩

/-- `𝒫̃` over `ℂ(ξ)` -/
abbrev redK (P : (Rξ m₁ m₂ m₃)[X]) : (Kξ m₁ m₂ m₃)[X] := P.map (algebraMap _ (Kξ m₁ m₂ m₃))

/-- the image of the Galois group of `𝒫̃` in the permutations of its roots -/
abbrev galPerm (P : (Rξ m₁ m₂ m₃)[X]) :
    Subgroup (Equiv.Perm ((redK P).rootSet (redK P).SplittingField)) :=
  (Gal.galActionHom (redK P) (redK P).SplittingField).range

/-- **(G)** the Galois group of `𝒫̃` over `ℂ(ξ)` is the full symmetric group of its roots -/
def GaloisSymmetric (P : (Rξ m₁ m₂ m₃)[X]) : Prop :=
  Function.Surjective (Gal.galActionHom (redK P) (redK P).SplittingField)

/-- **(G1)** doubly transitive on the roots (source: the incidence of two ordered distinct roots is
irreducible, an affine bundle over `Z × Z` minus the diagonal) -/
def GaloisTwoTransitive (P : (Rξ m₁ m₂ m₃)[X]) : Prop :=
  MulAction.IsMultiplyPretransitive (galPerm P) ((redK P).rootSet (redK P).SplittingField) 2

open scoped Classical in
/-- **(G2)** contains a transposition (source: a simple tangency `P(t) = P'(t) = 0`, `P''(t) ≠ 0`, other
roots simple; a small loop exchanges the two merging roots — algebraically, inertia at a prime of
`ℂ[ξ]` where the discriminant vanishes simply) -/
def GaloisHasSwap (P : (Rξ m₁ m₂ m₃)[X]) : Prop :=
  ∃ g ∈ galPerm P, Equiv.Perm.IsSwap g

/-- Jordan: (G1) and (G2) give (G) -/
theorem galoisSymmetric_of (P : (Rξ m₁ m₂ m₃)[X]) (h2 : GaloisTwoTransitive P)
    (hs : GaloisHasSwap P) : GaloisSymmetric P := by
  classical
  obtain ⟨g, hg, hsw⟩ := hs
  have hprim := MulAction.isPreprimitive_of_is_two_pretransitive h2
  have htop := Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim g hsw hg
  intro σ
  have : σ ∈ galPerm P := by rw [htop]; exact Subgroup.mem_top σ
  exact MonoidHom.mem_range.mp this

end Circle.S5c
