import P.Circle.Tensor

/-!
# Circle/Second — coordinate-free second forms and `b` (U11; secondsections.md l.10–66)

Definitions only; this replaces `bOf` (Tensor.lean) for `b_D` and `b_E`. `bOf` inverted a coordinate block
of `ι_x τ` on all of `D`; for `b_E` the forms are those of `S|_E` on the space `E`, and coordinate vectors
are not in `E`, so `bOf` computed a different number (finding 1 of the pfaffian argument, checked there
numerically). The definition below follows the `Claim4.IsSecond`/`Claim4.bMax`
(`lean/P/Claim4/SecondForms.lean`), with the family given as a plain function.

* `formsOn τ W ξ`: the bilinear form `ι_ξ τ` restricted to `W × W` (`ξ` in all of `D`).
* `IsSecond L ξ₀ ξ η β`: `β(h, l) = L ξ₀ (w, w')` whenever `L ξ₀ w = L ξ h` and `L ξ₀ w' = L η l`, for
  `h, l ∈ ker L ξ₀`.
* `bMax L ξ₀ Dir`: the largest rank of a combination of second forms with direction pairs in `Dir`.
-/

open Module

noncomputable section

namespace Circle

variable {K X D : Type*} [Field K] [AddCommGroup D] [Module K D]

/-- `β` is the second form of `L` at `ξ₀` in the directions `ξ, η` -/
def IsSecond (L : X → D →ₗ[K] D →ₗ[K] K) (ξ₀ ξ η : X)
    (β : LinearMap.BilinForm K (LinearMap.ker (L ξ₀))) : Prop :=
  ∀ (h l : LinearMap.ker (L ξ₀)) (w w' : D), L ξ₀ w = L ξ h → L ξ₀ w' = L η l → β h l = L ξ₀ w w'

/-- combinations of second forms with directions in `Dir` -/
def secondSpan (L : X → D →ₗ[K] D →ₗ[K] K) (ξ₀ : X) (Dir : Set (X × X)) :
    Submodule K (LinearMap.BilinForm K (LinearMap.ker (L ξ₀))) :=
  Submodule.span K {β | ∃ p ∈ Dir, IsSecond L ξ₀ p.1 p.2 β}

/-- the largest rank of a combination -/
def bMax (L : X → D →ₗ[K] D →ₗ[K] K) (ξ₀ : X) (Dir : Set (X × X)) : ℕ :=
  sSup {n | ∃ β ∈ secondSpan L ξ₀ Dir, n = finrank K (LinearMap.range β)}

variable {F : Type*} [Field F] {m₁ m₂ m₃ : ℕ}

/-- `ι_ξ τ` restricted to `W × W` -/
def formsOn (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F)
    (W : Submodule F (Idx m₁ m₂ m₃ → F)) (ξ : Idx m₁ m₂ m₃ → F) : W →ₗ[F] W →ₗ[F] F :=
  (Matrix.toLinearMap₂' F (contract τ ξ)).compl₁₂ W.subtype W.subtype

/-- direction pairs in one list, inside `W` -/
def pairsIn (W : Submodule F (Idx m₁ m₂ m₃ → F)) : Set ((Idx m₁ m₂ m₃ → F) × (Idx m₁ m₂ m₃ → F)) :=
  {pq | ∃ l : Fin 3, pq.1 ∈ onList l ⊓ W ∧ pq.2 ∈ onList l ⊓ W}

end Circle
