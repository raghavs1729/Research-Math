import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Leaf (e): the isotropic dimension bound behind claim (2)

PROOF.md §2 (2), via geometry/minimuminputs.md l.60–69: the direct sum of the restricted
list spaces is isotropic for an alternating form of rank `2|Ω|` whose radical meets it in
`P`; "its image modulo that radical has dimension at most `|Ω|`". Exact statement: for an
alternating (hence reflexive) bilinear form `B` on a finite-dimensional space `V` and a
totally isotropic subspace `W`,
`2 (dim W − dim (W ∩ ker B)) + dim ker B ≤ dim V`,
i.e. `dim W − dim (W ∩ ker B) ≤ rank B / 2`.
-/

open Module LinearMap LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Leaf (e).** -/
theorem isotropic_finrank_bound (B : LinearMap.BilinForm K V) (hB : B.IsAlt) (W : Submodule K V)
    (hW : ∀ x ∈ W, ∀ y ∈ W, B x y = 0) :
    2 * (finrank K W - finrank K (W ⊓ LinearMap.ker B : Submodule K V)) +
        finrank K (LinearMap.ker B) ≤ finrank K V := by
  have hrefl : B.IsRefl := hB.isRefl
  set k := LinearMap.ker B
  set W' := W ⊔ k
  -- `W'` is still totally isotropic
  have hW' : W' ≤ B.orthogonal W' := by
    intro y hy
    rw [mem_orthogonal_iff]
    intro x hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
    have h1 : B x₂ = 0 := hx₂
    have h2 : B y₂ = 0 := hy₂
    have h3 : B x₁ y₂ = 0 := hrefl _ _ (by rw [h2]; rfl)
    simp only [map_add, LinearMap.add_apply, h1, LinearMap.zero_apply, h3, hW x₁ hx₁ y₁ hy₁]
    simp
  have hk : k ≤ W' := le_sup_right
  have horth := finrank_add_finrank_orthogonal' (B := B) W'
  have hinf : (W' ⊓ B.ker : Submodule K V) = k := inf_eq_right.2 hk
  rw [show (B.ker : Submodule K V) = k from rfl] at horth
  rw [inf_eq_right.2 hk] at horth
  have hle : finrank K W' ≤ finrank K (B.orthogonal W') := Submodule.finrank_mono hW'
  have hsup : finrank K W' + finrank K (W ⊓ k : Submodule K V) = finrank K W + finrank K k :=
    Submodule.finrank_sup_add_finrank_inf_eq W k
  have hWk : finrank K (W ⊓ k : Submodule K V) ≤ finrank K W :=
    Submodule.finrank_mono inf_le_left
  have hor : finrank K W' + finrank K (B.orthogonal W') = finrank K V + finrank K k := horth
  omega
