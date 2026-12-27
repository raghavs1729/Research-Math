import P.AltRankEven

/-!
# Linalg/AltReduction — rank of an alternating form along a subspace

For an alternating (more generally reflexive) bilinear form `B` on a finite-dimensional space `V`
and any subspace `W`, with `N = W ∩ W^⊥` and `R = V^⊥` (the kernel of `B`):

  `rank B = rank B|_W + 2 (dim N − dim (N ∩ R)) + rank B|_{W^⊥}`.

This is the coordinate-free form of the "Schur complement, then residual" argument of
kernelvariation.md l.43–53 (B2.1): `W = E`, `N = H_x`, `dim N − dim (N ∩ R) = j`, and `W^⊥` carries
the residual block.
-/

open Module LinearMap LinearMap.BilinForm Submodule

namespace AltReduction

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem orthogonal_orthogonal (B : LinearMap.BilinForm K V) (hB : B.IsRefl) (W : Submodule K V) :
    B.orthogonal (B.orthogonal W) = W ⊔ B.orthogonal ⊤ := by
  have hle : W ⊔ B.orthogonal ⊤ ≤ B.orthogonal (B.orthogonal W) :=
    sup_le (le_orthogonal_orthogonal hB) (orthogonal_le le_top)
  refine (eq_of_le_of_finrank_le hle ?_).symm
  have h1 := finrank_add_finrank_orthogonal hB W
  have h2 := finrank_add_finrank_orthogonal hB (B.orthogonal W)
  have h3 : B.orthogonal W ⊓ B.orthogonal ⊤ = B.orthogonal ⊤ :=
    inf_eq_right.2 (orthogonal_le le_top)
  rw [h3] at h2
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq W (B.orthogonal ⊤)
  omega

/-- the reduction formula, in additive form -/
theorem rank_eq (B : LinearMap.BilinForm K V) (hB : B.IsRefl) (W : Submodule K V) :
    finrank K V - finrank K (B.orthogonal ⊤) =
      rankOn B W + 2 * (finrank K (W ⊓ B.orthogonal W : Submodule K V) -
        finrank K ((W ⊓ B.orthogonal W) ⊓ B.orthogonal ⊤ : Submodule K V)) +
        rankOn B (B.orthogonal W) := by
  set R := B.orthogonal ⊤
  set N := W ⊓ B.orthogonal W
  have hRW : R ≤ B.orthogonal W := orthogonal_le le_top
  have hWR : W ⊓ R = N ⊓ R := by
    apply le_antisymm
    · exact le_inf (le_inf inf_le_left (inf_le_right.trans hRW)) inf_le_right
    · exact inf_le_inf_right _ inf_le_left
  have hrad : B.orthogonal W ⊓ B.orthogonal (B.orthogonal W) = N ⊔ R := by
    rw [orthogonal_orthogonal B hB, inf_comm, sup_comm W, sup_comm N]
    exact sup_inf_assoc_of_le W hRW
  have h1 := finrank_add_finrank_orthogonal hB W
  rw [hWR] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq N R
  have hNW : finrank K N ≤ finrank K W := Submodule.finrank_mono inf_le_left
  have hNR : finrank K (N ⊓ R : Submodule K V) ≤ finrank K N := Submodule.finrank_mono inf_le_left
  have hS : finrank K (N ⊔ R : Submodule K V) ≤ finrank K (B.orthogonal W) :=
    Submodule.finrank_mono (sup_le (inf_le_right) hRW)
  have hRV : finrank K R ≤ finrank K V := Submodule.finrank_le R
  change finrank K V - finrank K R = (finrank K W - finrank K N) + 2 * (finrank K N -
    finrank K (N ⊓ R : Submodule K V)) + (finrank K (B.orthogonal W) -
    finrank K (B.orthogonal W ⊓ B.orthogonal (B.orthogonal W) : Submodule K V))
  rw [hrad]
  omega

end AltReduction
