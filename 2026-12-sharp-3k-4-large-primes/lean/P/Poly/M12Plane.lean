import P.Poly.SUExpProof
import P.Poly.SuTop

/-!
# M12 from one plane

`m12_of_plane`: if the Lie algebra `𝔤 = lieOfClosure` of the closure `G` of `⟨U, V⟩` contains `su(W)` for
one subspace `W` of dimension `≥ 2` (the output of Steps 2–3 of `thm:w3-onelist`), then
`SU(b) ⊆ G`. Uses Step 1 (`orbit_connected`), Step 4 (`suIn_top`), `SuGeneration` and `suExp`.
The conjugation invariance of `𝔤` under `R_{U^k p} = U^k R_p U^{-k} ∈ G` is `lieOfClosure_conj_orb`.
-/

open Matrix Relation

namespace CirclePlan.Poly

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {b : ℕ} {u : Fin b → ℂ} {p : Fin b → ℂ}

theorem star_mem_closureUV (v w : unitary (Matrix (Fin b) (Fin b) ℂ)) {M : Matrix (Fin b) (Fin b) ℂ}
    (hMu : M ∈ unitary (Matrix (Fin b) (Fin b) ℂ)) (hM : M ∈ closureUV v w) :
    star M ∈ closureUV v w :=
  inv_mem_closureUV v w (unitOfUnitary M hMu) hM

theorem diag_zpow_mem (hu : ∀ i, ‖u i‖ = 1) (hp : ∑ i, ‖p i‖ ^ 2 = 1) (k : ℤ) :
    diagonal (fun i => u i ^ k) ∈ closureUV (unitU u hu) (unitV u hu p hp) := by
  have hu0 : ∀ i, u i ≠ 0 := fun i h => by simpa [h] using hu i
  have hU : diagonal u ∈ closureUV (unitU u hu) (unitV u hu p hp) :=
    subset_closure (Submonoid.subset_closure (Set.mem_insert _ _))
  have hUs : diagonal (fun i => (u i)⁻¹) ∈ closureUV (unitU u hu) (unitV u hu p hp) := by
    have := star_mem_closureUV _ _ (diagonal_mem_unitary u hu) hU
    convert this using 1
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext i
    have : star (u i) * u i = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', hu i]; simp
    simp only [Pi.star_apply]
    exact (eq_inv_of_mul_eq_one_left this).symm
  induction k using Int.induction_on with
  | zero => simpa using one_mem_closureUV (unitU u hu) (unitV u hu p hp)
  | succ k ih =>
    have := mul_mem_closureUV _ _ _ ih _ hU
    rwa [diagonal_mul_diagonal, show (fun i => u i ^ (k : ℤ) * u i) = fun i => u i ^ ((k : ℤ) + 1)
      from funext fun i => (zpow_add_one₀ (hu0 i) _).symm] at this
  | pred k ih =>
    have := mul_mem_closureUV _ _ _ ih _ hUs
    rwa [diagonal_mul_diagonal, show (fun i => u i ^ (-(k : ℤ)) * (u i)⁻¹) =
      fun i => u i ^ (-(k : ℤ) - 1) from funext fun i => (zpow_sub_one₀ (hu0 i) _).symm] at this

theorem diag_zpow_mem_unitary (hu : ∀ i, ‖u i‖ = 1) (k : ℤ) :
    diagonal (fun i => u i ^ k) ∈ unitary (Matrix (Fin b) (Fin b) ℂ) :=
  diagonal_mem_unitary _ fun i => by rw [norm_zpow, hu i, _root_.one_zpow]

theorem reflQuarter_orb_mem (hu : ∀ i, ‖u i‖ = 1) (hp : ∑ i, ‖p i‖ ^ 2 = 1) (k : ℤ) :
    reflQuarter (orb u p k) ∈ closureUV (unitU u hu) (unitV u hu p hp) := by
  set G := closureUV (unitU u hu) (unitV u hu p hp)
  have hU : diagonal u ∈ G := subset_closure (Submonoid.subset_closure (Set.mem_insert _ _))
  have hV : diagonal u * reflQuarter p ∈ G :=
    subset_closure (Submonoid.subset_closure (Set.mem_insert_of_mem _ rfl))
  have hR : reflQuarter p ∈ G := by
    have := mul_mem_closureUV _ _ _ (star_mem_closureUV _ _ (diagonal_mem_unitary u hu) hU) _ hV
    rwa [← mul_assoc, Matrix.mem_unitaryGroup_iff'.mp (diagonal_mem_unitary u hu), one_mul] at this
  set g := diagonal (fun i => u i ^ k)
  have hg := diag_zpow_mem_unitary hu k
  have hgp : g *ᵥ p = orb u p k := by funext i; simp [g, orb, mulVec_diagonal]
  rw [← hgp, ← conj_reflQuarter g hg p]
  exact mul_mem_closureUV _ _ _ (mul_mem_closureUV _ _ _ (diag_zpow_mem hu hp k) _ hR) _
    (star_mem_closureUV _ _ hg (diag_zpow_mem hu hp k))

theorem norm_sq_orb_sum (hu : ∀ i, ‖u i‖ = 1) (hp : ∑ i, ‖p i‖ ^ 2 = 1) (k : ℤ) :
    ∑ i, ‖orb u p k i‖ ^ 2 = 1 := by simp only [norm_orb hu]; exact hp

/-- `𝔤` is invariant under conjugation by `R_{U^k p}` -/
theorem lieOfClosure_conj_orb (hu : ∀ i, ‖u i‖ = 1) (hp : ∑ i, ‖p i‖ ^ 2 = 1) (k : ℤ) :
    ∀ X ∈ lieOfClosure (unitU u hu) (unitV u hu p hp),
      reflQuarter (orb u p k) * X * star (reflQuarter (orb u p k)) ∈
        lieOfClosure (unitU u hu) (unitV u hu p hp) := by
  intro X hX
  have hRu := reflQuarter_mem_unitary (orb u p k) (norm_sq_orb_sum hu hp k)
  have hRG := reflQuarter_orb_mem hu hp k
  rw [mem_lieOfClosure]
  exact lie_conj_mem _ (mul_mem_closureUV _ _) X hX (unitOfUnitary _ hRu) hRG
    (star_mem_closureUV _ _ hRu hRG)

/-- **M12 from one plane**: Steps 1 and 4 and the exponential step, assembled. -/
theorem m12_of_plane {n : ℕ} {u p : Fin (n + 1) → ℂ} (hu : ∀ i, ‖u i‖ = 1)
    (hinj : Function.Injective u) (hp : ∑ i, ‖p i‖ ^ 2 = 1) (hp0 : ∀ i, p i ≠ 0)
    (haper : ∀ r : ℕ, 2 ≤ r →
      ¬ ((∀ z ∈ spectrum ℂ (diagonal u), Complex.exp (2 * Real.pi * Complex.I / r) * z ∈
            spectrum ℂ (diagonal u)) ∧
         (∀ z ∈ spectrum ℂ (diagonal u * reflQuarter p),
            Complex.exp (2 * Real.pi * Complex.I / r) * z ∈
            spectrum ℂ (diagonal u * reflQuarter p))))
    (hplane : ∃ W : Submodule ℂ (Fin (n + 1) → ℂ),
      SuIn (lieOfClosure (unitU u hu) (unitV u hu p hp)) W ∧ 2 ≤ Module.finrank ℂ W ∧
        ∃ v ∈ W, v ≠ 0) :
    (specialUnitaryGroup (Fin (n + 1)) ℂ : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) ⊆
      closure (Submonoid.closure {diagonal u, diagonal u * reflQuarter p} :
        Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) := by
  obtain ⟨W, hW, hW2, v, hvW, hv0⟩ := hplane
  set 𝔤 := lieOfClosure (unitU u hu) (unitV u hu p hp)
  have hconn := orbit_connected (Nat.succ_pos n) hu hinj hp0 haper
  have htop := suIn_top 𝔤 (lieOfClosure_bracket _ _) (Nat.succ_pos n) hu hinj hp0 hp hconn
    (lieOfClosure_conj_orb hu hp) W hW hW2 hvW hv0
  rw [← closureUV_unitU_unitV u hu p hp]
  exact specialUnitaryGroup_subset_of_su (suExp _) _ _ fun X hX htr =>
    skewHermitian_mem_of_suIn_top 𝔤 (lieOfClosure_bracket _ _) htop X hX htr

end CirclePlan.Poly
