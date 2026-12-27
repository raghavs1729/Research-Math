import Mathlib
import P.QD.QSectAlg

/-!
# QD/QSectBC — proof of `Circle.QSect.BaseChangeStmt` (S3)

Take a complement `W` of `𝒰` and the projection `p` onto `W` along `𝒰` (as an endomorphism of `ι → K`).
The equations are the rows of the matrix of `p`; the columns of `1 - p` lie in `𝒰`, and after applying `ψ`
every solution `y` of the mapped equations is the combination `∑ a, y a • ψ (col_a (1 - p))`.
-/

noncomputable section

namespace Circle.QSect

theorem baseChange : BaseChangeStmt := by
  intro K F _ _ ψ ι _ _ 𝒰
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl 𝒰
  -- projection onto `W` along `𝒰`
  let p : (ι → K) →ₗ[K] (ι → K) := W.projection 𝒰 hW.symm
  have hker : ∀ h, h ∈ 𝒰 ↔ p h = 0 := fun h =>
    (Submodule.projection_apply_eq_zero_iff hW.symm).symm
  have hidem : ∀ h, p (p h) = p h := fun h =>
    Submodule.projection_apply_of_mem_left hW.symm (Submodule.projection_apply_mem hW.symm h)
  let P : ι → ι → K := fun i a => p (Pi.single a 1) i
  have hP : ∀ (h : ι → K) (i : ι), ∑ a, P i a * h a = p h i := by
    intro h i
    have := congrFun (LinearMap.pi_apply_eq_sum_univ p h) i
    rw [this, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [P, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    have : (Pi.single a 1 : ι → K) = fun j => if a = j then 1 else 0 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    rw [this]
  let e := Fintype.equivFin ι
  have key1 : ∀ h, h ∈ 𝒰 ↔ ∀ i, ∑ a, P i a * h a = 0 := by
    intro h
    rw [hker]
    constructor
    · intro hh i; rw [hP, hh]; rfl
    · intro hh; ext i; rw [← hP, hh]; rfl
  -- columns of `1 - p`
  let c : ι → ι → K := fun a => Pi.single a 1 - p (Pi.single a 1)
  have hc : ∀ a, c a ∈ 𝒰 := by
    intro a
    rw [hker]
    simp only [c, map_sub, hidem, sub_self]
  have key2 : ∀ y : ι → F,
      y ∈ Submodule.span F ((fun (h : ι → K) a => ψ (h a)) '' (𝒰 : Set (ι → K))) ↔
        ∀ i, ∑ a, ψ (P i a) * y a = 0 := by
    intro y
    constructor
    · intro hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨h, hh, rfl⟩ := hx
        intro i
        have := (key1 h).1 hh i
        simp only [← map_mul, ← map_sum, this, map_zero]
      | zero => simp
      | add x z _ _ hx hz =>
        intro i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx i, hz i, add_zero]
      | smul r x _ hx =>
        intro i
        have : ∑ a, ψ (P i a) * (r • x) a = r * ∑ a, ψ (P i a) * x a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [this, hx i, mul_zero]
    · intro hy
      have hyeq : y = ∑ a, y a • (fun i => ψ (c a i)) := by
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, Pi.sub_apply, map_sub]
        have h1 : ∀ a, y a * (ψ ((Pi.single a 1 : ι → K) i) - ψ (p (Pi.single a 1) i))
            = (if a = i then y a else 0) - ψ (P i a) * y a := by
          intro a
          by_cases hai : a = i
          · subst hai; simp [P]; ring
          · simp [P, hai, Ne.symm hai]; ring
        simp only [h1, Finset.sum_sub_distrib, hy i, sub_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
      rw [hyeq]
      refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨c a, hc a, rfl⟩
  refine ⟨Fintype.card ι, fun i a => P (e.symm i) a, ?_, ?_⟩
  · intro h
    rw [key1]
    exact ⟨fun hh i => hh _, fun hh i => by simpa using hh (e i)⟩
  · intro y
    rw [key2]
    exact ⟨fun hh i => hh _, fun hh i => by simpa using hh (e i)⟩

end Circle.QSect
