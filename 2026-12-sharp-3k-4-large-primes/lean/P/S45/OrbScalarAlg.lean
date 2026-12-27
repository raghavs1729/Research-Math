import P.S45.IsoSpectral

/-!
# S45/OrbScalarAlg — on a joint space of dimension `≤ 2`, `A_a` is the scalar `μ`

`Iso.jsp_nondeg`: a nondegenerate form making a commuting family self-adjoint is nondegenerate on every joint
generalized eigenspace. `TriData.scalar_of_finrank_le_two`: if `dim V_λ ≤ 2` then `A_a = μ` on `V_λ` (the form is
skew and nondegenerate on `V_λ`, and `ω u (A_a u) = 0`).
-/

open Module

noncomputable section

namespace Circle

namespace S45

namespace Iso

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- the form is nondegenerate on each joint space -/
theorem jsp_nondeg {κ : Type*} (f : κ → End ℂ V) (hcom : ∀ i j, Commute (f i) (f j))
    (ω : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hnd : ∀ u, (∀ w, ω u w = 0) → u = 0)
    (hsa : ∀ i u w, ω (f i u) w = ω u (f i w)) (χ0 : κ → ℂ) {u : V} (hu : u ∈ jsp f χ0)
    (h : ∀ w ∈ jsp f χ0, ω u w = 0) : u = 0 := by
  obtain ⟨n, χ, π, -, -, p1, -, -, p4⟩ := exists_spectral f hcom
  refine hnd u fun v => ?_
  rw [← p4 v, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : χ l = χ0
  · exact h _ (hl ▸ p1 l v)
  · exact jsp_orth ω hsa (Ne.symm hl) hu (p1 l v)

omit [FiniteDimensional ℂ V] in
theorem pow_apply_of_eigen {T : End ℂ V} {u : V} {c : ℂ} (h : T u = c • u) (μ : ℂ) (k : ℕ) :
    ((T - μ • (1 : End ℂ V)) ^ k) u = (c - μ) ^ k • u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, LinearMap.sub_apply, map_sub, LinearMap.smul_apply, one_apply_eq_self, h,
      map_smul, map_smul, ih, smul_smul, smul_smul, ← sub_smul]
    congr 1; ring

end Iso

namespace TriData

open Iso

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- on a joint space of dimension `≤ 2`, `A_a` acts as the scalar `μ` -/
theorem scalar_of_finrank_le_two (D : TriData V) (a : Fin 3 → ℂ) (μ : ℂ) (ψ : Module.End ℂ V → ℂ)
    (h : Module.finrank ℂ (D.JointSp a μ ψ) ≤ 2) :
    ∀ u ∈ D.JointSp a μ ψ, D.Aa a u = μ • u := by
  classical
  intro u hu
  by_cases hu0 : u = 0
  · subst hu0; simp
  set f := D.fam a with hf
  have hcom : ∀ i j, Commute (f i) (f j) := by
    rintro (_ | z) (_ | z')
    · exact Commute.refl _
    · exact D.comAz a z'.2
    · exact (D.comAz a z.2).symm
    · exact (D.Z_comm z.1 z.2).2 z'.1 z'.2
  have hsa : ∀ i u w, D.ω (f i u) w = D.ω u (f i w) := by
    rintro (_ | z) u w
    · exact D.saA a u w
    · exact D.Z_sa z.1 z.2 u w
  let χ : Option D.Z → ℂ := fun o => o.elim μ (fun z => ψ z.1)
  have hJ : D.JointSp a μ ψ = jsp f χ := by
    unfold jsp JointSp
    rw [iInf_option]
    rfl
  have hAJ : D.Aa a u ∈ D.JointSp a μ ψ :=
    ⟨Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) μ hu.1,
      (Submodule.mem_iInf _).2 fun z =>
        Module.End.mapsTo_maxGenEigenspace_of_comm (D.comAz a z.2).symm _ ((Submodule.mem_iInf _).1 hu.2 z)⟩
  have hω1 : D.ω u (D.Aa a u) = 0 := by
    have s := D.saA a u u
    have k := D.skew (D.Aa a u) u
    linear_combination (1 / 2 : ℂ) * (k - s)
  have hω0 : D.ω u u = 0 := by
    have k := D.skew u u
    linear_combination (1 / 2 : ℂ) * k
  let g : D.JointSp a μ ψ →ₗ[ℂ] ℂ := (D.ω u).domRestrict (D.JointSp a μ ψ)
  have hg : g ≠ 0 := by
    intro h0
    apply hu0
    refine jsp_nondeg f hcom D.ω D.nondeg hsa χ (hJ ▸ hu) fun w hw => ?_
    have hw' : w ∈ D.JointSp a μ ψ := hJ ▸ hw
    exact LinearMap.congr_fun h0 ⟨w, hw'⟩
  have hK : Module.finrank ℂ (LinearMap.ker g) ≤ 1 := by
    have h1 := g.finrank_range_add_finrank_ker
    have h2 : 1 ≤ Module.finrank ℂ (LinearMap.range g) :=
      Submodule.one_le_finrank_iff.2 (fun hb => hg (LinearMap.range_eq_bot.1 hb))
    omega
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hK
  obtain ⟨c, hc⟩ := hv ⟨⟨u, hu⟩, hω0⟩
  obtain ⟨d, hd⟩ := hv ⟨⟨D.Aa a u, hAJ⟩, hω1⟩
  have hc' : c • (v : V) = u := congrArg (fun x : LinearMap.ker g => ((x : D.JointSp a μ ψ) : V)) hc
  have hd' : d • (v : V) = D.Aa a u := congrArg (fun x : LinearMap.ker g => ((x : D.JointSp a μ ψ) : V)) hd
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu0 (by rw [← hc', zero_smul])
  have hA : D.Aa a u = (d / c) • u := by
    rw [← hd', ← hc', smul_smul, div_mul_cancel₀ _ hc0]
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hu.1
  rw [pow_apply_of_eigen hA μ k] at hk
  have hz : d / c - μ = 0 := by
    rcases smul_eq_zero.1 hk with h' | h'
    · exact (pow_eq_zero_iff (by rintro rfl; simp at h')).1 h'
    · exact absurd h' hu0
  rw [hA, sub_eq_zero.1 hz]

end TriData

end S45

end Circle

#print axioms Circle.S45.TriData.scalar_of_finrank_le_two
