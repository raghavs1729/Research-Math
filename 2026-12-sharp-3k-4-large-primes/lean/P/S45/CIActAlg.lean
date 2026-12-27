import P.S45.IsoSpectral

/-!
# S45/CIActAlg — linear algebra for `ChartActive` (prop:w2-tri (iii), "planes")

* `Iso.selfAdjoint_scalar_of_two`: an `ω`-self-adjoint operator with a single eigenvalue `μ` on a two-dimensional
  subspace on which the alternating form `ω` is nondegenerate is the scalar `μ` there (w2-a7 l.256–257: "by
  Lemma eigen (`d_λ = 1`) every joint operator is a scalar on `V_λ`"; here from the dimension alone).
* `TriData.jointSp_nondeg`: `ω` is nondegenerate on every joint space `V_λ` of `{A_a} ∪ Z` (distinct joint spaces
  are `ω`-orthogonal, `Iso.jsp_orth`, and they span `V`).
* `TriData.Aa_scalar_of_two`: on a two-dimensional `V_λ`, `A_a = μ`.
* `TriData.line_of_functional`: the line clause of `CanonActive` from one functional per list.
-/

open Module

noncomputable section

namespace Circle

namespace S45

namespace Iso

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **two-dimensional symplectic: self-adjoint with one eigenvalue is scalar** -/
theorem selfAdjoint_scalar_of_two (ω : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (skew : ∀ u w, ω u w = -ω w u)
    (W : Submodule ℂ V) (h2 : finrank ℂ W = 2) [FiniteDimensional ℂ W]
    (hnd : ∀ u ∈ W, (∀ w ∈ W, ω u w = 0) → u = 0)
    (T : End ℂ V) (hT : ∀ u ∈ W, T u ∈ W) (hsa : ∀ u w, ω (T u) w = ω u (T w)) (μ : ℂ)
    (hgen : ∀ u ∈ W, ∃ k : ℕ, ((T - μ • (1 : End ℂ V)) ^ k) u = 0) :
    ∀ u ∈ W, T u = μ • u := by
  classical
  set N : End ℂ V := T - μ • (1 : End ℂ V) with hN
  have hNW : ∀ u ∈ W, N u ∈ W := fun u hu => by
    simp only [hN, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact W.sub_mem (hT u hu) (W.smul_mem μ hu)
  have hNsa : ∀ u w, ω (N u) w = ω u (N w) := fun u w => by
    simp only [hN, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, hsa]
  have hdiag : ∀ u, ω (N u) u = 0 := fun u => by
    have h1 := hNsa u u
    have h2 := skew u (N u)
    rw [← h1] at h2
    linear_combination h2 / 2
  have hself : ∀ x, ω x x = 0 := fun x => by
    have := skew x x
    linear_combination this / 2
  have hpow : ∀ (c : ℂ) (u : V), N u = c • u → ∀ k : ℕ, (N ^ k) u = c ^ k • u := by
    intro c u hc k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hc, smul_smul, pow_succ, mul_comm]
  intro u hu
  by_contra hne
  have hNu0 : N u ≠ 0 := by
    intro h0; apply hne
    have : T u - μ • u = 0 := by simpa [hN] using h0
    exact sub_eq_zero.1 this
  have hu0 : u ≠ 0 := by rintro rfl; exact hNu0 (map_zero N)
  have hli : LinearIndependent ℂ ![u, N u] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero] at hst
      exact ⟨(smul_eq_zero.1 hst).resolve_right hu0, rfl⟩
    · exfalso
      have hc : N u = (-(s / t)) • u := by
        have : t • N u = -(s • u) := eq_neg_of_add_eq_zero_right hst
        have h3 : N u = t⁻¹ • (t • N u) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        rw [h3, this, smul_neg, smul_smul, neg_smul, div_eq_mul_inv, mul_comm]
      obtain ⟨k, hk⟩ := hgen u hu
      have h1 := hpow _ u hc k
      rw [hk] at h1
      rcases smul_eq_zero.1 h1.symm with h | h
      · have hz : -(s / t) = 0 := pow_eq_zero_iff'.1 h |>.1
        rw [hz, zero_smul] at hc
        exact hNu0 hc
      · exact hu0 h
  have hle : Submodule.span ℂ (Set.range ![u, N u]) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact hu
    · exact hNW u hu
  have heq : Submodule.span ℂ (Set.range ![u, N u]) = W := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card hli, h2, Fintype.card_fin]
  refine hNu0 (hnd _ (hNW u hu) fun w hw => ?_)
  rw [← heq] at hw
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add,
    map_smul, smul_eq_mul, hself, mul_zero, add_zero]
  rw [show ω (N u) u = 0 from hdiag u, mul_zero]

end Iso

namespace TriData

open Iso

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (D : TriData V)

theorem fam_comm (a : Fin 3 → ℂ) : ∀ i j, Commute (D.fam a i) (D.fam a j) := by
  rintro (_ | z) (_ | z')
  · exact Commute.refl _
  · exact D.comAz a z'.2
  · exact (D.comAz a z.2).symm
  · exact (D.Z_comm z.1 z.2).2 z'.1 z'.2

theorem fam_sa (a : Fin 3 → ℂ) : ∀ i u w, D.ω (D.fam a i u) w = D.ω u (D.fam a i w) := by
  rintro (_ | z) u w
  · exact D.saA a u w
  · exact D.Z_sa z.1 z.2 u w

/-- the eigenvalue function of a pair `(μ, ψ)` on the family -/
def pairχ (μ : ℂ) (ψ : End ℂ V → ℂ) : Option D.Z → ℂ := fun o => o.elim μ (fun z => ψ z.1)

theorem jointSp_eq_jsp (a : Fin 3 → ℂ) (μ : ℂ) (ψ : End ℂ V → ℂ) :
    D.JointSp a μ ψ = jsp (D.fam a) (D.pairχ μ ψ) := by
  unfold jsp JointSp
  rw [iInf_option]
  rfl

/-- **`ω` is nondegenerate on every joint space** -/
theorem jointSp_nondeg (a : Fin 3 → ℂ) (μ : ℂ) (ψ : End ℂ V → ℂ) :
    ∀ u ∈ D.JointSp a μ ψ, (∀ w ∈ D.JointSp a μ ψ, D.ω u w = 0) → u = 0 := by
  classical
  intro u hu hw
  rw [jointSp_eq_jsp] at hu hw
  have hmaps : ∀ i j φ, Set.MapsTo (D.fam a i) ((D.fam a j).maxGenEigenspace φ)
      ((D.fam a j).maxGenEigenspace φ) :=
    fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (D.fam_comm a j i) φ
  have htop : ⨆ χ : Option D.Z → ℂ, jsp (D.fam a) χ = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo (D.fam a) hmaps
      (fun i => Module.End.iSup_maxGenEigenspace_eq_top _)
  refine D.nondeg u fun w => ?_
  have hw' : w ∈ ⨆ χ : Option D.Z → ℂ, jsp (D.fam a) χ := by rw [htop]; trivial
  refine Submodule.iSup_induction _ (motive := fun w => D.ω u w = 0) hw' (fun χ y hy => ?_) (by simp)
    (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
  by_cases hχ : χ = D.pairχ μ ψ
  · subst hχ; exact hw y hy
  · exact jsp_orth D.ω (D.fam_sa a) (Ne.symm hχ) hu hy

/-- **on a two-dimensional joint space `A_a` is the scalar `μ`** -/
theorem Aa_scalar_of_two (a : Fin 3 → ℂ) (μ : ℂ) (ψ : End ℂ V → ℂ)
    (h2 : finrank ℂ (D.JointSp a μ ψ) = 2) : ∀ u ∈ D.JointSp a μ ψ, D.Aa a u = μ • u := by
  refine selfAdjoint_scalar_of_two D.ω D.skew _ h2 (D.jointSp_nondeg a μ ψ) (D.Aa a) ?_ (D.saA a) μ ?_
  · intro u hu
    rw [jointSp_eq_jsp] at hu ⊢
    exact (Submodule.mem_iInf _).2 fun i => Module.End.mapsTo_maxGenEigenspace_of_comm
      (D.fam_comm a i none) _ ((Submodule.mem_iInf _).1 hu i)
  · intro u hu
    rw [jointSp_eq_jsp] at hu
    exact jsp_gen hu none

/-- **the line clause of `CanonActive` from one functional per list**: if on `V_λ` the pairing with each `p ∈ L_i`
is a multiple of one functional `φ`, the components `x` (`p - x ⊥ V_λ`) lie on a line -/
theorem line_of_functional (a : Fin 3 → ℂ) (μ : ℂ) (ψ : End ℂ V → ℂ) (i : Fin 3)
    (φ : V →ₗ[ℂ] ℂ) (hφ : ∀ p ∈ D.L i, ∃ c : ℂ, ∀ w ∈ D.JointSp a μ ψ, D.ω p w = c * φ w) :
    ∃ e : V, ∀ p ∈ D.L i, ∀ x ∈ D.JointSp a μ ψ,
      (∀ w ∈ D.JointSp a μ ψ, D.ω (p - x) w = 0) → ∃ c : ℂ, x = c • e := by
  classical
  by_cases hex : ∃ p₀ ∈ D.L i, ∃ x₀ ∈ D.JointSp a μ ψ,
      (∀ w ∈ D.JointSp a μ ψ, D.ω (p₀ - x₀) w = 0) ∧ x₀ ≠ 0
  · obtain ⟨p₀, hp₀, x₀, hx₀, h₀, hx₀0⟩ := hex
    obtain ⟨c₀, hc₀⟩ := hφ p₀ hp₀
    have hc₀0 : c₀ ≠ 0 := by
      intro hc
      refine hx₀0 (D.jointSp_nondeg a μ ψ x₀ hx₀ fun w hw => ?_)
      have := h₀ w hw
      rw [map_sub, LinearMap.sub_apply, hc₀ w hw, hc, zero_mul, zero_sub, neg_eq_zero] at this
      exact this
    refine ⟨x₀, fun p hp x hx hpx => ?_⟩
    obtain ⟨c, hc⟩ := hφ p hp
    refine ⟨c / c₀, ?_⟩
    have hmem : x - (c / c₀) • x₀ ∈ D.JointSp a μ ψ :=
      Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hx₀)
    refine sub_eq_zero.1 (D.jointSp_nondeg a μ ψ _ hmem fun w hw => ?_)
    have e1 := hpx w hw
    have e2 := h₀ w hw
    rw [map_sub, LinearMap.sub_apply, hc w hw] at e1
    rw [map_sub, LinearMap.sub_apply, hc₀ w hw] at e2
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    have ex : D.ω x w = c * φ w := by linear_combination -e1
    have ex₀ : D.ω x₀ w = c₀ * φ w := by linear_combination -e2
    rw [ex, ex₀]
    field_simp
    ring
  · push Not at hex
    exact ⟨0, fun p hp x hx hpx => ⟨0, by rw [zero_smul]; exact hex p hp x hx hpx⟩⟩

/-- **`CanonActive` from labelled joint spaces**: if a predicate `Act0` on the pairs `(μ, ψ)` has, on nonzero joint
spaces, dimension two and one functional per list when it holds, the "two" property when it fails, and is constant
on the pairs occurring in one constituent of `U`, then `CanonActive a` holds (with `Act0 ∨ V_λ = 0`) -/
theorem canonActive_of_labels (a : Fin 3 → ℂ) (Act0 : ℂ → (End ℂ V → ℂ) → Prop)
    (hdim : ∀ μ ψ, Act0 μ ψ → D.JointSp a μ ψ ≠ ⊥ → finrank ℂ (D.JointSp a μ ψ) = 2)
    (hline : ∀ μ ψ, Act0 μ ψ → ∀ i, ∃ φ : V →ₗ[ℂ] ℂ, ∀ p ∈ D.L i, ∃ c : ℂ,
      ∀ w ∈ D.JointSp a μ ψ, D.ω p w = c * φ w)
    (htwo : ∀ μ μ' ψ ψ', ¬Act0 μ ψ → ¬Act0 μ' ψ' → D.JointSp a μ ψ ≠ ⊥ → D.JointSp a μ' ψ' ≠ ⊥ →
      (∀ z ∈ D.Z, ψ z = ψ' z) → μ = μ')
    (hloop : ∀ P Q, D.Constituent P Q → Q ≤ D.U → ∀ μ μ' ψ ψ', D.Occurs a P Q μ ψ → D.Occurs a P Q μ' ψ' →
      (Act0 μ ψ ∨ D.JointSp a μ ψ = ⊥) → D.JointSp a μ' ψ' ≠ ⊥ → Act0 μ' ψ') :
    D.CanonActive a := by
  classical
  refine ⟨fun μ ψ => Act0 μ ψ ∨ D.JointSp a μ ψ = ⊥, fun μ ψ hA => ?_, fun μ μ' ψ ψ' h1 h2 hψ => ?_,
    fun P Q hPQ hQ μ μ' ψ ψ' ho ho' hA => ?_⟩
  · by_cases h0 : D.JointSp a μ ψ = ⊥
    · refine ⟨fun u hu => ?_, fun i => ⟨0, fun p _ x hx _ => ⟨0, ?_⟩⟩⟩
      · rw [h0, Submodule.mem_bot] at hu; rw [hu, map_zero, smul_zero]
      · rw [h0, Submodule.mem_bot] at hx; rw [hx, zero_smul]
    · have hA' : Act0 μ ψ := hA.resolve_right h0
      exact ⟨D.Aa_scalar_of_two a μ ψ (hdim μ ψ hA' h0), fun i =>
        let ⟨φ, hφ⟩ := hline μ ψ hA' i; D.line_of_functional a μ ψ i φ hφ⟩
  · push Not at h1 h2
    exact htwo μ μ' ψ ψ' h1.1 h2.1 h1.2 h2.2 hψ
  · by_cases h0 : D.JointSp a μ' ψ' = ⊥
    · exact Or.inr h0
    · exact Or.inl (hloop P Q hPQ hQ μ μ' ψ ψ' ho ho' hA h0)

end TriData

end S45

end Circle
