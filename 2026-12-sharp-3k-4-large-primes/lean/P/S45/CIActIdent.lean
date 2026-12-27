import P.S45.CIActJoint

/-!
# S45/CIActIdent — the family `{Ā_k} ∪ Z` at `k = Σ a_m v_m*` is `TriData.fam a` (gap_Act, piece A3c)

For `k = Σ_m a_m vs_m` and `A_k = Σ_m a_m A_m`: `A_k` represents `k` (`rep_sum3`), and `famK CF hk hAk` is the
family `CF.chartTri.fam a` (`famK_sum_eq`), so its joint generalized eigenspaces are the `JointSp a μ ψ` of
`prop:w2-tri` (iii) (`jointSp_eq_jspK`). `jointSp_ident`: at the rescaled point `(e^t, e^{tb}(y + Σ a_m vs_m))`, with
(J⁺)-type data `μ`, every nonzero `JointSp a μ ψ` lies (in `D`, modulo `e^{tb}K`) in one pointwise joint space
`ptJoint (μ s)`, whose eigenvalue on every pair `(g', B)` of `PtIdx` is `(ψ(Ā_{h₀}) + βμ)/(1+μ)`.
-/

open Module Matrix

noncomputable section

namespace Circle

namespace S45

open S3 Iso

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
  {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

theorem rep_sum3 (CF : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ) :
    G.Represents T t v ρ (∑ m, a m • vs m) (∑ m, a m • A m) := by
  intro z p
  have h1 : G.ωth T t v ρ ((∑ m, a m • A m) z) p = ∑ m, a m * G.ωth T t v ρ (A m z) p := by
    rw [← ωL_apply, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, ωL_apply]
  have h2 : ∀ (s : Finset (Fin 3)), G.theta T t v ρ (∑ m ∈ s, a m • vs m) z p =
      ∑ m ∈ s, a m * G.theta T t v ρ (vs m) z p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := S3.theta_smul1 (G := G) (T := T) (t := t) (v := v) ρ 0 z p 0
      simpa using this
    | insert m s hm ih =>
      rw [Finset.sum_insert hm, Finset.sum_insert hm, S3.theta_add1, S3.theta_smul1, ih]
  rw [h1, h2 Finset.univ]
  exact Finset.sum_congr rfl fun m _ => by rw [CF.hA m z p]

theorem sum_mem_K (CF : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ) : ∑ m, a m • vs m ∈ G.Kker T t v :=
  (Ksub G T t v).sum_mem fun m _ => (Ksub G T t v).smul_mem _ (CF.hvs m)

theorem famK_sum_eq (CF : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ) :
    famK CF (sum_mem_K CF a) (rep_sum3 CF a) = CF.chartTri.fam a := by
  funext o
  rcases o with _ | z
  · show CF.opq (sum_mem_K CF a) (rep_sum3 CF a) = ∑ m, a m • CF.Aq m
    refine CF.endq_ext fun z => ?_
    rw [CF.opq_mk, LinearMap.sum_apply, LinearMap.sum_apply, ← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, Submodule.mkQ_apply, CF.Aq_mk]
  · rfl

theorem jointSp_eq_jspK (CF : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ) (μ₁ : ℂ)
    (ψ : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) → ℂ) :
    CF.chartTri.JointSp a μ₁ ψ = jsp (famK CF (sum_mem_K CF a) (rep_sum3 CF a)) (CF.chartTri.pairχ μ₁ ψ) := by
  rw [famK_sum_eq, TriData.jointSp_eq_jsp]
  rfl

set_option maxHeartbeats 1600000 in
/-- **identification at the rescaled point**: every nonzero `JointSp a μ₁ ψ` of `prop:w2-tri` (iii) lies, modulo
`e^{tb}K`, in one pointwise joint space `ptJoint (μ s)` at `(e^t, e^{tb}(y + Σ a_m vs_m))`, and `μ s` is the form
`(ψ(Ā_{h₀}) + βμ₁)/(1 + μ₁)` on the pairs of `PtIdx` (with `e^{-tb}g' = h₀ + βk`) -/
theorem jointSp_ident (F : PtFacts G T t v ρ) (CF : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ)
    (hνk : G.nu t v (∑ m, a m • vs m) ≠ 0)
    (hinv : ∀ z, z + (∑ m, a m • A m) z ∈ G.Kker T t v → z ∈ G.Kker T t v)
    {τ : Type*} [Fintype τ] (μ : τ → ((Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
    (hμ : ∀ s s', (∀ i : PtIdx T (Complex.exp t) (scl T t (G.y t v + ∑ m, a m • vs m)), μ s i.1.1 = μ s' i.1.1) →
      s = s')
    (hlt : finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + ∑ m, a m • vs m))) <
      finrank ℂ ((Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))))
    (hsum : ∑ s, finrank ℂ (ptJoint T (Complex.exp t) (scl T t (G.y t v + ∑ m, a m • vs m)) (μ s)) +
        finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + ∑ m, a m • vs m))) =
      finrank ℂ (Idx m₁ m₂ m₃ → ℂ) +
        Fintype.card τ * finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + ∑ m, a m • vs m)))) :
    ∃ (h₀ : PtIdx T (Complex.exp t) (scl T t (G.y t v + ∑ m, a m • vs m)) → Idx m₁ m₂ m₃ → ℂ)
      (A₀ : PtIdx T (Complex.exp t) (scl T t (G.y t v + ∑ m, a m • vs m)) → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))
      (β : PtIdx T (Complex.exp t) (scl T t (G.y t v + ∑ m, a m • vs m)) → ℂ)
      (hh : ∀ i, h₀ i ∈ G.H0 T t v) (hA : ∀ i, G.Represents T t v ρ (h₀ i) (A₀ i)),
      (∀ i, scl T (-t) i.1.1 = h₀ i + β i • ∑ m, a m • vs m) ∧
      ∀ μ₁ ψ, CF.chartTri.JointSp a μ₁ ψ ≠ ⊥ → ∃ s,
        (∀ i, μ s i.1.1 = (ψ (CF.opq (hh i).1 (hA i)) + β i * μ₁) / (1 + μ₁)) ∧
        ((CF.chartTri.JointSp a μ₁ ψ).comap (Ksub G T t v).mkQ).map
            (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ≤
          ptJoint T (Complex.exp t) (scl T t (G.y t v + ∑ m, a m • vs m)) (μ s) ⊔
            (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) := by
  obtain ⟨n, χ, lam, hinj, hex, ⟨h₀, A₀, β, hh, hA, hZ, hform⟩, -, -, -, h4, h5⟩ :=
    ptJoint_typesJF F CF (sum_mem_K CF a) hνk (rep_sum3 CF a) hinv μ hμ hlt hsum
  refine ⟨h₀, A₀, β, hh, hA, fun i => (hform i).1, fun μ₁ ψ hne => ?_⟩
  rw [jointSp_eq_jspK] at hne ⊢
  obtain ⟨l, hl⟩ := hex _ hne
  rw [← hl] at hne ⊢
  obtain ⟨s, hs⟩ := h5 l hne
  refine ⟨s, fun i => ?_, ?_⟩
  · rw [← hs i, (hform i).2 l, hl]
    rfl
  · rw [h4 s]
    refine le_sup_of_le_right ?_
    exact le_iSup₂_of_le (f := fun l' (_ : l' ∈ {l' | ∀ i, lam l' i = μ s i.1.1}) =>
      ((jsp (famK CF (sum_mem_K CF a) (rep_sum3 CF a)) (χ l')).comap (Ksub G T t v).mkQ).map
        (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))) l hs le_rfl

end S45

end Circle
