import P.S45.TanGraphChartBaseStmt
import P.S3.ChartNormalGen
import P.Linalg.TensorFacts

/-!
# S45/TanGraphChartBase — the chart of `ℓ` (local biholomorphism) and the final assembly

* `nuTangent_of`: `NuTangent` from the product structure (section 3's `_root_.S3.nu_tg`).
* `chartBaseAt_univ`: `ChartLifts`, `ChartSepC S3.G` and `_root_.S3.HolFDeriv` (proved: `AlgBranch.holFDeriv`) ⇒ the affine
  chart `Ψ(b, c) = (e^t, e^{tb}(y + Σ c_j h_j))`, open on `B × ball(0, r)` (`ChartBaseAt MM S3 univ`). Parameters
  `b = (t, β) ∈ ℂ^{1 + dim E}`, `v = v₁ + Σ β_k e_k` (a basis of `E`). `Ψ` is `C¹` (holomorphic, `HolFDeriv`); its
  derivative at `(b₁, 0)` is onto (`z`-row `e^t`; every vector is `tg ω + Σ ν_j h_j` by `_root_.S3.eq_tg_add`,
  `_root_.S3.nu_tg`, `_root_.S3.nu_eOf`) between spaces of equal dimension (`finrank_zeroSum`), so the inverse function theorem
  (`HasStrictFDerivAt.toOpenPartialHomeomorph`) gives openness near `(b₁, 0)`.
* `chartGData_at`, `graphEigenAllAt_of`: `chartGData_of` and `graphEigenAll_of` with the open set made explicit
  (same proofs).
* `tangentGraphInput_all_lifts`: the consumers' `TangentGraphInput` (every eigen-data) from `HolFDeriv`, the input
  forms of `GraphPtAt`, `GraphPtUnique`, and the side facts `ChartSepC`, `MaxRankGen`, `ChartLifts`.
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- `ChartBase` at one open set `O` -/
def ChartBaseAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))) : Prop :=
  ∃ (p : ℕ) (B : Set (Fin p → ℂ)) (r : ℝ) (tf : (Fin p → ℂ) → ℂ) (vf : (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ)
    (hf : Fin 3 → (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ),
    IsOpen B ∧ B.Nonempty ∧ 0 < r ∧ ContinuousOn tf B ∧ ContinuousOn vf B ∧ (∀ j, ContinuousOn (hf j) B) ∧
    (∀ b ∈ B, (tf b, vf b) ∈ O ∧ S3.G.Pt (tf b) (vf b) ∧
      ∀ j, hf j b ∈ S3.G.Kker MM.T (tf b) (vf b) ∧ S3.G.nu (tf b) (vf b) (hf j b) = Pi.single j 1) ∧
    ∀ u ∈ B ×ˢ Metric.ball (0 : Fin 3 → ℂ) r, ∀ O' ∈ 𝓝 u,
      chartMap (Xc S3.G MM.T tf vf) (Wc MM.T tf hf) '' O' ∈ 𝓝 (chartMap (Xc S3.G MM.T tf vf) (Wc MM.T tf hf) u)

theorem chartBase_iff (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) :
    ChartBase MM S3 ↔ ∀ O, IsOpen O → (∃ tv ∈ O, S3.G.Pt tv.1 tv.2) → ChartBaseAt MM S3 O := Iff.rfl

/-- `GraphEigenAll` at one open set `O` -/
def GraphEigenAllAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))) : Prop :=
  ∃ δ > (0 : ℝ), ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ t v, (t, v) ∈ O → S3.G.Pt t v → ∀ w ∈ S3.G.Kker MM.T t v, ‖w‖ < δ → (∀ i, S3.G.nu t v w i ≠ 0) →
      eval (ptZX (Complex.exp t, zt MM.T t (S3.G.y t v + w))) cZ ≠ 0 →
      ∀ Lam, BranchVal ED (ptZX (Complex.exp t, zt MM.T t (S3.G.y t v + w))) Lam →
        ∃ s₀ ∈ Δ, ∑ a, Lam s₀ a * zt MM.T t (S3.G.y t v) a = 0 ∧
          ∀ s, 1 ≤ ED.d s → ∑ a, Lam s a * zt MM.T t (S3.G.y t v) a = 0 → s = s₀

theorem graphEigenAll_iff (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : GraphEigenAll MM S3 ED Δ ↔
      ∃ O, IsOpen O ∧ (∃ tv ∈ O, S3.G.Pt tv.1 tv.2) ∧ GraphEigenAllAt MM S3 ED Δ O := Iff.rfl

theorem nonempty3 (MM : MatchedMinimum m₁ m₂ m₃) : _root_.S3.Nonempty3 m₁ m₂ m₃ := by
  obtain ⟨h1, h2, h3⟩ := MM.counts
  exact ⟨by omega, by omega, by omega⟩

/-- **sub-statement 2, proved** -/
theorem nuTangent_of {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} (hsep : ChartSepC S3.G) :
    NuTangent MM S3 := by
  intro t v hpt u hu
  have hp := _root_.S3.differentiableAt_p S3.hG (_root_.S3.pt_mem_box S3.G hpt)
  rw [_root_.S3.fderiv_y_apply hp]
  exact _root_.S3.nu_tg (nonempty3 MM) hsep hp hpt.2.2.1 hu

/-! ## smoothness -/

theorem contDiffOn_one_of_hol (hHol : _root_.S3.HolFDeriv) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [FiniteDimensional ℂ E'] {ι : Type*} [Fintype ι] {Φ : E' → ι → ℂ} {U : Set E'} (hU : IsOpen U)
    (hd : DifferentiableOn ℂ Φ U) : ContDiffOn ℂ 1 Φ U := by
  refine contDiffOn_pi' fun i => ?_
  have hdi : DifferentiableOn ℂ (fun x => Φ x i) U := fun x hx =>
    ((differentiableAt_pi.1 ((hd x hx).differentiableAt (hU.mem_nhds hx))) i).differentiableWithinAt
  have : ContDiffOn ℂ ((0 : WithTop ℕ∞) + 1) (fun x => Φ x i) U := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hdi, fun h => absurd h (by simp), ?_⟩
    exact contDiffOn_zero.2 (_root_.S3.differentiableOn_fderiv hHol hU hdi).continuousOn
  simpa using this

theorem zt_differentiableOn (T : Trio m₁ m₂ m₃) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {s : Set E'} {f : E' → ℂ} {g : E' → Idx m₁ m₂ m₃ → ℂ} (hf : DifferentiableOn ℂ f s)
    (hg : DifferentiableOn ℂ g s) : DifferentiableOn ℂ (fun x => zt T (f x) (g x)) s := by
  refine differentiableOn_pi.2 fun a => ?_
  exact (Complex.differentiable_exp.comp_differentiableOn (hf.mul_const _)).mul
    ((differentiable_apply a).comp_differentiableOn hg)

theorem vecZX_add (w w' : Idx m₁ m₂ m₃ → ℂ) : vecZX (w + w') = vecZX w + vecZX w' := by
  funext o; rcases o with _ | a <;> simp [vecZX]

theorem vecZX_smul (c : ℂ) (w : Idx m₁ m₂ m₃ → ℂ) : vecZX (c • w) = c • vecZX w := by
  funext o; rcases o with _ | a <;> simp [vecZX]

theorem vecZX_sum {ι : Type*} (s : Finset ι) (w : ι → Idx m₁ m₂ m₃ → ℂ) :
    vecZX (∑ i ∈ s, w i) = ∑ i ∈ s, vecZX (w i) := by
  funext o; rcases o with _ | a <;> simp [vecZX, Finset.sum_apply]

theorem chartMap_differentiableOn {p : ℕ} {B : Set (Fin p → ℂ)} {X : (Fin p → ℂ) → ZX m₁ m₂ m₃ → ℂ}
    {W : Fin 3 → (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ} (hX : DifferentiableOn ℂ X B)
    (hW : ∀ j, DifferentiableOn ℂ (W j) B) : DifferentiableOn ℂ (chartMap X W) (B ×ˢ Set.univ) := by
  refine (hX.comp (differentiableOn_fst (s := B ×ˢ Set.univ)) (fun u hu => hu.1)).add
    (DifferentiableOn.fun_sum fun j _ => ?_)
  refine (((differentiable_apply j).comp differentiable_snd).differentiableOn).fun_smul ?_
  have : DifferentiableOn ℂ (fun u : (Fin p → ℂ) × (Fin 3 → ℂ) => W j u.1) (B ×ˢ Set.univ) :=
    (hW j).comp (differentiableOn_fst (s := B ×ˢ Set.univ)) (fun u hu => hu.1)
  refine differentiableOn_pi.2 fun o => ?_
  rcases o with _ | a
  · exact (differentiableOn_const (c := (0 : ℂ))).congr fun u _ => rfl
  · exact (differentiable_apply a).comp_differentiableOn this

/-! ## the chart -/

set_option maxHeartbeats 1600000 in
/-- **the affine chart of `ℓ`, open near a base point, inside a set `O` containing the domain of the lifts** -/
theorem chartBaseAt_in (hHol : _root_.S3.HolFDeriv) {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T}
    (hsep : ChartSepC S3.G) {O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))} (hL : ChartLiftsIn MM S3 O) :
    ChartBaseAt MM S3 O := by
  classical
  obtain ⟨t₁, v₁, hpt₁, N, hNo, hN₁, hNO, h, hhd, hhK⟩ := hL
  have hn := nonempty3 MM
  set E := (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) with hE
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℂ E = d := ⟨_, rfl⟩
  have bE : Module.Basis (Fin d) ℂ E := (Module.finBasis ℂ E).reindex (finCongr hd)
  set tf : (Fin (d + 1) → ℂ) → ℂ := fun b => b 0 with htf
  set vf : (Fin (d + 1) → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun b => v₁ + ∑ k : Fin d, b k.succ • (bE k : Idx m₁ m₂ m₃ → ℂ)
    with hvf
  set hf : Fin 3 → (Fin (d + 1) → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun j b => h j (tf b, vf b) with hhf
  set X := Xc S3.G MM.T tf vf with hX
  set W := Wc MM.T tf hf with hW
  set Ψ := chartMap X W with hΨ
  set b₁ : Fin (d + 1) → ℂ := Fin.cons t₁ 0 with hb₁
  have htf₁ : tf b₁ = t₁ := rfl
  have hvf₁ : vf b₁ = v₁ := by simp [vf, b₁]
  set x₀ : (Fin (d + 1) → ℂ) × (Fin 3 → ℂ) := (b₁, 0) with hx₀
  have htc : Continuous tf := continuous_apply 0
  have hvc : Continuous vf :=
    continuous_const.add (continuous_finsetSum _ fun k _ => (continuous_apply _).smul continuous_const)
  have hvE : ∀ b, vf b ∈ E := fun b =>
    Submodule.add_mem _ hpt₁.2.2.1 (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (bE k).2)
  -- the domain of holomorphy
  set Nb : Set (Fin (d + 1) → ℂ) := (fun b => (tf b, vf b)) ⁻¹' (_root_.S3.box S3.G ∩ N) with hNb
  have hNbo : IsOpen Nb := ((Metric.isOpen_ball.prod Metric.isOpen_ball : IsOpen (_root_.S3.box S3.G)).inter hNo).preimage (htc.prodMk hvc)
  have hb₁N : b₁ ∈ Nb := by
    show (tf b₁, vf b₁) ∈ _root_.S3.box S3.G ∩ N
    rw [htf₁, hvf₁]; exact ⟨_root_.S3.pt_mem_box S3.G hpt₁, hN₁⟩
  have hYd : DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => S3.G.y tv.1 tv.2) (_root_.S3.box S3.G) := by
    have hp : DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => S3.G.p tv.1 tv.2) (_root_.S3.box S3.G) :=
      S3.hG.2.2.2.1
    unfold FocalChart.y
    refine differentiableOn_snd.add (differentiableOn_fst.fun_smul (DifferentiableOn.fun_sum fun l _ => ?_))
    exact ((differentiable_apply l).comp_differentiableOn hp).smul_const _
  have htvd : Differentiable ℂ (fun b : Fin (d + 1) → ℂ => (tf b, vf b)) := by
    refine (differentiable_apply 0).prodMk ?_
    exact (differentiable_const _).add (Differentiable.fun_sum fun k _ => (differentiable_apply _).smul_const _)
  have hXd : DifferentiableOn ℂ X Nb := by
    refine differentiableOn_pi.2 fun o => ?_
    rcases o with _ | a
    · exact (Complex.differentiable_exp.comp (differentiable_apply 0)).differentiableOn
    · have hmaps : Set.MapsTo (fun b => (tf b, vf b)) Nb (_root_.S3.box S3.G) := fun b hb => hb.1
      have hy0 := hYd.comp htvd.differentiableOn hmaps
      have hz := zt_differentiableOn MM.T (s := Nb) (differentiable_apply 0).differentiableOn hy0
      exact (differentiable_apply a).comp_differentiableOn hz
  have hWd : ∀ j, DifferentiableOn ℂ (W j) Nb := fun j =>
    zt_differentiableOn MM.T (differentiable_apply 0).differentiableOn
      ((hhd j).comp htvd.differentiableOn fun b (hb : b ∈ Nb) =>
        (show (tf b, vf b) ∈ _root_.S3.box S3.G ∩ N from hb).2)
  have hΨd : DifferentiableOn ℂ Ψ (Nb ×ˢ Set.univ) := chartMap_differentiableOn hXd hWd
  have hNo' : IsOpen (Nb ×ˢ (Set.univ : Set (Fin 3 → ℂ))) := hNbo.prod isOpen_univ
  have hx₀N : x₀ ∈ Nb ×ˢ (Set.univ : Set (Fin 3 → ℂ)) := ⟨hb₁N, Set.mem_univ _⟩
  have hC1 := contDiffOn_one_of_hol hHol hNo' hΨd
  set f' := fderiv ℂ Ψ x₀ with hf'
  have hΨx₀ : HasFDerivAt Ψ f' x₀ := ((hΨd x₀ hx₀N).differentiableAt (hNo'.mem_nhds hx₀N)).hasFDerivAt
  have hstrict : HasStrictFDerivAt Ψ f' x₀ :=
    (hC1.contDiffAt (hNo'.mem_nhds hx₀N)).hasStrictFDerivAt hΨx₀ one_ne_zero
  -- derivatives along lines
  have hline : ∀ w, HasDerivAt (fun s : ℂ => Ψ (x₀ + s • w)) (f' w) 0 := fun w => by
    have h1 : HasDerivAt (fun s : ℂ => x₀ + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add x₀
    have h2 : HasFDerivAt Ψ f' (x₀ + (0 : ℂ) • w) := by simpa using hΨx₀
    exact h2.comp_hasDerivAt (0 : ℂ) h1
  -- (i) the `c`-directions
  have hc : ∀ δc : Fin 3 → ℂ, f' (0, δc) = ∑ j, δc j • vecZX (W j b₁) := by
    intro δc
    have e : (fun s : ℂ => Ψ (x₀ + s • ((0 : Fin (d + 1) → ℂ), δc))) =
        fun s => Ψ x₀ + s • ∑ j, δc j • vecZX (W j b₁) := by
      funext s
      simp only [Ψ, chartMap, x₀, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add,
        Pi.zero_apply, zero_smul, Finset.sum_const_zero, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    have h2 : HasDerivAt (fun s : ℂ => Ψ (x₀ + s • ((0 : Fin (d + 1) → ℂ), δc)))
        (∑ j, δc j • vecZX (W j b₁)) 0 := by
      rw [e]; simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (∑ j, δc j • vecZX (W j b₁))).const_add (Ψ x₀)
    exact (hline _).unique h2
  -- (ii) the `E`-directions
  have hu : ∀ β : Fin d → ℂ, f' ((Fin.cons 0 β : Fin (d + 1) → ℂ), 0) =
      vecZX (zt MM.T t₁ (_root_.S3.tg S3.G t₁ v₁ (∑ k, β k • (bE k : Idx m₁ m₂ m₃ → ℂ)))) := by
    intro β
    set ω : Idx m₁ m₂ m₃ → ℂ := ∑ k, β k • (bE k : Idx m₁ m₂ m₃ → ℂ) with hω
    have hp := _root_.S3.differentiableAt_p S3.hG (_root_.S3.pt_mem_box S3.G hpt₁)
    have hy : HasDerivAt (fun s : ℂ => S3.G.y t₁ (v₁ + s • ω)) (_root_.S3.tg S3.G t₁ v₁ ω) 0 := by
      have h1 : HasDerivAt (fun s : ℂ => v₁ + s • ω) ω 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const ω).const_add v₁
      have h2 : HasFDerivAt (fun v' => S3.G.y t₁ v') (fderiv ℂ (fun v' => S3.G.y t₁ v') v₁) (v₁ + (0 : ℂ) • ω) := by
        simpa using (_root_.S3.hasFDerivAt_y hp).differentiableAt.hasFDerivAt
      have := h2.comp_hasDerivAt (0 : ℂ) h1
      rwa [_root_.S3.fderiv_y_apply hp] at this
    have e : ∀ s : ℂ, Ψ (x₀ + s • ((Fin.cons 0 β : Fin (d + 1) → ℂ), (0 : Fin 3 → ℂ))) =
        ptZX (Complex.exp t₁, zt MM.T t₁ (S3.G.y t₁ (v₁ + s • ω))) := by
      intro s
      have ht : tf (b₁ + s • (Fin.cons 0 β : Fin (d + 1) → ℂ)) = t₁ := by
        simp [tf, b₁]
      have hv : vf (b₁ + s • (Fin.cons 0 β : Fin (d + 1) → ℂ)) = v₁ + s • ω := by
        simp only [vf, b₁, ω, Pi.add_apply, Pi.smul_apply, Fin.cons_succ, Pi.zero_apply, zero_add, smul_eq_mul,
          Finset.smul_sum, smul_smul]
      simp only [Ψ, x₀, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      rw [chartMap_eq]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      rw [ht, hv]
    have h2 : HasDerivAt (fun s : ℂ => Ψ (x₀ + s • ((Fin.cons 0 β : Fin (d + 1) → ℂ), (0 : Fin 3 → ℂ))))
        (vecZX (zt MM.T t₁ (_root_.S3.tg S3.G t₁ v₁ ω))) 0 := by
      simp only [e]
      refine hasDerivAt_pi.2 fun o => ?_
      rcases o with _ | a
      · exact hasDerivAt_const _ _
      · exact (hasDerivAt_pi.1 hy a).const_mul _
    exact (hline _).unique h2
  -- (iii) the `t`-direction
  set e₀ : (Fin (d + 1) → ℂ) × (Fin 3 → ℂ) := (Pi.single 0 1, 0) with he₀
  have ht0 : f' e₀ none = Complex.exp t₁ := by
    have h1 := hasDerivAt_pi.1 (hline e₀) none
    have e : (fun s : ℂ => Ψ (x₀ + s • e₀) none) = fun s => Complex.exp (t₁ + s) := by
      funext s
      simp [Ψ, chartMap, x₀, e₀, Xc, ptZX, vecZX, tf, b₁, Finset.sum_apply]
      rw [hX]; simp [Xc, ptZX, tf]
    rw [e] at h1
    have h2 : HasDerivAt (fun s : ℂ => Complex.exp (t₁ + s)) (Complex.exp t₁) 0 := by
      have := (Complex.hasDerivAt_exp (t₁ + 0)).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add t₁)
      simpa [Function.comp_def] using this
    exact h1.unique h2
  -- the derivative is onto
  have ht₁ : t₁ ≠ 0 := norm_pos_iff.1 hpt₁.1
  have hsurj : Function.Surjective f' := by
    intro q
    set α : ℂ := q none / Complex.exp t₁ with hα
    set r : ZX m₁ m₂ m₃ → ℂ := q - α • f' e₀ with hr
    have hr0 : r none = 0 := by
      simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ht0, α]
      rw [div_mul_cancel₀ _ (Complex.exp_ne_zero _), sub_self]
    set ξ : Idx m₁ m₂ m₃ → ℂ := fun a => Complex.exp (-(t₁ * (MM.T.startOf a : ℂ))) * r (some a) with hξ
    have hzξ : zt MM.T t₁ ξ = fun a => r (some a) := by
      funext a
      simp only [zt, ξ, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    set hb : Fin 3 → Idx m₁ m₂ m₃ → ℂ := fun j => h j (t₁, v₁) with hhb
    have hbK : ∀ j, hb j ∈ S3.G.Kker MM.T t₁ v₁ ∧ S3.G.nu t₁ v₁ (hb j) = Pi.single j 1 := fun j =>
      hhK (t₁, v₁) hN₁ hpt₁ j
    set νξ := S3.G.nu t₁ v₁ ξ with hνξ
    set ξ' := ξ - ∑ j, νξ j • hb j with hξ'
    have hν' : S3.G.nu t₁ v₁ ξ' = 0 := by
      have h1 := nu_add S3.G t₁ v₁ ξ' (∑ j, νξ j • hb j)
      rw [show ξ' + ∑ j, νξ j • hb j = ξ by simp [ξ'], nu_sum S3.G t₁ v₁ νξ hb fun j => (hbK j).2] at h1
      have := congrArg (fun z => z - νξ) h1
      simp only [add_sub_cancel_right, sub_self] at this
      rw [← hνξ] at this
      exact this.symm.trans (sub_self _)
    obtain ⟨ω, hω, cc, hdec⟩ := _root_.S3.eq_tg_add (G := S3.G) hn ht₁ v₁ ξ'
    have hcc : cc = 0 := by
      have h1 := nu_add S3.G t₁ v₁ (_root_.S3.tg S3.G t₁ v₁ ω) (_root_.S3.eOf cc)
      rw [← hdec, hν', _root_.S3.nu_tg hn hsep (_root_.S3.differentiableAt_p S3.hG (_root_.S3.pt_mem_box S3.G hpt₁)) hpt₁.2.2.1 hω,
        _root_.S3.nu_eOf hn, zero_add] at h1
      exact h1.symm
    rw [hcc] at hdec
    set β : Fin d → ℂ := fun k => bE.repr ⟨ω, hω⟩ k with hβ
    have hωβ : ∑ k, β k • (bE k : Idx m₁ m₂ m₃ → ℂ) = ω := by
      have := congrArg Subtype.val (bE.sum_repr ⟨ω, hω⟩)
      rw [Submodule.coe_sum] at this
      simpa only [Submodule.coe_smul, β] using this
    refine ⟨α • e₀ + ((Fin.cons 0 β : Fin (d + 1) → ℂ), 0) + (0, νξ), ?_⟩
    rw [map_add, map_add, map_smul, hu, hc, hωβ]
    have hW₁ : ∀ j, W j b₁ = zt MM.T t₁ (hb j) := fun j => by
      show zt MM.T (tf b₁) (h j (tf b₁, vf b₁)) = _
      rw [htf₁, hvf₁]
    have hsum : _root_.S3.tg S3.G t₁ v₁ ω + ∑ j, νξ j • hb j = ξ := by
      have : _root_.S3.eOf (0 : Fin 3 → ℂ) = (0 : Idx m₁ m₂ m₃ → ℂ) := by
        funext a; simp [_root_.S3.eOf]
      rw [this, add_zero] at hdec
      rw [← hdec]; simp [ξ']
    have hsumW : ∑ j, νξ j • vecZX (W j b₁) = vecZX (zt MM.T t₁ (∑ j, νξ j • hb j)) := by
      rw [zt_sum, vecZX_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hW₁, vecZX_smul]
    rw [hsumW, add_assoc, ← vecZX_add, ← zt_add, hsum, hzξ]
    funext o
    rcases o with _ | a
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecZX, Option.elim, ht0, add_zero, α]
      exact div_mul_cancel₀ _ (Complex.exp_ne_zero _)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecZX, Option.elim, r, Pi.sub_apply]
      ring
  -- equal dimensions: the derivative is an isomorphism
  have hdim : Module.finrank ℂ ((Fin (d + 1) → ℂ) × (Fin 3 → ℂ)) = Module.finrank ℂ (ZX m₁ m₂ m₃ → ℂ) := by
    have h0 := Circle.finrank_zeroSum (F := ℂ) hn.h₁ hn.h₂ hn.h₃
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      Fintype.card_option]
    rw [hd] at h0
    omega
  have hinj : Function.Injective f' :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := f'.toLinearMap)).2 hsurj
  set e := (LinearEquiv.ofBijective f'.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv with he
  have hee : (e : (Fin (d + 1) → ℂ) × (Fin 3 → ℂ) →L[ℂ] ZX m₁ m₂ m₃ → ℂ) = f' :=
    ContinuousLinearMap.ext fun w => rfl
  have hstrict' : HasStrictFDerivAt Ψ (e : (Fin (d + 1) → ℂ) × (Fin 3 → ℂ) →L[ℂ] ZX m₁ m₂ m₃ → ℂ) x₀ := by
    rw [hee]; exact hstrict
  set φ := hstrict'.toOpenPartialHomeomorph Ψ with hφ
  have hφΨ : (φ : (Fin (d + 1) → ℂ) × (Fin 3 → ℂ) → ZX m₁ m₂ m₃ → ℂ) = Ψ :=
    hstrict'.toOpenPartialHomeomorph_coe
  -- the base and the radius
  set S' := (φ.source ∩ Nb ×ˢ (Set.univ : Set (Fin 3 → ℂ))) ∩ {u | tf u.1 ≠ 0} with hS'
  have hS'o : IsOpen S' :=
    (φ.open_source.inter hNo').inter (isOpen_ne_fun (htc.comp continuous_fst) continuous_const)
  have hx₀S' : x₀ ∈ S' := ⟨⟨hstrict'.mem_toOpenPartialHomeomorph_source, hx₀N⟩, by
    show tf b₁ ≠ 0; rw [htf₁]; exact ht₁⟩
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hS'o x₀ hx₀S'
  have hsub : ∀ u ∈ Metric.ball b₁ ε₀ ×ˢ Metric.ball (0 : Fin 3 → ℂ) ε₀, u ∈ S' := fun u hu => by
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hu.1 hu.2
  have hbS : ∀ b ∈ Metric.ball b₁ ε₀, (b, (0 : Fin 3 → ℂ)) ∈ S' := fun b hb =>
    hsub _ ⟨hb, Metric.mem_ball_self hε₀⟩
  have hPtb : ∀ b ∈ Metric.ball b₁ ε₀, S3.G.Pt (tf b) (vf b) ∧ (tf b, vf b) ∈ N := fun b hb => by
    obtain ⟨⟨-, hN', -⟩, ht'⟩ := hbS b hb
    obtain ⟨hbox, hNN⟩ := hN'
    rw [_root_.S3.mem_box_iff] at hbox
    exact ⟨⟨norm_pos_iff.2 ht', hbox.1, hvE b, hbox.2⟩, hNN⟩
  refine ⟨d + 1, Metric.ball b₁ ε₀, ε₀, tf, vf, hf, Metric.isOpen_ball, ⟨b₁, Metric.mem_ball_self hε₀⟩, hε₀,
    htc.continuousOn, hvc.continuousOn, fun j => ?_, fun b hb => ⟨hNO (hPtb b hb).2, (hPtb b hb).1,
      fun j => hhK _ (hPtb b hb).2 (hPtb b hb).1 j⟩, fun u hu O' hO' => ?_⟩
  · exact (hhd j).continuousOn.comp (htc.prodMk hvc).continuousOn fun b hb => (hPtb b hb).2
  · have huS : u ∈ φ.source := (hsub u hu).1.1
    have := φ.image_mem_nhds huS hO'
    rw [hφΨ] at this
    exact this
/-- **the affine chart of `ℓ`, open near a base point** (`ChartBase` with `O = univ`) -/
theorem chartBaseAt_univ (hHol : _root_.S3.HolFDeriv) {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T}
    (hsep : ChartSepC S3.G) (hL : ChartLifts MM S3) : ChartBaseAt MM S3 Set.univ :=
  chartBaseAt_in hHol hsep (chartLiftsIn_univ.2 hL)

/-- **`ChartGData` from the chart and the eigenform input on one open set `O`** (the proof of `chartGData_of`) -/
theorem chartGData_at {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} {O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))} (hE : GraphEigenAllAt MM S3 ED Δ O)
    (hB : ChartBaseAt MM S3 O) (hΔ : IsPositiveActive MM S3 ED Δ) : ChartGData MM S3 ED Δ := by
  classical
  obtain ⟨δ, hδ, cZ, hcZ, hEig⟩ := hE
  obtain ⟨p, B, r, tf, vf, hf, hBo, hBne, hr, htc, hvc, hhc, hBpt, hΨo⟩ := hB
  set X := Xc S3.G MM.T tf vf with hXdef
  set W := Wc MM.T tf hf with hWdef
  set Ψ := chartMap X W with hΨdef
  have hpt : ∀ b ∈ B, S3.G.Pt (tf b) (vf b) := fun b hb => (hBpt b hb).2.1
  have hXc : ContinuousOn X B := xc_continuousOn MM S3 htc hvc hpt
  have hWc : ∀ j, ContinuousOn (W j) B := fun j => zt_continuousOn MM.T htc (hhc j)
  have hΨc : ContinuousOn Ψ (B ×ˢ Set.univ) := chartMap_continuousOn hXc hWc
  -- shrinking
  obtain ⟨b₀, hb₀⟩ := hBne
  set g : (Fin p → ℂ) → ℝ := fun b => ∑ j, ‖hf j b‖ with hg
  set M : ℝ := 1 + g b₀ with hM
  have hg0 : 0 ≤ g b₀ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hMpos : 0 < M := by rw [hM]; linarith
  have hgc : ContinuousOn g B := continuousOn_finsetSum _ fun j _ => (hhc j).norm
  set B' := B ∩ g ⁻¹' Set.Iio M with hB'
  have hB'o : IsOpen B' := hgc.isOpen_inter_preimage hBo isOpen_Iio
  have hb₀' : b₀ ∈ B' := ⟨hb₀, show g b₀ < M by rw [hM]; linarith⟩
  set r' : ℝ := min r (δ / M) with hr'def
  have hr' : 0 < r' := lt_min hr (div_pos hδ hMpos)
  have hwδ : ∀ b ∈ B', ∀ c ∈ Metric.ball (0 : Fin 3 → ℂ) r', ‖∑ j, c j • hf j b‖ < δ := by
    intro b hb c hc
    have hc' : ‖c‖ < δ / M := lt_of_lt_of_le (mem_ball_zero_iff.1 hc) (min_le_right _ _)
    calc ‖∑ j, c j • hf j b‖ ≤ ∑ j, ‖c j • hf j b‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖c‖ * ‖hf j b‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (norm_le_pi_norm c j) (norm_nonneg _)
      _ = ‖c‖ * g b := by rw [Finset.mul_sum]
      _ ≤ ‖c‖ * M := mul_le_mul_of_nonneg_left (le_of_lt hb.2) (norm_nonneg _)
      _ < δ / M * M := mul_lt_mul_of_pos_right hc' hMpos
      _ = δ := div_mul_cancel₀ δ hMpos.ne'
  -- the polynomial basis and the data over `K̄`
  obtain ⟨m, P, J, hG, hdetP⟩ := gsp_poly_basis (galClosed_of_positive hΔ)
  have hΔne : Δ.Nonempty := by
    obtain ⟨-, -, -, -, -, -, -, horb, -, -⟩ := hΔ
    obtain ⟨s, hs⟩ := horb.1
    exact ⟨s, hs⟩
  obtain ⟨h1, h2, h3⟩ := MM.counts
  obtain ⟨SD⟩ := exists_specData (by omega) (by omega) (by omega) hΔne P hG
  -- the open sets of parameters
  set C₀ : Set (Fin 3 → ℂ) := Metric.ball 0 r' ∩ {c | ∀ i, c i ≠ 0} with hC₀
  have hC₀o : IsOpen C₀ := by
    refine Metric.isOpen_ball.inter ?_
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const
  have hopen : ∀ U ⊆ B ×ˢ Metric.ball (0 : Fin 3 → ℂ) r, IsOpen U → IsOpen (Ψ '' U) := by
    intro U hU hUo
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u, hu, rfl⟩
    exact hΨo u (hU hu) U (hUo.mem_nhds hu)
  set U₁ := B' ×ˢ C₀ with hU₁
  have hU₁sub : U₁ ⊆ B ×ˢ Metric.ball (0 : Fin 3 → ℂ) r := fun u hu =>
    ⟨hu.1.1, Metric.ball_subset_ball (min_le_left _ _) hu.2.1⟩
  have hU₁o : IsOpen U₁ := hB'o.prod hC₀o
  have hU₁ne : U₁.Nonempty := by
    refine ⟨(b₀, fun _ => ((r' / 2 : ℝ) : ℂ)), hb₀', ?_, fun _ => ?_⟩
    · show (fun _ : Fin 3 => ((r' / 2 : ℝ) : ℂ)) ∈ Metric.ball 0 r'
      rw [mem_ball_zero_iff, pi_norm_const, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · exact Complex.ofReal_ne_zero.2 (by positivity)
  have hcZo : IsOpen {x : ZX m₁ m₂ m₃ → ℂ | eval x cZ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval cZ) continuous_const
  set U₀ := U₁ ∩ Ψ ⁻¹' {x | eval x cZ ≠ 0} with hU₀
  have hΨc₁ : ContinuousOn Ψ U₁ := hΨc.mono fun u hu => ⟨(hU₁sub hu).1, Set.mem_univ _⟩
  have hU₀o : IsOpen U₀ := hΨc₁.isOpen_inter_preimage hU₁o hcZo
  have hU₀ne : U₀.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    apply hcZ
    refine ZD.eq_zero_of_open' (hopen U₁ hU₁sub hU₁o) (hU₁ne.image Ψ) ?_
    rintro _ ⟨u, hu, rfl⟩
    by_contra h
    have : u ∈ U₀ := ⟨hu, h⟩
    rw [hne] at this; exact this
  have hUo : IsOpen (Ψ '' U₀) := hopen U₀ (fun u hu => hU₁sub hu.1) hU₀o
  obtain ⟨V, hVU, hVo, hVne, Fb, hFb⟩ := exists_branches (fval SD) hUo (hU₀ne.image Ψ)
  set W₀ := U₀ ∩ Ψ ⁻¹' V with hW₀
  have hW₀o : IsOpen W₀ := (hΨc₁.mono Set.inter_subset_left).isOpen_inter_preimage hU₀o hVo
  set BV := Prod.fst '' W₀ with hBV
  have hBVo : IsOpen BV := isOpenMap_fst _ hW₀o
  have hBVne : BV.Nonempty := by
    obtain ⟨x, hx⟩ := hVne
    obtain ⟨u, hu, rfl⟩ := hVU hx
    exact ⟨u.1, u, ⟨hu, hx⟩, rfl⟩
  have hBVsub : BV ⊆ B' := by rintro _ ⟨u, hu, rfl⟩; exact hu.1.1.1
  -- the directions lie in the span of `P` at the points of `V`
  have hspan : ∀ b ∈ BV, ∀ c, (b, c) ∈ W₀ → ∀ j,
      W j b ∈ Submodule.span ℂ (Set.range fun k => fun a => eval (Ψ (b, c)) (P k a)) := by
    intro b hb c hbc j
    have hbB : b ∈ B := (hBVsub hb).1
    obtain ⟨hO, hPt, hK⟩ := hBpt b hbB
    have hcC : c ∈ C₀ := hbc.1.1.2
    have hcZx : eval (Ψ (b, c)) cZ ≠ 0 := hbc.1.2
    have hxV : Ψ (b, c) ∈ V := hbc.2
    have hwK : ∑ i, c i • hf i b ∈ S3.G.Kker MM.T (tf b) (vf b) :=
      kker_sum _ _ _ _ c _ fun i => (hK i).1
    have hcp := chart_pt MM.T (tf b) (S3.G.y (tf b) (vf b)) (∑ i, c i • hf i b) (hf j b) hwK (hK j).1
    have hΨeq : Ψ (b, c) = ptZX (Complex.exp (tf b),
        zt MM.T (tf b) (S3.G.y (tf b) (vf b) + ∑ i, c i • hf i b)) := chartMap_eq _ _ _ _ _ _ _
    refine spec_point SD Fb (Ψ (b, c)) (fun Q hQ => hFb Q hQ _ hxV)
      (zt MM.T (tf b) (S3.G.y (tf b) (vf b))) (W j b) ?_ ?_ ?_
    · rw [hΨeq]; exact hcp.1
    · rw [hΨeq]; exact hcp.2
    · rw [hΨeq]
      refine hEig (tf b) (vf b) hO hPt _ hwK (hwδ b (hBVsub hb) c hcC.1) ?_ (by rw [← hΨeq]; exact hcZx)
      rw [nu_sum _ _ _ c _ fun i => (hK i).2]; exact hcC.2
  -- the Cramer condition for all `c`
  have hSG : ∀ b ∈ BV, ∀ j, ∀ c, SG P J (Ψ (b, c)) (W j b) := by
    intro b hb j
    obtain ⟨u, hu, hub⟩ := hb
    have hCbo : IsOpen {c | (b, c) ∈ W₀} := hW₀o.preimage (continuous_const.prodMk continuous_id)
    have hCbne : ({c | (b, c) ∈ W₀} : Set (Fin 3 → ℂ)).Nonempty := ⟨u.2, by rw [← hub]; exact hu⟩
    refine sg_all P J X W b (W j b) hCbo hCbne (fun c hc => sg_of_span P J _ ?_)
    have := hspan b ⟨u, hu, hub⟩ c hc j
    obtain ⟨κ, hκ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
    exact ⟨κ, hκ.symm⟩
  refine ⟨p, BV, r', X, W, (of fun j k => P k (J j)).det, hBVo, hBVne, hr',
    hXc.mono fun b hb => (hBVsub hb).1, fun j => (hWc j).mono fun b hb => (hBVsub hb).1, ?_, ?_, hdetP, ?_⟩
  · intro b hb
    obtain ⟨-, ⟨g1, g2, g3, g4⟩, -⟩ := hBpt b (hBVsub hb).1
    exact ⟨(Complex.exp (tf b), zt MM.T (tf b) (S3.G.y (tf b) (vf b))), ⟨tf b, vf b, g1, g2, g3, g4, rfl⟩, rfl⟩
  · intro u hu O' hO'
    exact hΨo u ⟨(hBVsub hu.1).1, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩ O' hO'
  · intro u hu hF j
    have hS := hSG u.1 hu.1 j u.2
    refine gpt_of_sg P J (fun k => ?_) _ hS ?_
    · rw [hG]; exact Submodule.subset_span ⟨k, rfl⟩
    · have := hF
      rw [RingHom.map_det] at this
      exact this

/-- **the adapter, on all of `(t, v)`** (the proof of `graphEigenAll_of`) -/
theorem graphEigenAllAt_of {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hP : GraphPtAt MM S3 ED ↑Δ) (hU : GraphPtUnique MM S3 ED)
    (hsep : ChartSepC S3.G) (hR : MaxRankGen MM S3) (hΔd : ∀ s ∈ Δ, 1 ≤ ED.d s) :
    GraphEigenAllAt MM S3 ED Δ Set.univ := by
  classical
  obtain ⟨cZ, hcZ, HP⟩ := hP S3.G S3.hG hsep
  obtain ⟨cU, hcU, HU⟩ := hU S3.G S3.hG hsep
  obtain ⟨cR, hcR, HR⟩ := hR
  refine ⟨1, one_pos, cZ * cU * cR, mul_ne_zero (mul_ne_zero hcZ hcU) hcR, ?_⟩
  intro t v _ hPt w hw _ hν hc Lam hL
  rw [map_mul, map_mul] at hc
  have hcZ' := left_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hcU' := right_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hcR' := right_ne_zero_of_mul hc
  have hmax := HR t v w hPt hw hν hcR'
  obtain ⟨s₀, hs₀, hval⟩ := HP t v w hPt hw hν hmax hcZ' Lam hL
  have h0 : (0 : Idx m₁ m₂ m₃ → ℂ) ∈ S3.G.H0 MM.T t v := by
    refine ⟨?_, ?_⟩
    · show MM.T.Lt t (S3.G.y t v) *ᵥ 0 = 0
      exact mulVec_zero _
    · show S3.G.nu t v 0 = 0
      have := nu_smul S3.G t v 0 0
      simpa using this
  have hw1 := hval 0 h0 1
  rw [zero_add, one_smul] at hw1
  have hx1 := branchVal_at_x ED hL s₀
  have hy : ∑ a, Lam s₀ a * zt MM.T t (S3.G.y t v) a = 0 := by
    have e : ∀ a, (ptZX (Complex.exp t, zt MM.T t (S3.G.y t v + w))) (some a) =
        zt MM.T t (S3.G.y t v) a + zt MM.T t w a := fun a => by
      show zt MM.T t (S3.G.y t v + w) a = _
      rw [zt_add]; rfl
    simp only [e, mul_add, Finset.sum_add_distrib] at hx1
    linear_combination hx1 - hw1
  refine ⟨s₀, hs₀, hy, fun s hs hsy => ?_⟩
  exact HU t v w hPt hw hν hmax hcU' Lam hL s s₀ hs (hΔd s₀ hs₀) hsy hy

/-- **the consumers' `TangentGraphInput` (every eigen-data)** from `HolFDeriv`, the input forms of `GraphPtAt`,
`GraphPtUnique`, and the side facts `ChartSepC`, `MaxRankGen`, `ChartLifts` -/
theorem tangentGraphInput_all_lifts (hHol : _root_.S3.HolFDeriv)
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), (∀ s, 1 ≤ ED.d s) → IsPositiveActive MM S3 ED Δ → GraphPtAt MM S3 ED ↑Δ)
    (hU : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → GraphPtUnique MM S3 ED)
    (hsep : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), ChartSepC S3.G)
    (hR : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), MaxRankGen MM S3)
    (hL : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), ChartLifts MM S3) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ := by
  intro m₁ m₂ m₃ MM S3 ED Δ hΔ
  refine tangentGraph_of_pos (fun ED' Δ' hd hΔ' => ?_) ED Δ hΔ
  exact tangentGraph_of_data (chartGData_at
    (graphEigenAllAt_of (hP MM S3 ED' Δ' hd hΔ') (hU MM S3 ED' hd) (hsep MM S3) (hR MM S3) fun s _ => hd s)
    (chartBaseAt_univ hHol (hsep MM S3) (hL MM S3)) hΔ') hΔ'

end TG

end S45

end Circle
