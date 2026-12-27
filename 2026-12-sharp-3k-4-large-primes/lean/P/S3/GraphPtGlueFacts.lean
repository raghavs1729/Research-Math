import P.S3.GraphPtGlueDefs
import P.S45.PtBlock
import P.S3.ChartNormalGen
import P.S3.FocalLocal
import P.Linalg.Minors
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# S3/GraphPtGlueFacts — the facts of B3.5 on one bundle ball (`SeedFacts`)

`seedFacts_of`: on a generic sub-chart (`S3.normalMaps_generic`) pick one chart point and `w₁ = ε w'` with
`ν w' = (1, 1, 1)`, `ε ≠ 0` such that `I + ε A'` is injective modulo `K` (`−1/ε` is not an eigenvalue of the
operator induced by `A'` on `D / K`). The block computation gives `ker L_t(y + w₁) = H₀ ⊕ ℂ w₁`, hence
`rank L_t(y + w₁) = 2k + 2`; the rank is lower semicontinuous, and `H₀ ⊕ ℂ w ⊆ ker L_t(y + w)` has dimension
`|D| − 2k − 2` at every bundle point of the sub-chart with `ν w ≠ 0`, so the kernel is `H₀ ⊕ ℂ w` near the centre.
-/

open Circle Matrix Module Topology Filter

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.GPt

open S3.O15 S3.G16 Circle.S45

variable {m₁ m₂ m₃ : ℕ}

/-! ### linear algebra -/

/-- the rank is lower semicontinuous -/
theorem eventually_le_rank {X : Type*} [TopologicalSpace X] {n : Type*} [Fintype n] [DecidableEq n]
    {M : X → Matrix n n ℂ} {x₀ : X} (hM : ∀ a b, ContinuousAt (fun x => M x a b) x₀) {k : ℕ}
    (hk : k ≤ (M x₀).rank) : ∀ᶠ x in 𝓝 x₀, k ≤ (M x).rank := by
  obtain ⟨r, c, hrc⟩ := Matrix.exists_submatrix_det_ne_zero (M x₀)
  have hsub : ContinuousAt (fun x => (Matrix.of fun i j => M x (r i) (c j) :
      Matrix (Fin (M x₀).rank) (Fin (M x₀).rank) ℂ)) x₀ :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => hM (r i) (c j)
  have hdet : Continuous (fun A : Matrix (Fin (M x₀).rank) (Fin (M x₀).rank) ℂ => A.det) :=
    continuous_id.matrix_det
  have hc : ContinuousAt (fun x => ((M x).submatrix r c).det) x₀ :=
    hdet.continuousAt.comp (f := fun x => (Matrix.of fun i j => M x (r i) (c j) :
      Matrix (Fin (M x₀).rank) (Fin (M x₀).rank) ℂ)) hsub
  filter_upwards [hc.eventually_ne hrc] with x hx
  exact hk.trans (Matrix.le_rank_of_submatrix_det_ne_zero (M x) r c hx)

/-- a polynomial vanishing on a nonempty open set is zero -/
theorem eq_zero_of_eval_zero_open {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) {U : Set (σ → ℂ)}
    (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ x ∈ U, MvPolynomial.eval x p = 0) : p = 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hbox : Set.pi Set.univ (fun i => Metric.ball (x i) ε) ⊆ U := by
    rw [← ball_pi x hε]; exact hball
  refine MvPolynomial.funext_set (fun i => Metric.ball (x i) ε)
    (fun i => infinite_of_mem_nhds (x i) (Metric.ball_mem_nhds (x i) hε)) ?_
  intro y hy
  rw [h y (hbox hy), map_zero]

/-- for an operator preserving `K`, `I + ε A` is injective modulo `K` for some `ε ≠ 0` -/
theorem exists_eps {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (K : Submodule ℂ V)
    (A : V →ₗ[ℂ] V) (hA : ∀ z ∈ K, A z ∈ K) : ∃ ε : ℂ, ε ≠ 0 ∧ ∀ z, z + ε • A z ∈ K → z ∈ K := by
  have hle : K ≤ K.comap A := fun z hz => hA z hz
  have hfin := Module.End.finite_hasEigenvalue (K.mapQ K A hle)
  obtain ⟨μ, hμ⟩ := ((hfin.union (Set.finite_singleton (0 : ℂ))).infinite_compl).nonempty
  have hμ0 : μ ≠ 0 := fun h => hμ (Or.inr h)
  have hμe : ¬ Module.End.HasEigenvalue (K.mapQ K A hle) μ := fun h => hμ (Or.inl h)
  refine ⟨-μ⁻¹, neg_ne_zero.2 (inv_ne_zero hμ0), fun z hz => ?_⟩
  by_contra hzK
  apply hμe
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := K.mkQ z)
  refine ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h0 => hzK ((Submodule.Quotient.mk_eq_zero K).1 h0)⟩
  have h1 : K.mkQ z + (-μ⁻¹) • K.mkQ (A z) = 0 := by
    rw [← map_smul, ← map_add]; exact (Submodule.Quotient.mk_eq_zero K).2 hz
  show K.mkQ (A z) = μ • K.mkQ z
  calc K.mkQ (A z) = μ • K.mkQ z - μ • (K.mkQ z + (-μ⁻¹) • K.mkQ (A z)) := by
        rw [smul_add, smul_smul, mul_neg, mul_inv_cancel₀ hμ0, neg_one_smul]; abel
    _ = μ • K.mkQ z := by rw [h1, smul_zero, sub_zero]

/-! ### at a chart point -/

variable {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {t : ℂ}
  {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}

theorem mem_kerK {z : Idx m₁ m₂ m₃ → ℂ} :
    z ∈ LinearMap.ker (T.Lt t (G.y t v)).mulVecLin ↔ z ∈ G.Kker T t v := by
  rw [LinearMap.mem_ker, mulVecLin_apply]; rfl

/-- `dim H₀ = dim K − 3` -/
theorem finrank_H0sub (F : PtFacts G T t v ρ) :
    finrank ℂ (H0sub T G t v) + 3 = finrank ℂ (LinearMap.ker (T.Lt t (G.y t v)).mulVecLin) := by
  have hsup : LinearMap.ker (T.Lt t (G.y t v)).mulVecLin ⊔ LinearMap.ker (nuL G t v) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨h, hh, hν⟩ := F.onto (G.nu t v z)
    refine Submodule.mem_sup.2 ⟨h, mem_kerK.2 hh, z - h, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, nuL_apply, nuL_apply, hν, sub_self]
  have hsurj : Function.Surjective (nuL G t v) := fun c => by
    obtain ⟨h, _, hν⟩ := F.onto c
    exact ⟨h, hν⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (T.Lt t (G.y t v)).mulVecLin)
    (LinearMap.ker (nuL G t v))
  have h2 := LinearMap.finrank_range_add_finrank_ker (nuL G t v)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun] at h2
  rw [hsup, finrank_top] at h1
  show finrank ℂ ↥(LinearMap.ker (T.Lt t (G.y t v)).mulVecLin ⊓ LinearMap.ker (nuL G t v)) + 3 = _
  omega

/-- `dim (H₀ ⊕ ℂ w) = dim K − 2` -/
theorem finrank_H0w (F : PtFacts G T t v ρ) {w : Idx m₁ m₂ m₃ → ℂ} (hν : G.nu t v w ≠ 0) :
    finrank ℂ ↥(H0sub T G t v ⊔ Submodule.span ℂ {w}) + 2 =
      finrank ℂ (LinearMap.ker (T.Lt t (G.y t v)).mulVecLin) := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    apply hν
    rw [← nuL_apply, map_zero]
  have hinf : H0sub T G t v ⊓ Submodule.span ℂ {w} = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hz1, hz2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz2
    have h0 : G.nu t v (c • w) = 0 := (mem_H0sub.1 hz1).2
    rw [← nuL_apply, map_smul, nuL_apply] at h0
    rcases smul_eq_zero.1 h0 with h | h
    · simp [h]
    · exact absurd h hν
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (H0sub T G t v) (Submodule.span ℂ {w})
  rw [hinf, finrank_bot, finrank_span_singleton hw0] at h1
  have h2 := finrank_H0sub F
  omega

theorem H0w_le (F : PtFacts G T t v ρ) {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ G.Kker T t v) :
    H0sub T G t v ⊔ Submodule.span ℂ {w} ≤ LinearMap.ker (T.Lt t (G.y t v + w)).mulVecLin := by
  rw [sup_le_iff]
  constructor
  · intro h hh
    have := F.ker_ge hw (mem_H0sub.1 hh) 0
    simpa using this
  · rw [Submodule.span_singleton_le_iff_mem]
    have := F.ker_ge hw (mem_H0sub.1 (zero_mem (H0sub T G t v))) 1
    simpa using this

/-- rank `≥ 2k + 2` at `y + w` gives `ker L_t(y + w) ⊆ H₀ ⊕ ℂ w` -/
theorem ker_sub_of_rank (F : PtFacts G T t v ρ) {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ G.Kker T t v)
    (hν : G.nu t v w ≠ 0) (hrk : (T.Lt t (G.y t v)).rank = twoK T)
    (hge : twoK T + 2 ≤ (T.Lt t (G.y t v + w)).rank) :
    ∀ h, T.Lt t (G.y t v + w) *ᵥ h = 0 → ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • w := by
  have e1 := finrank_ker_Lt (T := T) t (G.y t v)
  have e2 := finrank_ker_Lt (T := T) t (G.y t v + w)
  have e3 := finrank_H0w F hν
  have heq := Submodule.eq_of_le_of_finrank_le (H0w_le F hw) (by omega)
  intro h hh
  have hmem : h ∈ H0sub T G t v ⊔ Submodule.span ℂ {w} := by
    rw [heq, LinearMap.mem_ker, mulVecLin_apply]; exact hh
  obtain ⟨h₀, hh₀, z, hz, rfl⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨h₀, mem_H0sub.1 hh₀, c, rfl⟩

/-- `ker L_t(y + w) = H₀ ⊕ ℂ w` gives rank `≥ 2k + 2` at `y + w` -/
theorem rank_of_ker_eq (F : PtFacts G T t v ρ) {w : Idx m₁ m₂ m₃ → ℂ} (hν : G.nu t v w ≠ 0)
    (hrk : (T.Lt t (G.y t v)).rank = twoK T)
    (hker : ∀ g, g ∈ LinearMap.ker (T.Lt t (G.y t v + w)).mulVecLin ↔
      ∃ h₀ ∈ G.H0 T t v, ∃ β : ℂ, g = h₀ + β • w) :
    twoK T + 2 ≤ (T.Lt t (G.y t v + w)).rank := by
  have hle : LinearMap.ker (T.Lt t (G.y t v + w)).mulVecLin ≤ H0sub T G t v ⊔ Submodule.span ℂ {w} := by
    intro g hg
    obtain ⟨h₀, hh, β, rfl⟩ := (hker g).1 hg
    exact Submodule.add_mem_sup (mem_H0sub.2 hh) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
  have e0 := Submodule.finrank_mono hle
  have e1 := finrank_ker_Lt (T := T) t (G.y t v)
  have e2 := finrank_ker_Lt (T := T) t (G.y t v + w)
  have e3 := finrank_H0w F hν
  omega

/-- the eigenform identity of `PtFacts.eigen_K` in matrix form -/
theorem eigen_mulVec (F : PtFacts G T t v ρ) {w h₀ k : Idx m₁ m₂ m₃ → ℂ} (h₀H : h₀ ∈ G.H0 T t v)
    (hk : k ∈ G.Kker T t v) (β : ℂ) :
    T.Lt t (h₀ + β • w) *ᵥ k = β • (T.Lt t (G.y t v + w) *ᵥ k) := by
  funext a
  have h := F.eigen_K (w := w) h₀H hk β (Pi.single a 1)
  rw [(alt3_tauExp T t).h23, (alt3_tauExp T t).h23 (G.y t v + w), tri_apply, tri_apply,
    single_one_dotProduct, single_one_dotProduct] at h
  show (contract (T.tauExp t) (h₀ + β • w) *ᵥ k) a = β * (contract (T.tauExp t) (G.y t v + w) *ᵥ k) a
  linear_combination -h

/-- the centre: `w = ε w'` with `ν w' = (1, 1, 1)` and the kernel at `y + w` exactly `H₀ ⊕ ℂ w` -/
theorem exists_center_w (F : PtFacts G T t v ρ)
    (hrep : ∀ h ∈ G.Kker T t v, ∃ A, G.Represents T t v ρ h A)
    (hsa : ∀ h ∈ G.Kker T t v, ∀ A, G.Represents T t v ρ h A →
      ∀ z p, G.ωth T t v ρ (A z) p = G.ωth T t v ρ z (A p)) :
    ∃ w ∈ G.Kker T t v, (∀ i, G.nu t v w i ≠ 0) ∧
      ∀ g, g ∈ LinearMap.ker (T.Lt t (G.y t v + w)).mulVecLin ↔
        ∃ h₀ ∈ G.H0 T t v, ∃ β : ℂ, g = h₀ + β • w := by
  obtain ⟨w', hw', hν'⟩ := F.onto (fun _ => 1)
  obtain ⟨A', hA'⟩ := hrep w' hw'
  have hAK : ∀ z ∈ LinearMap.ker (T.Lt t (G.y t v)).mulVecLin,
      A' z ∈ LinearMap.ker (T.Lt t (G.y t v)).mulVecLin := by
    intro z hz
    rw [mem_kerK] at hz ⊢
    rw [← F.rad]
    intro p
    rw [hsa w' hw' A' hA' z p]
    exact (F.rad z).2 hz (A' p)
  obtain ⟨ε, hε, hinj⟩ := exists_eps _ A' hAK
  have hw : ε • w' ∈ G.Kker T t v := mem_kerK.1 (Submodule.smul_mem _ ε (mem_kerK.2 hw'))
  have hν : G.nu t v (ε • w') = fun _ => ε := by
    rw [← nuL_apply, map_smul, nuL_apply, hν']
    funext i
    simp
  have hA : G.Represents T t v ρ (ε • w') (ε • A') := by
    intro z p
    show G.theta T t v ρ (G.y t v) (ε • A' z) p = G.theta T t v ρ (ε • w') z p
    have h := hA' z p
    change G.theta T t v ρ (G.y t v) (A' z) p = _ at h
    rw [theta_smul2, theta_smul1, h]
  have hν0 : G.nu t v (ε • w') ≠ 0 := by
    rw [hν]
    intro h0
    exact hε (congrFun h0 0)
  have hinv : ∀ z, z + (ε • A') z ∈ G.Kker T t v → z ∈ G.Kker T t v := by
    intro z hz
    rw [LinearMap.smul_apply] at hz
    exact mem_kerK.1 (hinj z (mem_kerK.2 hz))
  have hνi : ∀ i, G.nu t v (ε • w') i ≠ 0 := by
    intro i
    rw [hν]
    exact hε
  exact ⟨ε • w', hw, hνi, F.mem_ker_iff_block hw hν0 hA hinv⟩

/-- continuity of the entries of `L_t(y(t, v) + w)` -/
theorem continuousAt_Lt (hG : IsFocalChart T Rsp G) {t₁ : ℂ} {v₁ : Idx m₁ m₂ m₃ → ℂ}
    (hz : (t₁, v₁) ∈ box G) (w₁ : Idx m₁ m₂ m₃ → ℂ) (a b : Idx m₁ m₂ m₃) :
    ContinuousAt (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) =>
      T.Lt x.1 (G.y x.1 x.2.1 + x.2.2) a b) (t₁, v₁, w₁) := by
  have e : ∀ x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ), T.Lt x.1 (G.y x.1 x.2.1 + x.2.2) a b =
      tri (T.tauExp x.1) (G.y x.1 x.2.1 + x.2.2) (Pi.single a 1) (Pi.single b 1) := by
    intro x
    rw [tri_apply, single_one_dotProduct, mulVec_single_one]
    rfl
  rw [show (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => T.Lt x.1 (G.y x.1 x.2.1 + x.2.2) a b) =
    fun x => tri (T.tauExp x.1) (G.y x.1 x.2.1 + x.2.2) (Pi.single a 1) (Pi.single b 1) from funext e]
  have hy : ContinuousAt (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => G.y x.1 x.2.1)
      (t₁, v₁, w₁) :=
    ContinuousAt.comp (g := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.y z.1 z.2)
      (f := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => (x.1, x.2.1))
      (differentiableAt_y hG hz).continuousAt
      (continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd))
  exact continuousAt_tri T continuousAt_fst (hy.add (continuousAt_snd.comp continuousAt_snd))
    continuousAt_const continuousAt_const

/-! ### the seed facts -/

/-- **the facts of B3.5 on one bundle ball** -/
theorem seedFacts_of (hHol : HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3.Rsp G) (hsep : ChartSep G) : SeedFacts MM.T G := by
  obtain ⟨c, hc, hgen⟩ := normalMaps_generic hHol hU hstrip MM S3.Rsp G hG hsep
  have hv₀ : G.v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := hG.1
  obtain ⟨x, hxU, hx⟩ : ∃ x, ‖projE' x - G.v₀‖ < G.ρ ∧ MvPolynomial.eval x c ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hc
    refine eq_zero_of_eval_zero_open c
      (U := {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < G.ρ}) ?_ ⟨G.v₀, ?_⟩ fun x hx => hno x hx
    · exact isOpen_lt ((differentiable_projE'.continuous).sub continuous_const).norm continuous_const
    · show ‖projE' G.v₀ - G.v₀‖ < G.ρ
      rw [projE'_of_mem hv₀, sub_self, norm_zero]
      exact hG.2.2.1
  obtain ⟨δ, hδ, hsub, ρ, -, -, hpt⟩ := hgen x hx hxU
  set v₁ : Idx m₁ m₂ m₃ → ℂ := projE' x with hv₁
  have hF : ∀ t v, (G.sub v₁ δ).Pt t v → PtFacts G MM.T t v (ρ t v) ∧
      (∀ h ∈ G.Kker MM.T t v, ∃ A, G.Represents MM.T t v (ρ t v) h A) ∧
      (∀ h ∈ G.Kker MM.T t v, ∀ A, G.Represents MM.T t v (ρ t v) h A →
        ∀ z p, G.ωth MM.T t v (ρ t v) (A z) p = G.ωth MM.T t v (ρ t v) z (A p)) := by
    intro t v h
    obtain ⟨h1, h2, h3, -, h5, h6, h7, h8⟩ := hpt t v h
    exact ⟨⟨norm_pos_iff.1 h.1, h1, h2, h3, h5, h6⟩, h7, h8⟩
  set t₁ : ℂ := ((δ / 2 : ℝ) : ℂ) with ht₁
  have hnt₁ : ‖t₁‖ = δ / 2 := by
    rw [ht₁, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpt₁ : (G.sub v₁ δ).Pt t₁ v₁ := by
    refine ⟨by rw [hnt₁]; positivity, ?_, projE'_mem x, ?_⟩
    · show ‖t₁‖ < δ
      rw [hnt₁]; linarith
    · show ‖v₁ - v₁‖ < δ
      rw [sub_self, norm_zero]; exact hδ
  obtain ⟨F₁, hrep, hsa⟩ := hF t₁ v₁ hpt₁
  obtain ⟨w₁, hw₁, hν₁, hker₁⟩ := exists_center_w F₁ hrep hsa
  have hGpt₁ := hsub t₁ v₁ hpt₁
  have hrk₁ := rank_of_ker_eq F₁ (fun h0 => hν₁ 0 (by rw [h0]; rfl)) (pt_rank hG hGpt₁) hker₁
  have hev := eventually_le_rank
    (M := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => MM.T.Lt x.1 (G.y x.1 x.2.1 + x.2.2))
    (x₀ := (t₁, v₁, w₁)) (fun a b => continuousAt_Lt hG (pt_mem_box G hGpt₁) w₁ a b) hrk₁
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨t₁, v₁, w₁, min r (δ / 2), lt_min hr (by positivity), hGpt₁, hw₁, hν₁, ?_⟩
  rintro t v w ⟨ht, hv, hw, hP, hwK, hν⟩
  have hsubpt : (G.sub v₁ δ).Pt t v := by
    refine ⟨hP.1, ?_, hP.2.2.1, ?_⟩
    · show ‖t‖ < δ
      have h1 : ‖t‖ ≤ ‖t - t₁‖ + ‖t₁‖ := by
        have := norm_add_le (t - t₁) t₁
        rwa [sub_add_cancel] at this
      have h2 := min_le_right r (δ / 2)
      linarith
    · show ‖v - v₁‖ < δ
      have h2 := min_le_right r (δ / 2)
      linarith
  obtain ⟨F, -, -⟩ := hF t v hsubpt
  have hge : twoK MM.T + 2 ≤ (MM.T.Lt t (G.y t v + w)).rank := by
    refine hball (y := (t, v, w)) ?_
    have h2 := min_le_left r (δ / 2)
    rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
  exact ⟨ker_sub_of_rank F hwK (fun h0 => hν 0 (by rw [h0]; rfl)) (pt_rank hG hP) hge,
    fun h₀ hh₀ β k hk => eigen_mulVec F hh₀ hk β⟩

end S3.GPt

#print axioms S3.GPt.seedFacts_of
