import P.S45.PtCTrans

/-!
# S45/PtCFinal — `ChartBlocks` from a chart cover, and `HC` of `chartInputs_of_spec`

`finrank_ker_block`: `dim ker L_t(y + k) = dim H₀ + 1`. `exists_delta`: along `k_ε = w + εg'` the hypotheses of the
block computation hold for small `ε`. `chartBlocks_of_cover`: `ChartBlocks` from a chart cover with `w ∈ K`, the facts
of `prop:w2-tri` and B4.2 at the base points, and `I + A_w` injective modulo `K`. `HC_of_cover`: hypothesis `HC` of
`chartInputs_of_spec` from the chart cover and (J⁺).
-/

open Matrix Module Filter Topology

set_option linter.deprecated false

noncomputable section

namespace Circle

namespace S45

open S3

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
  {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

/-- `H₀` as a submodule -/
def H0sub (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) :
    Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) := Ksub G T t v ⊓ LinearMap.ker (S45.nuL G t v)

theorem mem_H0sub {h : Idx m₁ m₂ m₃ → ℂ} : h ∈ H0sub G T t v ↔ h ∈ G.H0 T t v := by
  rw [H0sub, Submodule.mem_inf, LinearMap.mem_ker]; rfl

/-- `dim ker L_t(y + k) = dim H₀ + 1` -/
theorem finrank_ker_block (F : PtFacts G T t v ρ) {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v)
    (hνk : G.nu t v k ≠ 0) {Ak : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hAk : G.Represents T t v ρ k Ak)
    (hinv : ∀ z, z + Ak z ∈ G.Kker T t v → z ∈ G.Kker T t v) :
    finrank ℂ (LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin) = finrank ℂ (H0sub G T t v) + 1 := by
  let φ : (H0sub G T t v × ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) :=
    (H0sub G T t v).subtype.coprod (LinearMap.toSpanSingleton ℂ _ k)
  have hφ : ∀ x : H0sub G T t v × ℂ, φ x = (x.1 : Idx m₁ m₂ m₃ → ℂ) + x.2 • k := fun x => by
    simp [φ, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply]
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨h, hh⟩, β⟩ hx
    rw [hφ] at hx
    simp only at hx
    have h1 := congrArg (S45.nuL G t v) hx
    rw [map_add, map_smul, map_zero, (LinearMap.mem_ker.1 hh.2), zero_add, S45.nuL_apply] at h1
    have hβ : β = 0 := (smul_eq_zero.1 h1).resolve_right hνk
    rw [hβ, zero_smul, add_zero] at hx
    exact Prod.ext (Subtype.ext hx) hβ
  have hrange : LinearMap.range φ = LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin := by
    ext g
    rw [F.mem_ker_iff_block hk hνk hAk hinv g, LinearMap.mem_range]
    constructor
    · rintro ⟨⟨⟨h, hh⟩, β⟩, rfl⟩
      exact ⟨h, mem_H0sub.1 hh, β, hφ _⟩
    · rintro ⟨h₀, h₀H, β, rfl⟩
      exact ⟨(⟨h₀, mem_H0sub.2 h₀H⟩, β), hφ _⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self]

/-- `ker L_t(y + k)` is a proper subspace of `K` -/
theorem finrank_ker_block_lt (F : PtFacts G T t v ρ) {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v)
    (hνk : G.nu t v k ≠ 0) {Ak : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hAk : G.Represents T t v ρ k Ak)
    (hinv : ∀ z, z + Ak z ∈ G.Kker T t v → z ∈ G.Kker T t v) :
    finrank ℂ (LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin) < finrank ℂ (Ksub G T t v) := by
  have hle : LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin ≤ Ksub G T t v := by
    intro g hg
    obtain ⟨h₀', h₀'H, β', rfl⟩ := (F.mem_ker_iff_block hk hνk hAk hinv g).1 hg
    exact (Ksub G T t v).add_mem h₀'H.1 ((Ksub G T t v).smul_mem _ hk)
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun heq => ?_)
  obtain ⟨j, hj⟩ : ∃ j, G.nu t v k j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hνk (funext hcon)
  obtain ⟨j', hj'⟩ := exists_ne j
  obtain ⟨k₂, hk₂, hν₂⟩ := F.onto (Pi.single j' 1)
  have hk₂' : k₂ ∈ LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin := by rw [heq]; exact hk₂
  obtain ⟨h₀, h₀H, β, rfl⟩ := (F.mem_ker_iff_block hk hνk hAk hinv k₂).1 hk₂'
  have h1 : S45.nuL G t v (h₀ + β • k) = Pi.single j' 1 := hν₂
  rw [map_add, map_smul, S45.nuL_apply, S45.nuL_apply, show G.nu t v h₀ = 0 from h₀H.2, zero_add] at h1
  have e1 := congrFun h1 j
  have e2 := congrFun h1 j'
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, if_neg hj'.symm, if_true] at e1 e2
  have hβ : β = 0 := (mul_eq_zero.1 e1).resolve_right hj
  rw [hβ, zero_mul] at e2
  exact zero_ne_one e2

/-- a sum of representing operators -/
theorem rep_add_smul {w g' : Idx m₁ m₂ m₃ → ℂ}
    {Aw Ag : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hw : G.Represents T t v ρ w Aw)
    (hg : G.Represents T t v ρ g' Ag) (ε : ℂ) : G.Represents T t v ρ (w + ε • g') (Aw + ε • Ag) := by
  intro z p
  show ωL G T t v ρ ((Aw + ε • Ag) z) p = _
  have e1 : ωL G T t v ρ (Aw z) p = G.theta T t v ρ w z p := hw z p
  have e2 : ωL G T t v ρ (Ag z) p = G.theta T t v ρ g' z p := hg z p
  rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, e1, e2, S3.theta_add1, S3.theta_smul1]

set_option maxHeartbeats 1000000 in
/-- the hypotheses of the block computation hold along `k_ε = w + εg'` for small `ε` -/
theorem exists_delta (CF : ChartTriFacts G T t v ρ vs A) {w g' : Idx m₁ m₂ m₃ → ℂ}
    (hwK : w ∈ G.Kker T t v) (hgK : g' ∈ G.Kker T t v) (hνw : G.nu t v w 0 ≠ 0)
    {Aw Ag : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hw : G.Represents T t v ρ w Aw)
    (hg : G.Represents T t v ρ g' Ag) (hinv : ∀ z, z + Aw z ∈ G.Kker T t v → z ∈ G.Kker T t v) :
    ∃ δ > 0, ∀ ε : ℂ, ‖ε‖ < δ → G.nu t v (w + ε • g') ≠ 0 ∧
      ∀ z, z + (Aw + ε • Ag) z ∈ G.Kker T t v → z ∈ G.Kker T t v := by
  set aw := CF.opq hwK hw with haw
  set ag := CF.opq hgK hg with hag
  let b := Module.finBasis ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v)
  set f : ℂ → ℂ := fun ε => LinearMap.det (1 + aw + ε • ag) with hf
  have hfm : f = fun ε => (LinearMap.toMatrix b b (1 + aw) + ε • LinearMap.toMatrix b b ag).det := by
    funext ε
    rw [hf]
    simp only
    rw [← LinearMap.det_toMatrix b, map_add, map_smul]
  have hcont : Continuous f := by
    rw [hfm]
    exact Continuous.matrix_det (continuous_const.add (continuous_id.smul continuous_const))
  have hf0 : f 0 ≠ 0 := by
    rw [hf]; simp only [zero_smul, add_zero]
    intro h0
    obtain ⟨m, hm, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0)
    induction m using Submodule.Quotient.induction_on with
    | H z =>
      have h1 : (Submodule.Quotient.mk (z + Aw z) : (Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) = 0 := by
        rw [Submodule.Quotient.mk_add]; exact LinearMap.mem_ker.1 hm
      exact hne ((Submodule.Quotient.mk_eq_zero _).2 (hinv z ((Submodule.Quotient.mk_eq_zero _).1 h1)))
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.eventually_nhds_iff.1 (hcont.continuousAt.eventually_ne hf0)
  set δ₁ : ℝ := ‖G.nu t v w 0‖ / (‖G.nu t v g' 0‖ + 1) with hδ₁
  have hδ₁pos : 0 < δ₁ := div_pos (norm_pos_iff.2 hνw) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁pos hδ₂, fun ε hε => ⟨fun h0 => ?_, fun z hz => ?_⟩⟩
  · have h1 : S45.nuL G t v (w + ε • g') 0 = 0 := by rw [S45.nuL_apply, h0]; rfl
    rw [map_add, map_smul, S45.nuL_apply, S45.nuL_apply] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ‖G.nu t v w 0‖ = ‖ε‖ * ‖G.nu t v g' 0‖ := by
      rw [← norm_mul, show G.nu t v w 0 = -(ε * G.nu t v g' 0) by linear_combination h1, norm_neg]
    have h3 : ‖ε‖ < δ₁ := lt_of_lt_of_le hε (min_le_left _ _)
    have h4 : ‖ε‖ * (‖G.nu t v g' 0‖ + 1) < ‖G.nu t v w 0‖ := (lt_div_iff₀ (by positivity)).1 h3
    nlinarith [norm_nonneg ε, norm_nonneg (G.nu t v g' 0)]
  · have hne : f ε ≠ 0 := hδ₂' (by
      rw [dist_zero_right]; exact lt_of_lt_of_le hε (min_le_right _ _))
    have hker : LinearMap.ker (1 + aw + ε • ag) = ⊥ := by
      by_contra hcon
      exact hne (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hcon)
    have h1 : (1 + aw + ε • ag) (Submodule.Quotient.mk z) = 0 := by
      show Submodule.Quotient.mk z + aw (Submodule.Quotient.mk z) + ε • ag (Submodule.Quotient.mk z) = 0
      rw [haw, hag, CF.opq_mk, CF.opq_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
        ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
      have : z + Aw z + ε • Ag z = z + (Aw + ε • Ag) z := by
        simp [add_assoc]
      rw [this]; exact hz
    have h2 : (Submodule.Quotient.mk z : (Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) ∈
        LinearMap.ker (1 + aw + ε • ag) := LinearMap.mem_ker.2 h1
    rw [hker, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at h2
    exact h2

set_option maxHeartbeats 1600000 in
/-- **`ChartBlocks` from a chart cover** with `w ∈ K`, the facts of `prop:w2-tri` and B4.2 at the base points,
and `I + A_w` injective modulo `K` -/
theorem chartBlocks_of_cover {e : Fin 3 → Idx m₁ m₂ m₃} {V : Set (ZX m₁ m₂ m₃ → ℂ)}
    {K0 : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)} (C : ChartCover G T e V K0)
    (hwK : ∀ p ∈ V, C.ww p ∈ G.Kker T (C.tt p) (C.vv p))
    (hTri : ∀ p ∈ V, ∃ (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)),
      ChartTriFacts G T (C.tt p) (C.vv p) (C.rho (C.tt p) (C.vv p)) vs A ∧
      TriNilpAt G T (C.tt p) (C.vv p) (C.rho (C.tt p) (C.vv p)))
    (hinv : ∀ p ∈ V, ∀ Aw : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ),
      G.Represents T (C.tt p) (C.vv p) (C.rho (C.tt p) (C.vv p)) (C.ww p) Aw →
      ∀ z, z + Aw z ∈ G.Kker T (C.tt p) (C.vv p) → z ∈ G.Kker T (C.tt p) (C.vv p)) :
    ChartBlocks T V K0 := by
  intro p hp g hg
  have F := C.facts p hp
  obtain ⟨vs, A, CF, hT⟩ := hTri p hp
  have : LieRing.IsNilpotent (lieGen (triOps G T (C.tt p) (C.vv p) (C.rho (C.tt p) (C.vv p)))) := hT
  have hK' : K0 p = (Ksub G T (C.tt p) (C.vv p)).map
      (sclE T (C.tt p) : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) := C.hK p hp
  rw [hK'] at hg ⊢
  obtain ⟨g', hg', rfl⟩ := hg
  have hw := hwK p hp
  obtain ⟨Aw, hAw⟩ := CF.hrep _ hw
  obtain ⟨Ag, hAg⟩ := CF.hrep g' hg'
  have hi := hinv p hp Aw hAw
  obtain ⟨δ, hδ, hδ'⟩ := exists_delta CF hw hg' (C.hν p hp 0) hAw hAg hi
  have hνw : G.nu (C.tt p) (C.vv p) (C.ww p) ≠ 0 := fun h => C.hν p hp 0 (by rw [h]; rfl)
  refine ⟨δ, hδ, LieModule.Weight ℂ (lieGen (triOps G T (C.tt p) (C.vv p) (C.rho (C.tt p) (C.vv p))))
      ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T (C.tt p) (C.vv p)), Fintype.ofFinite _,
    fun χ => ((LieModule.genWeightSpace ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T (C.tt p) (C.vv p)) χ :
      Submodule ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T (C.tt p) (C.vv p))).comap (Ksub G T (C.tt p) (C.vv p)).mkQ).map
        (sclE T (C.tt p) : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
    finrank ℂ (H0sub G T (C.tt p) (C.vv p)) + 1, ?_, fun ε hε => ?_⟩
  · rw [LinearEquiv.finrank_map_eq, ← finrank_ker_block F hw hνw hAw hi]
    exact finrank_ker_block_lt F hw hνw hAw hi
  · obtain ⟨hνε, hinvε⟩ := hδ' ε hε
    have hkε : C.ww p + ε • g' ∈ G.Kker T (C.tt p) (C.vv p) :=
      (Ksub G T (C.tt p) (C.vv p)).add_mem hw ((Ksub G T (C.tt p) (C.vv p)).smul_mem ε hg')
    have hAε := rep_add_smul hAw hAg ε
    have hqn : (p + ε • xdir ((sclE T (C.tt p) : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) g')) none =
        Complex.exp (C.tt p) := by
      show p none + ε * 0 = _
      rw [mul_zero, add_zero, C.hz p hp]
    have hqx : (fun a => (p + ε • xdir ((sclE T (C.tt p) : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) g'))
        (some a)) = scl T (C.tt p) (G.y (C.tt p) (C.vv p) + (C.ww p + ε • g')) := by
      funext a
      show p (some a) + ε * (scl T (C.tt p) g') a = _
      rw [← add_assoc, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← congrFun (C.hx p hp) a]
    rw [hqn, hqx]
    refine ⟨?_, scaled_blockData F CF hkε hνε hAε hinvε⟩
    rw [ptKer_sclE, LinearEquiv.finrank_map_eq, finrank_ker_block F hkε hνε hAε hinvε]

/-- **hypothesis `HC` of `chartInputs_of_spec`** from a chart cover of the open set of the specialization, the
facts of `prop:w2-tri` and B4.2 at the base points, and (J⁺) -/
theorem HC_of_cover {e : Fin 3 → Idx m₁ m₂ m₃} {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) {n : ℕ}
    (rt : Fin n → ℕ) (b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb : ∀ t j a, b t j a ∈ specAlg f)
    (hfn : ∀ t j a, DifferentiableOn ℂ (Sp.fn (b t j a) (hb t j a)) Sp.V) (s₀ : Fin n)
    (J : PtJointData T Sp.V fun t => Sp.KptF (b t) (hb t))
    (C : ChartCover G T e Sp.V (Sp.KptF (b s₀) (hb s₀)))
    (hwK : ∀ p ∈ Sp.V, C.ww p ∈ G.Kker T (C.tt p) (C.vv p))
    (hTri : ∀ p ∈ Sp.V, ∃ (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)),
      ChartTriFacts G T (C.tt p) (C.vv p) (C.rho (C.tt p) (C.vv p)) vs A ∧
      TriNilpAt G T (C.tt p) (C.vv p) (C.rho (C.tt p) (C.vv p)))
    (hinv : ∀ p ∈ Sp.V, ∀ Aw : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ),
      G.Represents T (C.tt p) (C.vv p) (C.rho (C.tt p) (C.vv p)) (C.ww p) Aw →
      ∀ z, z + Aw z ∈ G.Kker T (C.tt p) (C.vv p) → z ∈ G.Kker T (C.tt p) (C.vv p)) :
    ∀ t, PtConst Sp.V (Sp.KptF (b s₀) (hb s₀)) (Sp.KptF (b t) (hb t)) :=
  HC_of_chartBlocks Sp rt b hb hfn s₀ J (chartBlocks_of_cover C hwK hTri hinv)

end S45

end Circle
