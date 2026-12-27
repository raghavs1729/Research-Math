import P.S45.Pt2Graph

/-!
# S45/Pt2Cover — from the chart on an open set to `ChartCover`; the pointwise half of `hK`

* `ChartOpen.toCover`: a `ChartOpen` whose pointwise property gives `PtFacts`, a subset `V ⊆ U` and the
  identification `hK` of `Kp` give `ChartCover G T e V Kp` (so `HN_of_cover` applies).
* `PtFacts.repr_y_mem`, `PtFacts.mem_K_of_pow` (**the pointwise half of `hK`, inclusion `⊆`**): if `B` represents
  `y` at `x = y + w` (`τ(y + w, B z, q) = τ(y, z, q)`), then `B z ∈ K ⟹ z ∈ K`; hence `B^n κ ∈ K ⟹ κ ∈ K`: the
  generalized eigenspace of the operator of `y ∈ H_x` for the value `ℓ(y) = 0` of the distinguished eigenform is
  contained in `K_y` (only `τ(K, K, T) = 0` and `D = T + K` are used). `PtFacts.repr_y_ker`: `B(K) ⊆ ker L_t(x)`.
* `Spec.branchVal`: the values of the eigenform coefficients under a specialization are `BranchVal`.
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}

namespace PtFacts

variable (F : PtFacts G T t v ρ)
include F

/-- `D = T + K` -/
theorem exists_T_add_K (q : Idx m₁ m₂ m₃ → ℂ) : ∃ z ∈ G.Ttan t v, ∃ k ∈ G.Kker T t v, q = z + k := by
  obtain ⟨k, hk, hν⟩ := F.onto (G.nu t v q)
  refine ⟨q - k, ?_, k, hk, by abel⟩
  show G.nu t v (q - k) = 0
  rw [← S3.nuL_apply, map_sub, S3.nuL_apply, S3.nuL_apply, hν, sub_self]

theorem add_mem_K {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ G.Kker T t v) : G.y t v + w ∈ G.Kker T t v := by
  show T.Lt t (G.y t v) *ᵥ (G.y t v + w) = 0
  rw [Matrix.mulVec_add, show T.Lt t (G.y t v) *ᵥ G.y t v = 0 from F.yK, show T.Lt t (G.y t v) *ᵥ w = 0 from hw,
    add_zero]

/-- the operator of `y` at `x = y + w` is injective modulo `K` -/
theorem repr_y_mem {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ G.Kker T t v)
    {B : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)}
    (hB : ∀ z q, tri (T.tauExp t) (G.y t v + w) (B z) q = tri (T.tauExp t) (G.y t v) z q)
    {z : Idx m₁ m₂ m₃ → ℂ} (hz : B z ∈ G.Kker T t v) : z ∈ G.Kker T t v := by
  rw [S3.mem_Kker_iff]
  refine LinearMap.ext fun q => ?_
  obtain ⟨z', hz', k, hk, rfl⟩ := F.exists_T_add_K q
  rw [map_add, LinearMap.zero_apply]
  have h1 : tri (T.tauExp t) (G.y t v) z z' = 0 := by
    rw [← hB]; exact F.block_KT (F.add_mem_K hw) hz hz'
  have h2 : tri (T.tauExp t) (G.y t v) z k = 0 := by
    rw [(S3.alt3_tauExp T t).h23, (S3.mem_Kker_iff G T t v k).1 hk, LinearMap.zero_apply, neg_zero]
  rw [h1, h2, add_zero]

omit F in
/-- the operator of `y` at `x = y + w` maps `K` into `ker L_t(x)` -/
theorem repr_y_ker {w : Idx m₁ m₂ m₃ → ℂ}
    {B : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)}
    (hB : ∀ z q, tri (T.tauExp t) (G.y t v + w) (B z) q = tri (T.tauExp t) (G.y t v) z q)
    {z : Idx m₁ m₂ m₃ → ℂ} (hz : z ∈ G.Kker T t v) : tri (T.tauExp t) (G.y t v + w) (B z) = 0 := by
  refine LinearMap.ext fun q => ?_
  rw [hB, (S3.mem_Kker_iff G T t v z).1 hz]

/-- **the generalized eigenspace of the operator of `y` at `x = y + w` for the value `0` lies in `K_y`** -/
theorem mem_K_of_pow {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ G.Kker T t v)
    {B : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)}
    (hB : ∀ z q, tri (T.tauExp t) (G.y t v + w) (B z) q = tri (T.tauExp t) (G.y t v) z q) :
    ∀ (n : ℕ) (κ : Idx m₁ m₂ m₃ → ℂ), (B ^ n) κ ∈ G.Kker T t v → κ ∈ G.Kker T t v
  | 0, κ, h => by simpa using h
  | n + 1, κ, h => by
    rw [pow_succ, mul_apply_eq_comp] at h
    exact F.repr_y_mem hw hB (mem_K_of_pow hw hB n (B κ) h)

/-- **pointwise inclusion `⊆` of `hK`**: let `A j` represent `h j` at `x = y + w`, let `y = Σ c_j h_j` and let the
values `ℓ j` satisfy `Σ c_j ℓ_j = 0` (the distinguished eigenform vanishes at `y`). A vector `κ` with
`(Σ c_j A_j − Σ c_j ℓ_j)^n κ ∈ ker L_t(x)`, where `ker L_t(x) ⊆ K_y`, lies in `K_y`. -/
theorem mem_K_of_joint {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ G.Kker T t v)
    (hker : ∀ h, T.Lt t (G.y t v + w) *ᵥ h = 0 → h ∈ G.Kker T t v)
    {ι : Type*} [Fintype ι] (h : ι → Idx m₁ m₂ m₃ → ℂ)
    (A : ι → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))
    (hA : ∀ j z q, tri (T.tauExp t) (G.y t v + w) (A j z) q = tri (T.tauExp t) (h j) z q)
    (c ℓ : ι → ℂ) (hy : G.y t v = ∑ j, c j • h j) (hℓ : ∑ j, c j * ℓ j = 0) (n : ℕ)
    {κ : Idx m₁ m₂ m₃ → ℂ}
    (hκ : T.Lt t (G.y t v + w) *ᵥ ((((∑ j, c j • A j) - (∑ j, c j * ℓ j) • LinearMap.id :
      Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) ^ n) κ) = 0) :
    κ ∈ G.Kker T t v := by
  rw [hℓ, zero_smul, sub_zero] at hκ
  refine F.mem_K_of_pow hw (B := ∑ j, c j • A j) (fun z q => ?_) n κ (hker _ hκ)
  have e : tri (T.tauExp t) (G.y t v) = ∑ j, c j • tri (T.tauExp t) (h j) := by
    conv_lhs => rw [hy]
    simp only [map_sum, map_smul]
  rw [e]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hA]

end PtFacts

/-- **`ChartCover` from the chart on an open set and the identification of `Kp`** -/
def ChartOpen.toCover {e : Fin 3 → Idx m₁ m₂ m₃} {ED : EigenData T} {Δ : Set (Fin ED.n)}
    {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (C : ChartOpen T G e ED Δ Φ)
    (hΦ : ∀ t v, Φ t v → ∃ ρ, PtFacts G T t v ρ) {V : Set (ZX m₁ m₂ m₃ → ℂ)} (hV : V ⊆ C.U)
    {Kp : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hK : ∀ p ∈ V, Kp p = (LinearMap.ker (T.Lt (C.tt p) (G.y (C.tt p) (C.vv p))).mulVecLin).map (scl T (C.tt p))) :
    ChartCover G T e V Kp where
  tt := C.tt
  vv := C.vv
  ww := C.ww
  rho := fun t v => by classical exact if h : ∃ ρ, PtFacts G T t v ρ then h.choose else 0
  facts p hp := by
    have h := hΦ _ _ (C.hΦ p (hV hp))
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact h.choose_spec
  hz p hp := C.hz p (hV hp)
  hx p hp := C.hx p (hV hp)
  hν p hp := C.hν p (hV hp)
  hc p hp := C.hc p (hV hp)
  hK := hK

/-- **the values of the eigenform coefficients under a specialization are branch values** -/
theorem Spec.branchVal {ED : EigenData T} {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f)
    (hlam : ∀ s a, ED.lam s (fun b => if a = b then 1 else 0) ∈ specAlg f) {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ Sp.V) :
    G16.BranchVal ED p (fun s a => Sp.val hp _ (hlam s a)) := by
  intro P hP
  set g' : ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃) → specAlg f :=
    Sum.elim (fun o => ⟨gco o, gco_mem f o⟩) (fun sa => ⟨_, hlam sa.1 sa.2⟩) with hg'
  have h1 : (specAlg f).val.comp (MvPolynomial.aeval g') = MvPolynomial.aeval (G16.eigVals ED) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rcases i with o | sa <;> simp [hg', G16.eigVals]
  have h2 : MvPolynomial.aeval g' P = 0 := by
    apply Subtype.ext
    have := congrArg (fun φ : MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃)) ℂ →ₐ[ℂ] Kbar m₁ m₂ m₃ => φ P) h1
    simp only [AlgHom.comp_apply, Subalgebra.coe_val] at this
    rw [this, hP]; rfl
  have h3 : (Sp.hom hp).comp (MvPolynomial.aeval g') =
      MvPolynomial.aeval (Sum.elim p (fun sa => Sp.val hp _ (hlam sa.1 sa.2))) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rcases i with o | sa
    · simp only [AlgHom.comp_apply, aeval_X, hg', Sum.elim_inl]
      exact Sp.val_gco hp o _
    · simp only [AlgHom.comp_apply, aeval_X, hg', Sum.elim_inr]
      rfl
  have h4 := congrArg (fun φ : MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃)) ℂ →ₐ[ℂ] ℂ => φ P) h3
  simp only [AlgHom.comp_apply, h2, map_zero] at h4
  rw [← MvPolynomial.aeval_eq_eval]
  exact h4.symm

end S45

end Circle
