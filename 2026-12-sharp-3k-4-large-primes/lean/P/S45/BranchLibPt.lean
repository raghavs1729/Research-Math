import P.S45.Pt2Graph

/-!
# S45/BranchLibPt — `PtSplit` and `PtEigenCont` at the points of a `ChartOpen`

* `contract_scl_iff`: `ι_{e^{tb} a} τ_{e^t} (e^{tb} h) = 0 ⟺ L_t(a) h = 0` (from `tau3_scl`; no alternation needed:
  `c ⬝ (ι_x τ k) = τ(x, c, k)`).
* `BranchLib.M17.PtSplit`, `BranchLib.M17.PtEigenCont`: verbatim copies of `S3.M17.PtSplit`
  (`P/S3/Mult17Cover.lean`) and `S3.M17.PtEigenCont` (`P/S3/Mult17GGlue.lean`).
* `ptSplit_chart`: for `C : ChartOpen T G e ED Δ Φ` with `Φ t v → y(t, v) ∈ H₀(t, v)` (`PtFacts.yH`), `PtSplit`
  holds on `U' = {p : (p.1, p.2) ∈ C.U}` with `y p = e^{tb} y(t, v)`, `w p = e^{tb} w`,
  `H₀ p = e^{tb} (ker L_t(y) ⊓ ker ν)` at `(t, v) = (tt, vv)(p)`.
* `ptEigenCont_chart`: `PtEigenCont` on `U'` with `Lv p = ν_i(t, v) ∘ e^{-tb}` (needs `IsFocalChart`).
* both restrict to every subset (`PtSplit.mono`, `PtEigenCont.mono`), e.g. to `O ∩ U'` for an open `O`.
-/

open Matrix Topology

noncomputable section

namespace Circle

namespace S45

namespace BranchLib

variable {m₁ m₂ m₃ : ℕ}

namespace M17

/-- **(ii)(a)**, verbatim copy of `S3.M17.PtSplit` -/
def PtSplit (T : Trio m₁ m₂ m₃) (U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)))
    (H₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))
    (y w : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ p ∈ U, p.2 = y p + w p ∧ y p ∈ H₀ p ∧ w p ∉ H₀ p ∧
    H₀ p ⊔ Submodule.span ℂ {w p} = LinearMap.ker (Matrix.mulVecLin (contract (T.tauZ p.1) p.2))

/-- verbatim copy of `S3.M17.PtEigenCont` -/
def PtEigenCont (U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)))
    (H₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))
    (w Lv : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ContinuousOn w U ∧ ContinuousOn Lv U ∧
    ∀ p ∈ U, (∑ a, Lv p a * w p a ≠ 0) ∧ ∀ q ∈ H₀ p, ∑ a, Lv p a * q a = 0

theorem PtSplit.mono {T : Trio m₁ m₂ m₃} {U U' : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))}
    {H₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)}
    {y w : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ} (h : PtSplit T U H₀ y w) (hU : U' ⊆ U) :
    PtSplit T U' H₀ y w := fun p hp => h p (hU hp)

theorem PtEigenCont.mono {U U' : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))}
    {H₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)}
    {w Lv : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ} (h : PtEigenCont U H₀ w Lv) (hU : U' ⊆ U) :
    PtEigenCont U' H₀ w Lv :=
  ⟨h.1.mono hU, h.2.1.mono hU, fun p hp => h.2.2 p (hU hp)⟩

end M17

/-! ### The translation lemma -/

theorem dot_contract (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (x c k : Idx m₁ m₂ m₃ → ℂ) :
    c ⬝ᵥ (contract τ x *ᵥ k) = ∑ u, ∑ v, ∑ w, x u * c v * k w * τ u v w := by
  simp only [dotProduct, mulVec, contract, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => by ring

theorem mulVec_eq_zero_iff_dot (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (k : Idx m₁ m₂ m₃ → ℂ) :
    M *ᵥ k = 0 ↔ ∀ c, c ⬝ᵥ (M *ᵥ k) = 0 := by
  classical
  refine ⟨fun h c => by rw [h, dotProduct_zero], fun h => funext fun a => ?_⟩
  have := h (Pi.single a 1)
  rwa [single_one_dotProduct] at this

theorem dot_scl (T : Trio m₁ m₂ m₃) (t : ℂ) (a h c : Idx m₁ m₂ m₃ → ℂ) :
    scl T t c ⬝ᵥ (contract (T.tauZ (Complex.exp t)) (scl T t a) *ᵥ scl T t h) = c ⬝ᵥ (T.Lt t a *ᵥ h) := by
  rw [dot_contract, Trio.Lt, dot_contract]
  have := tau3_scl T t a c h
  rw [tau3, tauPt] at this
  exact this.symm

/-- **`ι_{e^{tb} a} τ_{e^t} (e^{tb} h) = 0 ⟺ L_t(a) h = 0`** -/
theorem contract_scl_iff (T : Trio m₁ m₂ m₃) (t : ℂ) (a h : Idx m₁ m₂ m₃ → ℂ) :
    contract (T.tauZ (Complex.exp t)) (scl T t a) *ᵥ scl T t h = 0 ↔ T.Lt t a *ᵥ h = 0 := by
  rw [mulVec_eq_zero_iff_dot, mulVec_eq_zero_iff_dot]
  constructor
  · intro H c; rw [← dot_scl]; exact H _
  · intro H c
    rw [← scl_scl_neg T t c, dot_scl]; exact H _

/-! ### The chart data at points `p = (z, x)` -/

/-- the point of `ℂ^{ZX}` of `p = (z, x)` -/
def ptOf (p : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : ZX m₁ m₂ m₃ → ℂ := fun o => Option.elim o p.1 p.2

theorem continuous_ptOf : Continuous (ptOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := by
  refine continuous_pi fun o => ?_
  rcases o with _ | a
  · exact continuous_fst
  · exact (continuous_apply a).comp continuous_snd

variable {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} {e : Fin 3 → Idx m₁ m₂ m₃} {ED : EigenData T}
  {Δ : Set (Fin ED.n)} {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop}

/-- the open set of points `p = (z, x)` -/
def _root_.Circle.S45.ChartOpen.U' (C : ChartOpen T G e ED Δ Φ) : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)) := ptOf ⁻¹' C.U

theorem _root_.Circle.S45.ChartOpen.isOpen_U' (C : ChartOpen T G e ED Δ Φ) : IsOpen C.U' := C.isOpen.preimage continuous_ptOf

theorem _root_.Circle.S45.ChartOpen.nonempty_U' (C : ChartOpen T G e ED Δ Φ) : C.U'.Nonempty := by
  obtain ⟨q, hq⟩ := C.nonempty
  refine ⟨(q none, fun a => q (some a)), ?_⟩
  show ptOf _ ∈ C.U
  convert hq using 1
  funext o; rcases o with _ | a <;> rfl

/-- `y(p) = e^{tb} y(t, v)` -/
def _root_.Circle.S45.ChartOpen.ySp (C : ChartOpen T G e ED Δ Φ) (p : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : Idx m₁ m₂ m₃ → ℂ :=
  scl T (C.tt (ptOf p)) (G.y (C.tt (ptOf p)) (C.vv (ptOf p)))

/-- `w(p) = e^{tb} w` -/
def _root_.Circle.S45.ChartOpen.wSp (C : ChartOpen T G e ED Δ Φ) (p : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : Idx m₁ m₂ m₃ → ℂ :=
  scl T (C.tt (ptOf p)) (C.ww (ptOf p))

/-- `H₀(p) = e^{tb} (ker L_t(y) ⊓ ker ν)` -/
def _root_.Circle.S45.ChartOpen.H0Sp (C : ChartOpen T G e ED Δ Φ) (p : ℂ × (Idx m₁ m₂ m₃ → ℂ)) :
    Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) :=
  (LinearMap.ker (T.Lt (C.tt (ptOf p)) (G.y (C.tt (ptOf p)) (C.vv (ptOf p)))).mulVecLin ⊓
    LinearMap.ker (S3.nuL G (C.tt (ptOf p)) (C.vv (ptOf p)))).map (scl T (C.tt (ptOf p)))

/-- the eigenform vector `Lv p = ν_i(t, v) ∘ e^{-tb}` -/
def _root_.Circle.S45.ChartOpen.LvSp (C : ChartOpen T G e ED Δ Φ) (i : Fin 3) (p : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : Idx m₁ m₂ m₃ → ℂ :=
  fun a => G.nu (C.tt (ptOf p)) (C.vv (ptOf p)) (scl T (-C.tt (ptOf p)) (uvec a)) i

theorem scl_injective (T : Trio m₁ m₂ m₃) (t : ℂ) : Function.Injective (scl T t) := fun a b h => by
  rw [← scl_neg_scl T t a, h, scl_neg_scl]

/-- **`PtSplit` at the points of a `ChartOpen`** -/
theorem ptSplit_chart (C : ChartOpen T G e ED Δ Φ) (hy : ∀ t v, Φ t v → G.y t v ∈ G.H0 T t v) :
    M17.PtSplit T C.U' C.H0Sp C.ySp C.wSp := by
  intro p hp
  have hq : ptOf p ∈ C.U := hp
  set q := ptOf p
  set t := C.tt q
  set v := C.vv q
  have hx : p.2 = scl T t (G.y t v + C.ww q) := C.hx q hq
  have hz : p.1 = Complex.exp t := C.hz q hq
  have hyH := hy t v (C.hΦ q hq)
  refine ⟨by rw [hx, map_add]; rfl, ⟨G.y t v, ⟨?_, ?_⟩, rfl⟩, ?_, ?_⟩
  · exact hyH.1
  · exact hyH.2
  · rintro ⟨h, ⟨-, hν⟩, hh⟩
    have h1 : h = C.ww q := scl_injective T t hh
    have hν' : G.nu t v h = 0 := hν
    rw [h1] at hν'
    exact C.hν q hq 0 (congrFun hν' 0)
  · have key : ∀ x, contract (T.tauZ (Complex.exp t)) (scl T t (G.y t v + C.ww q)) *ᵥ x = 0 ↔
        ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, scl T (-t) x = h₀ + c • C.ww q := by
      intro x
      have := contract_scl_iff T t (G.y t v + C.ww q) (scl T (-t) x)
      rw [scl_scl_neg] at this
      rw [this]; exact C.hker q hq _
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hz, hx, key, Submodule.mem_sup]
    constructor
    · rintro ⟨y₁, ⟨h₀, ⟨hK, hT⟩, rfl⟩, z, hz', hsum⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz'
      refine ⟨h₀, ⟨hK, hT⟩, c, ?_⟩
      rw [← hsum, ChartOpen.wSp, map_add, map_smul, scl_neg_scl, scl_neg_scl]
    · rintro ⟨h₀, ⟨hK, hT⟩, c, hc⟩
      refine ⟨scl T t h₀, ⟨h₀, ⟨hK, hT⟩, rfl⟩, c • C.wSp p,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
      rw [← scl_scl_neg T t x, hc, map_add, map_smul]; rfl

theorem sum_nu_scl (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v x : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3) :
    ∑ a, G.nu t v (scl T (-t) (uvec a)) i * x a = G.nu t v (scl T (-t) x) i := by
  have := LinearMap.pi_apply_eq_sum_univ ((S3.nuL G t v).comp (scl T (-t))) x
  rw [LinearMap.comp_apply, S3.nuL_apply] at this
  rw [this, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply, S3.nuL_apply, mul_comm]
  rfl

/-- **`PtEigenCont` at the points of a `ChartOpen`** -/
theorem ptEigenCont_chart {Rsp : SeparatedResponse m₁ m₂ m₃} (hG : IsFocalChart T Rsp G)
    (C : ChartOpen T G e ED Δ Φ) (i : Fin 3) : M17.PtEigenCont C.U' C.H0Sp C.wSp (C.LvSp i) := by
  have htt : ∀ p ∈ C.U', ContinuousAt (fun p => C.tt (ptOf p)) p := fun p hp =>
    ContinuousAt.comp (g := C.tt) (f := ptOf) (x := p)
      ((C.dtt.differentiableAt (C.isOpen.mem_nhds hp)).continuousAt) continuous_ptOf.continuousAt
  have hvv : ∀ p ∈ C.U', ContinuousAt (fun p => C.vv (ptOf p)) p := fun p hp =>
    ContinuousAt.comp (g := C.vv) (f := ptOf) (x := p)
      ((C.dvv.differentiableAt (C.isOpen.mem_nhds hp)).continuousAt) continuous_ptOf.continuousAt
  have hww : ∀ p ∈ C.U', ContinuousAt (fun p => C.ww (ptOf p)) p := fun p hp =>
    ContinuousAt.comp (g := C.ww) (f := ptOf) (x := p)
      ((C.dww.differentiableAt (C.isOpen.mem_nhds hp)).continuousAt) continuous_ptOf.continuousAt
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ⟨?_, ?_⟩⟩
  · refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun a => ?_)
    simp only [ChartOpen.wSp, scl_apply]
    exact (Complex.continuous_exp.continuousAt.comp ((htt p hp).mul continuousAt_const)).mul
      ((continuous_apply a).continuousAt.comp (hww p hp))
  · refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun a => ?_)
    have hq : ptOf p ∈ C.U := hp
    have hbox : (C.tt (ptOf p), C.vv (ptOf p)) ∈ S3.box G := S3.pt_mem_box G (C.hPt _ hq)
    have hX : DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => scl T (-z.1) (uvec a))
        (C.tt (ptOf p), C.vv (ptOf p)) := by
      rw [differentiableAt_pi]
      intro b
      simp only [scl_apply]
      fun_prop
    have h1 := (S3.differentiableAt_nu holFDeriv_S3 hG hbox hX i).continuousAt
    exact ContinuousAt.comp (g := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.nu z.1 z.2 (scl T (-z.1) (uvec a)) i)
      (f := fun p => (C.tt (ptOf p), C.vv (ptOf p))) (x := p) h1 ((htt p hp).prodMk (hvv p hp))
  · have hq : ptOf p ∈ C.U := hp
    simp only [ChartOpen.LvSp, ChartOpen.wSp]
    rw [sum_nu_scl, scl_neg_scl]
    exact C.hν _ hq i
  · rintro _ ⟨h₀, ⟨-, hT⟩, rfl⟩
    simp only [ChartOpen.LvSp]
    rw [sum_nu_scl, scl_neg_scl]
    have hT' : G.nu (C.tt (ptOf p)) (C.vv (ptOf p)) h₀ = 0 := hT
    exact congrFun hT' i

end BranchLib

end S45

end Circle
