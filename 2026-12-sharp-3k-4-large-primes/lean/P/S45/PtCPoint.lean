import P.S45.PtCMain
import P.S45.PtCover

/-!
# S45/PtCPoint — the pointwise joint spaces and the interface (J⁺)

`ptKer T z x`, `PtRep T z x h A`, `ptJoint T z x μ`: the definitions `kerF`, `RepresentsF`, `jointSpace` of
`Circle/Active.lean` transcribed to a point `(z, x) ∈ ℂ × ℂ^D` (with `tauPt`): `H_x = ker ω(z, x)`, `A` represents
`h` if `τ_z(x, A u, p) = τ_z(h, u, p)`, and `ptJoint μ = {d | ∀ h ∈ H_x, ∀ A representing h, (A − μ(h))^{|D|} d ∈ H_x}`.

`PtJointData T V Kt` (**(J⁺)**, the input from the specialization layer; chart-free): on `V` the subspaces `Kt t q`
have constant dimension, and at every `q ∈ V` they are the pointwise joint spaces of functionals `μ t` that are
pairwise different on the elements of `H_q` having a representing operator (`PtIdx`), with `Σ_t (dim Kt t q − dim H_q) = |D| − dim H_q`.
To be proved for `Kt t = Sp.KptF (b t) (hb t)` from `EigenData` (`distinct`, `sum_d`, the joint decomposition over
`K̄`) for a specialization whose subalgebra contains the inverses of one maximal minor of each `b t` and of a basis
of `Hgen`, and of the differences `λ_s(h) − λ_{s'}(h)` of `EigenData.distinct`.
-/

open Matrix Module

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- `H_x = ker ω(z, x)` at a point -/
def ptKer (T : Trio m₁ m₂ m₃) (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) :=
  LinearMap.ker (contract (T.tauZ z) x).mulVecLin

/-- `A` represents `h` at the point `(z, x)` -/
def PtRep (T : Trio m₁ m₂ m₃) (z : ℂ) (x h : Idx m₁ m₂ m₃ → ℂ) (A : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) : Prop :=
  ∀ u p, tauPt T z x (A u) p = tauPt T z h u p

/-- the pairs (element of `H_x`, representing operator) -/
def PtIdx (T : Trio m₁ m₂ m₃) (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) : Type :=
  {i : (Idx m₁ m₂ m₃ → ℂ) × Module.End ℂ (Idx m₁ m₂ m₃ → ℂ) // i.1 ∈ ptKer T z x ∧ PtRep T z x i.1 i.2}

/-- the pointwise joint space of a functional `μ` (`jointSpace` of `Circle/Active.lean` at a point) -/
def ptJoint (T : Trio m₁ m₂ m₃) (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) (μ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ) :
    Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) :=
  jointAt (ptKer T z x) (fun i : PtIdx T z x => i.1.2) (Fintype.card (Idx m₁ m₂ m₃)) (fun i => μ i.1.1)

theorem mem_ptJoint {T : Trio m₁ m₂ m₃} {z : ℂ} {x : Idx m₁ m₂ m₃ → ℂ} {μ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ}
    {d : Idx m₁ m₂ m₃ → ℂ} : d ∈ ptJoint T z x μ ↔ ∀ h ∈ ptKer T z x, ∀ A, PtRep T z x h A →
      ((A - μ h • (1 : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))) ^ Fintype.card (Idx m₁ m₂ m₃)) d ∈ ptKer T z x := by
  rw [ptJoint, mem_jointAt]
  exact ⟨fun H h hh A hA => H ⟨(h, A), hh, hA⟩, fun H i => H i.1.1 i.2.1 i.1.2 i.2.2⟩

/-- **(J⁺)**: the subspaces `Kt t q` are the pointwise joint spaces of a complete family of distinct functionals,
of constant dimension on `V` -/
structure PtJointData (T : Trio m₁ m₂ m₃) (V : Set (ZX m₁ m₂ m₃ → ℂ)) {τ : Type*} [Fintype τ]
    (Kt : τ → (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) : Prop where
  rank : ∀ t, ∀ q ∈ V, ∀ q' ∈ V, finrank ℂ (Kt t q) = finrank ℂ (Kt t q')
  joint : ∀ q ∈ V, ∃ μ : τ → ((Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ),
    (∀ t t', (∀ i : PtIdx T (q none) (fun a => q (some a)), μ t i.1.1 = μ t' i.1.1) → t = t') ∧
    (∀ t, Kt t q = ptJoint T (q none) (fun a => q (some a)) (μ t)) ∧
    ∑ t, finrank ℂ (Kt t q) + finrank ℂ (ptKer T (q none) (fun a => q (some a))) =
      finrank ℂ (Idx m₁ m₂ m₃ → ℂ) + Fintype.card τ * finrank ℂ (ptKer T (q none) (fun a => q (some a)))

/-- **the chart input of `PtConst`** (open; the remaining glue): at the base point of `p` the chart facts give, along
every line `p + εg`, `g ∈ K_{s₀}(p)`, a block structure whose kernel is the pointwise kernel, whose operators are
all pairs of `PtIdx`, and whose `K` is `K_{s₀}(p)` -/
def ChartBlocks (T : Trio m₁ m₂ m₃) (V : Set (ZX m₁ m₂ m₃ → ℂ))
    (K0 : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) : Prop :=
  ∀ p ∈ V, ∀ g ∈ K0 p, ∃ δ > 0, ∃ (X : Type) (_ : Fintype X)
    (W : X → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) (h : ℕ), h < finrank ℂ (K0 p) ∧
    ∀ ε : ℂ, ‖ε‖ < δ → finrank ℂ (ptKer T ((p + ε • xdir g) none) fun a => (p + ε • xdir g) (some a)) = h ∧
      ∃ (β : PtIdx T ((p + ε • xdir g) none) (fun a => (p + ε • xdir g) (some a)) → ℂ)
        (lam : X → PtIdx T ((p + ε • xdir g) none) (fun a => (p + ε • xdir g) (some a)) → ℂ),
        BlockData (ptKer T ((p + ε • xdir g) none) fun a => (p + ε • xdir g) (some a)) (K0 p)
          (fun i : PtIdx T ((p + ε • xdir g) none) (fun a => (p + ε • xdir g) (some a)) => i.1.2) β W lam

/-- **`PtConst` from (J⁺) and the chart blocks** -/
theorem ptConst_of_chartBlocks {T : Trio m₁ m₂ m₃} {τ : Type*} [Fintype τ] {V : Set (ZX m₁ m₂ m₃ → ℂ)}
    (hV : IsOpen V) (Kt : τ → (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) (s₀ : τ)
    (hsec : ∀ t, ∃ (r : ℕ) (β : Fin r → (ZX m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ),
      (∀ j a, DifferentiableOn ℂ (fun q => β j q a) V) ∧
      ∀ q ∈ V, Kt t q = Submodule.span ℂ (Set.range fun j => β j q))
    (J : PtJointData T V Kt) (hCB : ChartBlocks T V (Kt s₀)) : ∀ t, PtConst V (Kt s₀) (Kt t) := by
  refine ptConst_of_blocks hV Kt s₀ hsec J.rank fun p hp g hg => ?_
  obtain ⟨δ₁, hδ₁, X, instX, W, h, hh, hε⟩ := hCB p hp g hg
  obtain ⟨δ₂, hδ₂, hsub⟩ := Metric.isOpen_iff.1 hV p hp
  refine ⟨min δ₁ (δ₂ / (‖xdir g‖ + 1)), lt_min hδ₁ (div_pos hδ₂ (by positivity)), X, instX, W, h, hh,
    fun ε hεδ => ?_⟩
  have hq : p + ε • xdir g ∈ V := by
    apply hsub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have h1 : ‖ε‖ < δ₂ / (‖xdir g‖ + 1) := lt_of_lt_of_le hεδ (min_le_right _ _)
    have h2 : ‖ε‖ * (‖xdir g‖ + 1) < δ₂ := (lt_div_iff₀ (by positivity)).1 h1
    nlinarith [norm_nonneg ε, norm_nonneg (xdir g)]
  obtain ⟨hH, β, lam, BD⟩ := hε ε (lt_of_lt_of_le hεδ (min_le_left _ _))
  obtain ⟨μ, hμ, hKt, hsum⟩ := J.joint _ hq
  have hpos : 1 ≤ Fintype.card (Idx m₁ m₂ m₃) := by
    have h1 : finrank ℂ (Kt s₀ p) ≤ finrank ℂ (Idx m₁ m₂ m₃ → ℂ) := Submodule.finrank_le _
    rw [Module.finrank_fintype_fun_eq_card] at h1
    omega
  refine ⟨_, _, _, β, lam, Fintype.card (Idx m₁ m₂ m₃), fun t i => μ t i.1.1, BD, hH, hpos, ?_, hKt, ?_⟩
  · intro t t' htt
    exact hμ t t' htt
  · rw [hH] at hsum; exact hsum

/-- **hypothesis `HC` of `chartInputs_of_spec`** from (J⁺) and the chart blocks, for one specialization -/
theorem HC_of_chartBlocks {T : Trio m₁ m₂ m₃} {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) {n : ℕ}
    (rt : Fin n → ℕ) (b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb : ∀ t j a, b t j a ∈ specAlg f)
    (hfn : ∀ t j a, DifferentiableOn ℂ (Sp.fn (b t j a) (hb t j a)) Sp.V) (s₀ : Fin n)
    (J : PtJointData T Sp.V fun t => Sp.KptF (b t) (hb t))
    (hCB : ChartBlocks T Sp.V (Sp.KptF (b s₀) (hb s₀))) :
    ∀ t, PtConst Sp.V (Sp.KptF (b s₀) (hb s₀)) (Sp.KptF (b t) (hb t)) := by
  refine ptConst_of_chartBlocks Sp.isOpen (fun t => Sp.KptF (b t) (hb t)) s₀ (fun t => ?_) J hCB
  refine ⟨rt t, fun j q a => Sp.fn (b t j a) (hb t j a) q, fun j a => hfn t j a, fun q hq => ?_⟩
  rw [Sp.KptF_eq _ _ hq, Spec.Kpt]
  congr 2
  funext j a
  simp only [Spec.fn, hq, dif_pos]
  rfl

end S45

end Circle
