import P.QA.Cov
import P.Fuchs.Assembly

/-!
# QA/CovB — covariance under block-diagonal changes only

The source's covariant `𝒫` (Section "the bounded covariant") has direction inputs on single lists, and it is
covariant under `∏ GL(D_i)` only. Every use of covariance in the constancy argument is for block-diagonal matrices
(the frame changes, the local matrices, the monodromy and torus elements). This file repeats `QA/Cov.lean` with the
compact group `U(m₁) × U(m₂) × U(m₃)` in place of `U(D)`.
-/

open Matrix Metric Filter Topology MeasureTheory Circle

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ : ℕ} {κ : Type} [Fintype κ]

/-- the block unitary group -/
abbrev UB (m₁ m₂ m₃ : ℕ) := UG (Fin m₁) × UG (Fin m₂) × UG (Fin m₃)

instance (m : ℕ) : SecondCountableTopology (Matrix (Fin m) (Fin m) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin m → ℂ))

instance (m : ℕ) : SecondCountableTopology (UG (Fin m)) :=
  TopologicalSpace.Subtype.secondCountableTopology _

example : BorelSpace (UB m₁ m₂ m₃) := inferInstance

/-- its matrices -/
def bm (g : UB m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  blk3 (g.1 : Matrix (Fin m₁) (Fin m₁) ℂ) (g.2.1 : Matrix (Fin m₂) (Fin m₂) ℂ) (g.2.2 : Matrix (Fin m₃) (Fin m₃) ℂ)

theorem bm_mul (g h : UB m₁ m₂ m₃) : bm (g * h) = bm g * bm h := by
  simp only [bm, blk3_mul]; rfl

theorem bm_one : bm (1 : UB m₁ m₂ m₃) = 1 := by
  show blk3 1 1 1 = 1
  simp only [blk3, fromBlocks_one]

theorem blk3_one' : blk3 (1 : Matrix (Fin m₁) (Fin m₁) ℂ) (1 : Matrix (Fin m₂) (Fin m₂) ℂ)
    (1 : Matrix (Fin m₃) (Fin m₃) ℂ) = 1 := by simp only [blk3, fromBlocks_one]

theorem continuous_bm : Continuous (bm : UB m₁ m₂ m₃ → _) := by
  unfold bm blk3
  exact (continuous_subtype_val.comp continuous_fst).matrix_fromBlocks continuous_const continuous_const
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).matrix_fromBlocks continuous_const
      continuous_const (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

/-- covariance under block-diagonal changes -/
def IsCovB (p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ) : Prop :=
  ∀ (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (A : Matrix (Fin m₁) (Fin m₁) ℂ)
    (B : Matrix (Fin m₂) (Fin m₂) ℂ) (C : Matrix (Fin m₃) (Fin m₃) ℂ) (k : κ → Idx m₁ m₂ m₃ → ℂ),
    Ev p (transform τ (blk3 A B C)) k = Ev p τ (actK (blk3 A B C) k)

theorem IsCov.isCovB {p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ} (hp : IsCov p) : IsCovB p :=
  fun τ A B C k => hp τ _ k

/-- the coordinates of the inputs along the orbit -/
def coordKB (k : κ → Idx m₁ m₂ m₃ → ℂ) (c : κ × Idx m₁ m₂ m₃) : C(UB m₁ m₂ m₃, ℂ) where
  toFun g := (bm g *ᵥ k c.1) c.2
  continuous_toFun := (continuous_apply c.2).comp (continuous_bm.matrix_mulVec continuous_const)

/-- `g ↦ Ev p τ (g k)` -/
def hUB (p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ) (k : κ → Idx m₁ m₂ m₃ → ℂ)
    (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) : C(UB m₁ m₂ m₃, ℂ) :=
  MvPolynomial.aeval (Sum.elim (fun t => algebraMap ℂ C(UB m₁ m₂ m₃, ℂ) (τ t.1 t.2.1 t.2.2)) (coordKB k)) p

theorem hUB_apply (p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ) (k : κ → Idx m₁ m₂ m₃ → ℂ)
    (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (g : UB m₁ m₂ m₃) :
    hUB p k τ g = Ev p τ (actK (bm g) k) := by
  let φ : C(UB m₁ m₂ m₃, ℂ) →ₐ[ℂ] ℂ := ContinuousMap.evalAlgHom ℂ ℂ g
  have h : φ (hUB p k τ) = Ev p τ (actK (bm g) k) := by
    rw [hUB, Ev, MvPolynomial.comp_aeval_apply]
    congr 2
    funext i
    rcases i with t | c
    · show algebraMap ℂ C(UB m₁ m₂ m₃, ℂ) (τ t.1 t.2.1 t.2.2) g = τ t.1 t.2.1 t.2.2
      simp
    · rfl
  exact h

/-- the Hilbert space -/
abbrev HSB (m₁ m₂ m₃ : ℕ) := Lp ℂ 2 (Measure.haar : Measure (UB m₁ m₂ m₃))

/-- the covariant along the orbit, in `L²` -/
def hLB (p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ) (k : κ → Idx m₁ m₂ m₃ → ℂ)
    (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) : HSB m₁ m₂ m₃ :=
  ContinuousMap.toLp (E := ℂ) 2 Measure.haar ℂ (hUB p k τ)

variable {p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ}

theorem norm_hLB_unitary (hp : IsCovB p) (k : κ → Idx m₁ m₂ m₃ → ℂ)
    (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) {A : Matrix (Fin m₁) (Fin m₁) ℂ}
    {B : Matrix (Fin m₂) (Fin m₂) ℂ} {C : Matrix (Fin m₃) (Fin m₃) ℂ} (hA : A ∈ unitaryGroup _ ℂ)
    (hB : B ∈ unitaryGroup _ ℂ) (hC : C ∈ unitaryGroup _ ℂ) :
    ‖hLB p k (transform τ (blk3 A B C))‖ = ‖hLB p k τ‖ := by
  set g : UB m₁ m₂ m₃ := (⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩)
  have hmp : MeasurePreserving (fun N : UB m₁ m₂ m₃ => g * N) (Measure.haar : Measure (UB m₁ m₂ m₃))
      Measure.haar := measurePreserving_mul_left _ g
  have h : hLB p k (transform τ (blk3 A B C)) =
      Lp.compMeasurePreserving (fun N : UB m₁ m₂ m₃ => g * N) hmp (hLB p k τ) := by
    apply Lp.ext
    refine (ContinuousMap.coeFn_toLp _ _).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ hmp).symm
    have h2 := hmp.quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := ℂ) (p := 2) (Measure.haar : Measure (UB m₁ m₂ m₃))
        (hUB p k τ))
    refine EventuallyEq.trans (Eventually.of_forall fun N => ?_) h2.symm
    show hUB p k (transform τ (blk3 A B C)) N = hUB p k τ (g * N)
    rw [hUB_apply, hUB_apply, hp, ← actK_mul, bm_mul]
    rfl
  rw [h, Lp.norm_compMeasurePreserving]

theorem differentiableAt_hLB (k : κ → Idx m₁ m₂ m₃ → ℂ)
    {τ : ℂ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ} {z : ℂ}
    (hτ : ∀ a b d, DifferentiableAt ℂ (fun w => τ w a b d) z) :
    DifferentiableAt ℂ (fun w => hLB p k (τ w)) z := by
  refine (ContinuousMap.toLp (E := ℂ) 2 (Measure.haar : Measure (UB m₁ m₂ m₃)) ℂ).differentiableAt.comp z ?_
  refine differentiableAt_aeval p fun i => ?_
  rcases i with t | c
  · exact (Algebra.linearMap ℂ C(UB m₁ m₂ m₃, ℂ)).toContinuousLinearMap.differentiableAt.comp z (hτ _ _ _)
  · exact differentiableAt_const _

theorem norm_hLB_le (k : κ → Idx m₁ m₂ m₃ → ℂ) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) :
    ‖hLB p k τ‖ ≤ ‖(ContinuousMap.toLp (E := ℂ) 2 (Measure.haar : Measure (UB m₁ m₂ m₃)) ℂ)‖ * ‖hUB p k τ‖ :=
  ContinuousLinearMap.le_opNorm _ _

theorem bounded_hLB (p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ) (k : κ → Idx m₁ m₂ m₃ → ℂ) (β : ℝ) :
    ∃ B : ℝ, ∀ τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ, (∀ a b d, ‖τ a b d‖ ≤ β) →
      ‖hLB p k τ‖ ≤ B := by
  set β' := max β (∑ c : κ × Idx m₁ m₂ m₃, ‖coordKB k c‖)
  obtain ⟨B, hB, h⟩ := bounded_aeval (A := C(UB m₁ m₂ m₃, ℂ)) p β'
  refine ⟨‖(ContinuousMap.toLp (E := ℂ) 2 (Measure.haar : Measure (UB m₁ m₂ m₃)) ℂ)‖ * B, fun τ hτ =>
    (norm_hLB_le k τ).trans (mul_le_mul_of_nonneg_left (h _ fun i => ?_) (norm_nonneg _))⟩
  rcases i with t | c
  · refine ((norm_algebraMap _ _).trans_le ?_).trans ((hτ t.1 t.2.1 t.2.2).trans (le_max_left _ _))
    simp
  · exact (Finset.single_le_sum (f := fun c => ‖coordKB k c‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ c)).trans (le_max_right _ _)

theorem hLB_injective {k : κ → Idx m₁ m₂ m₃ → ℂ} {τ τ' : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ}
    (h : hLB p k τ = hLB p k τ') : Ev p τ k = Ev p τ' k := by
  have h1 := ContinuousMap.toLp_injective (𝕜 := ℂ) (E := ℂ) (p := 2) (Measure.haar : Measure (UB m₁ m₂ m₃)) h
  have h2 := congrArg (fun f : C(UB m₁ m₂ m₃, ℂ) => f 1) h1
  simp only [hUB_apply, bm_one, actK_one] at h2
  exact h2

end Fuchs
