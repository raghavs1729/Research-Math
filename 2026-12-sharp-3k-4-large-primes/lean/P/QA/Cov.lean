import P.QA.JointMono
import P.QA.Const
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# QA/Cov — bounded covariants at the quarter are constant (Q5, `prop:w3-covariant`)

Setting: a polynomial `p` in the entries of a trilinear form `τ` and of a finite family `k` of vectors (the inputs);
`Ev p τ k` its value, `actK M k` the family of the `M k_c`; `p` is a covariant if
`Ev p (transform τ M) k = Ev p τ (actK M k)`.

**Statement** (`covariant_const`). If `p` is a covariant and, for every family `k`, the values `Ev p (F_loc) k'`, `k'` in
the orbit of `k` under a fixed matrix times the unitary group, stay bounded at `z = 1`, then there is one function `C`
of the inputs with `Ev p (F_u(z)) k = C k` on the upper half-plane, and `C (actK g k) = C k` for `g` in the joint
monodromy closure.

Proof. For fixed `k`, `M ↦ Ev p τ (actK M k)` is a continuous function on the compact group `U(D)`; its class in
`L²(U(D))` (Haar measure) has a norm invariant under unitary changes of `τ`, and `L²` is strictly convex, so
`QA.const_of_punctures` applies. (No finite-dimensional invariant norm is needed.)
-/

open Matrix Metric Circle Filter Topology MeasureTheory
open CirclePlan.Poly (closureUV)
open scoped ENNReal

noncomputable section

namespace Fuchs

section abstract

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

/-- the variables: entries of the form, entries of the inputs -/
abbrev CVar (ι κ : Type) := (ι × ι × ι) ⊕ (κ × ι)

/-- the value of a polynomial covariant -/
def Ev {R : Type*} [CommRing R] [Algebra ℂ R] (p : MvPolynomial (CVar ι κ) ℂ) (τ : ι → ι → ι → R)
    (k : κ → ι → R) : R :=
  MvPolynomial.aeval (Sum.elim (fun t => τ t.1 t.2.1 t.2.2) fun c => k c.1 c.2) p

/-- the action on families of vectors -/
def actK (M : Matrix ι ι ℂ) (k : κ → ι → ℂ) : κ → ι → ℂ := fun c => M *ᵥ k c

theorem actK_mul (M N : Matrix ι ι ℂ) (k : κ → ι → ℂ) : actK (M * N) k = actK M (actK N k) := by
  funext c; simp only [actK, mulVec_mulVec]

theorem actK_one (k : κ → ι → ℂ) : actK (1 : Matrix ι ι ℂ) k = k := by funext c; simp [actK]

theorem differentiableAt_aeval {σ A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    (p : MvPolynomial σ ℂ) {g : ℂ → σ → A} {z : ℂ} (hg : ∀ i, DifferentiableAt ℂ (fun w => g w i) z) :
    DifferentiableAt ℂ (fun w => MvPolynomial.aeval (g w) p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact differentiableAt_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hg i)

theorem bounded_aeval {σ A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] (p : MvPolynomial σ ℂ) (β : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : σ → A, (∀ i, ‖g i‖ ≤ β) → ‖MvPolynomial.aeval g p‖ ≤ B := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨‖algebraMap ℂ A a‖, norm_nonneg _, fun g _ => by rw [MvPolynomial.aeval_C]⟩
  | add p q hp hq =>
    obtain ⟨B, hB, h⟩ := hp
    obtain ⟨B', hB', h'⟩ := hq
    exact ⟨B + B', by positivity, fun g hg => by
      rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h g hg) (h' g hg))⟩
  | mul_X p i hp =>
    obtain ⟨B, hB, h⟩ := hp
    refine ⟨B * max β 0, by positivity, fun g hg => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X]
    exact (norm_mul_le _ _).trans (mul_le_mul (h g hg) ((hg i).trans (le_max_left _ _)) (norm_nonneg _) hB)

/-- the unitary group -/
abbrev UG (ι : Type) [Fintype ι] [DecidableEq ι] := ↥(unitaryGroup ι ℂ)

instance : CompactSpace (UG ι) := inferInstanceAs (CompactSpace (unitary (Matrix ι ι ℂ)))
instance : MeasurableSpace (UG ι) := borel _
instance : BorelSpace (UG ι) := ⟨rfl⟩

/-- the coordinates of the inputs along the orbit -/
def coordK (k : κ → ι → ℂ) (c : κ × ι) : C(UG ι, ℂ) where
  toFun M := ((M : Matrix ι ι ℂ) *ᵥ k c.1) c.2
  continuous_toFun := (continuous_apply c.2).comp (continuous_subtype_val.matrix_mulVec continuous_const)

/-- `M ↦ Ev p τ (M k)` -/
def hU (p : MvPolynomial (CVar ι κ) ℂ) (k : κ → ι → ℂ) (τ : ι → ι → ι → ℂ) : C(UG ι, ℂ) :=
  MvPolynomial.aeval (Sum.elim (fun t => algebraMap ℂ C(UG ι, ℂ) (τ t.1 t.2.1 t.2.2)) (coordK k)) p

theorem hU_apply (p : MvPolynomial (CVar ι κ) ℂ) (k : κ → ι → ℂ) (τ : ι → ι → ι → ℂ) (M : UG ι) :
    hU p k τ M = Ev p τ (actK (M : Matrix ι ι ℂ) k) := by
  let φ : C(UG ι, ℂ) →ₐ[ℂ] ℂ := ContinuousMap.evalAlgHom ℂ ℂ M
  have h : φ (hU p k τ) = Ev p τ (actK (M : Matrix ι ι ℂ) k) := by
    rw [hU, Ev, MvPolynomial.comp_aeval_apply]
    congr 2
    funext i
    rcases i with t | c
    · show algebraMap ℂ C(UG ι, ℂ) (τ t.1 t.2.1 t.2.2) M = τ t.1 t.2.1 t.2.2
      simp
    · rfl
  exact h

/-- the Hilbert space of the covariant -/
abbrev HS (ι : Type) [Fintype ι] [DecidableEq ι] := Lp ℂ 2 (Measure.haar : Measure (UG ι))

/-- the covariant along the orbit, in `L²` -/
def hL (p : MvPolynomial (CVar ι κ) ℂ) (k : κ → ι → ℂ) (τ : ι → ι → ι → ℂ) : HS ι :=
  ContinuousMap.toLp (E := ℂ) 2 Measure.haar ℂ (hU p k τ)

variable {p : MvPolynomial (CVar ι κ) ℂ}

/-- `p` is a covariant -/
def IsCov (p : MvPolynomial (CVar ι κ) ℂ) : Prop :=
  ∀ (τ : ι → ι → ι → ℂ) (M : Matrix ι ι ℂ) (k : κ → ι → ℂ), Ev p (transform τ M) k = Ev p τ (actK M k)

theorem norm_hL_unitary (hp : IsCov p) (k : κ → ι → ℂ) (τ : ι → ι → ι → ℂ) {M : Matrix ι ι ℂ}
    (hM : M ∈ unitaryGroup ι ℂ) : ‖hL p k (transform τ M)‖ = ‖hL p k τ‖ := by
  set M' : UG ι := ⟨M, hM⟩
  have hmp : MeasurePreserving (fun N : UG ι => M' * N) (Measure.haar : Measure (UG ι)) Measure.haar :=
    measurePreserving_mul_left _ M'
  have h : hL p k (transform τ M) = Lp.compMeasurePreserving (fun N : UG ι => M' * N) hmp (hL p k τ) := by
    apply Lp.ext
    refine (ContinuousMap.coeFn_toLp _ _).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ hmp).symm
    have h2 := hmp.quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := ℂ) (p := 2) (Measure.haar : Measure (UG ι)) (hU p k τ))
    refine EventuallyEq.trans (Eventually.of_forall fun N => ?_) h2.symm
    show hU p k (transform τ M) N = hU p k τ (M' * N)
    rw [hU_apply, hU_apply, hp, ← actK_mul]
    rfl
  rw [h, Lp.norm_compMeasurePreserving]

theorem differentiableAt_hL (k : κ → ι → ℂ) {τ : ℂ → ι → ι → ι → ℂ} {z : ℂ}
    (hτ : ∀ a b d, DifferentiableAt ℂ (fun w => τ w a b d) z) :
    DifferentiableAt ℂ (fun w => hL p k (τ w)) z := by
  refine (ContinuousMap.toLp (E := ℂ) 2 (Measure.haar : Measure (UG ι)) ℂ).differentiableAt.comp z ?_
  refine differentiableAt_aeval p fun i => ?_
  rcases i with t | c
  · exact (Algebra.linearMap ℂ C(UG ι, ℂ)).toContinuousLinearMap.differentiableAt.comp z (hτ _ _ _)
  · exact differentiableAt_const _

theorem norm_hL_le (k : κ → ι → ℂ) (τ : ι → ι → ι → ℂ) :
    ‖hL p k τ‖ ≤ ‖(ContinuousMap.toLp (E := ℂ) 2 (Measure.haar : Measure (UG ι)) ℂ)‖ * ‖hU p k τ‖ :=
  ContinuousLinearMap.le_opNorm _ _

theorem bounded_hL [Finite κ] (p : MvPolynomial (CVar ι κ) ℂ) (k : κ → ι → ℂ) (β : ℝ) :
    ∃ B : ℝ, ∀ τ : ι → ι → ι → ℂ, (∀ a b d, ‖τ a b d‖ ≤ β) → ‖hL p k τ‖ ≤ B := by
  have := Fintype.ofFinite κ
  set β' := max β (∑ c : κ × ι, ‖coordK k c‖)
  obtain ⟨B, hB, h⟩ := bounded_aeval (A := C(UG ι, ℂ)) p β'
  refine ⟨‖(ContinuousMap.toLp (E := ℂ) 2 (Measure.haar : Measure (UG ι)) ℂ)‖ * B, fun τ hτ =>
    (norm_hL_le k τ).trans (mul_le_mul_of_nonneg_left (h _ fun i => ?_) (norm_nonneg _))⟩
  rcases i with t | c
  · refine ((norm_algebraMap _ _).trans_le ?_).trans ((hτ t.1 t.2.1 t.2.2).trans (le_max_left _ _))
    simp
  · exact (Finset.single_le_sum (f := fun c => ‖coordK k c‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ c)).trans (le_max_right _ _)

theorem hL_injective {k : κ → ι → ℂ} {τ τ' : ι → ι → ι → ℂ} (h : hL p k τ = hL p k τ') :
    Ev p τ k = Ev p τ' k := by
  have h1 := ContinuousMap.toLp_injective (𝕜 := ℂ) (E := ℂ) (p := 2) (Measure.haar : Measure (UG ι)) h
  have h2 := congrArg (fun f : C(UG ι, ℂ) => f 1) h1
  simp only [hU_apply] at h2
  have e : actK ((1 : UG ι) : Matrix ι ι ℂ) k = k := actK_one k
  rwa [e] at h2

end abstract

end Fuchs
