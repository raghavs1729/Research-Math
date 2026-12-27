import P.S45.ChartOnePtJ
import P.S45.Pt3Chart
import P.S45.ChartOneBranchAux

/-!
# S45/ChartOneSpan — (B) `PtJointSpanG` from the pointwise joint spaces

`ptJointSpan_of`: at a chart point with `PtFacts` and maximal rank at `x = y + w`, for a branch homomorphism under
which `λ_{s₀}` is the chart eigenform on the values of polynomial kernel fields, the values of `b s₀` span
`e^{tb} K_y`: by `ptJoint_facts_of_hom` (the argument for one homomorphism) the values span the pointwise
joint space of `μ = λ_{s₀}(p)`, the kernel at `p` is spanned by the values of the fields `Y j`, so `μ` reads off the
`w`-coefficient on the whole kernel, and `ptJoint_eq_K_aux` identifies the joint space with `e^{tb} K_y`.
No genericity polynomial is needed (`cB = 1`): the needed nondegeneracy is carried by the inverses in the subalgebra.
-/

open MvPolynomial Matrix Module

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- the facts of B3.5 at a chart point, as in `PtFacts` -/
def PtFactsB (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∃ ρ, PtFacts G T t v ρ

theorem scl_eq_shiftV (T : Trio m₁ m₂ m₃) (t : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) : scl T t x = shiftV T t x := rfl

theorem ptJointSpan_of {T : Trio m₁ m₂ m₃} (G : FocalChart m₁ m₂ m₃) (ED : EigenData T) (s₀ : Fin ED.n)
    {k : ℕ} (f : Fin k → Kbar m₁ m₂ m₃) (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f)
    (hlam : ∀ s a, lamC ED s a ∈ specAlg f)
    (rt : Fin ED.n → ℕ) (b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)
    (hb : ∀ t j a, b t j a ∈ specAlg f) (hbK : ∀ t j, b t j ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t))
    (hbsp : ∀ t, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range (b t)))
    (hbm : ∀ t, ∃ e : Fin (rt t) → Idx m₁ m₂ m₃, (Matrix.of fun i j => b t i (e j)).det ≠ 0 ∧
      (Matrix.of fun i j => b t i (e j)).det⁻¹ ∈ specAlg f)
    {r₀ : ℕ} (Y : Fin r₀ → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hY : ∀ j, PolyKernelField T (Y j))
    (hksp : kerF (Kbar m₁ m₂ m₃) T ≤
      Submodule.span (Kbar m₁ m₂ m₃) (Set.range fun j => toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)))
    (hkmin : ∃ e : Fin r₀ → Idx m₁ m₂ m₃,
      (Matrix.of fun i j => (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y i a)) (e j)).det ≠ 0 ∧
      (Matrix.of fun i j => (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y i a)) (e j)).det⁻¹ ∈ specAlg f)
    (A : Fin r₀ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hA : ∀ j i l, A j i l ∈ specAlg f)
    (hArep : ∀ j, RepresentsF (Kbar m₁ m₂ m₃) T (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a))
      (Matrix.toLin' (A j)))
    (hω : ∃ e₁ e₂ : Fin (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).rank → Idx m₁ m₂ m₃,
      ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det ≠ 0 ∧
      ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det⁻¹ ∈ specAlg f)
    (hdist : ∀ s s', s ≠ s' → ∃ j,
      ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) ≠
        ED.lam s' (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) ∧
      (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) -
        ED.lam s' (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)))⁻¹ ∈ specAlg f)
    (htop : ⨆ s, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s) = ⊤) :
    PtJointSpanG (PtFactsB T G) T G ED s₀ f hlam (b s₀) (hb s₀) := by
  classical
  have hkm : ∀ j a, (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) a ∈ specAlg f :=
    fun j a => polyBar'_mem f (Y j a)
  have hkK : ∀ j, (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) ∈ kerF (Kbar m₁ m₂ m₃) T :=
    fun j => toBar_mem (hY j)
  refine ⟨1, one_ne_zero, fun t v w hPt hΦ hw hν hker _ φ hφ hmatch h hh => ?_⟩
  obtain ⟨ρ, F⟩ := hΦ
  set q := S3.GPt.ptOf T t (G.y t v + w)
  obtain ⟨hmax, hkerq, hjoint⟩ := ptJoint_facts_of_hom φ hφ hzi hlam rt b hb hbK hbsp hbm _ hkm hkK hksp hkmin
    A hA hArep hω hdist htop
  set μ := lamPtH φ (ED.lam s₀) (hlam s₀)
  -- values of the fields
  have hYval : ∀ j, (fun a => φ ⟨(toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) a, hkm j a⟩) =
      fun a => MvPolynomial.eval q (Y j a) := fun j => funext fun a => pv_polyBar φ hφ (Y j a)
  -- the `w`-coefficient on the kernel at `q`
  have hν0 : G.nu t v w 0 ≠ 0 := hν 0
  set βL : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ :=
    (G.nu t v w 0)⁻¹ • ((LinearMap.proj 0).comp ((S3.nuL G t v).comp (scl T (-t))))
  have hβ : ∀ h₀ ∈ G.H0 T t v, ∀ c : ℂ, βL (scl T t (h₀ + c • w)) = c := by
    intro h₀ hh₀ c
    have hn : G.nu t v h₀ = 0 := hh₀.2
    simp only [βL, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, scl_neg_scl,
      S3.nuL_apply]
    have e : G.nu t v (h₀ + c • w) = G.nu t v h₀ + c • G.nu t v w := by
      rw [← S3.nuL_apply, map_add, map_smul]; rfl
    rw [e, hn]
    simp only [S3.nuL_apply, Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_add]
    field_simp
  have hgen : ∀ j, ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ,
      (fun a => MvPolynomial.eval q (Y j a)) = scl T t (h₀ + c • w) := by
    intro j
    have hm : (fun a => MvPolynomial.eval q (Y j a)) ∈ ptKer T (q none) (fun a => q (some a)) := by
      rw [hkerq, ← hYval j]; exact Submodule.subset_span ⟨j, rfl⟩
    have hm' : (fun a => MvPolynomial.eval q (Y j a)) ∈ ptKer T (Complex.exp t) (scl T t (G.y t v + w)) := hm
    rw [mem_ptKer_scl, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hm'
    obtain ⟨h₀, hh₀, c, hc⟩ := (hker _).1 hm'
    refine ⟨h₀, hh₀, c, ?_⟩
    rw [← hc, scl_scl_neg]
  have hagree : ∀ g ∈ ptKer T (q none) (fun a => q (some a)), μ g = βL g := by
    intro g hg
    rw [hkerq] at hg
    refine Submodule.span_induction (p := fun g _ => μ g = βL g) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨j, rfl⟩
      beta_reduce
      rw [hYval j]
      obtain ⟨h₀, hh₀, c, hc⟩ := hgen j
      have hm := hmatch (Y j) (hY j) h₀ hh₀ c (fun a => congrFun hc a)
      rw [hc, hβ h₀ hh₀ c, ← hc]
      show ∑ a, MvPolynomial.eval q (Y j a) * φ ⟨lamC ED s₀ a, hlam s₀ a⟩ = c
      rw [← hm]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · simp
    · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
    · intro a x _ hx; rw [map_smul, map_smul, hx]
  have hμ : ∀ h₀ ∈ G.H0 T t v, ∀ c : ℂ, μ (scl T t (h₀ + c • w)) = c := by
    intro h₀ hh₀ c
    rw [hagree _ ?_, hβ h₀ hh₀ c]
    show scl T t (h₀ + c • w) ∈ ptKer T (Complex.exp t) (scl T t (G.y t v + w))
    rw [mem_ptKer_scl, scl_neg_scl, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact (hker _).2 ⟨h₀, hh₀, c, rfl⟩
  have hK := ptJoint_eq_K_aux F hw hker hmax μ hμ
  have hJ := hjoint s₀
  have hmem : scl T t h ∈ (LinearMap.ker (T.Lt t (G.y t v)).mulVecLin).map (scl T t) :=
    ⟨h, hh, rfl⟩
  rw [← hK] at hmem
  have e : ptJoint T (Complex.exp t) (scl T t (G.y t v + w)) μ =
      ptJoint T (q none) (fun a => q (some a)) (lamPtH φ (ED.lam s₀) (hlam s₀)) := rfl
  rw [e, ← hJ] at hmem
  exact hmem

end S45

end Circle
