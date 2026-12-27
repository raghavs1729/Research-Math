import P.S45.ChartOneField
import P.S45.ChartOne

/-!
# S45/ChartOneBranchAux — continuity of the chart curve, the conjugation `L_t ↔ ω`, continuity of `ν`,
values of eigenforms on polynomial kernel fields
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kz" => Kzx m₁ m₂ m₃

/-- **continuity of the chart curve** on `[0, ε₀)` -/
theorem chartCurve_continuousOn (hG : IsFocalChart T Rsp G) {v : Idx m₁ m₂ m₃ → ℂ} {kc : ℝ → Idx m₁ m₂ m₃ → ℂ}
    {ε₀ : ℝ} (hbox : ∀ s ∈ Set.Ico (0 : ℝ) ε₀, ((s : ℂ), v) ∈ box G) (hkc : ContinuousOn kc (Set.Ico 0 ε₀)) :
    ContinuousOn (chartCurve T G v kc) (Set.Ico 0 ε₀) := by
  intro s hs
  have hp : ContinuousWithinAt (fun s : ℝ => G.p s v) (Set.Ico 0 ε₀) s := by
    have h1 : ContinuousAt (pu G) ((s : ℂ), v) := (differentiableAt_pu hG (hbox s hs)).continuousAt
    have h2 : ContinuousWithinAt (fun s : ℝ => ((s : ℂ), v)) (Set.Ico 0 ε₀) s :=
      (Complex.continuous_ofReal.prodMk continuous_const).continuousWithinAt
    exact ContinuousAt.comp_continuousWithinAt (g := pu G) (f := fun s : ℝ => ((s : ℂ), v)) h1 h2
  have hy : ContinuousWithinAt (fun s : ℝ => G.y s v) (Set.Ico 0 ε₀) s := by
    have : (fun s : ℝ => G.y s v) = fun s : ℝ => v + (s : ℂ) • eOf (G.p s v) := rfl
    rw [this]
    exact continuousWithinAt_const.add ((Complex.continuous_ofReal.continuousWithinAt).smul
      ((continuous_eOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).continuousAt.comp_continuousWithinAt hp))
  refine continuousWithinAt_pi.2 fun o => ?_
  cases o with
  | none => exact (Complex.continuous_exp.comp Complex.continuous_ofReal).continuousWithinAt
  | some a =>
    show ContinuousWithinAt (fun s : ℝ => shiftV T s (G.y s v + kc s) a) _ s
    simp only [shiftV]
    exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousWithinAt).mul
      ((continuous_apply a).continuousAt.comp_continuousWithinAt (hy.add (hkc s hs)))

/-- continuity of `s ↦ ν(s, v)(w(s))` at an interior point -/
theorem ca_nu (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) {v : Idx m₁ m₂ m₃ → ℂ} {s₁ : ℝ}
    (hv : ((s₁ : ℂ), v) ∈ box G) {w : ℝ → Idx m₁ m₂ m₃ → ℂ} (hw : ContinuousAt w s₁)
    (i : Fin 3) : ContinuousAt (fun s : ℝ => G.nu s v (w s) i) s₁ := by
  set F : ℂ × (Idx m₁ m₂ m₃ → ℂ) → ℂ := fun z => G.p z.1 z.2 i
  have hFd : DifferentiableOn ℂ F (box G) := fun z hz =>
    ((differentiableAt_pi.1 (differentiableAt_pu hG hz)) i).differentiableWithinAt
  have hF' := differentiableOn_fderiv hHol (isOpen_box G) hFd
  have hcF : ContinuousAt (fderiv ℂ F) ((s₁ : ℂ), v) :=
    ((hF' _ hv).differentiableAt ((isOpen_box G).mem_nhds hv)).continuousAt
  have hc : ContinuousAt (fun s : ℝ => ((s : ℂ), v)) s₁ :=
    (Complex.continuous_ofReal.prodMk continuous_const).continuousAt
  have hev : ∀ᶠ s : ℝ in 𝓝 s₁, G.nu s v (w s) i =
      listSum i (w s) + (s : ℂ) * -((fderiv ℂ F ((s : ℂ), v)) (0, FocalChart.projL i (w s))) := by
    have hball : ∀ᶠ s : ℝ in 𝓝 s₁, ((s : ℂ), v) ∈ box G :=
      hc.preimage_mem_nhds ((isOpen_box G).mem_nhds hv)
    filter_upwards [hball] with s hs
    have hd : DifferentiableAt ℂ F ((s : ℂ), v) := (hFd _ hs).differentiableAt ((isOpen_box G).mem_nhds hs)
    simp only [FocalChart.nu, FocalChart.dG]
    rw [show (fun v' => G.p s v' i) = fun v' => F ((s : ℂ), v') from rfl, fderiv_partial hd]
    rfl
  refine ContinuousAt.congr ?_ (hev.mono fun s hs => hs.symm)
  have h1 : ContinuousAt (fun s : ℝ => fderiv ℂ F ((s : ℂ), v)) s₁ :=
    ContinuousAt.comp (g := fderiv ℂ F) (f := fun s : ℝ => ((s : ℂ), v)) hcF hc
  have h3 : ContinuousAt (fun s : ℝ => ((0 : ℂ), FocalChart.projL i (w s))) s₁ :=
    continuousAt_const.prodMk ((continuous_projL i).continuousAt.comp hw)
  exact ((continuous_listSum i).continuousAt.comp hw).add
    (Complex.continuous_ofReal.continuousAt.mul (h1.clm_apply h3).neg)

/-- `ω(e^t, Z_t x) g = 0` gives `L_t(x) (Z_{−t} g) = 0` -/
theorem lt_kernel_of_contract (T : Trio m₁ m₂ m₃) (t : ℂ) (x g : Idx m₁ m₂ m₃ → ℂ)
    (h : contract (T.tauZ (Complex.exp t)) (shiftV T t x) *ᵥ g = 0) : T.Lt t x *ᵥ shiftV T (-t) g = 0 := by
  rw [Lt_eq_conj, ← mulVec_mulVec, ← mulVec_mulVec]
  have e1 : diagonal (shift T t) *ᵥ shiftV T (-t) g = g := by
    funext a
    simp only [mulVec_diagonal, shiftV, shift]
    rw [← mul_assoc, ← Complex.exp_add]; simp
  have e2 : (fun a => shift T t a * x a) = shiftV T t x := rfl
  rw [e1, e2, h, mulVec_zero]

/-- **values of an eigenform on a polynomial kernel field** -/
theorem pv_lam_field {k : ℕ} {f : Fin k → 𝕂} (φ : specAlg f →ₐ[ℂ] ℂ) {p : ZX m₁ m₂ m₃ → ℂ}
    (hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = p o) (ED : EigenData T) (hlam : ∀ s a, lamC ED s a ∈ specAlg f)
    (u : Fin ED.n) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hm : ED.lam u (toBar fun a => algebraMap _ Kz (Y a)) ∈ specAlg f) :
    φ ⟨_, hm⟩ = ∑ a, lamV ED hlam φ u a * MvPolynomial.eval p (Y a) := by
  have he : ED.lam u (toBar fun a => algebraMap _ Kz (Y a)) = ∑ a, lamC ED u a * polyBar' (Y a) :=
    S3.GPt.lam_toBar_eq_sum ED u Y
  have hm' : ∀ a, lamC ED u a * polyBar' (Y a) ∈ specAlg f := fun a => mul_mem (hlam u a) (polyBar'_mem f (Y a))
  have h1 := pv_congr φ he hm (Subalgebra.sum_mem _ fun a _ => hm' a)
  rw [pv_sum φ _ _ hm'] at h1
  show pv φ _ hm = _
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pv_mul φ _ _ (hlam u a) (polyBar'_mem f (Y a)), pv_polyBar φ hφ]
  rfl

theorem lam_field_mem {k : ℕ} {f : Fin k → 𝕂} (ED : EigenData T) (hlam : ∀ s a, lamC ED s a ∈ specAlg f)
    (u : Fin ED.n) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    ED.lam u (toBar fun a => algebraMap _ Kz (Y a)) ∈ specAlg f := by
  rw [show ED.lam u (toBar fun a => algebraMap _ Kz (Y a)) = ∑ a, lamC ED u a * polyBar' (Y a) from
    S3.GPt.lam_toBar_eq_sum ED u Y]
  exact Subalgebra.sum_mem _ fun a _ => mul_mem (hlam u a) (polyBar'_mem f (Y a))

end S45

end Circle
