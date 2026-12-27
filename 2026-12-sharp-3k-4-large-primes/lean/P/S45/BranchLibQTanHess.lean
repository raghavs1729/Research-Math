import P.S45.BranchLibQBase
import P.S45.BranchLibQTanCalc

/-!
# B3.9(b): the Hessian of the graph function and the linear fibres

`gfn H hn i s u = p_i(s, Π u)` (`Π` the projection to `E` along the `e_l`): a holomorphic family on an open set
of `ℂ × ℂ^Idx` whose second derivatives in `u` are those of `p_i` along `E` (`gfn_fderiv2`), jointly continuous
(`continuousOn_gfn_entry`). At a good point, `π_i w` is in the Hessian kernel for `w ∈ K ∩ ker ν_i`
(`gfn_kernel`, from the first identity of B3.7 (3) and the second-order product structure). With the linear-fibre
property (`GaussLinearFibre`) the graph contains `y_i + w_i` with the same conormal (`fibre_move`).
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {H : FocalChart m₁ m₂ m₃}

/-- the graph function in the coordinates `Π u` -/
def gfn (H : FocalChart m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (i : Fin 3) : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ :=
  fun s u => H.p s (projPi hn u) i

theorem gfn_fderiv (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H) (i : Fin 3) {s : ℂ}
    {u : Idx m₁ m₂ m₃ → ℂ} (hu : projPi hn u ∈ slice H s) (β : Idx m₁ m₂ m₃ → ℂ) :
    fderiv ℂ (gfn H hn i s) u β = Fp H s i (projPi hn u) (projPi hn β) := by
  have hf : DifferentiableAt ℂ (fun v => H.p s v i) (projPi hn u) :=
    (differentiableOn_pi_slice hH s i _ hu).differentiableAt ((isOpen_slice s).mem_nhds hu)
  have h := hf.hasFDerivAt.comp u (projPi hn).hasFDerivAt
  rw [show gfn H hn i s = (fun v => H.p s v i) ∘ projPi hn from rfl, h.fderiv]
  rfl

theorem gfn_fderiv2 (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H) (i : Fin 3)
    {s : ℂ} {u : Idx m₁ m₂ m₃ → ℂ} (hu : projPi hn u ∈ slice H s) (α β : Idx m₁ m₂ m₃ → ℂ) :
    fderiv ℂ (fun q => fderiv ℂ (gfn H hn i s) q β) u α =
      -H.d2G s (projPi hn u) i (projPi hn α) (projPi hn β) := by
  have hnb : ∀ᶠ q in 𝓝 u, projPi hn q ∈ slice H s :=
    (projPi hn).continuous.continuousAt.preimage_mem_nhds ((isOpen_slice s).mem_nhds hu)
  have heq : (fun q => fderiv ℂ (gfn H hn i s) q β) =ᶠ[𝓝 u] fun q => Fp H s i (projPi hn q) (projPi hn β) := by
    filter_upwards [hnb] with q hq; exact gfn_fderiv hn hH i hq β
  rw [heq.fderiv_eq, d2G_eq, neg_neg]
  have hd : DifferentiableAt ℂ (fun v => Fp H s i v (projPi hn β)) (projPi hn u) :=
    (differentiableAt_Fp hHol hH hu i).clm_apply (differentiableAt_const _)
  have h := hd.hasFDerivAt.comp u (projPi hn).hasFDerivAt
  rw [show (fun q => Fp H s i (projPi hn q) (projPi hn β)) = (fun v => Fp H s i v (projPi hn β)) ∘ projPi hn from rfl,
    h.fderiv]
  show fderiv ℂ (fun v => Fp H s i v (projPi hn β)) (projPi hn u) (projPi hn α) = _
  rw [fderiv_clm_apply_const (differentiableAt_Fp hHol hH hu i)]

/-- joint holomorphy of the second derivatives -/
theorem continuousOn_d2G (hHol : HolFDeriv) (hH : IsFocalChart T Rsp H) (i : Fin 3) (a b : Idx m₁ m₂ m₃ → ℂ) :
    ContinuousOn (fun w : ℂ × (Idx m₁ m₂ m₃ → ℂ) => H.d2G w.1 w.2 i a b) (box H) := by
  set F2 : ℂ × (Idx m₁ m₂ m₃ → ℂ) → ℂ := fun w => H.p w.1 w.2 i
  have hF2 : DifferentiableOn ℂ F2 (box H) := fun w hw =>
    ((differentiableAt_pi.1 (differentiableAt_pu hH hw)) i).differentiableWithinAt
  have hF2' := differentiableOn_fderiv hHol (isOpen_box H) hF2
  set ψ : ℂ × (Idx m₁ m₂ m₃ → ℂ) → ℂ := fun w => fderiv ℂ F2 w (0, b)
  have hψ : DifferentiableOn ℂ ψ (box H) := fun w hw =>
    (((hF2' w hw).differentiableAt ((isOpen_box H).mem_nhds hw)).clm_apply
      (differentiableAt_const _)).differentiableWithinAt
  have hψ' := differentiableOn_fderiv hHol (isOpen_box H) hψ
  have hc : ContinuousOn (fun w => -fderiv ℂ ψ w (0, a)) (box H) := fun w hw =>
    (((hψ' w hw).differentiableAt ((isOpen_box H).mem_nhds hw)).clm_apply
      (differentiableAt_const _)).continuousAt.neg.continuousWithinAt
  refine hc.congr fun w hw => ?_
  obtain ⟨s, v⟩ := w
  have hv : v ∈ slice H s := hw
  have hin : HasFDerivAt (fun v' : Idx m₁ m₂ m₃ → ℂ => (s, v')) (ContinuousLinearMap.inr ℂ ℂ (Idx m₁ m₂ m₃ → ℂ)) v :=
    (hasFDerivAt_const s v).prodMk (hasFDerivAt_id v)
  have hFp : ∀ v' ∈ slice H s, Fp H s i v' b = fderiv ℂ F2 (s, v') (0, b) := fun v' hv' => by
    have h1 : DifferentiableAt ℂ F2 (s, v') := (hF2 _ hv').differentiableAt ((isOpen_box H).mem_nhds hv')
    have h2 := h1.hasFDerivAt.comp v' (hin.congr_of_eventuallyEq (by rfl) |> fun h => by
      exact (hasFDerivAt_const s v').prodMk (hasFDerivAt_id v'))
    rw [Fp, show (fun u => H.p s u i) = F2 ∘ (fun v'' => (s, v'')) from rfl, h2.fderiv]
    rfl
  rw [d2G_eq, ← fderiv_clm_apply_const (differentiableAt_Fp hHol hH hv i)]
  have heq : (fun v' => Fp H s i v' b) =ᶠ[𝓝 v] fun v' => ψ (s, v') := by
    filter_upwards [(isOpen_slice s).mem_nhds hv] with v' hv'; exact hFp v' hv'
  rw [heq.fderiv_eq]
  have h3 := ((hψ _ hw).differentiableAt ((isOpen_box H).mem_nhds hw)).hasFDerivAt.comp v hin
  rw [show (fun v' => ψ (s, v')) = ψ ∘ (fun v'' => (s, v'')) from rfl, h3.fderiv]
  rfl

/-- the Hessian entries of `gfn`, as functions of `(s, u)` -/
theorem continuousOn_gfn_entry (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H)
    (i : Fin 3) (α β : Idx m₁ m₂ m₃) :
    ContinuousOn (fun w : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      fderiv ℂ (fun q => fderiv ℂ (gfn H hn i w.1) q (Pi.single β 1)) w.2 (Pi.single α 1))
      {w | (w.1, projPi hn w.2) ∈ box H} := by
  have hc := (continuousOn_d2G hHol hH i (projPi hn (Pi.single α 1)) (projPi hn (Pi.single β 1))).comp
    (continuous_fst.prodMk ((projPi hn).continuous.comp continuous_snd)).continuousOn
    (fun w (hw : w ∈ {w : ℂ × (Idx m₁ m₂ m₃ → ℂ) | (w.1, projPi hn w.2) ∈ box H}) => hw)
  refine hc.neg.congr fun w hw => ?_
  exact gfn_fderiv2 hHol hn hH i hw _ _

theorem isOpen_gfn_dom (hn : Nonempty3 m₁ m₂ m₃) :
    IsOpen {w : ℂ × (Idx m₁ m₂ m₃ → ℂ) | (w.1, projPi hn w.2) ∈ box H} :=
  (isOpen_box H).preimage (continuous_fst.prodMk ((projPi hn).continuous.comp continuous_snd))

theorem differentiableOn_gfn (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H) (i : Fin 3) :
    DifferentiableOn ℂ (fun w : ℂ × (Idx m₁ m₂ m₃ → ℂ) => gfn H hn i w.1 w.2)
      {w | (w.1, projPi hn w.2) ∈ box H} := fun w hw => by
  have h1 := (differentiableAt_pi.1 (differentiableAt_pu hH hw)) i
  have h2 : DifferentiableAt ℂ (fun w : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (w.1, projPi hn w.2)) w :=
    differentiableAt_fst.prodMk ((projPi hn).differentiableAt.comp w differentiableAt_snd)
  exact (h1.comp w h2).differentiableWithinAt

end S3Q
