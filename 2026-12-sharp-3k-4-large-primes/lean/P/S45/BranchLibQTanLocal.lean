import P.S45.BranchLibQBase
import P.S45.BranchLibQTanFam2

/-!
# B3.9(b): the local construction

* `gauss_base`: a point `(t₀, v₀)` of a sub-chart near which the Hessian of `gfn` has constant rank, with the
  uniform linear-fibre radius of `GaussLinearFibre`;
* `kernel_sections`: holomorphic kernel sections through given lifts (`kv`).
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {H : FocalChart m₁ m₂ m₃}

theorem sub_pt_iff {v₁ : Idx m₁ m₂ m₃ → ℂ} {δ : ℝ} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} :
    (H.sub_Q v₁ δ).Pt t v ↔ 0 < ‖t‖ ∧ ‖t‖ < δ ∧ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧ ‖v - v₁‖ < δ :=
  Iff.rfl

theorem gfn_entry_P (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H) (i : Fin 3)
    {s : ℂ} {u : Idx m₁ m₂ m₃ → ℂ} (hu : (s, projPi hn u) ∈ box H) (α β : Idx m₁ m₂ m₃) :
    fderiv ℂ (fun q => fderiv ℂ (gfn H hn i s) q (Pi.single β 1)) (projPi hn u) (Pi.single α 1) =
      fderiv ℂ (fun q => fderiv ℂ (gfn H hn i s) q (Pi.single β 1)) u (Pi.single α 1) := by
  have hPP : projPi hn (projPi hn u) = projPi hn u := projPi_of_mem hn (projPi_mem hn u)
  rw [gfn_fderiv2 hHol hn hH i (by rw [hPP]; exact hu), gfn_fderiv2 hHol hn hH i hu, hPP]

set_option maxHeartbeats 800000 in
theorem gauss_base (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hn : Nonempty3 m₁ m₂ m₃)
    (hH : IsFocalChart T Rsp H) (i : Fin 3) {v₁ : Idx m₁ m₂ m₃ → ℂ}
    (hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsubPt : ∀ t v, (H.sub_Q v₁ δ₀).Pt t v → H.Pt t v) :
    ∃ t₀ v₀, (H.sub_Q v₁ δ₀).Pt t₀ v₀ ∧ ∃ δG > 0, ∀ (s : ℂ) (q : Idx m₁ m₂ m₃ → ℂ), ‖s - t₀‖ < δG → ‖q - v₀‖ < δG →
      ∀ lam : Idx m₁ m₂ m₃ → ℂ, (∀ β, fderiv ℂ (fun q' => fderiv ℂ (gfn H hn i s) q' β) q lam = 0) → ‖lam‖ < δG →
        ∀ β, fderiv ℂ (gfn H hn i s) (q + lam) β = fderiv ℂ (gfn H hn i s) q β := by
  classical
  set B : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)) := {w | 0 < ‖w.1‖ ∧ ‖w.1‖ < δ₀ ∧ ‖projPi hn w.2 - v₁‖ < δ₀}
  have c1 : Continuous fun w : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ‖w.1‖ := continuous_fst.norm
  have c2 : Continuous fun w : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ‖projPi hn w.2 - v₁‖ :=
    (((projPi hn).continuous.comp continuous_snd).sub continuous_const).norm
  have hBopen : IsOpen B :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) c1).inter ((isOpen_lt c1 (continuous_const (y := δ₀))).inter
      (isOpen_lt c2 (continuous_const (y := δ₀))))
  have hBsub : ∀ w ∈ B, (H.sub_Q v₁ δ₀).Pt w.1 (projPi hn w.2) := fun w hw => ⟨hw.1, hw.2.1, projPi_mem hn _, hw.2.2⟩
  have hBdom : ∀ w ∈ B, (w.1, projPi hn w.2) ∈ box H := fun w hw => pt_mem_box H (hsubPt _ _ (hBsub w hw))
  have hBne : B.Nonempty := ⟨(((δ₀ / 2 : ℝ) : ℂ), v₁), by
    refine ⟨?_, ?_, ?_⟩
    · simp [abs_of_pos hδ₀]; linarith
    · simp [abs_of_pos hδ₀]; linarith
    · simp [projPi_of_mem hn hv₁, hδ₀]⟩
  set M : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun w =>
    Matrix.of fun α β => fderiv ℂ (fun q => fderiv ℂ (gfn H hn i w.1) q (Pi.single β 1)) w.2 (Pi.single α 1)
  have hMc : ∀ α β, ContinuousOn (fun w => M w α β) B := fun α β =>
    (continuousOn_gfn_entry hHol hn hH i α β).mono fun w hw => hBdom w hw
  obtain ⟨m, x₀, hx₀B, hWopen, hx₀W, hWrank⟩ := exists_const_rank hBopen hBne hMc
  set W := {x ∈ B | m ≤ (M x).rank}
  set t₀ := x₀.1
  set v₀ := projPi hn x₀.2
  have hMP : ∀ w ∈ B, M (w.1, projPi hn w.2) = M w := fun w hw => by
    ext α β; exact gfn_entry_P hHol hn hH i (hBdom w hw) α β
  have hw₀B : (t₀, v₀) ∈ B := by
    refine ⟨hx₀B.1, hx₀B.2.1, ?_⟩
    show ‖projPi hn (projPi hn x₀.2) - v₁‖ < δ₀
    rw [projPi_of_mem hn (projPi_mem hn _)]; exact hx₀B.2.2
  have hw₀W : (t₀, v₀) ∈ W := ⟨hw₀B, by rw [hMP x₀ hx₀B]; exact hx₀W.2⟩
  have hdiff : DifferentiableOn ℂ (fun w : ℂ × (Idx m₁ m₂ m₃ → ℂ) => gfn H hn i w.1 w.2) W :=
    (differentiableOn_gfn (H := H) hn hH i).mono fun w hw => hBdom w hw.1
  obtain ⟨δG, hδG, hGF⟩ := hGauss (Idx m₁ m₂ m₃) (gfn H hn i) W m hWopen hdiff (fun w hw => hWrank w hw)
    (t₀, v₀) hw₀W
  have hpt₀ := hBsub _ hw₀B
  have hPv : projPi hn v₀ = v₀ := projPi_of_mem hn (projPi_mem hn _)
  simp only [hPv] at hpt₀
  exact ⟨t₀, v₀, hpt₀, δG, hδG, hGF⟩

/-- holomorphic kernel sections through given vectors of `K` -/
theorem kernel_sections (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H) {t₀ : ℂ}
    {v₀ : Idx m₁ m₂ m₃ → ℂ} (hpt : H.Pt t₀ v₀) (g : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (hg : ∀ a, g a ∈ H.Kker T t₀ v₀) :
    ∃ S : Fin 3 → ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ,
      (∀ a, ∀ z ∈ box H, DifferentiableAt ℂ (S a) z) ∧ (∀ a, S a (t₀, v₀) = g a) ∧
      ∀ᶠ z in 𝓝 (t₀, v₀), z.1 ≠ 0 → z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
        ∀ a, S a z ∈ H.Kker T z.1 z.2 := by
  have ht₀ : t₀ ≠ 0 := norm_pos_iff.1 hpt.1
  obtain ⟨J, -, hδ, hr⟩ := exists_block hn hH hpt
  choose e he using fun a => exists_kv T hn (z := (t₀, v₀)) hpt.2.2.1 ht₀ hδ ((mem_Kker_iff H T t₀ v₀ _).1 (hg a))
  refine ⟨fun a z => kv T hn J z (pu H z) (e a), fun a z hz => ?_, fun a => (he a).symm, ?_⟩
  · have h1 : DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (z, pu H z)) z :=
      differentiableAt_id.prodMk (differentiableAt_pu hH hz)
    have h2 := (contDiffAt_kv T hn J 1 (e a) (z, pu H z)).differentiableAt one_ne_zero
    exact DifferentiableAt.comp (g := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => kv T hn J x.1 x.2 (e a))
      (f := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (z, pu H z)) z h2 h1
  · filter_upwards [hr] with z hz hz1 hz2 a
    obtain ⟨h1, h2⟩ := hz hz1 hz2
    exact (mem_Kker_iff H T z.1 z.2 _).2 (kv_ker T hn (z := z) hz2 hz1 h1 h2 (e a))

end S3Q
