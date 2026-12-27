import P.S45.BranchLibQBase
import P.S45.BranchLibQTanLocal

/-!
# B3.9(b): tangency from the local construction (`tangencyAt_local`)

On a sub-chart where every point is good (`generic_package_T`), with `f` (in `z` and list `i`, irreducible)
vanishing on the graph: the family `famφ` near a base point of constant Hessian rank lies in `f = 0`, has injective
derivative and satisfies the tangency at its maximal-rank points; `dvd_of_family` and `tangencyAt_of_dense` give the
tangency for `f` everywhere.
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {H : FocalChart m₁ m₂ m₃}

set_option maxHeartbeats 4000000 in
theorem tangencyAt_local (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hn : Nonempty3 m₁ m₂ m₃)
    (hc1 : twoR T = twoK T + 2) (hH : IsFocalChart T Rsp H) (hsep : Sep H) {v₁ : Idx m₁ m₂ m₃ → ℂ}
    (hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpk : ∀ t v, (H.sub_Q v₁ δ₀).Pt t v → H.Pt t v ∧ ∃ Q : GoodPt H T t v, Hess2 H T t v Q.ρ₀ ∧
      ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ H.Kker T t v) ∧
        (∀ j, H.nu t v (vs j) = Pi.single j 1) ∧ Ident1 H T t v Q.ρ₀ vs)
    (i : Fin 3) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList i f) (hirr : Irreducible f)
    (hvanG : ∀ t v, (H.sub_Q v₁ δ₀).Pt t v → Fev T t f (H.y t v) = 0) : TangencyAt T f i := by
  classical
  obtain ⟨t₀, v₀, hpt0, δG, hδG, hGF⟩ := gauss_base hHol hGauss hn hH i hv₁ hδ₀ (fun t v h => (hpk t v h).1)
  obtain ⟨hPt0, Q₀, H2₀, vs₀, hvs₀, hνvs₀, h1₀⟩ := hpk t₀ v₀ hpt0
  obtain ⟨S, hSd, hS0, hSev⟩ := kernel_sections hn hH hPt0 vs₀ hvs₀
  set q₀ : NRi hn → ℂ := fun b => v₀ b.1
  have hq₀ : gE hn ℂ *ᵥ q₀ = v₀ := gE_mulVec_restrict hn hpt0.2.2.1
  -- constants
  have hbox0 := pt_mem_box H hPt0
  rw [mem_box_iff] at hbox0
  set μ := min (H.ε - ‖t₀‖) (H.ρ - ‖v₀ - H.v₀‖)
  have hb1 : ‖t₀‖ < H.ε := hbox0.1
  have hb2 : ‖v₀ - H.v₀‖ < H.ρ := hbox0.2
  have hμ : 0 < μ := lt_min (by linarith) (by linarith)
  have hv01 : ‖v₀ - v₁‖ < δ₀ := hpt0.2.2.2
  have hν₁ : 0 < δ₀ - ‖v₀ - v₁‖ := by linarith
  set δ' := min δG (min (μ / 3) ((δ₀ - ‖v₀ - v₁‖) / 4))
  have hδ' : 0 < δ' := lt_min hδG (lt_min (by linarith) (by linarith))
  have hδ'G : δ' ≤ δG := min_le_left _ _
  have hδ'μ : δ' ≤ μ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'ν : δ' ≤ (δ₀ - ‖v₀ - v₁‖) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hμε : μ ≤ H.ε - ‖t₀‖ := min_le_left _ _
  have hμρ : μ ≤ H.ρ - ‖v₀ - H.v₀‖ := min_le_right _ _
  -- the parametrization
  set Lz : ℂ × (NRi hn → ℂ) × (Fin 2 → ℂ) → ℂ × (Idx m₁ m₂ m₃ → ℂ) := fun w => (w.1, gE hn ℂ *ᵥ w.2.1)
  have hLz : Continuous Lz := continuous_fst.prodMk
    ((Matrix.mulVecLin (gE hn ℂ)).toContinuousLinearMap.continuous.comp (continuous_fst.comp continuous_snd))
  set w₀ : ℂ × (NRi hn → ℂ) × (Fin 2 → ℂ) := (t₀, q₀, 0)
  have hLz0 : Lz w₀ = (t₀, v₀) := by simp [Lz, w₀, hq₀]
  set wN : ℂ × (NRi hn → ℂ) × (Fin 2 → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun w =>
    w.2.2 0 • nsec H S i (i + 1) (Lz w) + w.2.2 1 • nsec H S i (i + 2) (Lz w)
  have hX : ∀ w, famX H hn S i w = H.y w.1 (gE hn ℂ *ᵥ w.2.1) + wN w := fun w => by
    simp only [famX, wN, Lz]; abel
  have hwN0 : wN w₀ = 0 := by simp [wN, w₀]
  have hwNc : ContinuousAt (fun w => FocalChart.projL i (wN w)) w₀ := by
    have hn' : ∀ m, ContinuousAt (fun w => nsec H S i m (Lz w)) w₀ := fun m => by
      have hdn : DifferentiableAt ℂ (nsec H S i m) (Lz w₀) := by
        rw [hLz0]
        have hb : (t₀, v₀) ∈ box H := pt_mem_box H hPt0
        have hnu : ∀ b, DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => H.nu z.1 z.2 (S b z) i) (t₀, v₀) :=
          fun b => differentiableAt_nu hHol hH hb (hSd b _ hb) i
        exact ((hnu i).smul (hSd m _ hb)).sub ((hnu m).smul (hSd i _ hb))
      exact hdn.continuousAt.comp hLz.continuousAt
    have hc : ∀ r : Fin 2, ContinuousAt (fun w : ℂ × (NRi hn → ℂ) × (Fin 2 → ℂ) => w.2.2 r) w₀ := fun r =>
      ((continuous_apply r).comp (continuous_snd.comp continuous_snd)).continuousAt
    exact (projLL i).continuous.continuousAt.comp (((hc 0).smul (hn' _)).add ((hc 1).smul (hn' _)))
  -- the neighbourhood
  have hE1 : ∀ᶠ w in 𝓝 w₀, 0 < ‖(Lz w).1‖ ∧ ‖(Lz w).1‖ < δ₀ ∧ ‖(Lz w).2 - v₁‖ < δ₀ ∧
      ‖(Lz w).1 - t₀‖ < δ' ∧ ‖(Lz w).2 - v₀‖ < δ' := by
    have hopen : IsOpen {z : ℂ × (Idx m₁ m₂ m₃ → ℂ) | 0 < ‖z.1‖ ∧ ‖z.1‖ < δ₀ ∧ ‖z.2 - v₁‖ < δ₀ ∧
        ‖z.1 - t₀‖ < δ' ∧ ‖z.2 - v₀‖ < δ'} := by
      have c1 : Continuous fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ‖z.1‖ := continuous_fst.norm
      have c2 : Continuous fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ‖z.2 - v₁‖ := (continuous_snd.sub continuous_const).norm
      have c3 : Continuous fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ‖z.1 - t₀‖ := (continuous_fst.sub continuous_const).norm
      have c4 : Continuous fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ‖z.2 - v₀‖ := (continuous_snd.sub continuous_const).norm
      exact (isOpen_lt (continuous_const (y := (0 : ℝ))) c1).inter ((isOpen_lt c1 (continuous_const (y := δ₀))).inter
        ((isOpen_lt c2 (continuous_const (y := δ₀))).inter ((isOpen_lt c3 (continuous_const (y := δ'))).inter
          (isOpen_lt c4 (continuous_const (y := δ'))))))
    have hmem : Lz w₀ ∈ {z : ℂ × (Idx m₁ m₂ m₃ → ℂ) | 0 < ‖z.1‖ ∧ ‖z.1‖ < δ₀ ∧ ‖z.2 - v₁‖ < δ₀ ∧
        ‖z.1 - t₀‖ < δ' ∧ ‖z.2 - v₀‖ < δ'} := by
      rw [hLz0]; exact ⟨hpt0.1, hpt0.2.1, hpt0.2.2.2, by simpa using hδ', by simpa using hδ'⟩
    exact hLz.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)
  have hE2 : ∀ᶠ w in 𝓝 w₀, (Lz w).1 ≠ 0 → (Lz w).2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      ∀ a, S a (Lz w) ∈ H.Kker T (Lz w).1 (Lz w).2 := by
    have := hLz.continuousAt (x := w₀)
    rw [ContinuousAt, hLz0] at this
    exact this.eventually hSev
  have hE3 : ∀ᶠ w in 𝓝 w₀, ‖FocalChart.projL i (wN w)‖ < δ' := by
    have h := hwNc
    rw [ContinuousAt, hwN0, show FocalChart.projL i (0 : Idx m₁ m₂ m₃ → ℂ) = 0 from by
      rw [← projLL_apply, map_zero]] at h
    exact h.eventually (Metric.ball_mem_nhds (0 : Idx m₁ m₂ m₃ → ℂ) hδ' |> fun hb => by
      filter_upwards [hb] with x hx; simpa [dist_zero_right] using hx)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hE1.and (hE2.and hE3))
  set U := Metric.ball w₀ r
  -- the facts at a point of `U`
  have good : ∀ u ∈ U, ∃ (hPt : H.Pt (Lz u).1 (Lz u).2) (Q : GoodPt H T (Lz u).1 (Lz u).2),
      wN u ∈ H.Kker T (Lz u).1 (Lz u).2 ∧ H.nu (Lz u).1 (Lz u).2 (wN u) i = 0 ∧
      (Lz u).2 + FocalChart.projL i (wN u) ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧
      (Lz u).2 + FocalChart.projL i (wN u) ∈ slice H (Lz u).1 ∧
      H.p (Lz u).1 ((Lz u).2 + FocalChart.projL i (wN u)) i =
        H.p (Lz u).1 (Lz u).2 i + Fp H (Lz u).1 i (Lz u).2 (FocalChart.projL i (wN u)) ∧
      (∀ e ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
        Fp H (Lz u).1 i ((Lz u).2 + FocalChart.projL i (wN u)) e = Fp H (Lz u).1 i (Lz u).2 e) ∧
      (∀ v'' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
        ‖v'' - ((Lz u).2 + FocalChart.projL i (wN u))‖ < δ' → Fev T (Lz u).1 f (H.y (Lz u).1 v'') = 0) := by
    intro u hu
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := hball hu
    set t := (Lz u).1
    set v := (Lz u).2
    have hvE : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := gE_mulVec_mem hn _
    have hsp : (H.sub_Q v₁ δ₀).Pt t v := ⟨h1, h2, hvE, h3⟩
    obtain ⟨hPt, Q, H2, vs, hvs, hνvs, h1v⟩ := hpk t v hsp
    have hSK := h6 (norm_pos_iff.1 h1) hvE
    have hw : wN u ∈ H.Kker T t v :=
      GoodPt.Kker_add (GoodPt.Kker_smul _ (nsec_mem S i _ hSK)) (GoodPt.Kker_smul _ (nsec_mem S i _ hSK))
    have hwi : H.nu t v (wN u) i = 0 := by
      have e1 := nsec_nu (H := H) S i (i + 1) (Lz u)
      have e2 := nsec_nu (H := H) S i (i + 2) (Lz u)
      show H.nu t v (u.2.2 0 • nsec H S i (i + 1) (Lz u) + u.2.2 1 • nsec H S i (i + 2) (Lz u)) i = 0
      rw [← nuL_apply_Q, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, nuL_apply_Q,
        nuL_apply_Q]
      rw [show H.nu t v (nsec H S i (i + 1) (Lz u)) i = 0 from e1, show H.nu t v (nsec H S i (i + 2) (Lz u)) i = 0 from e2]
      simp
    have hker := gfn_kernel hn hH hsep hHol hPt Q H2 hvs hνvs h1v i hw hwi
    have hGF' : ∀ lam : Idx m₁ m₂ m₃ → ℂ, (∀ β, fderiv ℂ (fun q => fderiv ℂ (gfn H hn i t) q β) v lam = 0) →
        ‖lam‖ < δ' → ∀ β, fderiv ℂ (gfn H hn i t) (v + lam) β = fderiv ℂ (gfn H hn i t) v β :=
      fun lam hl hn' => hGF t v (lt_of_lt_of_le h4 hδ'G) (lt_of_lt_of_le h5 hδ'G) lam hl (lt_of_lt_of_le hn' hδ'G)
    have hslice : ∀ lam : Idx m₁ m₂ m₃ → ℂ, ‖lam‖ < δ' → v + lam ∈ slice H t := fun lam hl => by
      show (t, v + lam) ∈ box H
      rw [mem_box_iff]
      constructor
      · calc ‖t‖ = ‖t₀ + (t - t₀)‖ := by congr 1; abel
          _ ≤ ‖t₀‖ + ‖t - t₀‖ := norm_add_le _ _
          _ < H.ε := by linarith
      · calc ‖v + lam - H.v₀‖ = ‖(v₀ - H.v₀) + (v - v₀) + lam‖ := by congr 1; abel
          _ ≤ ‖v₀ - H.v₀‖ + ‖v - v₀‖ + ‖lam‖ := norm_add₃_le
          _ < H.ρ := by linarith
    obtain ⟨hp, hFp⟩ := fibre_move hn hH hHol hPt i hGF' hslice (projL_mem_E hn i _) hker h7
    refine ⟨hPt, Q, hw, hwi, Submodule.add_mem _ hvE (projL_mem_E hn i _), hslice _ h7, hp, hFp, ?_⟩
    intro v'' hv'' hd
    refine hvanG t v'' ⟨h1, h2, hv'', ?_⟩
    calc ‖v'' - v₁‖ = ‖(v'' - (v + FocalChart.projL i (wN u))) + FocalChart.projL i (wN u) + (v - v₀) + (v₀ - v₁)‖ := by
          congr 1; abel
      _ ≤ ‖v'' - (v + FocalChart.projL i (wN u))‖ + ‖FocalChart.projL i (wN u)‖ + ‖v - v₀‖ + ‖v₀ - v₁‖ := by
          have e1 := norm_add_le (v'' - (v + FocalChart.projL i (wN u)) + FocalChart.projL i (wN u) + (v - v₀))
            (v₀ - v₁)
          have e2 := norm_add_le (v'' - (v + FocalChart.projL i (wN u)) + FocalChart.projL i (wN u)) (v - v₀)
          have e3 := norm_add_le (v'' - (v + FocalChart.projL i (wN u))) (FocalChart.projL i (wN u))
          linarith
      _ < δ₀ := by linarith
  -- the family
  set φ := famφ T H hn S i
  have hφd : DifferentiableOn ℂ φ U := fun u hu => by
    obtain ⟨hPt, -⟩ := good u hu
    have hb := pt_mem_box H hPt
    exact (differentiableAt_famφ hHol hn hH i hb (fun a => hSd a _ hb)).differentiableWithinAt
  have hevalF : ∀ u, ∀ g : MvPolynomial (ZX m₁ m₂ m₃) ℂ, eval (φ u) g = evalZX (Complex.exp u.1,
      fun a => shf T u.1 a * (H.y (Lz u).1 (Lz u).2 + wN u) a) g := fun u g => by
    show eval (fun o => Option.elim o (Complex.exp u.1) (fun a => shf T u.1 a * famX H hn S i u a)) g = _
    rw [hX u]; rfl
  have hvan : ∀ u ∈ U, eval (φ u) f = 0 := by
    intro u hu
    obtain ⟨hPt, Q, hw, hwi, hv'E, hv's, hp, hFp, hvan'⟩ := good u hu
    rw [hevalF]
    have := hvan' _ hv'E (by simpa using hδ')
    rw [← this]
    refine evalZX_congr_list hf _ fun a ha => ?_
    show shf T u.1 a * _ = shf T u.1 a * _
    rw [← y_list_eq hwi hp a ha]
  have hinj := fam_fderiv_injective hHol hn hH hsep (S := S) i (t₀ := t₀) (q₀ := q₀) (by rw [hq₀]; exact hPt0)
    (fun a => by rw [hq₀]; exact hSd a _ (pt_mem_box H hPt0)) (fun a => by rw [hq₀, hS0]; exact hνvs₀ a)
  have hdim : Module.finrank ℂ (ℂ × (NRi hn → ℂ) × (Fin 2 → ℂ)) + 1 = Fintype.card (ZX m₁ m₂ m₃) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fin_fun, Fintype.card_option]
    have := card_NRi hn
    omega
  have hdvd := dvd_of_family Metric.isOpen_ball (convex_ball w₀ r).isPreconnected hφd (Metric.mem_ball_self hr)
    hinj hdim hirr hvan
  set Spts : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)) := (fun u => (φ u none, fun a => φ u (some a))) '' U
  refine tangencyAt_of_dense T i Spts (fun g hg => hdvd g fun u hu => ?_) ?_ ?_
  · have := hg _ ⟨u, hu, rfl⟩
    rw [← this]; rfl
  · rintro _ ⟨u, hu, rfl⟩; exact Complex.exp_ne_zero _
  · rintro _ ⟨u, hu, rfl⟩ hrk h hh
    obtain ⟨hPt, Q, hw, hwi, hv'E, hv's, hp, hFp, hvan'⟩ := good u hu
    set X := H.y (Lz u).1 (Lz u).2 + wN u
    have hpt_eq : (φ u none, fun a => φ u (some a)) = (Complex.exp u.1, fun a => shf T u.1 a * X a) := by
      show (Complex.exp u.1, fun a => shf T u.1 a * famX H hn S i u a) = _
      rw [hX u]
    beta_reduce at hrk hh ⊢
    rw [hpt_eq] at hrk hh ⊢
    have hk := ker_Lt_of (T := T) u.1 X h hh
    have hrk' : (T.Lt u.1 X).rank = twoR T := by rw [rank_Lt_eq]; exact hrk
    obtain ⟨-, hki⟩ := kernel_of_max hH hPt Q hc1 hw hwi hrk' hk
    have := tan_point hn hH hf hwi hv'E hv's hp hFp hδ' hvan' hki
    convert this using 2
    funext a
    simp only [shf]
    field_simp
    rw [mul_comm (T.startOf a : ℂ)]

end S3Q
