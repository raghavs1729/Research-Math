import P.S45.BranchLibQBase
import P.S45.BranchLibQChartKernel

/-!
# B3.5 `normalMaps`, pointwise (w2-a6.tex, "Central commutators on the graph", eq. (w2-detrho))

At a chart point `(t, v)` of a chart with the product structure (`hsep`, the conclusion of B3.4) where `τ(t)` does
not vanish on `K × K × K` (`NondegPt`):

* `ν` (`G.nu t v`) is linear, `ν(e_l) = δ_l`, and its kernel is the tangent space of the graph
  (`mem_Ttan_iff`; this uses the product structure: `∂_w p_i = ∂_{w_i} p_i`);
* `normalMaps_pt`: there is `ρ₀ ≠ 0` with (i)–(vi) of `normalMaps` at the point; `rho_unique`: any `ρ`
  with (ii) at the point equals `ρ₀`.
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ}

/-! ### abstract lemmas -/

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ}

theorem _root_.S3.Alt3.tau_uComb_Q (h : Alt3 τ) (w : Fin 3 → V) (a b c : Fin 3 → ℂ) :
    τ (uComb w a) (uComb w b) (uComb w c) = τ (w 0) (w 1) (w 2) * det3 a b c := by
  have e1 : τ (w 0) (w 2) (w 1) = -τ (w 0) (w 1) (w 2) := h.h23 _ _ _
  have e2 : τ (w 1) (w 0) (w 2) = -τ (w 0) (w 1) (w 2) := h.h12 _ _ _
  have e3 : τ (w 1) (w 2) (w 0) = τ (w 0) (w 1) (w 2) := h.cyc _ _ _
  have e4 : τ (w 2) (w 0) (w 1) = τ (w 0) (w 1) (w 2) := h.cyc' _ _ _
  have e5 : τ (w 2) (w 1) (w 0) = -τ (w 0) (w 1) (w 2) := by rw [h.h12, e3]
  simp only [uComb_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h.self12, h.self13, h.self23, e1, e2, e3, e4, e5, det3]
  ring

variable {y : V} {u : Fin 3 → V}

/-- `τ(d, k₁, k₂) = τ(νd, νk₁, νk₂)` on `V × K × K` -/
theorem _root_.S3.NormalData.tri_nu_Q (D : NormalData τ y u) (d : V) {k₁ k₂ : V} (hk₁ : τ y k₁ = 0) (hk₂ : τ y k₂ = 0) :
    τ d k₁ k₂ = τ (D.nu d) (D.nu k₁) (D.nu k₂) := by
  have hA := D.alt
  have h0 : τ (d - D.nu d) k₁ k₂ = 0 := D.tan _ (D.nrm_sub_nu d) k₁ k₂ hk₁ hk₂
  rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero] at h0
  rw [h0]
  have hH₁ : τ y (k₁ - D.nu k₁) = 0 := by rw [map_sub, hk₁, D.ker_nu, sub_zero]
  have hH₂ : τ y (k₂ - D.nu k₂) = 0 := by rw [map_sub, hk₂, D.ker_nu, sub_zero]
  have e1 := D.kill hH₁ (D.nrm_sub_nu k₁) hk₂ (D.nu d)
  rw [hA.cyc (D.nu d) (k₁ - D.nu k₁) k₂, map_sub, LinearMap.sub_apply, sub_eq_zero] at e1
  have e2 := D.kill hH₂ (D.nrm_sub_nu k₂) (D.ker_nu d) (D.nu k₁)
  rw [hA.cyc' (D.nu d) (D.nu k₁) (k₂ - D.nu k₂), map_sub, sub_eq_zero] at e2
  rw [e1, e2]

end Abstract

/-! ### the normal map `ν` in the outline -/

theorem projL_add (i : Fin 3) (z w : Idx m₁ m₂ m₃ → ℂ) :
    FocalChart.projL i (z + w) = FocalChart.projL i z + FocalChart.projL i w := by
  funext a
  simp only [FocalChart.projL, Pi.add_apply, map_add]
  split_ifs <;> ring

theorem projL_smul (i : Fin 3) (c : ℂ) (z : Idx m₁ m₂ m₃ → ℂ) :
    FocalChart.projL i (c • z) = c • FocalChart.projL i z := by
  funext a
  simp only [FocalChart.projL, Pi.smul_apply, map_smul, smul_eq_mul]
  split_ifs <;> ring

variable (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ)

/-- `ν` as a linear map -/
def nuL_Q : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun := G.nu t v
  map_add' z w := by
    funext i; simp only [FocalChart.nu, Pi.add_apply, map_add, projL_add]; ring
  map_smul' c z := by
    funext i
    simp only [FocalChart.nu, Pi.smul_apply, map_smul, projL_smul, smul_eq_mul, RingHom.id_apply]
    ring

theorem nuL_apply_Q (z : Idx m₁ m₂ m₃ → ℂ) : nuL_Q G t v z = G.nu t v z := rfl

variable {G t v}

theorem projL_eOf (hn : Nonempty3 m₁ m₂ m₃) (i : Fin 3) (c : Fin 3 → ℂ) :
    FocalChart.projL i (eOf c : Idx m₁ m₂ m₃ → ℂ) = 0 := by
  funext a
  simp only [FocalChart.projL, listSum_eOf hn, Pi.zero_apply]
  split_ifs with h
  · have h0 : ∀ l, l ≠ i → (eVec l : Idx m₁ m₂ m₃ → ℂ) a = 0 := fun l hl =>
      eVec_onList l a (by rw [h]; exact fun e => hl e.symm)
    rw [eOf, Finset.sum_apply, Finset.sum_eq_single i (fun l _ hl => by simp [h0 l hl]) (by simp)]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · rfl

theorem nu_eOf (hn : Nonempty3 m₁ m₂ m₃) (c : Fin 3 → ℂ) : G.nu t v (eOf c) = c := by
  funext i
  simp only [FocalChart.nu, listSum_eOf hn, projL_eOf hn, map_zero, mul_zero, add_zero]

theorem nu_eVec (hn : Nonempty3 m₁ m₂ m₃) (l : Fin 3) : G.nu t v (eVec l) = Pi.single l 1 := by
  have : (eVec l : Idx m₁ m₂ m₃ → ℂ) = eOf (Pi.single l 1) := by
    rw [eOf, Finset.sum_eq_single l (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
      (fun h => absurd (Finset.mem_univ l) h), Pi.single_eq_same, one_smul]
  rw [this, nu_eOf hn]

theorem listSum_of_mem_E {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (i : Fin 3) : listSum i w = 0 := (Submodule.mem_iInf _).mp hw i

theorem projL_of_mem_E {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (i : Fin 3) : FocalChart.projL i w = restr i w := by
  funext a
  simp only [FocalChart.projL, listSum_of_mem_E hw, mul_zero, sub_zero, restr]

theorem fderiv_comp_apply {f : (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ} {v : Idx m₁ m₂ m₃ → ℂ}
    (hf : DifferentiableAt ℂ f v) (i : Fin 3) (w : Idx m₁ m₂ m₃ → ℂ) :
    fderiv ℂ (fun v' => f v' i) v w = fderiv ℂ f v w i := by
  have h : HasFDerivAt (fun v' => f v' i) ((ContinuousLinearMap.proj i).comp (fderiv ℂ f v)) v :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt.comp v hf.hasFDerivAt
  rw [h.fderiv]; rfl

/-- the product structure, as a property of a chart -/
def Sep (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
    v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
    (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l

/-- derivatives of `p_i` along `E` see list `i` only -/
theorem deriv_sep (hsep : Sep G) (hp : DifferentiableAt ℂ (fun w => G.p t w) v)
    (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) {w : Idx m₁ m₂ m₃ → ℂ}
    (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) {i : Fin 3} (hwi : ∀ a, listOf a = i → w a = 0) :
    fderiv ℂ (fun w => G.p t w) v w i = 0 := by
  have hline : HasDerivAt (fun s : ℂ => v + s • w) w 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add v
    rw [one_smul] at h; exact h
  have h1 : HasFDerivAt (fun w' => G.p t w') (fderiv ℂ (fun w => G.p t w) v) (v + (0 : ℂ) • w) := by
    rw [zero_smul, add_zero]; exact hp.hasFDerivAt
  have h2 := hasDerivAt_pi.1 (h1.comp_hasDerivAt (0 : ℂ) hline) i
  have hc : (fun s : ℂ => G.p t (v + s • w) i) = fun _ => G.p t v i := by
    funext s
    exact hsep t (v + s • w) v i (Submodule.add_mem _ hv (Submodule.smul_mem _ s hw)) hv
      (fun a ha => by simp [hwi a ha])
  have h3 : HasDerivAt (fun s : ℂ => G.p t (v + s • w) i) 0 0 := by
    rw [hc]; exact hasDerivAt_const _ _
  exact h2.unique h3

theorem deriv_sep' (hsep : Sep G) (hp : DifferentiableAt ℂ (fun w => G.p t w) v)
    (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) {w : Idx m₁ m₂ m₃ → ℂ}
    (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (i : Fin 3) :
    fderiv ℂ (fun w => G.p t w) v w i = fderiv ℂ (fun w => G.p t w) v (restr i w) i := by
  have h := deriv_sep hsep hp hv (w := w - restr i w) (Submodule.sub_mem _ hw (restr_mem hw i))
    (i := i) (fun a ha => by simp [restr, ha])
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at h
  exact h

/-- **tangent vectors are in the kernel of `ν`** (product structure) -/
theorem nu_tg (hn : Nonempty3 m₁ m₂ m₃) (hsep : Sep G) (hp : DifferentiableAt ℂ (fun w => G.p t w) v)
    (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) {w : Idx m₁ m₂ m₃ → ℂ}
    (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) : G.nu t v (tg G t v w) = 0 := by
  funext i
  simp only [FocalChart.nu, tg, map_add, map_smul, listSum_of_mem_E hw, listSum_eOf hn, projL_add,
    projL_smul, projL_eOf hn, smul_zero, add_zero, projL_of_mem_E hw, FocalChart.dG, zero_add,
    smul_eq_mul, Pi.zero_apply]
  have e : (-fderiv ℂ (fun v' => G.p t v' i) v) (restr i w) = -(fderiv ℂ (fun v' => G.p t v' i) v (restr i w)) :=
    rfl
  rw [e, fderiv_comp_apply hp, deriv_sep' hsep hp hv hw i]
  ring

/-- **`ker ν` is the tangent space** -/
theorem mem_Ttan_iff (hn : Nonempty3 m₁ m₂ m₃) (hsep : Sep G) (ht : t ≠ 0)
    (hp : DifferentiableAt ℂ (fun w => G.p t w) v) (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (d : Idx m₁ m₂ m₃ → ℂ) : d ∈ G.Ttan t v ↔ d ∈ Tsp G t v := by
  constructor
  · intro hd
    obtain ⟨w, hw, c, rfl⟩ := eq_tg_add (G := G) hn ht v d
    have h1 : G.nu t v (tg G t v w + eOf c) = 0 := hd
    rw [← nuL_apply_Q, map_add, nuL_apply_Q, nuL_apply_Q, nu_tg hn hsep hp hv hw, nu_eOf hn, zero_add] at h1
    rw [h1]
    simp only [eOf, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact nu_tg hn hsep hp hv hw

/-! ### `θ`, `ω` -/

theorem det3_cyc (a b c : Fin 3 → ℂ) : det3 b c a = det3 a b c := by simp only [det3]; ring
theorem det3_swap23 (a b c : Fin 3 → ℂ) : det3 a c b = -det3 a b c := by simp only [det3]; ring
theorem det3_swap12 (a b c : Fin 3 → ℂ) : det3 b a c = -det3 a b c := by simp only [det3]; ring

variable {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}

theorem theta_eq (ρ : ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) :
    G.theta T t v ρ a b c =
      (tri (T.tauExp t) a b c - ρ * det3 (G.nu t v a) (G.nu t v b) (G.nu t v c)) / t := by
  rw [FocalChart.theta, tau3_eq_tri, det3_eq]

theorem theta_swap23 (ρ : ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) :
    G.theta T t v ρ a c b = -G.theta T t v ρ a b c := by
  rw [theta_eq, theta_eq, (alt3_tauExp T t).h23, det3_swap23]; ring

theorem theta_swap12 (ρ : ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) :
    G.theta T t v ρ b a c = -G.theta T t v ρ a b c := by
  rw [theta_eq, theta_eq, (alt3_tauExp T t).h12, det3_swap12]; ring

theorem theta_cyc (ρ : ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) :
    G.theta T t v ρ b c a = G.theta T t v ρ a b c := by
  rw [theta_eq, theta_eq, (alt3_tauExp T t).cyc, det3_cyc]

theorem theta_add2 (ρ : ℂ) (a b b' c : Idx m₁ m₂ m₃ → ℂ) :
    G.theta T t v ρ a (b + b') c = G.theta T t v ρ a b c + G.theta T t v ρ a b' c := by
  simp only [theta_eq, map_add, LinearMap.add_apply, ← nuL_apply_Q G t v]
  simp only [det3, Pi.add_apply]; ring

theorem theta_smul2 (ρ : ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) (s : ℂ) :
    G.theta T t v ρ a (s • b) c = s * G.theta T t v ρ a b c := by
  simp only [theta_eq, map_smul, LinearMap.smul_apply, ← nuL_apply_Q G t v]
  simp only [det3, Pi.smul_apply, smul_eq_mul]; ring

theorem theta_add3 (ρ : ℂ) (a b c c' : Idx m₁ m₂ m₃ → ℂ) :
    G.theta T t v ρ a b (c + c') = G.theta T t v ρ a b c + G.theta T t v ρ a b c' := by
  simp only [theta_eq, map_add, LinearMap.add_apply, ← nuL_apply_Q G t v]
  simp only [det3, Pi.add_apply]; ring

theorem theta_smul3 (ρ : ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) (s : ℂ) :
    G.theta T t v ρ a b (s • c) = s * G.theta T t v ρ a b c := by
  simp only [theta_eq, map_smul, LinearMap.smul_apply, ← nuL_apply_Q G t v]
  simp only [det3, Pi.smul_apply, smul_eq_mul]; ring

theorem theta_add1 (ρ : ℂ) (a a' b c : Idx m₁ m₂ m₃ → ℂ) :
    G.theta T t v ρ (a + a') b c = G.theta T t v ρ a b c + G.theta T t v ρ a' b c := by
  simp only [theta_eq, map_add, LinearMap.add_apply, ← nuL_apply_Q G t v]
  simp only [det3, Pi.add_apply]; ring

theorem theta_smul1 (ρ : ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) (s : ℂ) :
    G.theta T t v ρ (s • a) b c = s * G.theta T t v ρ a b c := by
  simp only [theta_eq, map_smul, LinearMap.smul_apply, ← nuL_apply_Q G t v]
  simp only [det3, Pi.smul_apply, smul_eq_mul]; ring

theorem ωth_skew (ρ : ℂ) (z p : Idx m₁ m₂ m₃ → ℂ) : G.ωth T t v ρ z p = -G.ωth T t v ρ p z :=
  by rw [FocalChart.ωth, FocalChart.ωth, theta_swap23]

/-! ### the pointwise normal maps -/

/-- (ii) at the point, for a value `ρ` -/
def DetRel (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) : Prop :=
  ∀ p, ∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v,
    tau3 T t p h l = ρ * FocalChart.det3 (G.nu t v p) (G.nu t v h) (G.nu t v l)

/-- the data at a good point: normal data whose `ν` is `ν` up to `ρ₀` -/
theorem goodPt_data (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hsep : Sep G) (hpt : G.Pt t v)
    (hnd : NondegPt T G t v) :
    ∃ (h : Fin 3 → Idx m₁ m₂ m₃ → ℂ), (∀ m, h m ∈ G.Kker T t v) ∧ (∀ m, G.nu t v (h m) = Pi.single m 1) ∧
      tri (T.tauExp t) (h 0) (h 1) (h 2) ≠ 0 ∧ DetRel G T t v (tri (T.tauExp t) (h 0) (h 1) (h 2)) := by
  have ht : t ≠ 0 := norm_pos_iff.1 hpt.1
  have hp := differentiableAt_p hG (pt_mem_box G hpt)
  have hv := hpt.2.2.1
  obtain ⟨u, hu, D, hD⟩ := normalData_of_nondegPt hn hG hpt hnd
  set τ := tri (T.tauExp t)
  have hK : ∀ k, k ∈ G.Kker T t v ↔ τ (G.y t v) k = 0 := fun k => mem_Kker_iff _ _ _ _ _
  -- `ker nrm = ker ν`
  have hker : ∀ d, nrm τ u d = 0 ↔ G.nu t v d = 0 := fun d => by
    rw [hD d, ← mem_Ttan_iff hn hsep ht hp hv d]; rfl
  have hνnu : ∀ d, G.nu t v (D.nu d) = G.nu t v d := fun d => by
    have h1 := (hker _).1 (D.nrm_sub_nu d)
    rw [← nuL_apply_Q, map_sub, sub_eq_zero] at h1
    exact h1.symm
  set h : Fin 3 → Idx m₁ m₂ m₃ → ℂ := fun m => D.nu (eVec m)
  have hhK : ∀ m, h m ∈ G.Kker T t v := fun m => (hK _).2 (D.ker_nu _)
  have hhν : ∀ m, G.nu t v (h m) = Pi.single m 1 := fun m => by rw [hνnu, nu_eVec hn]
  -- `D.nu d = Σ (ν d)_m h_m`
  have hdec : ∀ d, D.nu d = uComb h (G.nu t v d) := by
    intro d
    have h1 : nrm τ u (d - eOf (G.nu t v d)) = 0 := by
      rw [hker, ← nuL_apply_Q, map_sub, nuL_apply_Q, nuL_apply_Q, nu_eOf hn, sub_self]
    have h2 : D.nu d = D.nu (eOf (G.nu t v d)) := by
      rw [map_sub, sub_eq_zero] at h1
      rw [NormalData.nu, NormalData.nu, h1]
    rw [h2, ← D.nuL_apply_Q, eOf, map_sum, uComb]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, D.nuL_apply_Q]
  have hrel : DetRel G T t v (τ (h 0) (h 1) (h 2)) := by
    intro p k hk l hl
    rw [tau3_eq_tri, D.tri_nu_Q p ((hK k).1 hk) ((hK l).1 hl), hdec, hdec, hdec, D.alt.tau_uComb_Q, det3_eq]
  refine ⟨h, hhK, hhν, ?_, hrel⟩
  intro h0
  apply D.vol
  have := hrel (u 0) (u 1) ((hK _).2 (D.ker 1)) (u 2) ((hK _).2 (D.ker 2))
  rw [tau3_eq_tri, h0, zero_mul] at this
  exact this

/-- `ρ` is determined by (ii) -/
theorem rho_unique {h : Fin 3 → Idx m₁ m₂ m₃ → ℂ} (hhK : ∀ m, h m ∈ G.Kker T t v)
    (hhν : ∀ m, G.nu t v (h m) = Pi.single m 1) {ρ : ℂ} (hρ : DetRel G T t v ρ) :
    ρ = tri (T.tauExp t) (h 0) (h 1) (h 2) := by
  have := hρ (h 0) (h 1) (hhK 1) (h 2) (hhK 2)
  rw [tau3_eq_tri, hhν, hhν, hhν, det3_eq] at this
  rw [this]; simp [det3]

/-- a response: a functional vanishing on `K` is `τ(y, w, ·)` -/
theorem _root_.S3.NormalData.exists_resp_of_Q {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ} {y : V} {u : Fin 3 → V} (D : NormalData τ y u) (f : V →ₗ[ℂ] ℂ)
    (hf : ∀ k, τ y k = 0 → f k = 0) : ∃ w, τ y w = f := by
  obtain ⟨n, b, -, hb0, hdec⟩ := D.exists_split
  have hb0' : (gramB (τ y) b).det ≠ 0 := hb0
  have hyK : ∀ v k', τ y k' = 0 → τ y v k' = 0 := fun v k' hk' => by rw [D.alt.h23, hk']; simp
  refine ⟨resW (τ y) b f, D.ext_split hdec (fun i => resW_spec hb0' _ i) (fun h hh _ => ?_) fun a => ?_⟩
  · rw [hyK _ _ hh, hf h hh]
  · rw [hyK _ _ (D.ker_uComb a), hf _ (D.ker_uComb a)]

/-- the functional `θ(h, z, ·)` -/
def thetaL (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ)
    (h z : Idx m₁ m₂ m₃ → ℂ) : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ where
  toFun p := G.theta T t v ρ h z p
  map_add' p p' := theta_add3 ρ h z p p'
  map_smul' s p := by rw [theta_smul3]; rfl

/-- **B3.5 at a good point** -/
theorem normalMaps_pt (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hsep : Sep G) (hpt : G.Pt t v)
    (hnd : NondegPt T G t v) : ∃ ρ₀ : ℂ, ρ₀ ≠ 0 ∧
      (∀ c : Fin 3 → ℂ, ∃ h ∈ G.Kker T t v, G.nu t v h = c) ∧
      DetRel G T t v ρ₀ ∧
      (∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v, ∀ p, G.theta T t v ρ₀ h l p = 0) ∧
      G.y t v ∈ G.H0 T t v ∧
      (∀ z, (∀ p, G.ωth T t v ρ₀ z p = 0) ↔ z ∈ G.Kker T t v) ∧
      (∀ h ∈ G.Kker T t v, ∃ A, G.Represents T t v ρ₀ h A) ∧
      (∀ h ∈ G.Kker T t v, ∀ A, G.Represents T t v ρ₀ h A →
        ∀ z p, G.ωth T t v ρ₀ (A z) p = G.ωth T t v ρ₀ z (A p)) := by
  have ht : t ≠ 0 := norm_pos_iff.1 hpt.1
  obtain ⟨hb, hbK, hbν, hρ0, hrel⟩ := goodPt_data hn hG hsep hpt hnd
  set ρ₀ := tri (T.tauExp t) (hb 0) (hb 1) (hb 2)
  set τ := tri (T.tauExp t)
  have hA := alt3_tauExp T t
  have hK : ∀ k, k ∈ G.Kker T t v ↔ τ (G.y t v) k = 0 := fun k => mem_Kker_iff _ _ _ _ _
  -- (i)
  have hi : ∀ c : Fin 3 → ℂ, ∃ h ∈ G.Kker T t v, G.nu t v h = c := by
    intro c
    refine ⟨uComb hb c, ?_, ?_⟩
    · rw [hK, uComb, map_sum]
      exact Finset.sum_eq_zero fun m _ => by rw [map_smul, (hK _).1 (hbK m), smul_zero]
    · rw [← nuL_apply_Q, uComb, map_sum]
      simp only [map_smul, nuL_apply_Q, hbν]
      funext i; simp [Finset.sum_apply, Pi.single_apply]
  -- (iii)
  have hiii : ∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v, ∀ p, G.theta T t v ρ₀ h l p = 0 := by
    intro h hh l hl p
    rw [theta_eq, hA.cyc p h l, ← tau3_eq_tri, hrel p h hh l hl, det3_eq,
      det3_cyc (G.nu t v p) (G.nu t v h) (G.nu t v l), sub_self, zero_div]
  -- (iv)
  have hyK : G.y t v ∈ G.Kker T t v := (hK _).2 (LinearMap.ext fun w => hA.self12 _ w)
  have hνy : G.nu t v (G.y t v) = 0 := by
    have key : ∀ m n, ρ₀ * det3 (G.nu t v (G.y t v)) (Pi.single m 1) (Pi.single n 1) = 0 := by
      intro m n
      have := hrel (G.y t v) (hb m) (hbK m) (hb n) (hbK n)
      rw [tau3_eq_tri, (hK _).1 (hbK m), LinearMap.zero_apply, hbν, hbν, det3_eq] at this
      exact this.symm
    funext i
    have k0 := (mul_eq_zero.1 (key 1 2)).resolve_left hρ0
    have k1 := (mul_eq_zero.1 (key 2 0)).resolve_left hρ0
    have k2 := (mul_eq_zero.1 (key 0 1)).resolve_left hρ0
    simp [det3, Pi.single_apply] at k0 k1 k2
    fin_cases i
    · exact k0
    · exact k1
    · exact k2
  have hω : ∀ z p, G.ωth T t v ρ₀ z p = τ (G.y t v) z p / t := by
    intro z p
    rw [FocalChart.ωth, theta_eq, hνy]; simp [det3]; rfl
  -- (v)
  have hv' : ∀ z, (∀ p, G.ωth T t v ρ₀ z p = 0) ↔ z ∈ G.Kker T t v := by
    intro z
    rw [hK]
    constructor
    · intro H
      refine LinearMap.ext fun p => ?_
      have := H p
      rw [hω, div_eq_zero_iff] at this
      exact this.resolve_right ht
    · intro H p
      rw [hω, H]; simp
  -- normal data, for responses
  obtain ⟨u, hu, D, -⟩ := normalData_of_nondegPt hn hG hpt hnd
  -- (vi)
  have hvi : ∀ h ∈ G.Kker T t v, ∃ A, G.Represents T t v ρ₀ h A := by
    intro h hh
    have hw : ∀ a : Idx m₁ m₂ m₃, ∃ w, τ (G.y t v) w = t • thetaL G T t v ρ₀ h (Pi.single a 1) := by
      intro a
      refine D.exists_resp_of_Q _ fun k hk => ?_
      rw [LinearMap.smul_apply]
      show t • G.theta T t v ρ₀ h (Pi.single a 1) k = 0
      rw [theta_cyc ρ₀ k h (Pi.single a 1), hiii k ((hK k).2 hk) h hh (Pi.single a 1), smul_zero]
    choose w hw using hw
    refine ⟨(Pi.basisFun ℂ (Idx m₁ m₂ m₃)).constr ℂ w, fun z p => ?_⟩
    have hz : z = ∑ a, z a • Pi.single a 1 := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    have hAz : (Pi.basisFun ℂ (Idx m₁ m₂ m₃)).constr ℂ w z = ∑ a, z a • w a := by
      rw [Basis.constr_apply_fintype]; simp
    have hθsum : ∀ (s : Finset (Idx m₁ m₂ m₃)), G.theta T t v ρ₀ h (∑ a ∈ s, z a • Pi.single a 1) p =
        ∑ a ∈ s, z a * G.theta T t v ρ₀ h (Pi.single a 1) p := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have := theta_smul2 (G := G) (T := T) (t := t) (v := v) ρ₀ h 0 p 0
        simpa using this
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, theta_add2, theta_smul2, ih]
    rw [hω, hAz, map_sum, LinearMap.sum_apply]
    conv_rhs => rw [hz, hθsum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, LinearMap.smul_apply, hw a, smul_eq_mul, LinearMap.smul_apply, smul_eq_mul]
    show z a * (t * G.theta T t v ρ₀ h (Pi.single a 1) p) / t = _
    field_simp
  have hsa : ∀ h ∈ G.Kker T t v, ∀ A, G.Represents T t v ρ₀ h A →
      ∀ z p, G.ωth T t v ρ₀ (A z) p = G.ωth T t v ρ₀ z (A p) := by
    intro h _ A hA' z p
    rw [hA' z p, ωth_skew, hA' p z, theta_swap23]
  exact ⟨ρ₀, hρ0, hi, hrel, hiii, ⟨hyK, hνy⟩, hv', hvi, hsa⟩

end S3Q
