import P.QA.AtOne
import P.QA.Bounds
import P.QA.Unitary
import P.QA.Asym
import P.QA.CovConst

/-!
# QA/LocForm — the formal expansion of `s F_loc(s)` at `z = 1` (`lem:w3-expansion`, w3-rank.tex)

At mass `1/4`, with `s = e^{w/4}`, `FL w = s⁻¹ f(s)`, `f(s) = s · (Λ(s⁴) ∘ D_s)` and `D_s = π + s (1 − π)`, `π` the
projection onto sum-zero vectors along the widths. `f` has a formal expansion `F̂ ∈ ℂ⟦X⟧` (`exists_Fhat`) with
`F̂ ≡ J + X · S'(D_X ·, D_X ·, D_X ·) mod X³`, `S'` agreeing with `S` when two arguments have sum zero.
-/

open Matrix Metric Circle Filter Topology Asymptotics PowerSeries

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

/-- the projection onto sum-zero vectors along the widths -/
def pwM : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  Fuchs.blk3 (Fuchs.projE T.A.b T.A.e) (Fuchs.projE T.B.b T.B.e) (Fuchs.projE T.C.b T.C.e)

/-- `D_s = π + s (1 − π)` -/
def DS (s : ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := pwM T + s • (1 - pwM T)

theorem expB_eq {m : ℕ} (x y : Fin m → ℝ) (w : ℂ) : Fuchs.expB x y w =
    Fuchs.projE x y + Complex.exp (Fuchs.mass x y * w) • (1 - Fuchs.projE x y) := by
  ext i j
  simp only [Fuchs.expB, Fuchs.projE, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem blk3_expB (hA : T.A.mass = 1 / 4) (hB : T.B.mass = 1 / 4) (hC : T.C.mass = 1 / 4) (w : ℂ) :
    Fuchs.blk3 (Fuchs.expB T.A.b T.A.e w) (Fuchs.expB T.B.b T.B.e w) (Fuchs.expB T.C.b T.C.e w) =
      DS T (Complex.exp (w / 4)) := by
  have e : ∀ {m : ℕ} (X : ArcList m), X.mass = 1 / 4 → Complex.exp (Fuchs.mass X.b X.e * w) = Complex.exp (w / 4) := by
    intro m X h
    have : Fuchs.mass X.b X.e = 1 / 4 := h
    rw [this]; congr 1; push_cast; ring
  rw [expB_eq, expB_eq, expB_eq, e _ hA, e _ hB, e _ hC, DS, pwM]
  ext a b
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp [Fuchs.blk3, fromBlocks, Matrix.one_apply]

theorem pwM_mulVec_A (v : Idx m₁ m₂ m₃ → ℂ) : pwM T *ᵥ v = Sum.elim
    (Fuchs.projE T.A.b T.A.e *ᵥ fun i => v (Sum.inl i))
    (Sum.elim (Fuchs.projE T.B.b T.B.e *ᵥ fun i => v (Sum.inr (Sum.inl i)))
      (Fuchs.projE T.C.b T.C.e *ᵥ fun i => v (Sum.inr (Sum.inr i)))) := by
  funext a
  rcases a with a | a | a <;> simp [pwM, Fuchs.blk3, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type]

theorem projE_mulVec {m : ℕ} (x y : Fin m → ℝ) (v : Fin m → ℂ) :
    Fuchs.projE x y *ᵥ v = v - ((∑ i, v i) / Fuchs.mass x y) • Fuchs.widths x y := by
  rw [Fuchs.projE, sub_mulVec, one_mulVec, smul_mulVec, Fuchs.Bmat_mulVec, smul_smul]
  congr 2; ring

/-- the function `f(s) = s F_loc` -/
def fS (W : ℂ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (s : ℂ) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ :=
  s • Fuchs.transform ((s ^ 4)⁻¹ • T.tauZ (1 + s ^ 4)) (W (s ^ 4) * DS T s)

theorem FL_eq (hA : T.A.mass = 1 / 4) (hB : T.B.mass = 1 / 4) (hC : T.C.mass = 1 / 4)
    (WA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ) (WB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ)
    (WC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ) (w : ℂ) :
    Fuchs.FL T WA WB WC w = (Complex.exp (w / 4))⁻¹ •
      fS T (fun t => Fuchs.blk3 (WA t) (WB t) (WC t)) (Complex.exp (w / 4)) := by
  have h4 : Complex.exp (w / 4) ^ 4 = Complex.exp w := by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [fS, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul, h4, ← blk3_expB T hA hB hC, Fuchs.blk3_mul]
  rfl

/-- positive masses -/
def MassPos : Prop := Fuchs.mass T.A.b T.A.e ≠ 0 ∧ Fuchs.mass T.B.b T.B.e ≠ 0 ∧ Fuchs.mass T.C.b T.C.e ≠ 0

theorem sum_projE {m : ℕ} {x y : Fin m → ℝ} (h : Fuchs.mass x y ≠ 0) (v : Fin m → ℂ) :
    ∑ i, (Fuchs.projE x y *ᵥ v) i = 0 := by
  have h' : (Fuchs.mass x y : ℂ) ≠ 0 := by exact_mod_cast h
  rw [projE_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Fuchs.sum_widths]
  field_simp; ring

variable {T} in
theorem pwM_mem (h : MassPos T) (v : Idx m₁ m₂ m₃ → ℂ) :
    pwM T *ᵥ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
  simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
  intro l
  rw [pwM_mulVec_A]
  change ∑ u ∈ Finset.univ.filter (fun u => listOf u = l), _ = 0
  rw [Finset.sum_filter]
  fin_cases l <;> simp [Fintype.sum_sum_type, listOf, sum_projE h.1, sum_projE h.2.1, sum_projE h.2.2]

variable {T} in
theorem uvec_DS (h : MassPos T) (s : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : uvec (DS T s *ᵥ v) = s • uvec v := by
  rw [DS, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, map_add, map_smul, map_sub, uvec_of_mem (pwM_mem h v)]
  simp

theorem transform_entry (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (G : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (a b d : Idx m₁ m₂ m₃) :
    Fuchs.transform τ G a b d = Circle.tri3 τ (G *ᵥ Pi.single a 1) (G *ᵥ Pi.single b 1) (G *ᵥ Pi.single d 1) := by
  rw [← tri3_transform]
  simp [Circle.tri3, Pi.single_apply, Finset.sum_ite_eq']

variable {T} in
theorem transform_Jform_DS (h : MassPos T) (s : ℂ) :
    Fuchs.transform Jform (DS T s) = s ^ 3 • (Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) := by
  funext a b d
  have h1 := transform_entry (Jform (F := ℂ)) (1 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) a b d
  have h2 : Fuchs.transform (Jform (F := ℂ)) (1 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) a b d = Jform a b d := by
    simp [Fuchs.transform, Matrix.one_apply, Finset.sum_ite_eq']
  rw [h2] at h1
  simp only [one_mulVec] at h1
  rw [transform_entry, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, h1, tri3_Jform, tri3_Jform, uvec_DS h,
    uvec_DS h, uvec_DS h]
  simp only [map_smul, LinearMap.smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem transform_add_tensor (τ σ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (G : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) :
    Fuchs.transform (τ + σ) G = Fuchs.transform τ G + Fuchs.transform σ G := by
  funext a b d
  simp only [Fuchs.transform, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem transform_smul' (c : ℂ) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (G : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) :
    Fuchs.transform (c • τ) G = c • Fuchs.transform τ G := by
  funext a b d
  simp only [Fuchs.transform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `transform` over any commutative ring -/
def transR {R : Type*} [CommRing R] (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R)
    (G : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R :=
  fun a b c => ∑ u, ∑ v, ∑ w, τ u v w * G u a * G v b * G w c

/-- the matrix `D_X` over `ℂ⟦X⟧` -/
def DX : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ⟦X⟧ := fun a b => C (pwM T a b) + X * C ((1 - pwM T) a b)

theorem asym_DS (a b : Idx m₁ m₂ m₃) : Asym (fun s => DS T s a b) (DX T a b) :=
  (asym_const _).add (asym_id.mul (asym_const _))

theorem asym_transform_DS (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (a b d : Idx m₁ m₂ m₃) :
    Asym (fun s => Fuchs.transform τ (DS T s) a b d) (transR (fun a b d => C (τ a b d)) (DX T) a b d) :=
  asym_sum _ fun u => asym_sum _ fun v => asym_sum _ fun w =>
    (((asym_const _).mul (asym_DS T u a)).mul (asym_DS T v b)).mul (asym_DS T w d)

set_option maxHeartbeats 4000000 in
variable {T} in
/-- **the formal expansion of `f(s) = s F_loc`** -/
theorem exists_Fhat (h : MassPos T) (W : ℂ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (r : ℝ) (hr : 0 < r)
    (hW : ∀ a b, DifferentiableOn ℂ (fun t => W t a b) (Metric.ball 0 r)) (hW0 : W 0 = 1) :
    ∃ (Fh : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ⟦X⟧)
      (S' : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ),
      (∀ a b d, Asym (fun s => fS T W s a b d) (Fh a b d)) ∧
      (∀ a b d, X ^ 3 ∣ Fh a b d - (C (Jform a b d) + X * transR (fun a b d => C (S' a b d)) (DX T) a b d)) ∧
      (∀ a b c : Idx m₁ m₂ m₃ → ℂ,
        ((a ∈ (zeroSum : Submodule ℂ _) ∧ b ∈ (zeroSum : Submodule ℂ _)) ∨
         (a ∈ (zeroSum : Submodule ℂ _) ∧ c ∈ (zeroSum : Submodule ℂ _)) ∨
         (b ∈ (zeroSum : Submodule ℂ _) ∧ c ∈ (zeroSum : Submodule ℂ _))) →
        Circle.tri3 S' a b c = Circle.tri3 (T.Sneg (F := ℂ)) a b c) := by
  obtain ⟨S', hS', Cx, δ, hCx, hδ, hexp⟩ := quarter_expansion_explicit T W r hr hW hW0
  -- the difference `f - (J + s S' ∘ D_s)` is `O(s³)`
  have hdiff : ∀ a b d, (fun s => fS T W s a b d - (Jform a b d + s * Fuchs.transform S' (DS T s) a b d))
      =O[𝓝[≠] 0] fun s : ℂ => s ^ 3 := by
    intro a b d
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∑ u, ∑ a, ‖DS T s u a‖) ≤ M := by
      have hc : Continuous fun s : ℂ => ∑ u, ∑ a, ‖DS T s u a‖ := by
        refine continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun a _ => ?_
        simp only [DS, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        fun_prop
      refine ⟨(∑ u, ∑ a, ‖DS T 0 u a‖) + 1, ?_⟩
      exact ((hc.tendsto 0).eventually_le_const (lt_add_one _)).filter_mono nhdsWithin_le_nhds
    refine IsBigO.of_bound ((Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (Cx * M ^ 3)) ?_
    have hs4 : Tendsto (fun s : ℂ => ‖s ^ 4‖) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun s : ℂ => ‖s ^ 4‖ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hs1 : Tendsto (fun s : ℂ => ‖s‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    filter_upwards [hM, hs4.eventually_lt_const hδ, hs1.eventually_lt_const one_pos, self_mem_nhdsWithin]
      with s h1 h2 h3 h4
    have hs0 : s ≠ 0 := h4
    set t := s ^ 4
    have ht : t ≠ 0 := pow_ne_zero 4 hs0
    set Rm : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ :=
      t⁻¹ • Fuchs.transform (T.tauZ (1 + t)) (W t) + (-t⁻¹) • Jform + (-1 : ℂ) • S' with hRm
    have hR : ∀ i j k, ‖Rm i j k‖ ≤ Cx * ‖t‖ := fun i j k => by
      refine le_trans (le_of_eq ?_) (hexp t ht h2 i j k)
      congr 1
      simp only [hRm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have key : fS T W s a b d - (Jform a b d + s * Fuchs.transform S' (DS T s) a b d) =
        s * Fuchs.transform Rm (DS T s) a b d := by
      have e1 : Fuchs.transform (t⁻¹ • T.tauZ (1 + t)) (W t * DS T s) =
          t⁻¹ • Fuchs.transform (Fuchs.transform (T.tauZ (1 + t)) (W t)) (DS T s) := by
        rw [transform_smul', Fuchs.transform_transform]
      rw [fS, e1, hRm, transform_add_tensor, transform_add_tensor, transform_smul', transform_smul', transform_smul',
        transform_Jform_DS h]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
      field_simp
      ring
    rw [key, norm_mul]
    have h5 := Fuchs.norm_transform_const (G := DS T s) hR a b d
    have h6 : ‖t‖ = ‖s‖ ^ 4 := norm_pow _ _
    have h7 : 0 ≤ ∑ u, ∑ a, ‖DS T s u a‖ := by positivity
    calc ‖s‖ * ‖Fuchs.transform Rm (DS T s) a b d‖
        ≤ 1 * ((Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (Cx * ‖t‖ * M ^ 3)) := by
          refine mul_le_mul h3.le (h5.trans ?_) (norm_nonneg _) zero_le_one
          gcongr
      _ = (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (Cx * M ^ 3) * ‖s‖ ^ 4 := by rw [h6]; ring
      _ ≤ (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (Cx * M ^ 3) * ‖s ^ 3‖ := by
          rw [norm_pow]
          have hM0 : 0 ≤ M := h7.trans h1
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_of_le_one (norm_nonneg _) h3.le (by norm_num)
  -- the series
  have hser : ∀ a b d, ∃ e, Asym (fun s => fS T W s a b d) e := by
    intro a b d
    have han : AnalyticAt ℂ (fun s => Fuchs.transform (T.tauZ (1 + s ^ 4)) (W (s ^ 4) * DS T s) a b d) 0 := by
      have hU : {s : ℂ | ‖s ^ 4‖ < min r 1} ∈ 𝓝 (0 : ℂ) := by
        refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
        simp [hr]
      refine DifferentiableOn.analyticAt (s := {s : ℂ | ‖s ^ 4‖ < min r 1}) (fun s hs => ?_) hU
      have hs' : ‖s ^ 4‖ < min r 1 := hs
      refine (Fuchs.differentiableAt_transform (fun a b d => ?_) (fun i j => ?_) a b d).differentiableWithinAt
      · have h1 : 1 + s ^ 4 ≠ 0 := fun h0 => by
          have : s ^ 4 = -1 := by linear_combination h0
          rw [this, norm_neg, norm_one] at hs'
          exact absurd (hs'.trans_le (min_le_right _ _)) (lt_irrefl _)
        exact (Fuchs.differentiableAt_tauZ_entry T h1 a b d).comp (𝕜 := ℂ) (g := fun t => T.tauZ t a b d)
          (f := fun s : ℂ => 1 + s ^ 4) s (by fun_prop)
      · simp only [Matrix.mul_apply]
        refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.mul ?_ ?_
        · have h1 : s ^ 4 ∈ Metric.ball (0 : ℂ) r := by
            rw [mem_ball_zero_iff]; exact hs'.trans_le (min_le_left _ _)
          exact ((hW i k).differentiableAt (isOpen_ball.mem_nhds h1)).comp (𝕜 := ℂ) (g := fun t => W t i k)
            (f := fun s : ℂ => s ^ 4) s (by fun_prop)
        · simp only [DS, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          fun_prop
    obtain ⟨e, he⟩ := exists_asym han
    have hgf : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Fuchs.transform (T.tauZ (1 + s ^ 4)) (W (s ^ 4) * DS T s) a b d =
        s ^ 3 * fS T W s a b d := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := hs
      rw [fS, transform_smul']
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    have hO : (fun s => fS T W s a b d) =O[𝓝[≠] 0] fun _ => (1 : ℂ) := by
      have h1 := (hdiff a b d).trans (isBigO_pow_le (Nat.zero_le 3))
      have h2 : (fun s => Jform a b d + s * Fuchs.transform S' (DS T s) a b d) =O[𝓝[≠] 0] fun _ => (1 : ℂ) :=
        ((asym_const _).add (asym_id.mul (asym_transform_DS T S' a b d))).isBigO_one
      simp only [pow_zero] at h1
      exact (h1.add h2).congr_left fun s => by ring
    have hO3 : (fun s => Fuchs.transform (T.tauZ (1 + s ^ 4)) (W (s ^ 4) * DS T s) a b d) =O[𝓝[≠] 0]
        fun s : ℂ => s ^ 3 := by
      have := (isBigO_refl (fun s : ℂ => s ^ 3) (𝓝[≠] 0)).mul hO
      refine IsBigO.congr' this ?_ (Eventually.of_forall fun s => by simp)
      filter_upwards [hgf] with s hs; rw [hs]
    obtain ⟨e', rfl⟩ := dvd_of_isBigO he hO3
    exact ⟨e', he.div hgf⟩
  choose Fh hFh using hser
  refine ⟨Fh, S', hFh, fun a b d => ?_, hS'⟩
  exact dvd_of_isBigO ((hFh a b d).sub ((asym_const _).add (asym_id.mul (asym_transform_DS T S' a b d)))) (hdiff a b d)

end QA
