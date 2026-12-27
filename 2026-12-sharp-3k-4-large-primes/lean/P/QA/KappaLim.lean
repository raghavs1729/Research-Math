import P.QA.KappaGood
import P.QA.BddFinal

/-!
# QA/KappaLim — `s · F_u(z) → J ∘ C₁` as `z → 1` (step R4 of `lem:w3-kappa`)

Near `z = 1` in the upper half-plane, `Ψ_+(z) = W₁(z − 1) expB(bL(z − 1)) C₁` (`at1p`), so
`F_u(z) = (J-free part) = transform (F_loc(w), blk3 C₁)` with `e^w = z − 1`, and `F_loc(w) = s⁻¹ f(s)`,
`s = e^{w/4}` (`QA.FL_eq`). **`fp_eq_fS`**: `s • F_u(z) = transform (f(s), blk3 C₁)`;
**`tendsto_fS`**: `f(s) → J` (the constant coefficient of the asymptotic series is `J`).
-/

open Matrix Circle Filter Topology Asymptotics PowerSeries

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

theorem fp_eq_fS (hA : T.A.mass = 1 / 4) (hB : T.B.mass = 1 / 4) (hC : T.C.mass = 1 / 4)
    (FA : Fuchs.MonoFrame T.A.b T.A.e) (FB : Fuchs.MonoFrame T.B.b T.B.e) (FC : Fuchs.MonoFrame T.C.b T.C.e)
    {z : ℂ} (hz : 0 < z.im) (hA1 : ‖z - 1‖ < Real.exp FA.c1) (hB1 : ‖z - 1‖ < Real.exp FB.c1)
    (hC1 : ‖z - 1‖ < Real.exp FC.c1) :
    Complex.exp (Fuchs.bL (z - 1) / 4) • Fuchs.Fp FA FB FC z =
      Fuchs.transform (fS T (fun t => Fuchs.blk3 (FA.W1 t) (FB.W1 t) (FC.W1 t))
        (Complex.exp (Fuchs.bL (z - 1) / 4))) (Fuchs.blk3 FA.C1 FB.C1 FC.C1) := by
  have hz1 : z - 1 ≠ 0 := fun h => by
    have : z = 1 := sub_eq_zero.mp h
    rw [this] at hz; simp at hz
  set w := Fuchs.bL (z - 1)
  have hw : Complex.exp w = z - 1 := Fuchs.exp_bL hz1
  have hFL := FL_eq T hA hB hC FA.W1 FB.W1 FC.W1 w
  have hΨ : Fuchs.blk3 (FA.Ψp z) (FB.Ψp z) (FC.Ψp z) =
      Fuchs.blk3 (FA.W1 (Complex.exp w) * Fuchs.expB T.A.b T.A.e w) (FB.W1 (Complex.exp w) * Fuchs.expB T.B.b T.B.e w)
        (FC.W1 (Complex.exp w) * Fuchs.expB T.C.b T.C.e w) * Fuchs.blk3 FA.C1 FB.C1 FC.C1 := by
    rw [FA.at1p z hz hA1, FB.at1p z hz hB1, FC.at1p z hz hC1, Fuchs.blk3_mul, hw]
  have hsig : Fuchs.sig T z = (Complex.exp w)⁻¹ • T.tauZ (1 + Complex.exp w) := by
    rw [hw, Fuchs.sig, add_sub_cancel]
  rw [Fuchs.Fp, hΨ, ← Fuchs.transform_transform, hsig]
  change _ • Fuchs.transform (Fuchs.FL T FA.W1 FB.W1 FC.W1 w) _ = _
  rw [hFL, transform_smul', smul_smul, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_smul]

theorem tendsto_fS {W : ℂ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ}
    {Fh : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ⟦X⟧}
    (hF : ∀ a b d, Asym (fun s => fS T W s a b d) (Fh a b d))
    (hJ : ∀ a b d, constantCoeff (Fh a b d) = Jform a b d) :
    Tendsto (fun s => fS T W s) (𝓝[≠] 0) (𝓝 Jform) := by
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => tendsto_pi_nhds.mpr fun d => ?_
  have h1 := hF a b d 1
  have htr : (trunc 1 (Fh a b d)) = Polynomial.C (Jform a b d) := by
    ext n
    rw [coeff_trunc, Polynomial.coeff_C]
    split_ifs with h1 h2 h2
    · subst h2; rw [coeff_zero_eq_constantCoeff_apply, hJ]
    · omega
    · omega
    · rfl
  simp only [htr, Polynomial.eval_C, pow_one] at h1
  have h2 : Tendsto (fun s : ℂ => s) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h3 := h1.trans_tendsto h2
  have h4 := h3.add (tendsto_const_nhds (x := (Jform a b d : ℂ)))
  simp only [sub_add_cancel, zero_add] at h4
  exact h4

theorem tendsto_s_bL : Tendsto (fun z : ℂ => Complex.exp (Fuchs.bL (z - 1) / 4)) (𝓝[≠] 1) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun z => Complex.exp_ne_zero _⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have e : ∀ z : ℂ, ‖Complex.exp (Fuchs.bL (z - 1) / 4)‖ = Real.exp (Real.log ‖z - 1‖ / 4) := fun z => by
    rw [Complex.norm_exp, Complex.div_re, Fuchs.bL_re]
    simp [Complex.normSq]; ring_nf
  simp only [e]
  have h1 : Tendsto (fun z : ℂ => ‖z - 1‖) (𝓝[≠] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℂ => ‖z - 1‖) (𝓝 1) (𝓝 ‖(1 : ℂ) - 1‖) :=
        ((continuous_id.sub continuous_const).norm).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have h2 := (Real.tendsto_log_nhdsGT_zero.comp h1)
  have h3 : Tendsto (fun z : ℂ => Real.log ‖z - 1‖ / 4) (𝓝[≠] 1) atBot :=
    h2.atBot_div_const (by norm_num)
  exact Real.tendsto_exp_atBot.comp h3

theorem continuous_transform (G : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) :
    Continuous fun τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ => Fuchs.transform τ G := by
  unfold Fuchs.transform
  fun_prop

/-- **`s · F_u(z) → J ∘ C₁`** -/
theorem tendsto_Fp (hA : T.A.mass = 1 / 4) (hB : T.B.mass = 1 / 4) (hC : T.C.mass = 1 / 4)
    (FA : Fuchs.MonoFrame T.A.b T.A.e) (FB : Fuchs.MonoFrame T.B.b T.B.e) (FC : Fuchs.MonoFrame T.C.b T.C.e)
    {Fh : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ⟦X⟧}
    (hF : ∀ a b d, Asym (fun s => fS T (fun t => Fuchs.blk3 (FA.W1 t) (FB.W1 t) (FC.W1 t)) s a b d) (Fh a b d))
    (hJ : ∀ a b d, constantCoeff (Fh a b d) = Jform a b d) :
    Tendsto (fun z => Complex.exp (Fuchs.bL (z - 1) / 4) • Fuchs.Fp FA FB FC z) (𝓝[{z : ℂ | 0 < z.im}] 1)
      (𝓝 (Fuchs.transform Jform (Fuchs.blk3 FA.C1 FB.C1 FC.C1))) := by
  set r := min (Real.exp FA.c1) (min (Real.exp FB.c1) (Real.exp FC.c1))
  have hr : 0 < r := lt_min (Real.exp_pos _) (lt_min (Real.exp_pos _) (Real.exp_pos _))
  have hsub : {z : ℂ | 0 < z.im} ⊆ {1}ᶜ := fun z hz h => by
    rw [Set.mem_singleton_iff.mp h] at hz; simp at hz
  have hs : Tendsto (fun z : ℂ => Complex.exp (Fuchs.bL (z - 1) / 4)) (𝓝[{z : ℂ | 0 < z.im}] 1) (𝓝[≠] 0) :=
    tendsto_s_bL.mono_left (nhdsWithin_mono _ hsub)
  have hlim := ((continuous_transform (Fuchs.blk3 FA.C1 FB.C1 FC.C1)).tendsto Jform).comp
    ((tendsto_fS hF hJ).comp hs)
  refine hlim.congr' ?_
  have hnear : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (1 : ℂ), ‖z - 1‖ < r := by
    have : ∀ᶠ z in 𝓝 (1 : ℂ), ‖z - 1‖ < r := by
      have := Metric.ball_mem_nhds (1 : ℂ) hr
      filter_upwards [this] with z hz
      rwa [Metric.mem_ball, dist_eq_norm] at hz
    exact this.filter_mono nhdsWithin_le_nhds
  filter_upwards [hnear, self_mem_nhdsWithin] with z hz hzi
  have h1 : ‖z - 1‖ < Real.exp FA.c1 := lt_of_lt_of_le hz (min_le_left _ _)
  have h2 : ‖z - 1‖ < Real.exp FB.c1 := lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : ‖z - 1‖ < Real.exp FC.c1 := lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_right _ _))
  exact (fp_eq_fS hA hB hC FA FB FC hzi h1 h2 h3).symm

end QA
