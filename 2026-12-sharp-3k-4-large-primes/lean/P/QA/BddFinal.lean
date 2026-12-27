import P.QA.BddAlg

/-!
# QA/BddFinal — `prop:w3-bounded` (input 1 of `QA.QuarterPInput`)

`bddOne_of_coeff`: if `𝒫` is homogeneous of degree `q` in the tensor and `X^q` divides every coefficient of
`𝒫(F̂, ·)` for an asymptotic series `F̂` of `f(s) = s F_loc(s)`, then `𝒫(F_loc(w), k)` is bounded as
`Re w → −∞`, uniformly for bounded `k` (`F_loc(w) = s⁻¹ f(s)`, `s = e^{w/4}`).
**`quarter_bddOne`**: input 1 for every list pattern good for `b_E`.
-/

open Matrix Circle Module PowerSeries Filter Topology Asymptotics

noncomputable section

set_option linter.unusedSectionVars false

namespace QA

variable {m₁ m₂ m₃ : ℕ} {κ : Type}

/-- `P` with tensor variables as coefficients -/
def Pc (P : MvPolynomial (Fuchs.CVar (Idx m₁ m₂ m₃) κ) ℂ) :
    MvPolynomial (κ × Idx m₁ m₂ m₃) (MvPolynomial (Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃) ℂ) :=
  MvPolynomial.aeval (Sum.elim (fun t => MvPolynomial.C (MvPolynomial.X t)) MvPolynomial.X) P

theorem Qp_eq (P : MvPolynomial (Fuchs.CVar (Idx m₁ m₂ m₃) κ) ℂ)
    (Fh : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ⟦X⟧) :
    Qp P Fh = MvPolynomial.map
      (MvPolynomial.aeval (fun t : Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃ => Fh t.1 t.2.1 t.2.2)).toRingHom
      (Pc P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [Qp, Pc, MvPolynomial.algHom_C, MvPolynomial.algebraMap_apply, MvPolynomial.map_C]
    simp [MvPolynomial.algebraMap_apply]
  | add p r hp hr => simp only [Qp, Pc, map_add] at hp hr ⊢; rw [hp, hr]
  | mul_X p i hp =>
    simp only [Qp, Pc, map_mul] at hp ⊢
    rw [hp]
    rcases i with t | c <;> simp

theorem ev_eq_sum (P : MvPolynomial (Fuchs.CVar (Idx m₁ m₂ m₃) κ) ℂ)
    (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (k : κ → Idx m₁ m₂ m₃ → ℂ) :
    Fuchs.Ev P τ k = ∑ d ∈ (Pc P).support,
      MvPolynomial.aeval (fun t : Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃ => τ t.1 t.2.1 t.2.2) ((Pc P).coeff d) *
        ∏ i ∈ d.support, k i.1 i.2 ^ d i := by
  have e : Fuchs.Ev P τ k = MvPolynomial.eval₂
      (MvPolynomial.aeval (fun t : Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃ => τ t.1 t.2.1 t.2.2)).toRingHom
      (fun i => k i.1 i.2) (Pc P) := by
    rw [Fuchs.Ev]
    induction P using MvPolynomial.induction_on with
    | C a => simp [Pc]
    | add p r hp hr => simp only [Pc, map_add, MvPolynomial.eval₂_add] at hp hr ⊢; rw [hp, hr]
    | mul_X p i hp =>
      simp only [Pc, map_mul, MvPolynomial.eval₂_mul] at hp ⊢
      rw [hp]
      rcases i with t | c <;> simp
  rw [e, MvPolynomial.eval₂_eq]
  rfl

variable {T : Trio m₁ m₂ m₃}

/-- **boundedness from the coefficients** -/
theorem bddOne_of_coeff (P : MvPolynomial (Fuchs.CVar (Idx m₁ m₂ m₃) κ) ℂ) {q : ℕ}
    (hhom : ∀ (c : ℂ) τ k, Fuchs.Ev P (c • τ) k = c ^ q * Fuchs.Ev P τ k)
    (hA : T.A.mass = 1 / 4) (hB : T.B.mass = 1 / 4) (hC : T.C.mass = 1 / 4)
    (WA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ) (WB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ)
    (WC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ) {Fh : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ⟦X⟧}
    (hF : ∀ a b d, Asym (fun s => fS T (fun t => Fuchs.blk3 (WA t) (WB t) (WC t)) s a b d) (Fh a b d))
    (hdiv : ∀ m, (X : ℂ⟦X⟧) ^ q ∣ (Qp P Fh).coeff m) : Fuchs.BddOne P T WA WB WC := by
  intro ρ
  set W : ℂ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun t => Fuchs.blk3 (WA t) (WB t) (WC t)
  set f : (κ × Idx m₁ m₂ m₃ →₀ ℕ) → ℂ → ℂ := fun d s =>
    MvPolynomial.aeval (fun t : Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃ => fS T W s t.1 t.2.1 t.2.2) ((Pc P).coeff d)
  have hO : ∀ d, f d =O[𝓝[≠] 0] fun s : ℂ => s ^ q := by
    intro d
    refine (asym_aeval3 (fun a b d s => fS T W s a b d) Fh hF _).isBigO ?_
    have := hdiv d
    rwa [Qp_eq, MvPolynomial.coeff_map] at this
  choose Cd hCd using fun d => (hO d).bound
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ d ∈ (Pc P).support, ‖f d s‖ ≤ Cd d * ‖s ^ q‖ :=
    (Filter.eventually_all_finset _).2 fun d _ => hCd d
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  refine ⟨4 * Real.log ε, ∑ d ∈ (Pc P).support, Cd d * ∏ i ∈ d.support, ρ ^ d i, fun w hw k hk => ?_⟩
  set s := Complex.exp (w / 4)
  have hs0 : s ≠ 0 := Complex.exp_ne_zero _
  have hsn : ‖s‖ < ε := by
    rw [Complex.norm_exp, show (w / 4).re = w.re / 4 by simp]
    calc Real.exp (w.re / 4) < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε
  have hb := hball (by simpa using hsn) hs0
  rw [FL_eq T hA hB hC, hhom, ev_eq_sum, Finset.mul_sum]
  -- termwise
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [← mul_assoc, norm_mul, norm_mul]
  have h1 : ‖s⁻¹ ^ q‖ * ‖f d s‖ ≤ Cd d := by
    have := hb d hd
    rw [norm_pow] at this
    rw [norm_pow, norm_inv]
    calc ‖s‖⁻¹ ^ q * ‖f d s‖ ≤ ‖s‖⁻¹ ^ q * (Cd d * ‖s‖ ^ q) := by gcongr
      _ = Cd d := by
        rw [inv_pow, mul_comm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hs0)), mul_one]
  have h2 : ‖∏ i ∈ d.support, k i.1 i.2 ^ d i‖ ≤ ∏ i ∈ d.support, ρ ^ d i := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hk _ _) _
  have h3 : 0 ≤ Cd d := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans h1
  exact mul_le_mul h1 h2 (norm_nonneg _) h3

theorem massPos_of (QM : QuarterModel m₁ m₂ m₃) : MassPos QM.T := by
  refine ⟨?_, ?_, ?_⟩
  · change QM.T.A.mass ≠ 0; rw [QM.massA]; norm_num
  · change QM.T.B.mass ≠ 0; rw [QM.massB]; norm_num
  · change QM.T.C.mass ≠ 0; rw [QM.massC]; norm_num

/-- **`prop:w3-bounded` (input 1 of `QA.QuarterPInput`)**, for every list pattern good for `b_E` -/
theorem quarter_bddOne (QM : QuarterModel m₁ m₂ m₃) (hr2 : twoR QM.T = twoK QM.T + 2)
    (hbE : bEs QM.T < bDs QM.T) {n₀ : ℕ} {il : Fin n₀ → Fin 3} (hg : GoodE QM.T il)
    (FA : Fuchs.MonoFrame QM.T.A.b QM.T.A.e) (FB : Fuchs.MonoFrame QM.T.B.b QM.T.B.e) (FC : Fuchs.MonoFrame QM.T.C.b QM.T.C.e) :
    Fuchs.BddOne (Fuchs.Pcov m₁ m₂ m₃ il (twoR QM.T * 2 ^ n₀ + bDs QM.T * 2 ^ n₀) (2 * (bDs QM.T * 2 ^ n₀)))
      QM.T FA.W1 FB.W1 FC.W1 := by
  obtain ⟨c₁, c₂, c₃⟩ := QM.counts
  have h := massPos_of QM
  set W : ℂ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun t => Fuchs.blk3 (FA.W1 t) (FB.W1 t) (FC.W1 t)
  set r := Real.exp (min FA.c1 (min FB.c1 FC.c1))
  have hr : 0 < r := Real.exp_pos _
  have hsA : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 (Real.exp FA.c1) :=
    Metric.ball_subset_ball (Real.exp_le_exp.mpr (min_le_left _ _))
  have hsB : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 (Real.exp FB.c1) :=
    Metric.ball_subset_ball (Real.exp_le_exp.mpr ((min_le_right _ _).trans (min_le_left _ _)))
  have hsC : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 (Real.exp FC.c1) :=
    Metric.ball_subset_ball (Real.exp_le_exp.mpr ((min_le_right _ _).trans (min_le_right _ _)))
  have hW : ∀ a b, DifferentiableOn ℂ (fun t => W t a b) (Metric.ball 0 r) := by
    rintro (a | a | a) (b | b | b) <;>
      simp only [W, Fuchs.blk3, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply]
    · exact (FA.hol_W1 a b).mono hsA
    · exact differentiableOn_const _
    · exact differentiableOn_const _
    · exact differentiableOn_const _
    · exact (FB.hol_W1 a b).mono hsB
    · exact differentiableOn_const _
    · exact differentiableOn_const _
    · exact differentiableOn_const _
    · exact (FC.hol_W1 a b).mono hsC
  have hW0 : W 0 = 1 := by
    simp only [W, Fuchs.blk3, FA.W1_zero, FB.W1_zero, FC.W1_zero, fromBlocks_one]
  obtain ⟨Fh, S', hA, hF, hS⟩ := exists_Fhat h W r hr hW hW0
  have hdiv := bdd_coeff_dvd h (by omega) (by omega) (by omega) hr2 hbE hg hA hF hS rfl
  exact bddOne_of_coeff _ (fun c τ k => Fuchs.isHom_Pcov il _ c τ k) QM.massA QM.massB QM.massC _ _ _ hA hdiv

end QA
