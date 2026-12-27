import P.Bridge.Reduce.L11Phase

/-!
# Block `Reduce`, layer `L12Lines`: 5.7–5.8, Step 5 (the spectral-lines lemma)

Paper w5, Lemma `lem:lines` and Step 5 of Prop. `prop:circle`, for a set `S` of primitive lines
closed under `v ↦ −v` (no choice of representatives):

* iterated differences `diffL` and their algebra (`diffL_add`, `diffL_eq_zero_of_mem`,
  `diffL_comp`, …);
* `mp_dot`: `y ↦ v·y` preserves Haar measure for primitive `v`;
* `ind_decomp`: if the Fourier coefficients of `1_E` vanish off the lines `ℤv`, `v ∈ S`, then
  `1_E = β + ½ Σ_{v∈S} (g_v(v·y) − β)` a.e., with `g_v` the section masses (Fourier uniqueness);
* `period_of_finite_lines`: with finitely many carrier lines and `d ≥ 2`, `O_0` has a nonzero period
  in measure.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BridgePlan.Circ

local notation "𝕋" => UnitAddCircle

open BridgePlan.Torus.G10 (ex ex_add ex_zero norm_ex ex_injective continuous_ex ex_neg)

variable {d : ℕ}

/-! ### Iterated differences -/

section Diff

variable {X : Type*} [AddCommGroup X]

/-- `diffL [h₁, …, h_q] f = Δ_{h_q} ⋯ Δ_{h₁} f`, with `Δ_h f (x) = f(x + h) − f(x)`. -/
def diffL : List X → (X → ℝ) → (X → ℝ)
  | [], f => f
  | h :: hs, f => diffL hs (fun x => f (x + h) - f x)

@[simp] lemma diffL_nil (f : X → ℝ) : diffL [] f = f := rfl

lemma diffL_cons (h : X) (hs : List X) (f : X → ℝ) :
    diffL (h :: hs) f = diffL hs (fun x => f (x + h) - f x) := rfl

lemma diffL_add (hs : List X) (f g : X → ℝ) :
    diffL hs (fun x => f x + g x) = fun x => diffL hs f x + diffL hs g x := by
  induction hs generalizing f g with
  | nil => rfl
  | cons h hs ih =>
    simp only [diffL_cons]
    rw [← ih]; congr 1; funext x; ring

lemma diffL_smul (hs : List X) (a : ℝ) (f : X → ℝ) :
    diffL hs (fun x => a * f x) = fun x => a * diffL hs f x := by
  induction hs generalizing f with
  | nil => rfl
  | cons h hs ih =>
    simp only [diffL_cons]
    rw [← ih]; congr 1; funext x; ring

lemma diffL_zero (hs : List X) : diffL hs (fun _ => (0 : ℝ)) = fun _ => 0 := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp only [diffL_cons, sub_self]; exact ih

lemma diffL_sum {ι : Type*} (s : Finset ι) (hs : List X) (f : ι → X → ℝ) :
    diffL hs (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, diffL hs (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact diffL_zero hs
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [diffL_add, ih]

lemma diffL_const_cons (h : X) (hs : List X) (a : ℝ) : diffL (h :: hs) (fun _ => a) = fun _ => 0 := by
  simp only [diffL_cons, sub_self]; exact diffL_zero hs

/-- A difference along a period kills the function. -/
lemma diffL_eq_zero_of_mem {hs : List X} {h : X} (hh : h ∈ hs) {f : X → ℝ}
    (hf : ∀ x, f (x + h) = f x) : diffL hs f = fun _ => 0 := by
  induction hs generalizing f with
  | nil => simp at hh
  | cons h' hs ih =>
    rw [diffL_cons]
    rcases List.mem_cons.1 hh with rfl | hmem
    · simp only [hf, sub_self]; exact diffL_zero hs
    · apply ih hmem
      intro x
      simp only [add_right_comm x h h', hf]

lemma diffL_comp {Y : Type*} [AddCommGroup Y] (χ : X →+ Y) (hs : List X) (G : Y → ℝ) :
    diffL hs (fun x => G (χ x)) = fun x => diffL (hs.map χ) G (χ x) := by
  induction hs generalizing G with
  | nil => rfl
  | cons h hs ih =>
    simp only [diffL_cons, List.map_cons, map_add]
    exact ih (fun y => G (y + χ h) - G y)

lemma diffL_int (hs : List X) {f : X → ℝ} (hf : ∀ x, ∃ m : ℤ, f x = m) :
    ∀ x, ∃ m : ℤ, diffL hs f x = m := by
  induction hs generalizing f with
  | nil => exact hf
  | cons h hs ih =>
    apply ih
    intro x
    obtain ⟨a, ha⟩ := hf (x + h)
    obtain ⟨b, hb⟩ := hf x
    exact ⟨a - b, by rw [ha, hb]; push_cast; ring⟩

lemma diffL_ae {mX : MeasurableSpace X} [MeasurableAdd X] {μ : Measure X} [μ.IsAddRightInvariant]
    (hs : List X) {f g : X → ℝ} (hfg : f =ᵐ[μ] g) : diffL hs f =ᵐ[μ] diffL hs g := by
  induction hs generalizing f g with
  | nil => exact hfg
  | cons h hs ih =>
    apply ih
    have h1 : (fun x => f (x + h)) =ᵐ[μ] fun x => g (x + h) :=
      (measurePreserving_add_right μ h).quasiMeasurePreserving.ae_eq_comp hfg
    filter_upwards [h1, hfg] with x hx1 hx2
    rw [hx1, hx2]

lemma measurable_diffL {mX : MeasurableSpace X} [MeasurableAdd X] (hs : List X) {f : X → ℝ}
    (hf : Measurable f) : Measurable (diffL hs f) := by
  induction hs generalizing f with
  | nil => exact hf
  | cons h hs ih => exact ih ((hf.comp (measurable_add_const h)).sub hf)

end Diff

/-- Integer differences on the circle in terms of `diffL`. -/
lemma intDiff_of_diffL : ∀ (q : ℕ) (f : 𝕋 → ℝ),
    (∀ ss : List 𝕋, ss.length = q → ∀ᵐ t, ∃ m : ℤ, diffL ss f t = m) → IntDiff q f
  | 0, f, h => h [] rfl
  | q + 1, f, h => fun s => intDiff_of_diffL q _ fun ss hss => h (s :: ss) (by simp [hss])

/-! ### Measure preservation and coefficients along a line -/

lemma mp_dot {v c : Fin d → ℤ} (hvc : idot v c = 1) :
    MeasurePreserving (dot v) (volume : Measure (Td d)) (volume : Measure 𝕋) := by
  have hm : Measurable (fun y : Td d => dot v y) := (dot v).continuous.measurable
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  have := lintegral_secMap v c (fun y => A.indicator 1 (dot v y))
    ((measurable_one.indicator hA).comp (dot v).continuous.measurable)
  simp only [dot_secMap hvc] at this
  rw [← lintegral_indicator_one (hm hA)]
  have e : ∫⁻ (a : Td d), ((fun y => (dot v) y) ⁻¹' A).indicator 1 a =
      ∫⁻ (x : Td d), A.indicator 1 ((dot v) x) := rfl
  rw [e, ← this]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [lintegral_indicator_one hA]

lemma integral_comp_dot {v c : Fin d → ℤ} (hvc : idot v c = 1) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : 𝕋 → E} (hg : AEStronglyMeasurable g volume) :
    ∫ y : Td d, g (dot v y) = ∫ t, g t := by
  rw [← integral_map (mp_dot hvc).measurable.aemeasurable (by rwa [(mp_dot hvc).map_eq]),
    (mp_dot hvc).map_eq]

/-- Two primitive vectors with a common nonzero multiple are equal up to sign. -/
lemma prim_eq_or_neg {v v' : Fin d → ℤ} (hv : Prim v) (hv' : Prim v') {n n' : ℤ} (hn : n ≠ 0)
    (h : n • v = n' • v') : v' = v ∨ v' = -v := by
  obtain ⟨c, hc⟩ := hv
  obtain ⟨c', hc'⟩ := hv'
  have h1 : n * idot v c' = n' := by rw [← idot_smul, h, idot_smul, hc', mul_one]
  have h2 : n = n' * idot v' c := by rw [← idot_smul, ← h, idot_smul, hc, mul_one]
  have h3 : idot v c' * idot v' c = 1 := by
    have : n * (idot v c' * idot v' c) = n * 1 := by rw [mul_one, ← mul_assoc, h1, ← h2]
    exact mul_left_cancel₀ hn this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h3 with ⟨_, h4⟩ | ⟨_, h4⟩
  · left
    rw [h4, mul_one] at h2; rw [h2] at h
    exact (smul_right_injective _ (by rwa [h2] at hn)).eq_iff.1 h |>.symm
  · right
    rw [h4, mul_neg_one] at h2; rw [h2, neg_smul, ← smul_neg] at h
    have := (smul_right_injective (Fin d → ℤ) (show n' ≠ 0 by rintro rfl; simp at h2; exact hn h2)).eq_iff.1 h
    exact this.symm

/-- The coefficients of `g(v·y)` on the line `ℤ v`. -/
lemma coef_comp_dot_line {v c : Fin d → ℤ} (hvc : idot v c = 1) {g : 𝕋 → ℝ} (hg : Measurable g)
    (n : ℤ) : ∫ y : Td d, ((g (dot v y) : ℝ) : ℂ) * ex (-(dot (n • v) y)) =
      ∫ t, ((g t : ℝ) : ℂ) * ex (-(n • t)) := by
  simp only [dot_smul_vec]
  exact integral_comp_dot hvc (g := fun t => ((g t : ℝ) : ℂ) * ex (-(n • t)))
    ((Complex.measurable_ofReal.comp hg).mul
      (continuous_ex.comp (continuous_neg.comp (continuous_zsmul n))).measurable).aestronglyMeasurable

/-- The coefficients of `g(v·y)` vanish off the line `ℤ v`. -/
lemma coef_comp_dot_off {v : Fin d → ℤ} (hv : Prim v) {k : Fin d → ℤ} (hk : ∀ m : ℤ, k ≠ m • v)
    (g : 𝕋 → ℝ) : ∫ y : Td d, ((g (dot v y) : ℝ) : ℂ) * ex (-(dot k y)) = 0 := by
  obtain ⟨h, hh1, hh2⟩ := exists_torus_sol (indep_of hv hk) 0 ((1 / 2 : ℝ) : 𝕋)
  have h1 : ∫ y : Td d, ((g (dot v (y + h)) : ℝ) : ℂ) * ex (-(dot k (y + h))) =
      ∫ y : Td d, ((g (dot v y) : ℝ) : ℂ) * ex (-(dot k y)) :=
    integral_add_right_eq_self (fun y => ((g (dot v y) : ℝ) : ℂ) * ex (-(dot k y))) h
  simp only [map_add, hh1, add_zero, hh2, neg_add, ex_add, ← mul_assoc] at h1
  rw [integral_mul_const] at h1
  have hne : ex (-(((1 / 2 : ℝ) : 𝕋))) ≠ 1 := ex_ne_one (neg_ne_zero.2 half_ne_zero)
  have : (∫ y : Td d, ((g (dot v y) : ℝ) : ℂ) * ex (-(dot k y))) * (ex (-(((1 / 2 : ℝ) : 𝕋))) - 1) = 0 := by
    rw [mul_sub, mul_one, h1, sub_self]
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)

/-! ### The decomposition along finitely many lines -/

lemma integrable_cexp_mul {f : Td d → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    (k : Fin d → ℤ) : Integrable fun y => ((f y : ℝ) : ℂ) * ex (-(dot k y)) := by
  refine Integrable.mono' (integrable_const M) ?_ (Eventually.of_forall fun y => ?_)
  · exact ((Complex.measurable_ofReal.comp hf).mul
      (continuous_ex.comp (continuous_neg.comp (dot k).continuous)).measurable).aestronglyMeasurable
  · rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hM y

lemma integral_ex_neg_dot (k : Fin d → ℤ) :
    ∫ y : Td d, ex (-(dot k y)) = if k = 0 then 1 else 0 := by
  simp only [← dot_neg_vec, integral_ex_dot, neg_eq_zero]

lemma secF_abs_le (v c : Fin d → ℤ) (S : Set (Td d)) (t : 𝕋) : |secF v c S t| ≤ 1 := by
  rw [abs_of_nonneg (secF_nonneg _ _ _ _)]; exact secF_le_one _ _ _ _

/-- **Decomposition along finitely many lines** (paper (eq:lines)). -/
theorem ind_decomp {E : Set (Td d)} (hE : MeasurableSet E) (S : Finset (Fin d → ℤ))
    (hprim : ∀ v ∈ S, Prim v) (hneg : ∀ v ∈ S, -v ∈ S)
    (hcov : ∀ k, k ≠ 0 → coef E k ≠ 0 → ∃ n : ℤ, ∃ v ∈ S, k = n • v)
    (c : (Fin d → ℤ) → (Fin d → ℤ)) (hc : ∀ v ∈ S, idot v (c v) = 1) :
    (fun y => E.indicator (1 : Td d → ℝ) y) =ᵐ[volume] fun y =>
      (volume E).toReal + (1 / 2) * ∑ v ∈ S, (secF v (c v) E (dot v y) - (volume E).toReal) := by
  set β := (volume E).toReal
  set g : (Fin d → ℤ) → 𝕋 → ℝ := fun v => secF v (c v) E
  have hgm : ∀ v, Measurable (g v) := fun v => measurable_secF v (c v) hE
  set R : Td d → ℝ := fun y => β + (1 / 2) * ∑ v ∈ S, (g v (dot v y) - β)
  have hRm : Measurable R := measurable_const.add (measurable_const.mul
    (Finset.measurable_sum _ fun v _ => ((hgm v).comp (dot v).continuous.measurable).sub_const _))
  have hRb : ∀ y, |R y| ≤ 1 + S.card := by
    intro y
    have hβ : |β| ≤ 1 := by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (s := E))
    have : |∑ v ∈ S, (g v (dot v y) - β)| ≤ ∑ v ∈ S, (2 : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      have := secF_abs_le v (c v) E (dot v y)
      calc |g v (dot v y) - β| ≤ |g v (dot v y)| + |β| := abs_sub _ _
        _ ≤ 2 := by simp only [g] at this ⊢; linarith
    simp only [Finset.sum_const, nsmul_eq_mul, mul_two] at this
    calc |R y| ≤ |β| + |1 / 2 * ∑ v ∈ S, (g v (dot v y) - β)| := abs_add_le _ _
      _ ≤ 1 + 1 / 2 * (S.card + S.card) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        gcongr
      _ = 1 + S.card := by ring
  have hIm : Measurable fun y : Td d => E.indicator (1 : Td d → ℝ) y := measurable_one.indicator hE
  have hIb : ∀ y, |E.indicator (1 : Td d → ℝ) y| ≤ 1 := fun y => by
    by_cases hy : y ∈ E <;> simp [hy]
  suffices h : (fun y => ((E.indicator (1 : Td d → ℝ) y : ℝ) : ℂ) - ((R y : ℝ) : ℂ)) =ᵐ[volume] 0 by
    filter_upwards [h] with y hy
    have := sub_eq_zero.1 hy
    exact_mod_cast this
  -- the coefficients
  have hcoefR : ∀ k : Fin d → ℤ, ∫ y, ((R y : ℝ) : ℂ) * ex (-(dot k y)) =
      (β : ℂ) * (if k = 0 then 1 else 0) + ∑ v ∈ S, (1 / 2 : ℂ) *
        ((∫ y, ((g v (dot v y) : ℝ) : ℂ) * ex (-(dot k y))) - (β : ℂ) * (if k = 0 then 1 else 0)) := by
    intro k
    have hTi : ∀ v, Integrable fun y => ((g v (dot v y) : ℝ) : ℂ) * ex (-(dot k y)) := fun v =>
      integrable_cexp_mul ((hgm v).comp (dot v).continuous.measurable)
        (fun y => secF_abs_le v (c v) E (dot v y)) k
    have hei : Integrable fun y : Td d => ex (-(dot k y)) :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (continuous_ex.comp (continuous_neg.comp (dot k).continuous)).measurable.aestronglyMeasurable
        (Eventually.of_forall fun y => (norm_ex _).le)
    have hexp : ∀ y, ((R y : ℝ) : ℂ) * ex (-(dot k y)) = (β : ℂ) * ex (-(dot k y)) +
        ∑ v ∈ S, (1 / 2 : ℂ) * (((g v (dot v y) : ℝ) : ℂ) * ex (-(dot k y)) -
          (β : ℂ) * ex (-(dot k y))) := fun y => by
      simp only [R]; push_cast
      simp only [add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun v _ => by ring
    simp only [hexp]
    have hti : ∀ v, Integrable fun y => (1 / 2 : ℂ) * (((g v (dot v y) : ℝ) : ℂ) * ex (-(dot k y)) -
        (β : ℂ) * ex (-(dot k y))) := fun v => ((hTi v).sub (hei.const_mul _)).const_mul _
    rw [integral_add (hei.const_mul _) (integrable_finsetSum _ fun v _ => hti v),
      integral_const_mul, integral_finsetSum _ fun v _ => hti v, integral_ex_neg_dot]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_const_mul, integral_sub (hTi v) (hei.const_mul _), integral_const_mul,
      integral_ex_neg_dot]
  -- along a line of `S`
  have hline : ∀ v ∈ S, ∀ n : ℤ,
      ∫ y, ((g v (dot v y) : ℝ) : ℂ) * ex (-(dot (n • v) y)) = coef E (n • v) := fun v hv n => by
    rw [coef_comp_dot_line (hc v hv) (hgm v), secF_coef (hc v hv) hE]
  have hcoef0 : coef E 0 = β := by
    simp only [coef, dot_zero_vec, neg_zero, ex_zero, mul_one]
    rw [integral_complex_ofReal, integral_indicator_one hE]; rfl
  apply ae_eq_zero_of_forall_integral_mul (B := range (UnitAddTorus.mFourier (d := Fin d)))
    UnitAddTorus.span_mFourier_closure_eq_top
    ((integrable_cexp_mul hIm hIb 0 |>.congr (Eventually.of_forall fun y => by
      simp [dot_zero_vec, ex_zero])).sub (integrable_cexp_mul hRm hRb 0 |>.congr
      (Eventually.of_forall fun y => by simp [dot_zero_vec, ex_zero])))
  rintro _ ⟨k', rfl⟩
  set k := -k'
  have hk' : ∀ y, UnitAddTorus.mFourier k' y = ex (-(dot k y)) := fun y => by
    rw [mFourier_eq_ex, dot_neg_vec, neg_neg]
  simp only [hk', Pi.sub_apply, sub_mul]
  rw [integral_sub (integrable_cexp_mul hIm hIb k) (integrable_cexp_mul hRm hRb k), hcoefR k]
  change coef E k - _ = 0
  by_cases hk0 : k = 0
  · rw [hk0, hcoef0]
    simp only [if_true, mul_one]
    have : ∀ v ∈ S, (1 / 2 : ℂ) *
        ((∫ y, ((g v (dot v y) : ℝ) : ℂ) * ex (-(dot (0 : Fin d → ℤ) y))) - β) = 0 :=
      fun v hv => by
        have := hline v hv 0
        rw [zero_smul] at this
        rw [this, hcoef0, sub_self, mul_zero]
    rw [Finset.sum_eq_zero this, add_zero, sub_self]
  · simp only [hk0, if_false, mul_zero, sub_zero, zero_add]
    by_cases hon : ∃ n : ℤ, ∃ v ∈ S, k = n • v
    · obtain ⟨n, v₀, hv₀, hkn⟩ := hon
      have hn0 : n ≠ 0 := by rintro rfl; rw [zero_smul] at hkn; exact hk0 hkn
      have hv₀0 : v₀ ≠ -v₀ := by
        intro h
        apply (hprim v₀ hv₀).ne_zero
        have : (2 : ℤ) • v₀ = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel v₀
        exact (smul_eq_zero.1 this).resolve_left (by norm_num)
      rw [Finset.sum_eq_add_of_mem v₀ (-v₀) hv₀ (hneg v₀ hv₀) hv₀0]
      · rw [hkn, hline v₀ hv₀ n]
        have : n • v₀ = (-n) • (-v₀) := by rw [neg_smul_neg]
        rw [this, hline (-v₀) (hneg v₀ hv₀) (-n), ← this]
        ring
      · intro v hv hvne
        rw [coef_comp_dot_off (hprim v hv) (fun m hm => ?_), mul_zero]
        rw [hkn] at hm
        rcases prim_eq_or_neg (hprim v₀ hv₀) (hprim v hv) hn0 hm with h | h
        · exact hvne.1 h
        · exact hvne.2 h
    · push Not at hon
      have hc0 : coef E k = 0 := by
        by_contra hne
        obtain ⟨n, v, hv, hkv⟩ := hcov k hk0 hne
        exact hon n v hv hkv
      rw [hc0, Finset.sum_eq_zero fun v hv => by
        rw [coef_comp_dot_off (hprim v hv) (fun m hm => hon m v hv hm) _, mul_zero], sub_zero]

/-! ### Step 5: finitely many lines give a period -/

lemma mem_zipWith_of_mem {α β γ : Type*} (f : α → β → γ) :
    ∀ (l : List α) (ss : List β), l.length = ss.length → ∀ a ∈ l, ∃ s, f a s ∈ List.zipWith f l ss
  | [], _, _, a, ha => by simp at ha
  | b :: l, [], h, _, _ => by simp at h
  | b :: l, s :: ss, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact ⟨s, by simp⟩
    · obtain ⟨s', hs'⟩ := mem_zipWith_of_mem f l ss (by simpa using h) a ha'
      exact ⟨s', by simp [hs']⟩

lemma map_zipWith_eq {α β γ : Type*} (f : α → β → γ) (g : γ → β) :
    ∀ (l : List α) (ss : List β), l.length = ss.length → (∀ a ∈ l, ∀ s, g (f a s) = s) →
      (List.zipWith f l ss).map g = ss
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b :: l, s :: ss, h, hg => by
    simp only [List.zipWith_cons_cons, List.map_cons, hg b (List.mem_cons_self) s, List.cons.injEq,
      true_and]
    exact map_zipWith_eq f g l ss (by simpa using h) fun a ha => hg a (List.mem_cons_of_mem _ ha)

lemma measurableSet_intVal {f : 𝕋 → ℝ} (hf : Measurable f) :
    MeasurableSet {t | ∃ m : ℤ, f t = m} := by
  have : {t | ∃ m : ℤ, f t = m} = f ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext t; simp [eq_comm]
  rw [this]; exact hf (Set.countable_range _).measurableSet

lemma secF_mem_Icc (v c : Fin d → ℤ) (S : Set (Td d)) (t : 𝕋) : secF v c S t ∈ Icc (0 : ℝ) 1 :=
  ⟨secF_nonneg _ _ _ _, secF_le_one _ _ _ _⟩

lemma exists_ker_ne_zero (hd : 2 ≤ d) {v : Fin d → ℤ} (hv : Prim v) :
    ∃ h : Td d, h ≠ 0 ∧ dot v h = 0 := by
  classical
  set e : Fin d → Fin d → ℤ := fun i => Pi.single i 1
  have he : ∀ i, Prim (e i) := fun i => ⟨e i, by simp [idot, e, Pi.single_apply]⟩
  have hne : ∀ i j, i ≠ j → e j ≠ e i ∧ e j ≠ -e i := fun i j hij => by
    constructor
    · intro h; have := congrFun h j; simp [e, Pi.single_apply, hij.symm] at this
    · intro h; have := congrFun h j; simp [e, Pi.single_apply, hij.symm] at this
  set i0 : Fin d := ⟨0, by omega⟩
  set i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨u, hu, hu1, hu2⟩ : ∃ u, Prim u ∧ u ≠ v ∧ u ≠ -v := by
    by_cases h0 : e i0 = v ∨ e i0 = -v
    · refine ⟨e i1, he i1, fun h => ?_, fun h => ?_⟩
      · rcases h0 with h0 | h0
        · exact (hne i0 i1 h01).1 (h.trans h0.symm)
        · exact (hne i0 i1 h01).2 (by rw [h, h0, neg_neg])
      · rcases h0 with h0 | h0
        · exact (hne i0 i1 h01).2 (by rw [h, h0])
        · exact (hne i0 i1 h01).1 (by rw [h, h0])
    · push Not at h0
      exact ⟨e i0, he i0, h0.1, h0.2⟩
  obtain ⟨h, hh1, hh2⟩ := exists_torus_sol (prim_indep hv hu hu1 hu2) 0 ((1 / 2 : ℝ) : 𝕋)
  refine ⟨h, fun h0 => half_ne_zero ?_, hh1⟩
  rw [← hh2, h0, map_zero]

/-- **Step 5 of Prop. `prop:circle`** (Lemma `lem:lines` and aperiodicity): if only finitely many
primitive lines carry nonzero Fourier coefficients of `1_E`, `0 < |E| < 1/2` and `d ≥ 2`, then `E`
has a nonzero period in measure. -/
theorem period_of_finite_lines {E : Set (Td d)} (hE : MeasurableSet E)
    (hβ0 : 0 < (volume E).toReal) (hβ : (volume E).toReal < 1 / 2)
    (hfin : {v : Fin d → ℤ | Prim v ∧ ∃ n : ℤ, n ≠ 0 ∧ coef E (n • v) ≠ 0}.Finite) (hd : 2 ≤ d) :
    ∃ h : Td d, h ≠ 0 ∧ ∀ᵐ x, (x ∈ E ↔ x + h ∈ E) := by
  classical
  set β := (volume E).toReal
  set S := hfin.toFinset
  have hmemS : ∀ v, v ∈ S ↔ Prim v ∧ ∃ n : ℤ, n ≠ 0 ∧ coef E (n • v) ≠ 0 :=
    fun v => hfin.mem_toFinset
  have hprim : ∀ v ∈ S, Prim v := fun v hv => ((hmemS v).1 hv).1
  have hneg : ∀ v ∈ S, -v ∈ S := fun v hv => by
    obtain ⟨hp, n, hn, hcn⟩ := (hmemS v).1 hv
    exact (hmemS _).2 ⟨hp.neg, -n, neg_ne_zero.2 hn, by rwa [neg_smul_neg]⟩
  have hcov : ∀ k, k ≠ 0 → coef E k ≠ 0 → ∃ n : ℤ, ∃ v ∈ S, k = n • v := by
    intro k hk hck
    obtain ⟨n, hn, v, hv, rfl⟩ := exists_prim hk
    exact ⟨n, v, (hmemS v).2 ⟨hv, n, hn, hck⟩, rfl⟩
  let c : (Fin d → ℤ) → Fin d → ℤ := fun v => if h : Prim v then h.choose else 0
  have hc : ∀ v ∈ S, idot v (c v) = 1 := fun v hv => by
    simp only [c, hprim v hv, ↓reduceDIte]; exact (hprim v hv).choose_spec
  have hdec := ind_decomp hE S hprim hneg hcov c hc
  set F : Td d → ℝ := fun y => E.indicator (1 : Td d → ℝ) y
  have hF01 : ∀ y, F y = 0 ∨ F y = 1 := fun y => by
    by_cases hy : y ∈ E <;> simp [F, hy]
  -- `S` is not empty
  obtain ⟨v₀, hv₀⟩ : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp only [hS, Finset.sum_empty, mul_zero, add_zero] at hdec
    obtain ⟨y, hy⟩ := hdec.exists
    rcases hF01 y with h | h
    · change F y = _ at hy; rw [h] at hy; simp only at hy; linarith
    · change F y = _ at hy; rw [h] at hy; simp only at hy; linarith
  have hvc₀ := hc v₀ hv₀
  have hnv₀ := hneg v₀ hv₀
  have hneq : -v₀ ≠ v₀ := fun h => (hprim v₀ hv₀).ne_zero (by
    have : (2 : ℤ) • v₀ = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel v₀
    exact (smul_eq_zero.1 this).resolve_left (by norm_num))
  have hnv₀' : -v₀ ∈ S.erase v₀ := Finset.mem_erase.2 ⟨hneq, hnv₀⟩
  -- the other lines and the increments killing them
  set T := (S.erase v₀).erase (-v₀)
  have hT : ∀ u ∈ T, u ∈ S ∧ u ≠ v₀ ∧ u ≠ -v₀ := fun u hu => by
    simp only [T, Finset.mem_erase] at hu
    exact ⟨hu.2.2, hu.2.1, hu.1⟩
  have hsol : ∀ u ∈ T, ∀ s : 𝕋, ∃ x : Td d, dot u x = 0 ∧ dot v₀ x = s := fun u hu s => by
    obtain ⟨huS, h1, h2⟩ := hT u hu
    exact exists_torus_sol (prim_indep (hprim u huS) (hprim v₀ hv₀) (Ne.symm h1)
      (fun h => h2 (by rw [h, neg_neg]))) 0 s
  let H : (Fin d → ℤ) → 𝕋 → Td d := fun u s =>
    if hu : u ∈ T then (hsol u hu s).choose else 0
  have hH1 : ∀ u ∈ T, ∀ s, dot u (H u s) = 0 := fun u hu s => by
    simp only [H, hu, ↓reduceDIte]; exact (hsol u hu s).choose_spec.1
  have hH2 : ∀ u ∈ T, ∀ s, dot v₀ (H u s) = s := fun u hu s => by
    simp only [H, hu, ↓reduceDIte]; exact (hsol u hu s).choose_spec.2
  set Tl := T.toList
  -- the line function
  set g : (Fin d → ℤ) → 𝕋 → ℝ := fun v => secF v (c v) E
  have hgm : ∀ v, Measurable (g v) := fun v => measurable_secF v (c v) hE
  set Gf : 𝕋 → ℝ := fun t => (1 / 2) * (g v₀ t + g (-v₀) (-t))
  have hGm : Measurable Gf :=
    measurable_const.mul ((hgm v₀).add ((hgm (-v₀)).comp measurable_neg))
  have hG01 : ∀ t, Gf t ∈ Icc (0 : ℝ) 1 := fun t => by
    have h1 := secF_mem_Icc v₀ (c v₀) E t
    have h2 := secF_mem_Icc (-v₀) (c (-v₀)) E (-t)
    simp only [Gf, g]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  -- integer differences
  have hdiff : ∀ ss : List 𝕋, ss.length = Tl.length → ∀ᵐ t, ∃ m : ℤ, diffL ss Gf t = m := by
    intro ss hss
    set hs := List.zipWith H Tl ss
    have hmap : hs.map (dot v₀) = ss :=
      map_zipWith_eq H (dot v₀) Tl ss hss.symm fun u hu s => hH2 u (Finset.mem_toList.1 hu) s
    -- the right side of the decomposition, after the differences
    have hR : diffL hs (fun y => β + (1 / 2) * ∑ v ∈ S, (g v (dot v y) - β)) =
        fun y => diffL ss Gf (dot v₀ y) := by
      have hsplit : (fun y => β + (1 / 2) * ∑ v ∈ S, (g v (dot v y) - β)) = fun y =>
          (β - (1 / 2) * S.card * β) + (Gf (dot v₀ y) + ∑ v ∈ T, (1 / 2) * g v (dot v y)) := by
        funext y
        have h1 : ∑ v ∈ S, (g v (dot v y) - β) = ∑ v ∈ S, g v (dot v y) - S.card * β := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ v ∈ S, g v (dot v y) =
            g v₀ (dot v₀ y) + (g (-v₀) (dot (-v₀) y) + ∑ v ∈ T, g v (dot v y)) := by
          rw [← Finset.add_sum_erase S _ hv₀, ← Finset.add_sum_erase (S.erase v₀) _ hnv₀']
        rw [h1, h2, dot_neg_vec]
        simp only [Gf]
        rw [← Finset.mul_sum]
        ring
      rw [hsplit, diffL_add, diffL_add, diffL_sum]
      have hconst : diffL hs (fun _ => β - (1 / 2) * S.card * β) = fun _ => 0 := by
        rcases hTl : Tl with _ | ⟨u, Tl'⟩
        · have hT0 : T = ∅ := by rw [← Finset.toList_eq_nil]; exact hTl
          have hcard : S.card = 2 := by
            have h1 := Finset.card_erase_add_one hv₀
            have h2 := Finset.card_erase_add_one hnv₀'
            rw [show ((S.erase v₀).erase (-v₀)) = T from rfl, hT0, Finset.card_empty] at h2
            omega
          have hs0 : hs = [] := by
            simp only [hs, hTl, List.zipWith_nil_left]
          rw [hs0, hcard]; funext y; simp only [diffL_nil]; push_cast; ring
        · have : hs = H u (ss.head!) :: List.zipWith H Tl' ss.tail := by
            rcases ss with _ | ⟨s, ss'⟩
            · simp [hTl] at hss
            · simp [hs, hTl]
          rw [this]; exact diffL_const_cons _ _ _
      have hTpart : ∀ v ∈ T, diffL hs (fun y => (1 / 2) * g v (dot v y)) = fun _ => 0 := by
        intro v hv
        obtain ⟨s, hs'⟩ := mem_zipWith_of_mem H Tl ss hss.symm v (Finset.mem_toList.2 hv)
        refine diffL_eq_zero_of_mem hs' fun x => ?_
        rw [map_add, hH1 v hv s, add_zero]
      have hmain : diffL hs (fun y => Gf (dot v₀ y)) = fun y => diffL ss Gf (dot v₀ y) := by
        have hmap' : hs.map (dot v₀).toAddMonoidHom = ss := hmap
        have := diffL_comp (dot v₀).toAddMonoidHom hs Gf
        rw [hmap'] at this
        exact this
      rw [hconst, hmain]
      funext y
      simp only [zero_add]
      rw [Finset.sum_congr rfl fun v hv => congrFun (hTpart v hv) y, Finset.sum_const_zero, add_zero]
    have h1 := diffL_int hs (f := F) fun y => by
      rcases hF01 y with h | h
      · exact ⟨0, by rw [h]; simp⟩
      · exact ⟨1, by rw [h]; simp⟩
    have h2 := diffL_ae (μ := (volume : Measure (Td d))) hs hdec
    rw [hR] at h2
    have h3 : ∀ᵐ y : Td d, ∃ m : ℤ, diffL ss Gf (dot v₀ y) = m :=
      h2.mono fun y hy => by simp only at hy; rw [← hy]; exact h1 y
    have hmp := mp_dot hvc₀
    rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable
      (measurableSet_intVal (measurable_diffL ss hGm))]
    exact h3
  obtain ⟨k, c', hphase⟩ := phase_of_intDiff Tl.length Gf hGm (intDiff_of_diffL _ _ hdiff)
  -- the mean of the line function
  have hmean : ∫ t, Gf t = β := by
    have hi : ∀ v, Integrable (g v) := fun v => Integrable.mono' (integrable_const (1 : ℝ))
      (hgm v).aestronglyMeasurable (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]; exact secF_abs_le _ _ _ _)
    simp only [Gf]
    have hneg' : Integrable fun t => g (-v₀) (-t) :=
      ((Measure.measurePreserving_neg volume).integrable_comp (hi _).aestronglyMeasurable).2 (hi _)
    rw [integral_const_mul, integral_add (hi v₀) hneg',
      integral_neg_eq_self (fun t => g (-v₀) t), integral_secF _ _ hE, integral_secF _ _ hE]
    ring
  -- the coefficients of the line function
  have hcint : ∀ f : 𝕋 → ℝ, Measurable f → (∀ t, |f t| ≤ 1) → ∀ n : ℤ,
      Integrable fun t => ((f t : ℝ) : ℂ) * ex (-(n • t)) := fun f hf hb n =>
    Integrable.mono' (integrable_const (1 : ℝ))
      ((Complex.measurable_ofReal.comp hf).mul
        (continuous_ex.comp (continuous_neg.comp (continuous_zsmul n))).measurable).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hb t)
  have hGcoef : ∀ n : ℤ, ∫ t, ((Gf t : ℝ) : ℂ) * ex (-(n • t)) = coef E (n • v₀) := by
    intro n
    have h1 : ∫ t, ((g v₀ t : ℝ) : ℂ) * ex (-(n • t)) = coef E (n • v₀) := secF_coef hvc₀ hE n
    have h2 : ∫ t, ((g (-v₀) (-t) : ℝ) : ℂ) * ex (-(n • t)) = coef E (n • v₀) := by
      have := integral_neg_eq_self (fun t => ((g (-v₀) t : ℝ) : ℂ) * ex (-(n • -t))) volume
      simp only [neg_neg] at this
      rw [this]
      have h3 : ∀ t : 𝕋, -(n • -t) = -((-n) • t) := fun t => by rw [smul_neg, neg_smul]
      simp only [h3]
      rw [secF_coef (hc _ hnv₀) hE (-n), neg_smul_neg]
    have hi1 := hcint (g v₀) (hgm v₀) (fun t => secF_abs_le _ _ _ _) n
    have hi2 := hcint (fun t => g (-v₀) (-t)) ((hgm (-v₀)).comp measurable_neg)
      (fun t => secF_abs_le _ _ _ _) n
    have : ∀ t, ((Gf t : ℝ) : ℂ) * ex (-(n • t)) = (1 / 2 : ℂ) *
        (((g v₀ t : ℝ) : ℂ) * ex (-(n • t)) + ((g (-v₀) (-t) : ℝ) : ℂ) * ex (-(n • t))) := fun t => by
      simp only [Gf]; push_cast; ring
    simp only [this]
    rw [integral_const_mul, integral_add hi1 hi2, h1, h2]; ring
  obtain ⟨n₀, hn₀, hcn₀⟩ := ((hmemS v₀).1 hv₀).2
  -- the line function takes the values `0` and `1`
  have hG01' : ∀ᵐ t, Gf t = 0 ∨ Gf t = 1 := by
    by_cases hk : k = 0
    · subst hk
      simp only [zero_smul, zero_add] at hphase
      obtain ⟨t₀, ht₀⟩ := hphase.exists
      set r := Gf t₀
      have hr := hG01 t₀
      have hint : ∀ᵐ t, ∃ m : ℤ, Gf t - r = m := hphase.mono fun t ht => by
        have : ((Gf t - r : ℝ) : 𝕋) = 0 := by rw [AddCircle.coe_sub, ht, ht₀, sub_self]
        obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 this
        exact ⟨m, by simpa using hm.symm⟩
      by_cases hr01 : r = 0 ∨ r = 1
      · filter_upwards [hint] with t ⟨m, hm⟩
        have ht := hG01 t
        have hm' : Gf t = m + r := by linarith
        rcases hr01 with h | h
        · rw [h, add_zero] at hm'
          have h0 : (0 : ℝ) ≤ m := hm' ▸ ht.1
          have h1 : (m : ℝ) ≤ 1 := hm' ▸ ht.2
          have h0' : 0 ≤ m := by exact_mod_cast h0
          have h1' : m ≤ 1 := by exact_mod_cast h1
          rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
          · left; simpa using hm'
          · right; simpa using hm'
        · rw [h] at hm'
          have h0 : (-1 : ℝ) ≤ m := by linarith [ht.1]
          have h1 : (m : ℝ) ≤ 0 := by linarith [ht.2]
          have h0' : -1 ≤ m := by exact_mod_cast h0
          have h1' : m ≤ 0 := by exact_mod_cast h1
          rcases (show m = -1 ∨ m = 0 by omega) with rfl | rfl
          · left; rw [hm']; push_cast; ring
          · right; rw [hm']; push_cast; ring
      · exfalso
        push Not at hr01
        have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr01.1)
        have hr1 : r < 1 := lt_of_le_of_ne hr.2 hr01.2
        have hconst : ∀ᵐ t, Gf t = r := hint.mono fun t ⟨m, hm⟩ => by
          have ht := hG01 t
          have h1 : (m : ℝ) < 1 := by linarith [ht.2]
          have h2 : (-1 : ℝ) < m := by linarith [ht.1]
          have h1' : m < 1 := by exact_mod_cast h1
          have h2' : -1 < m := by exact_mod_cast h2
          have hm0 : m = 0 := by omega
          rw [hm0] at hm; simp at hm; linarith
        apply hcn₀
        rw [← hGcoef n₀, integral_congr_ae (hconst.mono fun t ht => by
          show ((Gf t : ℝ) : ℂ) * ex (-(n₀ • t)) = (r : ℂ) * ex ((-n₀) • t)
          rw [ht, ex_neg_zsmul]), integral_const_mul, integral_ex_zsmul (neg_ne_zero.2 hn₀),
          mul_zero]
    · exfalso
      have := mean_of_phase hGm hG01 hk hphase
      rw [hmean] at this; linarith
  have hg01 : ∀ᵐ t, g v₀ t = 0 ∨ g v₀ t = 1 := hG01'.mono fun t ht => by
    have h1 := secF_mem_Icc v₀ (c v₀) E t
    have h2 := secF_mem_Icc (-v₀) (c (-v₀)) E (-t)
    simp only [Gf, g] at ht h1 h2 ⊢
    rcases ht with h | h
    · left; exact le_antisymm (by linarith [h2.1]) h1.1
    · right; exact le_antisymm h1.2 (by linarith [h2.2])
  -- conditional variance
  have hFm : Measurable F := measurable_one.indicator hE
  have hφm : Measurable fun y => (F y - g v₀ (dot v₀ y)) ^ 2 :=
    (hFm.sub ((hgm v₀).comp (dot v₀).continuous.measurable)).pow_const 2
  have hφi : Integrable fun y => (F y - g v₀ (dot v₀ y)) ^ 2 :=
    Integrable.mono' (integrable_const (4 : ℝ)) hφm.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        have h1 := secF_mem_Icc v₀ (c v₀) E (dot v₀ y)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        rcases hF01 y with h | h <;> rw [h] <;> simp only [g] at h1 ⊢ <;> nlinarith [h1.1, h1.2])
  have hvar : ∫ y, (F y - g v₀ (dot v₀ y)) ^ 2 = 0 := by
    rw [← integral_secMap v₀ (c v₀) hφi]
    have hinner : ∀ t, ∫ x, (F (secMap v₀ (c v₀) (t, x)) -
        g v₀ (dot v₀ (secMap v₀ (c v₀) (t, x)))) ^ 2 = g v₀ t - g v₀ t ^ 2 := by
      intro t
      simp only [dot_secMap hvc₀]
      have hsq : ∀ x, (F (secMap v₀ (c v₀) (t, x)) - g v₀ t) ^ 2 =
          (1 - 2 * g v₀ t) * F (secMap v₀ (c v₀) (t, x)) + g v₀ t ^ 2 := fun x => by
        rcases hF01 (secMap v₀ (c v₀) (t, x)) with h | h <;> rw [h] <;> ring
      simp only [hsq]
      have hFi : Integrable fun x => F (secMap v₀ (c v₀) (t, x)) :=
        Integrable.mono' (integrable_const (1 : ℝ))
          (hFm.comp (continuous_secMap_t v₀ (c v₀) t).measurable).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rcases hF01 (secMap v₀ (c v₀) (t, x)) with h | h <;> simp [h])
      rw [integral_add (hFi.const_mul _) (integrable_const _), integral_const_mul,
        ← secF_eq_integral v₀ (c v₀) hE t, integral_const]
      simp only [g, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      ring
    simp only [hinner]
    rw [integral_congr_ae (hg01.mono fun t ht => show g v₀ t - g v₀ t ^ 2 = (0 : 𝕋 → ℝ) t by
      rcases ht with h | h <;> rw [h] <;> simp)]
    simp
  have hFg : ∀ᵐ y, F y = g v₀ (dot v₀ y) := by
    have := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) hφi).1 hvar
    filter_upwards [this] with y hy
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff] at hy
    exact sub_eq_zero.1 hy
  -- the period
  obtain ⟨h, hh0, hh⟩ := exists_ker_ne_zero hd (hprim v₀ hv₀)
  refine ⟨h, hh0, ?_⟩
  have hFg' : ∀ᵐ y, F (y + h) = g v₀ (dot v₀ (y + h)) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
      (p := fun y => F y = g v₀ (dot v₀ y)) hFg
  filter_upwards [hFg, hFg'] with y h1 h2
  rw [map_add, hh, add_zero] at h2
  have : F y = F (y + h) := h1.trans h2.symm
  simp only [F] at this
  by_cases hy : y ∈ E <;> by_cases hyh : y + h ∈ E <;> simp [hy, hyh] at this ⊢

end BridgePlan.Circ
