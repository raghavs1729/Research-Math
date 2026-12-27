import P.Bridge.Reduce.L1Base
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Bases
import P.Statement

/-!
# Block `Reduce`, layer `L2Arcs`

The parts `FA.Runs`, `FA.Integrate`, `FA.Arcs`, `FA.Comps`, `FA.Edit`, `FA.EditMeasure`, `FA.TransferGeom`, `FA.Finite`, `FA.Transfer`, `FA.Conclude`, one `section` each.
Each section treats one step of the reduction.
-/

/-! ## Part `FA.Runs` -/

section

/-!
# Block `Reduce`, 5.10 (FINITEARCS), infrastructure: runs of a periodic open subset of `ℝ`

A `1`-periodic open set `U ⊆ ℝ` missing some point is the
disjoint union of its *runs*, the maximal open intervals `(a, b) ⊆ U` with `a, b ∉ U`
(`exists_run`, `run_eq_of_mem`); runs have length at most `1`; translating a run by an integer gives
a run.
-/

open Set

namespace BridgePlan.FA

/-- `U` is `1`-periodic. -/
def Per (U : Set ℝ) : Prop := ∀ x, x ∈ U ↔ x + 1 ∈ U

/-- `(a, b)` is a run of `U`: a maximal open interval inside `U`. -/
def IsRun (U : Set ℝ) (a b : ℝ) : Prop := a < b ∧ Ioo a b ⊆ U ∧ a ∉ U ∧ b ∉ U

variable {U : Set ℝ}

lemma Per.add_nat (hU : Per U) (x : ℝ) (n : ℕ) : x + n ∈ U ↔ x ∈ U := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ← add_assoc, ← hU]; exact ih

lemma Per.add_int (hU : Per U) (x : ℝ) (n : ℤ) : x + n ∈ U ↔ x ∈ U := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hU.add_nat x m
  · have := hU.add_nat (x - m) m
    simp only [sub_add_cancel] at this
    simp only [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]
    exact this.symm

lemma Per.compl (hU : Per U) : Per Uᶜ := fun x => by simp [hU x]

lemma exists_not_mem_le (hU : Per U) {c : ℝ} (hc : c ∉ U) (x : ℝ) : ∃ t ≤ x, t ∉ U := by
  obtain ⟨n, hn⟩ := exists_int_gt (c - x)
  refine ⟨c - n, by linarith, ?_⟩
  rw [← hU.add_int (c - n) n]; simpa using hc

lemma exists_not_mem_ge (hU : Per U) {c : ℝ} (hc : c ∉ U) (x : ℝ) : ∃ t ≥ x, t ∉ U := by
  obtain ⟨n, hn⟩ := exists_int_gt (x - c)
  refine ⟨c + n, by linarith, ?_⟩
  rwa [hU.add_int c n]

/-- Every point of a periodic open set missing a point lies in a run. -/
theorem exists_run (hUo : IsOpen U) (hU : Per U) {c : ℝ} (hc : c ∉ U) {x : ℝ} (hx : x ∈ U) :
    ∃ a b, IsRun U a b ∧ x ∈ Ioo a b := by
  set L := {t | t ≤ x ∧ t ∉ U}
  set R := {t | x ≤ t ∧ t ∉ U}
  have hLne : L.Nonempty := let ⟨t, ht, htU⟩ := exists_not_mem_le hU hc x; ⟨t, ht, htU⟩
  have hRne : R.Nonempty := let ⟨t, ht, htU⟩ := exists_not_mem_ge hU hc x; ⟨t, ht, htU⟩
  have hLb : BddAbove L := ⟨x, fun t ht => ht.1⟩
  have hRb : BddBelow R := ⟨x, fun t ht => ht.1⟩
  have hLc : IsClosed L := isClosed_le continuous_id continuous_const |>.inter hUo.isClosed_compl
  have hRc : IsClosed R := isClosed_le continuous_const continuous_id |>.inter hUo.isClosed_compl
  set a := sSup L
  set b := sInf R
  have haL : a ∈ L := hLc.csSup_mem hLne hLb
  have hbR : b ∈ R := hRc.csInf_mem hRne hRb
  have hax : a < x := lt_of_le_of_ne haL.1 (fun h => haL.2 (h ▸ hx))
  have hxb : x < b := lt_of_le_of_ne hbR.1 (fun h => hbR.2 (h.symm ▸ hx))
  refine ⟨a, b, ⟨hax.trans hxb, ?_, haL.2, hbR.2⟩, hax, hxb⟩
  intro t ⟨hat, htb⟩
  by_contra htU
  rcases le_total t x with htx | hxt
  · exact absurd (le_csSup hLb ⟨htx, htU⟩) (not_le.2 hat)
  · exact absurd (csInf_le hRb ⟨hxt, htU⟩) (not_le.2 htb)

/-- Runs that share a point coincide. -/
theorem run_eq_of_mem {a b a' b' x : ℝ} (h : IsRun U a b) (h' : IsRun U a' b')
    (hx : x ∈ Ioo a b) (hx' : x ∈ Ioo a' b') : a = a' ∧ b = b' := by
  obtain ⟨-, hab, ha, hb⟩ := h
  obtain ⟨-, hab', ha', hb'⟩ := h'
  have h1 : a' ≤ a := by
    by_contra h; push Not at h
    exact ha' (hab ⟨h, hx'.1.trans hx.2⟩)
  have h2 : a ≤ a' := by
    by_contra h; push Not at h
    exact ha (hab' ⟨h, hx.1.trans hx'.2⟩)
  have h3 : b ≤ b' := by
    by_contra h; push Not at h
    exact hb' (hab ⟨hx.1.trans hx'.2, h⟩)
  have h4 : b' ≤ b := by
    by_contra h; push Not at h
    exact hb (hab' ⟨hx'.1.trans hx.2, h⟩)
  exact ⟨le_antisymm h2 h1, le_antisymm h3 h4⟩

/-- Distinct runs are disjoint. -/
theorem run_disjoint {a b a' b' : ℝ} (h : IsRun U a b) (h' : IsRun U a' b') (hne : a ≠ a') :
    Disjoint (Ioo a b) (Ioo a' b') :=
  Set.disjoint_left.2 fun x hx hx' => hne (run_eq_of_mem h h' hx hx').1

/-- Integer translates of runs are runs. -/
lemma IsRun.add_int (hU : Per U) {a b : ℝ} (h : IsRun U a b) (n : ℤ) : IsRun U (a + n) (b + n) := by
  obtain ⟨hab, hsub, ha, hb⟩ := h
  refine ⟨by linarith, fun t ht => ?_, by rwa [hU.add_int], by rwa [hU.add_int]⟩
  have : t - n ∈ U := hsub ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have := (hU.add_int (t - n) n).2 this
  simpa using this

/-- Runs of a periodic set missing a point have length at most `1`. -/
lemma IsRun.length_le_one (hU : Per U) {c : ℝ} (hc : c ∉ U) {a b : ℝ} (h : IsRun U a b) :
    b - a ≤ 1 := by
  by_contra hlt; push Not at hlt
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℤ, a < c + n ∧ c + n ≤ a + 1 := by
    refine ⟨⌊a + 1 - c⌋, ?_, ?_⟩
    · have := Int.lt_floor_add_one (a + 1 - c); linarith
    · have := Int.floor_le (a + 1 - c); linarith
  exact (show c + n ∉ U by rwa [hU.add_int]) (h.2.1 ⟨hn1, by linarith⟩)

end BridgePlan.FA

end

/-! ## Part `FA.Integrate` -/

section

/-!
# Block `Reduce`, 5.10 (FINITEARCS): the final integration step

LARGEPRIMES l.1080–1089; paper w5-circle.tex, end of the proof of Prop. `prop:finitearcs`.

For countable families of positive lengths (`ℓ` for the runs of one side, `γ₁, γ₂` for the gaps of
the other two), write `cnt ℓ h` for the number of members `≥ h`, `Us ℓ t` for the total length of the
members `< t`, and `T ℓ d = Σ min(ℓ, d)/d`. If `cnt ℓ ≤ R_q · cnt γ_q` at every scale and
`Us ℓ t ≥ ¾ (R₁ Us γ₁ t + R₂ Us γ₂ t)` for all small `t`, then `cnt ℓ` is bounded (`cnt_bounded`).
The proof integrates against `dt/t²`: `∫_d^c Us ℓ t dt/t² + T ℓ c = T ℓ d` (`integral_identity`),
and `T ℓ ≤ R_q T γ_q` by the layer-cake formula. All sums and integrals are in `ℝ≥0∞`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace BridgePlan.FA

variable {ι : Type*} [Countable ι]

/-- Number of members of length at least `h`. -/
noncomputable def cnt (ℓ : ι → ℝ) (h : ℝ) : ℝ≥0∞ := ∑' r, if h ≤ ℓ r then 1 else 0

/-- Total length of the members shorter than `t`. -/
noncomputable def Us (ℓ : ι → ℝ) (t : ℝ) : ℝ≥0∞ := ∑' r, if ℓ r < t then ENNReal.ofReal (ℓ r) else 0

/-- `Σ min(ℓ, d) / d`. -/
noncomputable def T (ℓ : ι → ℝ) (d : ℝ) : ℝ≥0∞ := ∑' r, ENNReal.ofReal (min (ℓ r) d / d)

/-- The weight `1/t²`. -/
noncomputable def wt (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / t ^ 2)

lemma measurable_wt : Measurable wt := by
  unfold wt; fun_prop

/-- `∫_a^c x/t² dt = x (1/a − 1/c)`. -/
lemma lintegral_inv_sq {a c x : ℝ} (ha : 0 < a) (hac : a ≤ c) (hx : 0 ≤ x) :
    ∫⁻ t in Ioc a c, ENNReal.ofReal x * wt t = ENNReal.ofReal (x * (1 / a - 1 / c)) := by
  have hcont : ContinuousOn (fun t : ℝ => x / t ^ 2) (Icc a c) := by
    apply ContinuousOn.div continuousOn_const (continuousOn_pow 2)
    intro t ht; have : 0 < t := ha.trans_le ht.1; positivity
  have hint : IntegrableOn (fun t : ℝ => x / t ^ 2) (Ioc a c) :=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h1 : ∫⁻ t in Ioc a c, ENNReal.ofReal x * wt t = ∫⁻ t in Ioc a c, ENNReal.ofReal (x / t ^ 2) := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have : 0 < t := ha.trans ht.1
    show ENNReal.ofReal x * ENNReal.ofReal (1 / t ^ 2) = ENNReal.ofReal (x / t ^ 2)
    rw [← ENNReal.ofReal_mul hx]; congr 1; field_simp
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t => by positivity)]
  congr 1
  rw [← intervalIntegral.integral_of_le hac]
  have hderiv : ∀ t ∈ uIcc a c, HasDerivAt (fun t : ℝ => -x / t) (x / t ^ 2) t := by
    intro t ht
    rw [uIcc_of_le hac] at ht
    have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
    have := (hasDerivAt_inv (𝕜 := ℝ) ht0).const_mul (-x)
    convert this using 1
    · funext s; ring
    · field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hac)]
  field_simp
  ring

lemma ite_mul_wt_eq (x : ℝ) (t : ℝ) :
    (if x < t then ENNReal.ofReal x else 0) * wt t = (Ioi x).indicator (fun t => ENNReal.ofReal x * wt t) t := by
  by_cases h : x < t
  · rw [if_pos h, indicator_of_mem (show t ∈ Ioi x from h)]
  · rw [if_neg h, zero_mul, indicator_of_notMem (show t ∉ Ioi x from h)]

/-- The identity for one member. -/
lemma term_identity {x d c : ℝ} (hx : 0 < x) (hd : 0 < d) (hdc : d ≤ c) :
    (∫⁻ t in Ioc d c, (if x < t then ENNReal.ofReal x else 0) * wt t) + ENNReal.ofReal (min x c / c) =
      ENNReal.ofReal (min x d / d) := by
  have hc : 0 < c := hd.trans_le hdc
  simp_rw [ite_mul_wt_eq]
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hset : Ioi x ∩ Ioc d c = Ioc (max d x) c := by
    ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, max_lt_iff]; tauto
  rw [hset]
  by_cases hxc : x < c
  · rw [lintegral_inv_sq (lt_max_of_lt_left hd) (max_le hdc hxc.le) hx.le, min_eq_left hxc.le,
      ← ENNReal.ofReal_add (by
        have : 1 / c ≤ 1 / max d x := one_div_le_one_div_of_le (lt_max_of_lt_left hd) (max_le hdc hxc.le)
        nlinarith) (by positivity)]
    congr 1
    rcases le_total x d with hxd | hxd
    · rw [max_eq_left hxd, min_eq_left hxd]; field_simp; ring
    · rw [max_eq_right hxd, min_eq_right hxd]; field_simp; ring
  · push Not at hxc
    rw [Ioc_eq_empty (not_lt.2 ((hxc.trans (le_max_right d x)))), Measure.restrict_empty,
      lintegral_zero_measure, zero_add, min_eq_right hxc, min_eq_right (hdc.trans hxc),
      div_self hc.ne', div_self hd.ne']

lemma measurable_term (x : ℝ) : Measurable fun t : ℝ => (if x < t then ENNReal.ofReal x else 0) * wt t := by
  simp_rw [ite_mul_wt_eq]
  exact (measurable_const.mul measurable_wt).indicator measurableSet_Ioi

/-- **The integral identity**: `∫_d^c Us ℓ t dt/t² + T ℓ c = T ℓ d`. -/
theorem integral_identity (ℓ : ι → ℝ) (hℓ : ∀ r, 0 < ℓ r) {d c : ℝ} (hd : 0 < d) (hdc : d ≤ c) :
    (∫⁻ t in Ioc d c, Us ℓ t * wt t) + T ℓ c = T ℓ d := by
  unfold Us T
  simp_rw [← ENNReal.tsum_mul_right]
  rw [lintegral_tsum (fun r => (measurable_term (ℓ r)).aemeasurable), ← ENNReal.tsum_add]
  congr 1; funext r
  exact term_identity (hℓ r) hd hdc

/-- Layer cake: `T ℓ d = (1/d) ∫_0^d cnt ℓ`. -/
theorem T_eq_lintegral (ℓ : ι → ℝ) (hℓ : ∀ r, 0 < ℓ r) {d : ℝ} (hd : 0 < d) :
    T ℓ d = ENNReal.ofReal (1 / d) * ∫⁻ h in Ioc 0 d, cnt ℓ h := by
  unfold T cnt
  have hm : ∀ r, Measurable fun h : ℝ => (if h ≤ ℓ r then (1 : ℝ≥0∞) else 0) := fun r =>
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  rw [lintegral_tsum (fun r => (hm r).aemeasurable), ← ENNReal.tsum_mul_left]
  congr 1; funext r
  have : ∫⁻ h in Ioc 0 d, (if h ≤ ℓ r then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal (min (ℓ r) d) := by
    have e : (fun h : ℝ => if h ≤ ℓ r then (1 : ℝ≥0∞) else 0) = (Iic (ℓ r)).indicator 1 := by
      funext h; by_cases hh : h ≤ ℓ r
      · rw [if_pos hh, indicator_of_mem (show h ∈ Iic (ℓ r) from hh)]; rfl
      · rw [if_neg hh, indicator_of_notMem (show h ∉ Iic (ℓ r) from hh)]
    rw [e, lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    have : Iic (ℓ r) ∩ Ioc 0 d = Ioc 0 (min (ℓ r) d) := by
      ext h; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
    rw [this, Real.volume_Ioc, sub_zero]
  rw [this, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

lemma cnt_le_T (ℓ : ι → ℝ) {d : ℝ} (hd : 0 < d) : cnt ℓ d ≤ T ℓ d := by
  unfold cnt T
  apply ENNReal.tsum_le_tsum; intro r
  split_ifs with h
  · rw [min_eq_right h, div_self hd.ne', ENNReal.ofReal_one]
  · exact zero_le

lemma cnt_antitone (ℓ : ι → ℝ) {d d' : ℝ} (h : d ≤ d') : cnt ℓ d' ≤ cnt ℓ d := by
  unfold cnt
  apply ENNReal.tsum_le_tsum; intro r
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h.trans h1) h2
  · exact zero_le
  · exact le_rfl

lemma T_ne_top (ℓ : ι → ℝ) (hℓ : ∀ r, 0 < ℓ r) (hsum : ∑' r, ENNReal.ofReal (ℓ r) ≠ ∞) {d : ℝ}
    (hd : 0 < d) : T ℓ d ≠ ∞ := by
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 / d)) hsum)
  unfold T
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum; intro r
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show 1 / d * ℓ r = ℓ r / d by ring]
  exact div_le_div_of_nonneg_right (min_le_left _ _) hd.le

/-- `T ℓ ≤ R · T γ` if `cnt ℓ ≤ R · cnt γ` at every positive scale. -/
lemma T_le_of_cnt_le {ι' : Type*} [Countable ι'] (ℓ : ι → ℝ) (γ : ι' → ℝ) (hℓ : ∀ r, 0 < ℓ r)
    (hγ : ∀ r, 0 < γ r) (R : ℝ≥0∞) (hR : R ≠ ∞) (hc : ∀ h > 0, cnt ℓ h ≤ R * cnt γ h) {d : ℝ}
    (hd : 0 < d) : T ℓ d ≤ R * T γ d := by
  rw [T_eq_lintegral ℓ hℓ hd, T_eq_lintegral γ hγ hd, mul_left_comm, ← lintegral_const_mul' R _ hR]
  refine mul_le_mul_right ?_ _
  exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2
    (Eventually.of_forall fun h hh => hc h hh.1))

/-- **Bounded counts** (end of the proof of Prop. `prop:finitearcs`). -/
theorem cnt_bounded {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂] (ℓ : ι → ℝ) (γ₁ : ι₁ → ℝ)
    (γ₂ : ι₂ → ℝ) (hℓ : ∀ r, 0 < ℓ r) (hγ₁ : ∀ r, 0 < γ₁ r) (hγ₂ : ∀ r, 0 < γ₂ r)
    (hsℓ : ∑' r, ENNReal.ofReal (ℓ r) ≠ ∞) (hs₁ : ∑' r, ENNReal.ofReal (γ₁ r) ≠ ∞)
    (hs₂ : ∑' r, ENNReal.ofReal (γ₂ r) ≠ ∞)
    (R₁ R₂ : ℝ≥0∞) (hR₁ : R₁ ≠ ∞) (hR₂ : R₂ ≠ ∞)
    (hc₁ : ∀ h > 0, cnt ℓ h ≤ R₁ * cnt γ₁ h) (hc₂ : ∀ h > 0, cnt ℓ h ≤ R₂ * cnt γ₂ h)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hUV : ∀ t ∈ Ioo 0 t₀, (3 / 4 : ℝ≥0∞) * (R₁ * Us γ₁ t + R₂ * Us γ₂ t) ≤ Us ℓ t) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ d > 0, cnt ℓ d ≤ M := by
  set c := t₀ / 2 with hc
  have hc0 : 0 < c := by positivity
  have hct : c < t₀ := by linarith
  set K := (3 / 4 : ℝ≥0∞) * (R₁ * T γ₁ c + R₂ * T γ₂ c)
  have hK : K ≠ ∞ := by
    apply ENNReal.mul_ne_top (by norm_num)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hR₁ (T_ne_top γ₁ hγ₁ hs₁ hc0),
      ENNReal.mul_ne_top hR₂ (T_ne_top γ₂ hγ₂ hs₂ hc0)⟩
  -- the bound for `d ≤ c`
  have hmain : ∀ d, 0 < d → d ≤ c → T ℓ d ≤ 2 * K := by
    intro d hd hdc
    have hIℓ := integral_identity ℓ hℓ hd hdc
    have hI₁ := integral_identity γ₁ hγ₁ hd hdc
    have hI₂ := integral_identity γ₂ hγ₂ hd hdc
    set J₁ := ∫⁻ t in Ioc d c, Us γ₁ t * wt t
    set J₂ := ∫⁻ t in Ioc d c, Us γ₂ t * wt t
    set Jℓ := ∫⁻ t in Ioc d c, Us ℓ t * wt t
    have hJ : (3 / 4 : ℝ≥0∞) * (R₁ * J₁ + R₂ * J₂) ≤ Jℓ := by
      calc (3 / 4 : ℝ≥0∞) * (R₁ * J₁ + R₂ * J₂)
          = (∫⁻ t in Ioc d c, (3 / 4 : ℝ≥0∞) * R₁ * (Us γ₁ t * wt t)) +
            ∫⁻ t in Ioc d c, (3 / 4 : ℝ≥0∞) * R₂ * (Us γ₂ t * wt t) := by
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) hR₁),
              lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) hR₂)]
            ring
        _ ≤ ∫⁻ t in Ioc d c, ((3 / 4 : ℝ≥0∞) * R₁ * (Us γ₁ t * wt t) +
            (3 / 4 : ℝ≥0∞) * R₂ * (Us γ₂ t * wt t)) := le_lintegral_add _ _
        _ ≤ Jℓ := by
            apply lintegral_mono_ae
            refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
            have := hUV t ⟨hd.trans ht.1, ht.2.trans_lt hct⟩
            calc (3 / 4 : ℝ≥0∞) * R₁ * (Us γ₁ t * wt t) + (3 / 4 : ℝ≥0∞) * R₂ * (Us γ₂ t * wt t)
                = (3 / 4 : ℝ≥0∞) * (R₁ * Us γ₁ t + R₂ * Us γ₂ t) * wt t := by ring
              _ ≤ Us ℓ t * wt t := by gcongr
    have hT₁ := T_le_of_cnt_le ℓ γ₁ hℓ hγ₁ R₁ hR₁ hc₁ hd
    have hT₂ := T_le_of_cnt_le ℓ γ₂ hℓ hγ₂ R₂ hR₂ hc₂ hd
    have hX := T_ne_top ℓ hℓ hsℓ hd
    have key : (3 / 4 : ℝ≥0∞) * (T ℓ d + T ℓ d) ≤ T ℓ d + K := by
      calc (3 / 4 : ℝ≥0∞) * (T ℓ d + T ℓ d) ≤ (3 / 4 : ℝ≥0∞) * (R₁ * T γ₁ d + R₂ * T γ₂ d) := by
            gcongr
        _ = (3 / 4 : ℝ≥0∞) * (R₁ * J₁ + R₂ * J₂) + K := by
            rw [← hI₁, ← hI₂]; simp only [K]; ring
        _ ≤ Jℓ + K := by gcongr
        _ ≤ T ℓ d + K := by gcongr; rw [← hIℓ]; exact le_self_add
    -- pass to real numbers
    have key' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hX, hK⟩) key
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hX hX, ENNReal.toReal_add hX hK] at key'
    have h34 : (3 / 4 : ℝ≥0∞).toReal = 3 / 4 := by norm_num [ENNReal.toReal_div]
    rw [h34] at key'
    rw [← ENNReal.ofReal_toReal hX, ← ENNReal.ofReal_toReal hK,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    linarith
  refine ⟨2 * K, ENNReal.mul_ne_top (by norm_num) hK, fun d hd => ?_⟩
  rcases le_total d c with hdc | hdc
  · exact (cnt_le_T ℓ hd).trans (hmain d hd hdc)
  · exact (cnt_antitone ℓ hdc).trans ((cnt_le_T ℓ hc0).trans (hmain c hc0 le_rfl))

end BridgePlan.FA

end

/-! ## Part `FA.Arcs` -/

section

/-!
# Block `Reduce`, 5.10: components of open subsets of the circle are open arcs (G15)

For an open `O ⊆ 𝕋` missing a point, the connected component of `x ∈ O` in `O` is `π '' (a, b)` for a
run `(a, b)` of the lift `π⁻¹ O` (`component_eq_arc`), and its measure is `b − a`
(`volume_arc_image`).
-/

open Set MeasureTheory

namespace BridgePlan.FA

/-- The covering map `ℝ → 𝕋`. -/
noncomputable abbrev π : ℝ → UnitAddCircle := (↑)

lemma per_preimage (O : Set UnitAddCircle) : Per (π ⁻¹' O) := by
  intro x; simp [π]

lemma isOpen_preimage {O : Set UnitAddCircle} (hO : IsOpen O) : IsOpen (π ⁻¹' O) :=
  hO.preimage (by fun_prop)

lemma mem_image_iff_equivIoc {S : Set ℝ} {a : ℝ} (h : S ⊆ Ioc a (a + 1)) (p : UnitAddCircle) :
    p ∈ π '' S ↔ (AddCircle.equivIoc 1 a p : ℝ) ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [AddCircle.equivIoc_coe_eq (h hx)]; exact hx
  · intro hp
    exact ⟨_, hp, AddCircle.coe_equivIoc⟩

lemma measurableSet_image_of_subset_Ioc {S : Set ℝ} (hS : MeasurableSet S) {a : ℝ}
    (h : S ⊆ Ioc a (a + 1)) : MeasurableSet (π '' S) := by
  have e : π '' S = (AddCircle.measurableEquivIoc 1 a) ⁻¹' (Subtype.val ⁻¹' S) := by
    ext p; rw [mem_image_iff_equivIoc h]; rfl
  rw [e]
  exact (AddCircle.measurableEquivIoc 1 a).measurable (measurable_subtype_coe hS)

lemma injOn_Ioc (a : ℝ) : InjOn π (Ioc a (a + 1)) := by
  intro x hx y hy hxy
  have h1 := AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) hx
  have h2 := AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) hy
  have : (⟨x, hx⟩ : Ioc a (a + 1)) = ⟨y, hy⟩ := by rw [← h1, ← h2]; exact congrArg _ hxy
  exact congrArg Subtype.val this

/-- Image of a short real set: measure equals measure. -/
lemma volume_image_of_subset_Ioc {S : Set ℝ} (hS : MeasurableSet S) {a : ℝ} (h : S ⊆ Ioc a (a + 1)) :
    volume (π '' S) = volume S := by
  rw [AddCircle.add_projection_respects_measure (T := 1) a (measurableSet_image_of_subset_Ioc hS h)]
  congr 1
  ext x; constructor
  · rintro ⟨⟨y, hy, hyx⟩, hx⟩
    rwa [← injOn_Ioc a (h hy) hx hyx]
  · intro hx; exact ⟨⟨x, hx, rfl⟩, h hx⟩

/-- The component of `x` in an open `O ⊆ 𝕋` missing a point is the image of a run of the lift. -/
theorem component_eq_arc {O : Set UnitAddCircle} (hO : IsOpen O) {c : UnitAddCircle} (hc : c ∉ O)
    {x : UnitAddCircle} (hx : x ∈ O) :
    ∃ a b, IsRun (π ⁻¹' O) a b ∧ connectedComponentIn O x = π '' Ioo a b := by
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨c', rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨a, b, hrun, hmem⟩ := exists_run (isOpen_preimage hO) (per_preimage O)
    (show c' ∉ π ⁻¹' O from hc) (show x' ∈ π ⁻¹' O from hx)
  refine ⟨a, b, hrun, le_antisymm ?_ ?_⟩
  · -- the component lies in the arc
    have hK := isPreconnected_connectedComponentIn (F := O) (x := (x' : UnitAddCircle))
    set A := π '' Ioo a b
    set B := O \ π '' Icc a b
    have hA : IsOpen A := by
      have : IsOpen (Ioo a b) := isOpen_Ioo
      exact QuotientAddGroup.isOpenMap_coe _ this
    have hB : IsOpen B := hO.sdiff (isCompact_Icc.image (by fun_prop)).isClosed
    have hAB : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ ⟨_, hy'⟩
      exact hy' ⟨y, Ioo_subset_Icc_self hy, rfl⟩
    have hsub : connectedComponentIn O (x' : UnitAddCircle) ⊆ A ∪ B := by
      intro p hp
      have hpO := connectedComponentIn_subset O _ hp
      by_cases hpA : p ∈ π '' Icc a b
      · obtain ⟨y, hy, rfl⟩ := hpA
        left
        rcases eq_or_lt_of_le hy.1 with h | h
        · exact absurd (show y ∈ π ⁻¹' O from hpO) (h ▸ hrun.2.2.1)
        rcases eq_or_lt_of_le hy.2 with h' | h'
        · exact absurd (show y ∈ π ⁻¹' O from hpO) (h' ▸ hrun.2.2.2)
        exact ⟨y, ⟨h, h'⟩, rfl⟩
      · exact Or.inr ⟨hpO, hpA⟩
    exact hK.subset_left_of_subset_union hA hB hAB hsub
      ⟨_, mem_connectedComponentIn hx, x', hmem, rfl⟩
  · -- the arc lies in the component
    apply IsPreconnected.subset_connectedComponentIn
    · exact (isPreconnected_Ioo).image _ (by fun_prop : Continuous π).continuousOn
    · exact ⟨x', hmem, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩; exact hrun.2.1 hy

end BridgePlan.FA

end

/-! ## Part `FA.Comps` -/

section

/-!
# Block `Reduce`, 5.10: the components of an open subset of the circle

`comps O` is the set of connected components of `O`. For open `O ≠ 𝕋`: components are open arcs,
pairwise disjoint, cover `O`, form a countable family, and only finitely many have measure `≥ h`.
-/

open Set MeasureTheory Topology
open scoped ENNReal

namespace BridgePlan.FA

/-- The connected components of `O`. -/
def comps (O : Set UnitAddCircle) : Set (Set UnitAddCircle) :=
  {C | ∃ x ∈ O, connectedComponentIn O x = C}

variable {O : Set UnitAddCircle}

lemma comps_subset {C : Set UnitAddCircle} (hC : C ∈ comps O) : C ⊆ O := by
  obtain ⟨x, -, rfl⟩ := hC; exact connectedComponentIn_subset O x

lemma comps_nonempty {C : Set UnitAddCircle} (hC : C ∈ comps O) : C.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hC; exact ⟨x, mem_connectedComponentIn hx⟩

lemma comps_eq_of_mem {C : Set UnitAddCircle} (hC : C ∈ comps O) {y : UnitAddCircle} (hy : y ∈ C) :
    connectedComponentIn O y = C := by
  obtain ⟨x, -, rfl⟩ := hC; exact (connectedComponentIn_eq hy).symm

lemma comps_disjoint {C C' : Set UnitAddCircle} (hC : C ∈ comps O) (hC' : C' ∈ comps O)
    (hne : C ≠ C') : Disjoint C C' := by
  rw [Set.disjoint_left]
  intro y hy hy'
  exact hne ((comps_eq_of_mem hC hy).symm.trans (comps_eq_of_mem hC' hy'))

lemma comps_pairwiseDisjoint : (comps O).PairwiseDisjoint id :=
  fun _ hC _ hC' hne => comps_disjoint hC hC' hne

lemma mem_comps_of_mem {x : UnitAddCircle} (hx : x ∈ O) : connectedComponentIn O x ∈ comps O :=
  ⟨x, hx, rfl⟩

lemma sUnion_comps : ⋃₀ comps O = O := by
  apply le_antisymm
  · rintro x ⟨C, hC, hx⟩; exact comps_subset hC hx
  · intro x hx; exact ⟨_, mem_comps_of_mem hx, mem_connectedComponentIn hx⟩

variable (hO : IsOpen O) {c : UnitAddCircle} (hc : c ∉ O)
include hO hc

lemma comps_isOpen {C : Set UnitAddCircle} (hC : C ∈ comps O) : IsOpen C := by
  obtain ⟨x, hx, rfl⟩ := hC
  obtain ⟨a, b, -, he⟩ := component_eq_arc hO hc hx
  rw [he]; exact QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

lemma comps_countable : (comps O).Countable :=
  comps_pairwiseDisjoint.countable_of_isOpen (fun _ hC => comps_isOpen hO hc hC)
    (fun _ hC => comps_nonempty hC)

lemma comps_measurableSet {C : Set UnitAddCircle} (hC : C ∈ comps O) : MeasurableSet C :=
  (comps_isOpen hO hc hC).measurableSet

/-- Only finitely many components have measure at least `ε > 0`. -/
lemma comps_finite_le {ε : ℝ≥0∞} (hε : 0 < ε) : {C ∈ comps O | ε ≤ volume C}.Finite := by
  have h := Measure.finite_const_le_meas_of_disjoint_iUnion (volume : Measure UnitAddCircle) hε
    (As := fun C : comps O => (C : Set UnitAddCircle))
    (fun C => comps_measurableSet hO hc C.2)
    (fun C C' hne => comps_disjoint C.2 C'.2 (fun h => hne (Subtype.ext h)))
    (measure_ne_top _ _)
  have : {C ∈ comps O | ε ≤ volume C} = Subtype.val '' {C : comps O | ε ≤ volume (C : Set UnitAddCircle)} := by
    ext C; constructor
    · rintro ⟨hC, hle⟩; exact ⟨⟨C, hC⟩, hle, rfl⟩
    · rintro ⟨C', hle, rfl⟩; exact ⟨C'.2, hle⟩
  rw [this]; exact h.image _

end BridgePlan.FA

end

/-! ## Part `FA.Edit` -/

section

/-!
# Block `Reduce`, 5.10: the rungap lemma and the edited trio

`rungap`: if a connected open `K` and a set `S` satisfy `w + v + z ≠ 0` for `w ∈ K`, `v ∈ S`, then
`−z − K` lies in one gap of `S` (component of `(closure S)ᶜ`) of measure at least `|K|`
(LARGEPRIMES l.1017–1022; paper Lemma `lem:rungap`).

`edited_avoid`: keeping only the runs of side `i` of measure `≥ t`, and removing from sides `j, k`
the closures of their gaps of measure `≥ t`, preserves avoidance of zero (paper, proof of
Prop. `prop:finitearcs`, first paragraph).
-/

open Set MeasureTheory Topology
open scoped ENNReal Pointwise

namespace BridgePlan.FA

/-- `0 ∉ A + B + C`, pointwise. -/
def Avoid3 (A B C : Set UnitAddCircle) : Prop := ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, x + y + z ≠ 0

lemma Avoid3.perm12 {A B C : Set UnitAddCircle} (h : Avoid3 A B C) : Avoid3 B A C :=
  fun x hx y hy z hz hs => h y hy x hx z hz (by rw [← hs]; abel)

lemma Avoid3.perm23 {A B C : Set UnitAddCircle} (h : Avoid3 A B C) : Avoid3 A C B :=
  fun x hx y hy z hz hs => h x hx z hz y hy (by rw [← hs]; abel)

lemma Avoid3.mono {A B C A' B' C' : Set UnitAddCircle} (h : Avoid3 A B C) (hA : A' ⊆ A) (hB : B' ⊆ B)
    (hC : C' ⊆ C) : Avoid3 A' B' C' :=
  fun x hx y hy z hz => h x (hA hx) y (hB hy) z (hC hz)

/-- The gaps of `S`: components of the complement of its closure. -/
def gaps (S : Set UnitAddCircle) : Set (Set UnitAddCircle) := comps (closure S)ᶜ

/-- The reflected translate `−z − K`. -/
def refl (z : UnitAddCircle) (K : Set UnitAddCircle) : Set UnitAddCircle := (fun w => -z - w) '' K

lemma volume_refl (z : UnitAddCircle) {K : Set UnitAddCircle} (hK : MeasurableSet K) :
    volume (refl z K) = volume K := by
  have e : refl z K = (fun w => -z - w) ⁻¹' K := by
    ext v; simp only [refl, mem_image, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hv; exact ⟨-z - v, hv, by abel⟩
  rw [e, (Measure.measurePreserving_sub_left volume (-z)).measure_preimage hK.nullMeasurableSet]

lemma isOpen_refl (z : UnitAddCircle) {K : Set UnitAddCircle} (hK : IsOpen K) : IsOpen (refl z K) := by
  have e : refl z K = (fun w => -z - w) ⁻¹' K := by
    ext v; simp only [refl, mem_image, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hv; exact ⟨-z - v, hv, by abel⟩
  rw [e]; exact hK.preimage (by fun_prop)

/-- **Rungap.** -/
theorem rungap {K S : Set UnitAddCircle} (hKo : IsOpen K) (hKc : IsPreconnected K) (hKne : K.Nonempty)
    {z : UnitAddCircle} (hav : ∀ w ∈ K, ∀ v ∈ S, w + v + z ≠ 0) :
    ∃ Γ ∈ gaps S, refl z K ⊆ Γ ∧ volume K ≤ volume Γ := by
  obtain ⟨w₀, hw₀⟩ := hKne
  have hdisj : Disjoint (refl z K) S := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hv
    exact hav w hw _ hv (by show w + (-z - w) + z = 0; abel)
  have hdisj' : refl z K ⊆ (closure S)ᶜ := by
    intro v hv hcl
    exact (Set.disjoint_left.1 (hdisj.closure_right (isOpen_refl z hKo)) hv) hcl
  have hmem : -z - w₀ ∈ (closure S)ᶜ := hdisj' ⟨w₀, hw₀, rfl⟩
  refine ⟨connectedComponentIn (closure S)ᶜ (-z - w₀), mem_comps_of_mem hmem, ?_, ?_⟩
  · exact (hKc.image _ (by fun_prop : Continuous fun w : UnitAddCircle => -z - w).continuousOn).subset_connectedComponentIn
      ⟨w₀, hw₀, rfl⟩ hdisj'
  · rw [← volume_refl z hKo.measurableSet]
    exact measure_mono ((hKc.image _ (by fun_prop : Continuous fun w : UnitAddCircle => -z - w).continuousOn).subset_connectedComponentIn
      ⟨w₀, hw₀, rfl⟩ hdisj')

/-- Components of measure at least `t`. -/
def longComps (O : Set UnitAddCircle) (t : ℝ) : Set (Set UnitAddCircle) :=
  {C ∈ comps O | ENNReal.ofReal t ≤ volume C}

/-- The edited run side: the union of the long runs. -/
def runCut (O : Set UnitAddCircle) (t : ℝ) : Set UnitAddCircle := ⋃₀ longComps O t

/-- The edited gap side: remove the closures of the long gaps. -/
def gapCut (O : Set UnitAddCircle) (t : ℝ) : Set UnitAddCircle :=
  (⋃₀ (closure '' longComps (closure O)ᶜ t))ᶜ

lemma runCut_subset (O : Set UnitAddCircle) (t : ℝ) : runCut O t ⊆ O := by
  rintro x ⟨C, ⟨hC, -⟩, hx⟩; exact comps_subset hC hx

lemma subset_gapCut {O : Set UnitAddCircle} (hO : IsOpen O) (t : ℝ) : O ⊆ gapCut O t := by
  rintro x hx ⟨_, ⟨Γ, ⟨hΓ, -⟩, rfl⟩, hxΓ⟩
  have hΓsub : Γ ⊆ (closure O)ᶜ := comps_subset hΓ
  have : Disjoint O (closure Γ) := by
    have h1 : Disjoint O Γ := Set.disjoint_left.2 fun y hy hyΓ => hΓsub hyΓ (subset_closure hy)
    exact h1.closure_right hO
  exact Set.disjoint_left.1 this hx hxΓ

/-- **The edited trio avoids zero.** Sides: runs of `A` of measure `≥ t`; `B`, `C` without the closures
of their gaps of measure `≥ t`. -/
theorem edited_avoid {A B C : Set UnitAddCircle} (hA : IsOpen A) {a : UnitAddCircle} (ha : a ∉ A)
    (hav : Avoid3 A B C) (t : ℝ) : Avoid3 (runCut A t) (gapCut B t) (gapCut C t) := by
  rintro x ⟨K, ⟨hK, hKt⟩, hxK⟩ y hy z hz hs
  have hKo : IsOpen K := comps_isOpen hA ha hK
  have hKc : IsPreconnected K := by
    obtain ⟨x0, -, rfl⟩ := hK; exact isPreconnected_connectedComponentIn
  have hKne : K.Nonempty := ⟨x, hxK⟩
  -- `−y − K` misses `C`
  have h2 : ∀ w ∈ K, ∀ v ∈ C, w + v + y ≠ 0 := by
    intro w hw v hv hs'
    obtain ⟨Γ, hΓ, hsub, hvol⟩ := rungap hKo hKc hKne (S := B) (z := v)
      (fun w' hw' u hu => hav w' (comps_subset hK hw') u hu v hv)
    apply hy
    refine ⟨closure Γ, ⟨Γ, ⟨hΓ, hKt.trans hvol⟩, rfl⟩, subset_closure (hsub ⟨w, hw, ?_⟩)⟩
    show -v - w = y
    rw [eq_comm, ← sub_eq_zero, show y - (-v - w) = w + v + y by abel]; exact hs'
  obtain ⟨Γ', hΓ', hsub', hvol'⟩ := rungap hKo hKc hKne (S := C) (z := y) h2
  apply hz
  refine ⟨closure Γ', ⟨Γ', ⟨hΓ', hKt.trans hvol'⟩, rfl⟩, subset_closure (hsub' ⟨x, hxK, ?_⟩)⟩
  show -y - x = z
  rw [eq_comm, ← sub_eq_zero, show z - (-y - x) = x + y + z by abel]; exact hs

end BridgePlan.FA

end

/-! ## Part `FA.EditMeasure` -/

section

/-!
# Block `Reduce`, 5.10: measures of the edited sides

* `volume_runCut_add`: `|runCut A t| + |short runs| = |A|`.
* `volume_short_eq_tsum`: `|short runs| = Σ_C [|C| < t] |C|` over the components.
* `closure_disjoint_of_regular`: for a regular open `A` missing a point, distinct components have
  disjoint closures.
-/

open Set MeasureTheory Topology
open scoped ENNReal

namespace BridgePlan.FA

/-- The union of the short components. -/
noncomputable def shortPart (O : Set UnitAddCircle) (t : ℝ) : Set UnitAddCircle :=
  ⋃ C : comps O, if volume (C : Set UnitAddCircle) < ENNReal.ofReal t then (C : Set UnitAddCircle) else ∅

variable {A : Set UnitAddCircle} (hA : IsOpen A) {a : UnitAddCircle} (ha : a ∉ A)
include hA ha

omit hA ha in
lemma pairwise_disjoint_comps_fam (f : comps A → Set UnitAddCircle) (hf : ∀ C, f C ⊆ C) :
    Pairwise (Function.onFun Disjoint f) := by
  intro C C' hne
  exact (comps_disjoint C.2 C'.2 (fun h => hne (Subtype.ext h))).mono (hf C) (hf C')

lemma volume_shortPart (t : ℝ) :
    volume (shortPart A t) = ∑' C : comps A,
      if volume (C : Set UnitAddCircle) < ENNReal.ofReal t then volume (C : Set UnitAddCircle) else 0 := by
  have : Countable (comps A) := (comps_countable hA ha).to_subtype
  unfold shortPart
  rw [measure_iUnion (pairwise_disjoint_comps_fam _ (fun C => by split_ifs <;> simp))
    (fun C => by split_ifs; exacts [comps_measurableSet hA ha C.2, MeasurableSet.empty])]
  congr 1; funext C; split_ifs <;> simp

omit hA ha in
lemma runCut_union_shortPart (t : ℝ) : runCut A t ∪ shortPart A t = A := by
  apply le_antisymm
  · rintro x (hx | hx)
    · exact runCut_subset A t hx
    · obtain ⟨C, hxC⟩ := mem_iUnion.1 hx
      split_ifs at hxC
      · exact comps_subset C.2 hxC
      · exact absurd hxC (notMem_empty x)
  · intro x hx
    set C := connectedComponentIn A x
    have hC : C ∈ comps A := mem_comps_of_mem hx
    by_cases hlt : volume C < ENNReal.ofReal t
    · right; exact mem_iUnion.2 ⟨⟨C, hC⟩, by simp only [hlt, if_true]; exact mem_connectedComponentIn hx⟩
    · left; exact ⟨C, ⟨hC, not_lt.1 hlt⟩, mem_connectedComponentIn hx⟩

omit hA ha in
lemma disjoint_runCut_shortPart (t : ℝ) : Disjoint (runCut A t) (shortPart A t) := by
  rw [Set.disjoint_left]
  rintro x ⟨K, ⟨hK, hKt⟩, hxK⟩ hx
  obtain ⟨C, hxC⟩ := mem_iUnion.1 hx
  split_ifs at hxC with hlt
  · have : K = C := by
      by_contra hne; exact Set.disjoint_left.1 (comps_disjoint hK C.2 hne) hxK hxC
    subst this; exact absurd hKt (not_le.2 hlt)
  · exact notMem_empty x hxC

lemma measurableSet_runCut (t : ℝ) : MeasurableSet (runCut A t) := by
  have := (comps_countable hA ha).mono
    (sep_subset (comps A) (fun C => ENNReal.ofReal t ≤ volume C))
  exact MeasurableSet.sUnion this (fun C hC => comps_measurableSet hA ha hC.1)

lemma volume_runCut_add (t : ℝ) : volume (runCut A t) + volume (shortPart A t) = volume A := by
  rw [← measure_union (disjoint_runCut_shortPart t) ?_, runCut_union_shortPart t]
  have : Countable (comps A) := (comps_countable hA ha).to_subtype
  exact MeasurableSet.iUnion fun C => by
    split_ifs; exacts [comps_measurableSet hA ha C.2, MeasurableSet.empty]

omit hA ha in
/-- Closure of a component meets the open set only in the component. -/
lemma closure_comp_inter_subset {G : Set UnitAddCircle} (hG : IsOpen G) {b : UnitAddCircle}
    (hb : b ∉ G) {Γ : Set UnitAddCircle} (hΓ : Γ ∈ comps G) : closure Γ ∩ G ⊆ Γ := by
  obtain ⟨x, hx, rfl⟩ := hΓ
  obtain ⟨c', c, hrun, he⟩ := component_eq_arc hG hb hx
  rw [he]
  have hcl : closure (π '' Ioo c' c) ⊆ π '' Icc c' c :=
    closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image (by fun_prop)).isClosed
  rintro p ⟨hp, hpG⟩
  obtain ⟨y, hy, rfl⟩ := hcl hp
  rcases eq_or_lt_of_le hy.1 with h | h
  · exact absurd (show y ∈ π ⁻¹' G from hpG) (h ▸ hrun.2.2.1)
  rcases eq_or_lt_of_le hy.2 with h' | h'
  · exact absurd (show y ∈ π ⁻¹' G from hpG) (h' ▸ hrun.2.2.2)
  exact ⟨y, ⟨h, h'⟩, rfl⟩

omit hA ha in
/-- **Measure of the edited gap side**: `|gapCut B t| = |B| + |short gaps of B|`. -/
theorem volume_gapCut {B : Set UnitAddCircle} (hB : IsOpen B)
    (hfr : volume (frontier B) = 0) {b : UnitAddCircle} (hb : b ∈ B) {t : ℝ} (ht : 0 < t) :
    volume (gapCut B t) = volume B + volume (shortPart (closure B)ᶜ t) := by
  set G := (closure B)ᶜ
  have hG : IsOpen G := isClosed_closure.isOpen_compl
  have hbG : b ∉ G := fun h => h (subset_closure hb)
  set L := ⋃₀ (closure '' longComps G t)
  have hL1 : runCut G t ⊆ L := by
    rintro x ⟨Γ, hΓ, hx⟩; exact ⟨closure Γ, ⟨Γ, hΓ, rfl⟩, subset_closure hx⟩
  have hL2 : L ⊆ runCut G t ∪ frontier B := by
    rintro x ⟨_, ⟨Γ, hΓ, rfl⟩, hx⟩
    by_cases hxG : x ∈ G
    · exact Or.inl ⟨Γ, hΓ, closure_comp_inter_subset hG hbG hΓ.1 ⟨hx, hxG⟩⟩
    · right
      have hxcl : x ∈ closure B := by simpa [G] using hxG
      refine ⟨hxcl, fun hxi => ?_⟩
      rw [hB.interior_eq] at hxi
      -- `x ∈ closure Γ ⊆ closure G`, which misses `B = interior (closure B)`
      have : closure Γ ⊆ closure G := closure_mono (comps_subset hΓ.1)
      have hdisj : Disjoint B (closure G) := by
        have : Disjoint B G := Set.disjoint_left.2 fun y hy hyG => hyG (subset_closure hy)
        exact this.closure_right hB
      exact Set.disjoint_left.1 hdisj hxi (this hx)
  have hLm : MeasurableSet L :=
    ((comps_finite_le hG hbG (ENNReal.ofReal_pos.2 ht)).image closure).measurableSet_sUnion
      fun _ ⟨Γ, _, h⟩ => h ▸ isClosed_closure.measurableSet
  have hvL : volume L = volume (runCut G t) := by
    apply le_antisymm _ (measure_mono hL1)
    calc volume L ≤ volume (runCut G t ∪ frontier B) := measure_mono hL2
      _ ≤ volume (runCut G t) + volume (frontier B) := measure_union_le _ _
      _ = volume (runCut G t) := by rw [hfr, add_zero]
  have hcl : volume (closure B) = volume B := by
    apply le_antisymm _ (measure_mono subset_closure)
    calc volume (closure B) ≤ volume (B ∪ frontier B) := measure_mono fun x hx => by
          by_cases h : x ∈ B
          · exact Or.inl h
          · exact Or.inr ⟨hx, by rwa [hB.interior_eq]⟩
      _ ≤ volume B + volume (frontier B) := measure_union_le _ _
      _ = volume B := by rw [hfr, add_zero]
  have h1 : volume (closure B) + volume G = 1 := by
    rw [measure_add_measure_compl isClosed_closure.measurableSet, measure_univ]
  have h2 := volume_runCut_add hG hbG t
  have h3 : volume L + volume Lᶜ = 1 := by
    rw [measure_add_measure_compl hLm, measure_univ]
  show volume Lᶜ = _
  rw [hcl, ← h2] at h1
  rw [hvL] at h3
  have hfin : volume (runCut G t) ≠ ⊤ := measure_ne_top _ _
  apply (ENNReal.add_right_inj hfin).1
  rw [h3, ← h1]; ring

end BridgePlan.FA

end

/-! ## Part `FA.TransferGeom` -/

section

/-!
# Block `Reduce`, 5.10: the geometry of the transfer on a finite configuration

`payer_geometry`: let a payer side be the complement of finitely many closed arcs
`π''[c'_g, c_g]`, with the smallness condition that the `ε`-neighbourhoods just outside each arc lie
in the side. If a lifted point `ỹ` of the side has the interval `(ỹ − u − ℓ, ỹ − u)` (with
`0 < u ≤ ε < ℓ`) outside the side, then some arc `g` has length `≥ ℓ` and a lift `m = c_g + n` of its
right end satisfies `ỹ − u ≤ m < ỹ` and `(m, ỹ]` lies in the side.
-/

open Set

namespace BridgePlan.FA

lemma π_add_int (x : ℝ) (n : ℤ) : π (x + n) = π x := by
  simp [π]

lemma exists_int_of_π_eq {x y : ℝ} (h : π x = π y) : ∃ n : ℤ, x = y + n := by
  have : ((x - y : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub]; exact sub_eq_zero.2 h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 this
  have h2 : (n : ℝ) = x - y := by rw [← hn, zsmul_eq_mul, mul_one]
  exact ⟨n, by linarith⟩

theorem payer_geometry {B : Set UnitAddCircle} {ι : Type*} (c' c : ι → ℝ)
    (hB : ∀ p : ℝ, π p ∉ B ↔ ∃ g, ∃ n : ℤ, p ∈ Icc (c' g + n) (c g + n))
    {ε : ℝ} (hs1 : ∀ g, ∀ p ∈ Ico (c' g - ε) (c' g), π p ∈ B)
    (hs2 : ∀ g, ∀ p ∈ Ioc (c g) (c g + ε), π p ∈ B)
    {ℓ u y : ℝ} (hu0 : 0 < u) (huε : u ≤ ε) (hεℓ : ε < ℓ) (hy : π y ∈ B)
    (hJ : ∀ w ∈ Ioo 0 ℓ, π (y - u - w) ∉ B) :
    ∃ g, ∃ n : ℤ, ℓ ≤ c g - c' g ∧ y - u ≤ c g + n ∧ c g + n < y ∧
      ∀ p ∈ Ioc (c g + n) y, π p ∈ B := by
  have hs1' : ∀ g, ∀ n : ℤ, ∀ p ∈ Ico (c' g + n - ε) (c' g + n), π p ∈ B := by
    intro g n p hp
    rw [← π_add_int p (-n)]
    exact hs1 g _ ⟨by push_cast; linarith [hp.1], by push_cast; linarith [hp.2]⟩
  have hs2' : ∀ g, ∀ n : ℤ, ∀ p ∈ Ioc (c g + n) (c g + n + ε), π p ∈ B := by
    intro g n p hp
    rw [← π_add_int p (-n)]
    exact hs2 g _ ⟨by push_cast; linarith [hp.1], by push_cast; linarith [hp.2]⟩
  -- `J` lies outside `B`
  have hJ' : ∀ p ∈ Ioo (y - u - ℓ) (y - u), π p ∉ B := by
    intro p hp
    have := hJ (y - u - p) ⟨by linarith [hp.2], by linarith [hp.1]⟩
    rwa [show y - u - (y - u - p) = p by ring] at this
  set p₀ := y - u - ℓ / 2 with hp₀def
  have hp₀ : p₀ ∈ Ioo (y - u - ℓ) (y - u) := ⟨by simp only [p₀]; linarith, by simp only [p₀]; linarith⟩
  obtain ⟨g, n, hgn⟩ := (hB p₀).1 (hJ' p₀ hp₀)
  set e := c' g + n
  set m := c g + n
  -- `J ⊆ [e, m]`
  have hJm : ∀ p ∈ Ioo (y - u - ℓ) (y - u), p ≤ m := by
    intro p hp
    by_contra hpm; push Not at hpm
    set p₁ := min p (m + ε)
    have hp₁J : p₁ ∈ Ioo (y - u - ℓ) (y - u) :=
      ⟨by have := hgn.2; simp only [p₁, lt_min_iff]; constructor <;> linarith [hp₀.1, hp.1],
       lt_of_le_of_lt (min_le_left _ _) hp.2⟩
    exact hJ' p₁ hp₁J (hs2' g n p₁ ⟨lt_min hpm (by linarith), min_le_right _ _⟩)
  have hJe : ∀ p ∈ Ioo (y - u - ℓ) (y - u), e ≤ p := by
    intro p hp
    by_contra hpe; push Not at hpe
    set p₁ := max p (e - ε)
    have hp₁J : p₁ ∈ Ioo (y - u - ℓ) (y - u) :=
      ⟨lt_of_lt_of_le hp.1 (le_max_left _ _),
       by have := hgn.1; simp only [p₁, max_lt_iff]; constructor <;> linarith [hp₀.2, hp.2]⟩
    exact hJ' p₁ hp₁J (hs1' g n p₁ ⟨le_max_right _ _, max_lt hpe (by linarith)⟩)
  have hm : y - u ≤ m := by
    by_contra h; push Not at h
    have := hJm ((m + (y - u)) / 2) ⟨by linarith [hJe p₀ hp₀, hgn.2, hp₀def], by linarith⟩
    linarith
  have he : e ≤ y - u - ℓ := by
    by_contra h; push Not at h
    have := hJe ((e + (y - u - ℓ)) / 2) ⟨by linarith, by linarith [hJm p₀ hp₀, hgn.1, hp₀def]⟩
    linarith
  have hmy : m < y := by
    by_contra h; push Not at h
    exact (hB y).2 ⟨g, n, ⟨by linarith, h⟩⟩ hy
  refine ⟨g, n, ?_, hm, hmy, fun p hp => hs2' g n p ⟨hp.1, by linarith [hp.2]⟩⟩
  have : ℓ ≤ m - e := by linarith
  simpa [m, e] using this

end BridgePlan.FA

namespace BridgePlan.FA

open Set

/-- **One zero sum through a new point** (both payers). -/
theorem transfer_point {A Bj Bk : Set UnitAddCircle} (hav : Avoid3 A Bj Bk)
    {ιj ιk : Type*} (cj' cj : ιj → ℝ) (ck' ck : ιk → ℝ)
    (hBj : ∀ p : ℝ, π p ∉ Bj ↔ ∃ g, ∃ n : ℤ, p ∈ Icc (cj' g + n) (cj g + n))
    (hBk : ∀ p : ℝ, π p ∉ Bk ↔ ∃ g, ∃ n : ℤ, p ∈ Icc (ck' g + n) (ck g + n))
    {ε : ℝ} (hj1 : ∀ g, ∀ p ∈ Ico (cj' g - ε) (cj' g), π p ∈ Bj)
    (hj2 : ∀ g, ∀ p ∈ Ioc (cj g) (cj g + ε), π p ∈ Bj)
    (hk1 : ∀ g, ∀ p ∈ Ico (ck' g - ε) (ck' g), π p ∈ Bk)
    (hk2 : ∀ g, ∀ p ∈ Ioc (ck g) (ck g + ε), π p ∈ Bk)
    {a ℓ u y z : ℝ} (hrun : ∀ w ∈ Ioo a (a + ℓ), π w ∈ A) (hu0 : 0 < u) (huε : u ≤ ε)
    (h2ε : 2 * ε < ℓ) (hy : π y ∈ Bj) (hz : π z ∈ Bk) (hsum : (a - u) + y + z = 0) :
    ∃ gj, ∃ nj : ℤ, ∃ gk, ∃ nk : ℤ, ℓ ≤ cj gj - cj' gj ∧ ℓ ≤ ck gk - ck' gk ∧
      y - u ≤ cj gj + nj ∧ cj gj + nj < y ∧ z - u ≤ ck gk + nk ∧ ck gk + nk < z ∧
      (y - (cj gj + nj)) + (z - (ck gk + nk)) ≤ u := by
  have hε0 : 0 < ε := hu0.trans_le huε
  have hεℓ : ε < ℓ := by linarith
  have hsumπ : ∀ p q r : ℝ, p + q + r = 0 → π p + π q + π r = 0 := by
    intro p q r h
    rw [← AddCircle.coe_add, ← AddCircle.coe_add, h]; rfl
  have hJj : ∀ w ∈ Ioo 0 ℓ, π (y - u - w) ∉ Bj := by
    intro w hw hin
    exact hav _ (hrun (a + w) ⟨by linarith [hw.1], by linarith [hw.2]⟩) _ hin _ hz
      (hsumπ _ _ _ (by linarith))
  have hJk : ∀ w ∈ Ioo 0 ℓ, π (z - u - w) ∉ Bk := by
    intro w hw hin
    exact hav _ (hrun (a + w) ⟨by linarith [hw.1], by linarith [hw.2]⟩) _ hy _ hin
      (hsumπ _ _ _ (by linarith))
  obtain ⟨gj, nj, hlj, hmj1, hmj2, hmj3⟩ := payer_geometry cj' cj hBj hj1 hj2 hu0 huε hεℓ hy hJj
  obtain ⟨gk, nk, hlk, hmk1, hmk2, hmk3⟩ := payer_geometry ck' ck hBk hk1 hk2 hu0 huε hεℓ hz hJk
  refine ⟨gj, nj, gk, nk, hlj, hlk, hmj1, hmj2, hmk1, hmk2, ?_⟩
  set A' := y - (cj gj + nj)
  set B' := z - (ck gk + nk)
  by_contra hgt; push Not at hgt
  set η := (A' + B' - u) / 3
  have hη : 0 < η := by simp only [η]; linarith
  have hA'u : A' ≤ u := by simp only [A']; linarith
  have hB'u : B' ≤ u := by simp only [B']; linarith
  set v := A' - η
  set w := B' - η
  have hv0 : 0 < v := by simp only [v, η]; linarith
  have hw0 : 0 < w := by simp only [w, η]; linarith
  have hvw : u < v + w := by simp only [v, w, η]; linarith
  have hvw2 : v + w < ℓ := by simp only [v, w]; linarith
  apply hav _ (hrun (a - u + v + w) ⟨by linarith, by linarith⟩) _
    (hmj3 (y - v) ⟨by simp only [v, A'] at *; linarith, by linarith⟩) _
    (hmk3 (z - w) ⟨by simp only [w, B'] at *; linarith, by linarith⟩)
  exact hsumπ _ _ _ (by linarith)

end BridgePlan.FA

namespace BridgePlan.FA

open Set

/-- The budget of a run of length `ℓ`: `b(ℓ) = Σ_{q : h_q ≤ ℓ} s_q`. -/
noncomputable def budget (hj hk sj sk ℓ : ℝ) : ℝ :=
  (if hj ≤ ℓ then sj else 0) + (if hk ≤ ℓ then sk else 0)

/-- **The transfer avoids zero.** Side `i` gains, left of each listed run `(a_r, a_r + ℓ_r)`, an
interval of length `b(ℓ_r)`; each payer loses, right of each listed gap of length `≥ h_q`, an
interval of length `s_q`. -/
theorem transfer_avoid {A Bj Bk : Set UnitAddCircle} (hav : Avoid3 A Bj Bk)
    {ιj ιk ιA : Type*} (cj' cj : ιj → ℝ) (ck' ck : ιk → ℝ)
    (hBj : ∀ p : ℝ, π p ∉ Bj ↔ ∃ g, ∃ n : ℤ, p ∈ Icc (cj' g + n) (cj g + n))
    (hBk : ∀ p : ℝ, π p ∉ Bk ↔ ∃ g, ∃ n : ℤ, p ∈ Icc (ck' g + n) (ck g + n))
    {ε : ℝ} (hj1 : ∀ g, ∀ p ∈ Ico (cj' g - ε) (cj' g), π p ∈ Bj)
    (hj2 : ∀ g, ∀ p ∈ Ioc (cj g) (cj g + ε), π p ∈ Bj)
    (hk1 : ∀ g, ∀ p ∈ Ico (ck' g - ε) (ck' g), π p ∈ Bk)
    (hk2 : ∀ g, ∀ p ∈ Ioc (ck g) (ck g + ε), π p ∈ Bk)
    (ar ℓr : ιA → ℝ) (hrun : ∀ r, ∀ w ∈ Ioo (ar r) (ar r + ℓr r), π w ∈ A)
    (hℓ : ∀ r, 2 * ε < ℓr r) {hj hk sj sk : ℝ} (hsj : 0 ≤ sj) (hsk : 0 ≤ sk)
    (hbε : ∀ r, budget hj hk sj sk (ℓr r) ≤ ε) :
    Avoid3 (A ∪ ⋃ r, π '' Ico (ar r - budget hj hk sj sk (ℓr r)) (ar r))
      (Bj \ ⋃ g, if hj ≤ cj g - cj' g then π '' Ioc (cj g) (cj g + sj) else ∅)
      (Bk \ ⋃ g, if hk ≤ ck g - ck' g then π '' Ioc (ck g) (ck g + sk) else ∅) := by
  rintro x hx y ⟨hyB, hyD⟩ z ⟨hzB, hzD⟩ hs
  rcases hx with hxA | hxP
  · exact hav x hxA y hyB z hzB hs
  obtain ⟨r, hr⟩ := mem_iUnion.1 hxP
  obtain ⟨x', hx', rfl⟩ := hr
  obtain ⟨y', rfl⟩ := QuotientAddGroup.mk_surjective y
  set b := budget hj hk sj sk (ℓr r)
  set u := ar r - x'
  have hu0 : 0 < u := by simp only [u]; linarith [hx'.2]
  have hub : u ≤ b := by simp only [u]; linarith [hx'.1]
  set z' := -(ar r - u) - y'
  have hz' : π z' = z := by
    have h1 : π x' + π y' + π z' = 0 := by
      rw [← AddCircle.coe_add, ← AddCircle.coe_add, show x' + y' + z' = 0 by simp only [z', u]; ring]
      rfl
    exact add_left_cancel (h1.trans hs.symm)
  rw [← hz'] at hzB hzD
  have hsum : (ar r - u) + y' + z' = 0 := by simp only [z']; ring
  obtain ⟨gj, nj, gk, nk, hlj, hlk, hmj1, hmj2, hmk1, hmk2, hkey⟩ :=
    transfer_point hav cj' cj ck' ck hBj hBk hj1 hj2 hk1 hk2 (hrun r) hu0 (hub.trans (hbε r))
      (hℓ r) hyB hzB hsum
  -- survival of `y` and `z` past the paying gaps
  have hyj : hj ≤ ℓr r → sj < y' - (cj gj + nj) := by
    intro hh
    by_contra hle; push Not at hle
    apply hyD
    refine mem_iUnion.2 ⟨gj, ?_⟩
    rw [if_pos (hh.trans hlj)]
    refine ⟨y' - nj, ⟨by linarith, by linarith⟩, ?_⟩
    rw [← π_add_int (y' - nj) nj, sub_add_cancel]
  have hzk : hk ≤ ℓr r → sk < z' - (ck gk + nk) := by
    intro hh
    by_contra hle; push Not at hle
    apply hzD
    refine mem_iUnion.2 ⟨gk, ?_⟩
    rw [if_pos (hh.trans hlk)]
    refine ⟨z' - nk, ⟨by linarith, by linarith⟩, ?_⟩
    rw [← π_add_int (z' - nk) nk, sub_add_cancel]
  have hb0 : 0 < b := hu0.trans_le hub
  simp only [b, budget] at hub hb0
  split_ifs at hub hb0 with h1 h2 h2
  · linarith [hyj h1, hzk h2]
  · linarith [hyj h1]
  · linarith [hzk h2]
  · linarith

end BridgePlan.FA

end

/-! ## Part `FA.Finite` -/

section

/-!
# Block `Reduce`, 5.10: the edited trio is a finite configuration

* `closure_arc`: `closure (π '' (a, b)) = π '' [a, b]` for `a < b`.
* `closure_disjoint`: distinct components of a regular open set missing a point have disjoint
  closures.
* `exists_pos_forall_finset`: a positive `ε` working for finitely many conditions at once.
-/

open Set MeasureTheory Topology
open scoped ENNReal

namespace BridgePlan.FA

lemma closure_arc {a b : ℝ} (hab : a < b) : closure (π '' Ioo a b) = π '' Icc a b := by
  apply le_antisymm
  · exact closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image (by fun_prop)).isClosed
  · calc π '' Icc a b = π '' closure (Ioo a b) := by rw [closure_Ioo hab.ne]
      _ ⊆ closure (π '' Ioo a b) := image_closure_subset_closure_image (by fun_prop)

/-- A positive `ε` for finitely many antitone conditions. -/
lemma exists_pos_forall_finset {ι : Type*} (s : Finset ι) (P : ι → ℝ → Prop)
    (hmono : ∀ r ε ε', 0 < ε' → ε' ≤ ε → P r ε → P r ε') (h : ∀ r ∈ s, ∃ ε > 0, P r ε) :
    ∃ ε > 0, ∀ r ∈ s, P r ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun r hr => absurd hr (Finset.notMem_empty r)⟩
  | insert r s hr ih =>
    obtain ⟨ε₁, hε₁, h₁⟩ := ih (fun r' hr' => h r' (Finset.mem_insert_of_mem hr'))
    obtain ⟨ε₂, hε₂, h₂⟩ := h r (Finset.mem_insert_self r s)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun r' hr' => ?_⟩
    rcases Finset.mem_insert.1 hr' with rfl | hr'
    · exact hmono r' ε₂ _ (lt_min hε₁ hε₂) (min_le_right _ _) h₂
    · exact hmono r' ε₁ _ (lt_min hε₁ hε₂) (min_le_left _ _) (h₁ r' hr')

/-- Near a point outside a closed set of the circle, lifted points stay outside. -/
lemma exists_pos_not_mem {F : Set UnitAddCircle} (hF : IsClosed F) {x : ℝ} (hx : π x ∉ F) :
    ∃ ε > 0, ∀ δ, |δ| < ε → π (x + δ) ∉ F := by
  have ho : IsOpen (π ⁻¹' Fᶜ) := hF.isOpen_compl.preimage (by fun_prop)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho x hx
  refine ⟨ε, hε, fun δ hδ => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]; simpa using hδ

/-- Two runs of the lift of a regular open set cannot meet at an endpoint. -/
lemma runs_not_adjacent {O : Set UnitAddCircle} (hreg : interior (closure O) = O)
    {a'' a b : ℝ} (h1 : IsRun (π ⁻¹' O) a'' a) (h2 : IsRun (π ⁻¹' O) a b) : False := by
  set δ := min (b - a) (a - a'')
  have hδ : 0 < δ := lt_min (by linarith [h2.1]) (by linarith [h1.1])
  have hsub : π '' Ioo (a - δ) (a + δ) ⊆ closure O := by
    rintro _ ⟨q, hq, rfl⟩
    rcases lt_trichotomy q a with hqa | rfl | hqa
    · apply subset_closure
      exact h1.2.1 ⟨by linarith [hq.1, min_le_right (b - a) (a - a'')], hqa⟩
    · have : π q ∈ closure (π '' Ioo q b) := by
        rw [closure_arc h2.1]; exact ⟨q, ⟨le_rfl, h2.1.le⟩, rfl⟩
      exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact h2.2.1 hw) this
    · apply subset_closure
      exact h2.2.1 ⟨hqa, by linarith [hq.2, min_le_left (b - a) (a - a'')]⟩
  have hopen : IsOpen (π '' Ioo (a - δ) (a + δ)) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have : π a ∈ interior (closure O) :=
    interior_maximal hsub hopen ⟨a, ⟨by linarith, by linarith⟩, rfl⟩
  rw [hreg] at this
  exact h2.2.2.1 this

/-- **Distinct components of a regular open set have disjoint closures.** -/
theorem closure_disjoint {O : Set UnitAddCircle} (hO : IsOpen O) (hreg : interior (closure O) = O)
    {c : UnitAddCircle} (hc : c ∉ O) {C C' : Set UnitAddCircle} (hC : C ∈ comps O)
    (hC' : C' ∈ comps O) (hne : C ≠ C') : Disjoint (closure C) (closure C') := by
  obtain ⟨x, hx, rfl⟩ := hC
  obtain ⟨x', hx', rfl⟩ := hC'
  obtain ⟨a, b, hr, he⟩ := component_eq_arc hO hc hx
  obtain ⟨a', b', hr', he'⟩ := component_eq_arc hO hc hx'
  have hper := per_preimage O
  rw [Set.disjoint_left]
  intro p hp hp'
  rw [he, closure_arc hr.1] at hp
  rw [he', closure_arc hr'.1] at hp'
  obtain ⟨s, hs, rfl⟩ := hp
  obtain ⟨s', hs', hss'⟩ := hp'
  obtain ⟨n, hn⟩ := exists_int_of_π_eq hss'
  -- interior points give a common point of the components
  have hCC : ∀ q, π q ∈ connectedComponentIn O x → π q ∈ connectedComponentIn O x' → False := by
    intro q h h'
    exact Set.disjoint_left.1 (comps_disjoint ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ hne) h h'
  have hint : s ∈ Ioo a b → False := by
    intro hsab
    have h1 : π s ∈ connectedComponentIn O x := he ▸ ⟨s, hsab, rfl⟩
    have h2 : π s ∈ closure (connectedComponentIn O x') := by
      rw [he', closure_arc hr'.1]; exact ⟨s', hs', hss'⟩
    exact hCC s h1 (closure_comp_inter_subset hO hc ⟨x', hx', rfl⟩ ⟨h2, connectedComponentIn_subset O x h1⟩)
  have hint' : s' ∈ Ioo a' b' → False := by
    intro hsab
    have h1 : π s' ∈ connectedComponentIn O x' := he' ▸ ⟨s', hsab, rfl⟩
    have h2 : π s' ∈ closure (connectedComponentIn O x) := by
      rw [he, closure_arc hr.1]; exact ⟨s, hs, hss'.symm⟩
    exact hCC s' (closure_comp_inter_subset hO hc ⟨x, hx, rfl⟩ ⟨h2, connectedComponentIn_subset O x' h1⟩) h1
  -- the translated run
  have hr'' := hr'.add_int hper (-n)
  have ha'' : a' + ((-n : ℤ) : ℝ) = a' - n := by push_cast; ring
  have hb'' : b' + ((-n : ℤ) : ℝ) = b' - n := by push_cast; ring
  rw [ha'', hb''] at hr''
  -- same component if the runs coincide
  have hsame : a = a' - n → b = b' - n → False := by
    intro h1 h2
    apply hne
    rw [he, he', show a' = a + n by linarith, show b' = b + n by linarith]
    ext q; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w + n, ⟨by linarith [hw.1], by linarith [hw.2]⟩, π_add_int w n⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w - n, ⟨by linarith [hw.1], by linarith [hw.2]⟩, by rw [← π_add_int (w - n) n, sub_add_cancel]⟩
  have hs1 : s = a ∨ s = b := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le hs.2 with h' | h'
    · exact Or.inr h'
    exact absurd ⟨h, h'⟩ hint
  have hs2 : s' = a' ∨ s' = b' := by
    rcases eq_or_lt_of_le hs'.1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le hs'.2 with h' | h'
    · exact Or.inr h'
    exact absurd ⟨h, h'⟩ hint'
  rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2
  · -- common left end: `a = a' - n`
    have hA : a = a' - n := by linarith
    set m := min (b - a) (b' - n - a)
    have hm : 0 < m := lt_min (by linarith [hr.1]) (by linarith [hr''.1])
    have := run_eq_of_mem hr hr'' (x := a + m / 2)
      ⟨by linarith, by linarith [min_le_left (b - a) (b' - n - a)]⟩
      ⟨by linarith, by linarith [min_le_right (b - a) (b' - n - a)]⟩
    exact hsame this.1 this.2
  · -- `C'` ends where `C` starts: `b' - n = a`
    have hB : b' - n = a := by linarith
    rw [hB] at hr''
    exact runs_not_adjacent hreg hr'' hr
  · -- `C` ends where `C'` starts: `a' - n = b`
    have hB : a' - n = b := by linarith
    rw [hB] at hr''
    exact runs_not_adjacent hreg hr hr''
  · -- common right end: `b = b' - n`
    have hB : b = b' - n := by linarith
    set m := min (b - a) (b - (a' - n))
    have hm : 0 < m := lt_min (by linarith [hr.1]) (by linarith [hr''.1])
    have := run_eq_of_mem hr hr'' (x := b - m / 2)
      ⟨by linarith [min_le_left (b - a) (b - (a' - n))], by linarith⟩
      ⟨by linarith [min_le_right (b - a) (b - (a' - n))], by linarith⟩
    exact hsame this.1 this.2

/-- A lifted run of an open set whose complement has interior points has length `< 1`. -/
lemma IsRun.length_lt_one {O : Set UnitAddCircle} {a b : ℝ} (h : IsRun (π ⁻¹' O) a b)
    {V : Set UnitAddCircle} (hV : IsOpen V) (hVne : V.Nonempty) (hVO : Disjoint V O) : b - a < 1 := by
  have hc : π a ∉ O := h.2.2.1
  have hle := h.length_le_one (per_preimage O) (show a ∉ π ⁻¹' O from hc)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  exfalso
  -- `O` contains everything but `π a`
  have hall : ∀ q : UnitAddCircle, q ≠ π a → q ∈ O := by
    intro q hq
    obtain ⟨q', rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨n, hn⟩ : ∃ n : ℤ, q' + n ∈ Ioc a (a + 1) := by
      refine ⟨⌊a + 1 - q'⌋, ?_, ?_⟩
      · have := Int.lt_floor_add_one (a + 1 - q'); push_cast; linarith
      · have := Int.floor_le (a + 1 - q'); push_cast; linarith
    have hne : q' + n ≠ a + 1 := by
      intro he; apply hq
      show π q' = π a
      rw [← π_add_int q' n, he]; exact π_add_int a 1
    have hmem : q' + n ∈ Ioo a b := ⟨hn.1, by rw [show b = a + 1 by linarith]; exact lt_of_le_of_ne hn.2 hne⟩
    have := h.2.1 hmem
    rwa [show q' + (n : ℝ) ∈ π ⁻¹' O ↔ π q' ∈ O from by simp [π_add_int]] at this
  -- `V` is open and nonempty, so it has a point other than `π a`
  obtain ⟨v, hv⟩ := hVne
  obtain ⟨v', rfl⟩ := QuotientAddGroup.mk_surjective v
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hV.preimage (by fun_prop : Continuous π)) v' hv
  have hv1 : π (v' + min δ (1 / 2) / 2) ∈ V := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have := min_le_left δ (1 / 2); have := lt_min hδ (show (0:ℝ) < 1 / 2 by norm_num)
    rw [abs_of_pos (by linarith)]; linarith)
  have hdist : π (v' + min δ (1 / 2) / 2) ≠ π v' := by
    intro he
    obtain ⟨n, hn⟩ := exists_int_of_π_eq he
    have h1 : (n : ℝ) = min δ (1 / 2) / 2 := by linarith
    have h2 : 0 < min δ (1 / 2) / 2 := by have := lt_min hδ (show (0:ℝ) < 1 / 2 by norm_num); linarith
    have h3 : min δ (1 / 2) / 2 < 1 := by have := min_le_right δ (1 / 2); linarith
    have h4 : (0 : ℝ) < n := by linarith
    have h5 : (n : ℝ) < 1 := by linarith
    have : (0 : ℤ) < n := by exact_mod_cast h4
    have : n < (1 : ℤ) := by exact_mod_cast h5
    omega
  by_cases hva : π v' = π a
  · exact Set.disjoint_left.1 hVO hv1 (hall _ (hva ▸ hdist))
  · exact Set.disjoint_left.1 hVO hv (hall _ hva)

lemma comps_arc {O : Set UnitAddCircle} (hO : IsOpen O) {c : UnitAddCircle} (hc : c ∉ O)
    {C : Set UnitAddCircle} (hC : C ∈ comps O) : ∃ a b, IsRun (π ⁻¹' O) a b ∧ C = π '' Ioo a b := by
  obtain ⟨x, hx, rfl⟩ := hC; exact component_eq_arc hO hc hx

/-- Chosen representatives `(a, b)` of a component as a lifted run. -/
noncomputable def rep (O : Set UnitAddCircle) (C : Set UnitAddCircle) : ℝ × ℝ :=
  open Classical in
  if h : ∃ a b, IsRun (π ⁻¹' O) a b ∧ C = π '' Ioo a b then (h.choose, h.choose_spec.choose) else (0, 1)

lemma rep_spec {O : Set UnitAddCircle} (hO : IsOpen O) {c : UnitAddCircle} (hc : c ∉ O)
    {C : Set UnitAddCircle} (hC : C ∈ comps O) :
    IsRun (π ⁻¹' O) (rep O C).1 (rep O C).2 ∧ C = π '' Ioo (rep O C).1 (rep O C).2 := by
  have h := comps_arc hO hc hC
  unfold rep
  rw [dif_pos h]
  exact h.choose_spec.choose_spec

lemma regular_compl_closure {B : Set UnitAddCircle} (hreg : interior (closure B) = B) :
    interior (closure (closure B)ᶜ) = (closure B)ᶜ := by
  rw [closure_compl, hreg, interior_compl]

/-- **The edited gap side is a finite configuration.** -/
theorem gapCut_config {B : Set UnitAddCircle} (hB : IsOpen B) (hreg : interior (closure B) = B)
    {b : UnitAddCircle} (hb : b ∈ B) {t : ℝ} (ht : 0 < t) :
    let G := (closure B)ᶜ
    let L := (comps_finite_le (O := G) isClosed_closure.isOpen_compl
      (fun h => h (subset_closure hb)) (ENNReal.ofReal_pos.2 ht)).toFinset
    (∀ p : ℝ, π p ∉ gapCut B t ↔
      ∃ Γ ∈ L, ∃ n : ℤ, p ∈ Icc ((rep G Γ).1 + n) ((rep G Γ).2 + n)) ∧
    (∃ ε > 0, ∀ Γ ∈ L, (∀ p ∈ Ico ((rep G Γ).1 - ε) (rep G Γ).1, π p ∈ gapCut B t) ∧
      (∀ p ∈ Ioc (rep G Γ).2 ((rep G Γ).2 + ε), π p ∈ gapCut B t)) := by
  intro G L
  have hG : IsOpen G := isClosed_closure.isOpen_compl
  have hbG : b ∉ G := fun h => h (subset_closure hb)
  have hGreg : interior (closure G) = G := regular_compl_closure hreg
  have hmemL : ∀ Γ, Γ ∈ L ↔ Γ ∈ longComps G t := fun Γ => by simp [L, longComps]
  have hspec : ∀ Γ ∈ L, IsRun (π ⁻¹' G) (rep G Γ).1 (rep G Γ).2 ∧
      Γ = π '' Ioo (rep G Γ).1 (rep G Γ).2 := fun Γ hΓ => rep_spec hG hbG ((hmemL Γ).1 hΓ).1
  have hclΓ : ∀ Γ ∈ L, closure Γ = π '' Icc (rep G Γ).1 (rep G Γ).2 := by
    intro Γ hΓ
    obtain ⟨hr, he⟩ := hspec Γ hΓ
    conv_lhs => rw [he]
    rw [closure_arc hr.1]
  have hlen : ∀ Γ ∈ L, (rep G Γ).2 - (rep G Γ).1 < 1 := by
    intro Γ hΓ
    exact (hspec Γ hΓ).1.length_lt_one hB ⟨b, hb⟩
      (Set.disjoint_left.2 fun y hy hyG => hyG (subset_closure hy))
  -- membership in `gapCut`
  have hgc : ∀ q : UnitAddCircle, q ∉ gapCut B t ↔ ∃ Γ ∈ L, q ∈ closure Γ := by
    intro q
    simp only [gapCut, Set.mem_compl_iff, not_not, Set.mem_sUnion, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨Γ, hΓ, rfl⟩, hq⟩; exact ⟨Γ, (hmemL Γ).2 hΓ, hq⟩
    · rintro ⟨Γ, hΓ, hq⟩; exact ⟨closure Γ, ⟨Γ, (hmemL Γ).1 hΓ, rfl⟩, hq⟩
  refine ⟨fun p => ?_, ?_⟩
  · rw [hgc]
    constructor
    · rintro ⟨Γ, hΓ, hp⟩
      rw [hclΓ Γ hΓ] at hp
      obtain ⟨q, hq, hqp⟩ := hp
      obtain ⟨n, hn⟩ := exists_int_of_π_eq hqp.symm
      exact ⟨Γ, hΓ, n, ⟨by linarith [hq.1], by linarith [hq.2]⟩⟩
    · rintro ⟨Γ, hΓ, n, hp⟩
      refine ⟨Γ, hΓ, ?_⟩
      rw [hclΓ Γ hΓ]
      exact ⟨p - n, ⟨by linarith [hp.1], by linarith [hp.2]⟩, by rw [← π_add_int (p - n) n, sub_add_cancel]⟩
  · -- smallness
    apply exists_pos_forall_finset L (fun Γ ε => (∀ p ∈ Ico ((rep G Γ).1 - ε) (rep G Γ).1,
        π p ∈ gapCut B t) ∧ (∀ p ∈ Ioc (rep G Γ).2 ((rep G Γ).2 + ε), π p ∈ gapCut B t))
    · intro Γ ε ε' hε' hle ⟨h1, h2⟩
      exact ⟨fun p hp => h1 p ⟨by linarith [hp.1], hp.2⟩, fun p hp => h2 p ⟨hp.1, by linarith [hp.2]⟩⟩
    intro Γ hΓ
    obtain ⟨hr, -⟩ := hspec Γ hΓ
    set c' := (rep G Γ).1 with hc'def
    set c := (rep G Γ).2 with hcdef
    set F := ⋃₀ (closure '' ((L.erase Γ : Finset (Set UnitAddCircle)) : Set (Set UnitAddCircle)))
    have hF : IsClosed F := by
      apply Set.Finite.isClosed_sUnion ((L.erase Γ).finite_toSet.image _)
      rintro _ ⟨Γ', -, rfl⟩; exact isClosed_closure
    have hnotF : ∀ y ∈ closure Γ, y ∉ F := by
      rintro y hy ⟨_, ⟨Γ', hΓ', rfl⟩, hy'⟩
      have hΓ'L := Finset.mem_of_mem_erase hΓ'
      have hne : Γ' ≠ Γ := Finset.ne_of_mem_erase hΓ'
      exact Set.disjoint_left.1 (closure_disjoint hG hGreg hbG ((hmemL Γ).1 hΓ).1
        ((hmemL Γ').1 hΓ'L).1 hne.symm) hy hy'
    have hc'cl : π c' ∈ closure Γ := by rw [hclΓ Γ hΓ]; exact ⟨c', ⟨le_rfl, hr.1.le⟩, rfl⟩
    have hccl : π c ∈ closure Γ := by rw [hclΓ Γ hΓ]; exact ⟨c, ⟨hr.1.le, le_rfl⟩, rfl⟩
    obtain ⟨ε₁, hε₁, h₁⟩ := exists_pos_not_mem hF (hnotF _ hc'cl)
    obtain ⟨ε₂, hε₂, h₂⟩ := exists_pos_not_mem hF (hnotF _ hccl)
    have hl := hlen Γ hΓ
    refine ⟨min (min (ε₁ / 2) (ε₂ / 2)) ((1 - (c - c')) / 2),
      lt_min (lt_min (by linarith) (by linarith)) (by linarith), ?_, ?_⟩
    · intro p hp
      rw [← not_not (a := π p ∈ gapCut B t), hgc]
      rintro ⟨Γ'', hΓ'', hp''⟩
      by_cases hΓe : Γ'' = Γ
      · subst hΓe
        rw [hclΓ _ hΓ''] at hp''
        obtain ⟨q, hq, hqp⟩ := hp''
        obtain ⟨n, hn⟩ := exists_int_of_π_eq hqp
        have hq1 := hq.1; have hq2 := hq.2
        rw [← hc'def] at hq1; rw [← hcdef] at hq2
        have hm : (0 : ℝ) < n := by linarith [hp.2]
        have hn1 : (1 : ℝ) ≤ n := by
          have : 0 < n := by exact_mod_cast hm
          exact_mod_cast (show 1 ≤ n by omega)
        have := min_le_right (min (ε₁ / 2) (ε₂ / 2)) ((1 - (c - c')) / 2)
        rw [← hc'def, ← hcdef] at hl
        linarith [hp.1]
      · have hpF : π p ∈ F := ⟨closure Γ'', ⟨Γ'', Finset.mem_erase.2 ⟨hΓe, hΓ''⟩, rfl⟩, hp''⟩
        apply h₁ (p - c') _ (by rw [add_sub_cancel]; exact hpF)
        rw [abs_lt]
        have := (min_le_left (min (ε₁ / 2) (ε₂ / 2)) ((1 - (c - c')) / 2)).trans (min_le_left (ε₁ / 2) (ε₂ / 2))
        constructor <;> linarith [hp.1, hp.2]
    · intro p hp
      rw [← not_not (a := π p ∈ gapCut B t), hgc]
      rintro ⟨Γ'', hΓ'', hp''⟩
      by_cases hΓe : Γ'' = Γ
      · subst hΓe
        rw [hclΓ _ hΓ''] at hp''
        obtain ⟨q, hq, hqp⟩ := hp''
        obtain ⟨n, hn⟩ := exists_int_of_π_eq hqp
        have hq1 := hq.1; have hq2 := hq.2
        rw [← hc'def] at hq1; rw [← hcdef] at hq2
        have hm : (n : ℝ) < 0 := by linarith [hp.1]
        have hn1 : (n : ℝ) ≤ -1 := by
          have : n < 0 := by exact_mod_cast hm
          exact_mod_cast (show n ≤ -1 by omega)
        have := min_le_right (min (ε₁ / 2) (ε₂ / 2)) ((1 - (c - c')) / 2)
        rw [← hc'def, ← hcdef] at hl
        linarith [hp.2]
      · have hpF : π p ∈ F := ⟨closure Γ'', ⟨Γ'', Finset.mem_erase.2 ⟨hΓe, hΓ''⟩, rfl⟩, hp''⟩
        apply h₂ (p - c) _ (by rw [add_sub_cancel]; exact hpF)
        rw [abs_lt]
        have := (min_le_left (min (ε₁ / 2) (ε₂ / 2)) ((1 - (c - c')) / 2)).trans (min_le_right (ε₁ / 2) (ε₂ / 2))
        constructor <;> linarith [hp.1, hp.2]

end BridgePlan.FA

end

/-! ## Part `FA.Transfer` -/

section

/-!
# Block `Reduce`, 5.10: the measure-based transfer (paper Lemma `lem:transferthr`)

`gap_left_of`: if a lifted point `ỹ` of an open `B ⊆ 𝕋` has `π (ỹ − u − w) ∉ B` for `w ∈ (0, ℓ)`, then
the interval `(ỹ − u − ℓ, ỹ − u)` lies in a lifted run `(e, m)` of `(closure B)ᶜ` (a gap of `B`) with
`m − e ≥ ℓ` and `ỹ − u ≤ m ≤ ỹ`. No finiteness of the configuration is used.
-/

open Set MeasureTheory Topology
open scoped ENNReal Pointwise

namespace BridgePlan.FA

lemma isOpenMap_π : IsOpenMap π := fun s hs => QuotientAddGroup.isOpenMap_coe s hs

lemma preimage_closure (S : Set UnitAddCircle) : π ⁻¹' closure S = closure (π ⁻¹' S) :=
  isOpenMap_π.preimage_closure_eq_closure_preimage (by fun_prop) S

theorem gap_left_of {B : Set UnitAddCircle} {y u ℓ : ℝ} (hu : 0 ≤ u) (hℓ : 0 < ℓ)
    (hy : π y ∈ B) (hJ : ∀ w ∈ Ioo 0 ℓ, π (y - u - w) ∉ B) :
    ∃ e m, IsRun (π ⁻¹' (closure B)ᶜ) e m ∧ ℓ ≤ m - e ∧ y - u ≤ m ∧ m ≤ y := by
  set U := π ⁻¹' (closure B)ᶜ
  have hUo : IsOpen U := isOpen_preimage isClosed_closure.isOpen_compl
  have hyU : y ∉ U := fun h => h (subset_closure hy)
  -- the interval misses the closure
  have hJU : ∀ p ∈ Ioo (y - u - ℓ) (y - u), p ∈ U := by
    intro p hp
    show π p ∉ closure B
    rw [← Set.mem_preimage, preimage_closure]
    intro hcl
    have hsub : Ioo (y - u - ℓ) (y - u) ⊆ (π ⁻¹' B)ᶜ := by
      intro q hq hqB
      exact hJ (y - u - q) ⟨by linarith [hq.2], by linarith [hq.1]⟩
        (by rw [show y - u - (y - u - q) = q by ring]; exact hqB)
    have : Disjoint (Ioo (y - u - ℓ) (y - u)) (π ⁻¹' B) :=
      Set.disjoint_left.2 fun q hq hqB => hsub hq hqB
    exact Set.disjoint_left.1 (this.closure_right isOpen_Ioo) hp hcl
  set p₀ := y - u - ℓ / 2 with hp₀
  have hp₀J : p₀ ∈ Ioo (y - u - ℓ) (y - u) := ⟨by linarith, by linarith⟩
  obtain ⟨e, m, hrun, hmem⟩ := exists_run hUo (per_preimage _) hyU (hJU p₀ hp₀J)
  have he : e ≤ y - u - ℓ := by
    by_contra h; push Not at h
    exact hrun.2.2.1 (hJU e ⟨h, by linarith [hmem.1, hp₀J.2]⟩)
  have hm : y - u ≤ m := by
    by_contra h; push Not at h
    exact hrun.2.2.2 (hJU m ⟨by linarith [hmem.2, hp₀J.1], h⟩)
  have hmy : m ≤ y := by
    by_contra h; push Not at h
    exact hyU (hrun.2.1 ⟨by linarith, h⟩)
  exact ⟨e, m, hrun, by linarith, hm, hmy⟩

lemma π_sum_eq_zero {p q r : ℝ} (h : p + q + r = 0) : π p + π q + π r = 0 := by
  rw [← AddCircle.coe_add, ← AddCircle.coe_add, h]; rfl

/-- **The core of the transfer**: a zero sum through `π (a − u)`, left of a run `(a, a + ℓ)` of `A`,
forces gaps of `B_j`, `B_k` ending within `u` to the left of the lifted points, and missing measure
of `A` on `[a − u, a]` at least the measure of `B_j`, `B_k` between those gap ends and the points. -/
theorem transfer_core {A Bj Bk : Set UnitAddCircle} (hBj : IsOpen Bj) (hBk : IsOpen Bk)
    (hav : Avoid3 A Bj Bk) {a ℓ u y z : ℝ} (hrun : ∀ w ∈ Ioo a (a + ℓ), π w ∈ A)
    (hu : 0 ≤ u) (h2u : 2 * u < ℓ) (hy : π y ∈ Bj) (hz : π z ∈ Bk) (hsum : (a - u) + y + z = 0) :
    (∃ ej mj, IsRun (π ⁻¹' (closure Bj)ᶜ) ej mj ∧ ℓ ≤ mj - ej ∧ y - u ≤ mj ∧ mj ≤ y) ∧
    (∃ ek mk, IsRun (π ⁻¹' (closure Bk)ᶜ) ek mk ∧ ℓ ≤ mk - ek ∧ z - u ≤ mk ∧ mk ≤ z) ∧
    volume ((π ⁻¹' Bj) ∩ Icc (y - u) y) + volume ((π ⁻¹' Bk) ∩ Icc (z - u) z) ≤
      volume (Icc (a - u) a \ π ⁻¹' A) := by
  have hℓ : 0 < ℓ := by linarith
  refine ⟨gap_left_of hu hℓ hy fun w hw hin => hav _ (hrun (a + w) ⟨by linarith [hw.1], by linarith [hw.2]⟩)
      _ hin _ hz (π_sum_eq_zero (by linarith)),
    gap_left_of hu hℓ hz fun w hw hin => hav _ (hrun (a + w) ⟨by linarith [hw.1], by linarith [hw.2]⟩)
      _ hy _ hin (π_sum_eq_zero (by linarith)), ?_⟩
  set V := {v ∈ Icc 0 u | π (y - v) ∈ Bj}
  set W := {w ∈ Icc 0 u | π (z - w) ∈ Bk}
  have hVm : MeasurableSet V :=
    measurableSet_Icc.inter ((isOpen_preimage hBj).preimage (by fun_prop : Continuous fun v : ℝ => y - v)).measurableSet
  have hWm : MeasurableSet W :=
    measurableSet_Icc.inter ((isOpen_preimage hBk).preimage (by fun_prop : Continuous fun w : ℝ => z - w)).measurableSet
  have hV0 : (0 : ℝ) ∈ V := ⟨⟨le_rfl, hu⟩, by simpa using hy⟩
  have hW0 : (0 : ℝ) ∈ W := ⟨⟨le_rfl, hu⟩, by simpa using hz⟩
  -- the reflections
  have hrefl : ∀ (c : ℝ) (S : Set UnitAddCircle), MeasurableSet S →
      volume ((π ⁻¹' S) ∩ Icc (c - u) c) = volume {v ∈ Icc 0 u | π (c - v) ∈ S} := by
    intro c S hS
    have e : {v ∈ Icc 0 u | π (c - v) ∈ S} = (fun v => c - v) ⁻¹' ((π ⁻¹' S) ∩ Icc (c - u) c) := by
      ext v; simp only [mem_sep_iff, mem_Icc, mem_preimage, mem_inter_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, by linarith, by linarith⟩
      · rintro ⟨h3, h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩
    have hm : MeasurableSet ((π ⁻¹' S) ∩ Icc (c - u) c) :=
      ((by fun_prop : Continuous π).measurable hS).inter measurableSet_Icc
    rw [e, (Measure.measurePreserving_sub_left volume c).measure_preimage hm.nullMeasurableSet]
  rw [hrefl y Bj hBj.measurableSet, hrefl z Bk hBk.measurableSet]
  -- `V + W ⊆ [0, u]`, and its translate is missing from `A`
  have hsub : V + W ⊆ Icc 0 u := by
    rintro _ ⟨v, hv, w, hw, rfl⟩
    refine ⟨by linarith [hv.1.1, hw.1.1], ?_⟩
    by_contra hgt; push Not at hgt
    exact hav _ (hrun (a - u + v + w) ⟨by linarith, by linarith [hv.1.2, hw.1.2]⟩) _ hv.2 _ hw.2
      (π_sum_eq_zero (by linarith))
  have himg : (fun s => a - u + s) '' (V + W) ⊆ Icc (a - u) a \ π ⁻¹' A := by
    rintro _ ⟨_, ⟨v, hv, w, hw, rfl⟩, rfl⟩
    have h := hsub ⟨v, hv, w, hw, rfl⟩
    refine ⟨⟨by linarith [h.1], by linarith [h.2]⟩, fun hA => ?_⟩
    exact hav _ hA _ hv.2 _ hw.2 (π_sum_eq_zero (by linarith))
  have htr : volume ((fun s => a - u + s) '' (V + W)) = volume (V + W) := by
    rw [image_add_left, measure_preimage_add]
  have hfin : ∀ T ⊆ Icc (0 : ℝ) u, volume T ≠ ⊤ := fun T hT =>
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hT)
  calc volume V + volume W ≤ volume (V + W) :=
        volume_add_ge hVm hWm ⟨0, hV0⟩ ⟨0, hW0⟩ (hfin V (sep_subset _ _)) (hfin W (sep_subset _ _))
    _ = volume ((fun s => a - u + s) '' (V + W)) := htr.symm
    _ ≤ volume (Icc (a - u) a \ π ⁻¹' A) := measure_mono himg

/-- The deletion after a gap ending at `c`: points of `B` in `[c, c + δ]` preceded by at most `s` of
`B`. -/
noncomputable def delSet (B : Set UnitAddCircle) (c δ s : ℝ) : Set UnitAddCircle :=
  π '' {p ∈ Icc c (c + δ) | π p ∈ B ∧ volume ((π ⁻¹' B) ∩ Icc c p) ≤ ENNReal.ofReal s}

lemma volume_inter_Icc_translate (B : Set UnitAddCircle) (c p : ℝ) (n : ℤ) :
    volume ((π ⁻¹' B) ∩ Icc (c - n) (p - n)) = volume ((π ⁻¹' B) ∩ Icc c p) := by
  have e : (π ⁻¹' B) ∩ Icc (c - n) (p - n) = (fun x => x + (n : ℝ)) ⁻¹' ((π ⁻¹' B) ∩ Icc c p) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Icc, π_add_int]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
  rw [e, measure_preimage_add_right]

/-- Survival past a paying gap. -/
lemma survive {B : Set UnitAddCircle} {c δ s y m : ℝ} {n : ℤ} (hm : m = c + n) (hmy : m ≤ y)
    (hyδ : y - m ≤ δ) (hy : π y ∈ B) (hnot : π y ∉ delSet B c δ s) :
    ENNReal.ofReal s < volume ((π ⁻¹' B) ∩ Icc m y) := by
  by_contra hle; push Not at hle
  apply hnot
  refine ⟨y - n, ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩, ?_⟩
  · rwa [show y - (n : ℝ) = y + ((-n : ℤ) : ℝ) by push_cast; ring, π_add_int]
  · rw [show c = m - n by linarith, volume_inter_Icc_translate]; exact hle
  · rw [show y - (n : ℝ) = y + ((-n : ℤ) : ℝ) by push_cast; ring, π_add_int]

/-- **The measure-based transfer avoids zero.** `A, Bj, Bk` avoid zero; the listed runs
`(a_r, a_r + ℓ_r)` of `A` get the extensions `π''[a_r − u_r, a_r]` (when their budget `b_r` is
positive), whose missing measure is at most `b_r`; each gap of `B_q` of length `≥ h_q` has its right
end among the `c_q g` (mod 1), and the deletions `delSet B_q (c_q g) δ s_q` are removed from `B_q`. -/
theorem transfer_avoid' {A Bj Bk : Set UnitAddCircle} (hBj : IsOpen Bj) (hBk : IsOpen Bk)
    (hav : Avoid3 A Bj Bk) {ιA ιj ιk : Type*} (ar ℓr ur : ιA → ℝ) (cj : ιj → ℝ) (ck : ιk → ℝ)
    {δ hj hk sj sk : ℝ} (hsj : 0 ≤ sj) (hsk : 0 ≤ sk)
    (hrun : ∀ r, ∀ w ∈ Ioo (ar r) (ar r + ℓr r), π w ∈ A)
    (hur : ∀ r, 0 ≤ ur r ∧ ur r ≤ δ) (hδℓ : ∀ r, 2 * δ < ℓr r)
    (hmiss : ∀ r, volume (Icc (ar r - ur r) (ar r) \ π ⁻¹' A) ≤
      ENNReal.ofReal (FA.budget hj hk sj sk (ℓr r)))
    (hgj : ∀ e m, IsRun (π ⁻¹' (closure Bj)ᶜ) e m → hj ≤ m - e → ∃ g, ∃ n : ℤ, m = cj g + n)
    (hgk : ∀ e m, IsRun (π ⁻¹' (closure Bk)ᶜ) e m → hk ≤ m - e → ∃ g, ∃ n : ℤ, m = ck g + n) :
    Avoid3 (A ∪ ⋃ r, if 0 < FA.budget hj hk sj sk (ℓr r) then π '' Icc (ar r - ur r) (ar r) else ∅)
      (Bj \ ⋃ g, delSet Bj (cj g) δ sj) (Bk \ ⋃ g, delSet Bk (ck g) δ sk) := by
  rintro x hx y ⟨hyB, hyD⟩ z ⟨hzB, hzD⟩ hs
  rcases hx with hxA | hxP
  · exact hav x hxA y hyB z hzB hs
  obtain ⟨r, hr⟩ := mem_iUnion.1 hxP
  split_ifs at hr with hb
  swap
  · exact notMem_empty x hr
  obtain ⟨x', hx', rfl⟩ := hr
  obtain ⟨y', rfl⟩ := QuotientAddGroup.mk_surjective y
  set u := ar r - x'
  have hu0 : 0 ≤ u := by simp only [u]; linarith [hx'.2]
  have hu1 : u ≤ ur r := by simp only [u]; linarith [hx'.1]
  set z' := -(ar r - u) - y'
  have hz' : π z' = z := by
    have h1 : π x' + π y' + π z' = 0 := π_sum_eq_zero (by simp only [z', u]; ring)
    exact add_left_cancel (h1.trans hs.symm)
  rw [← hz'] at hzB hzD
  have h2u : 2 * u < ℓr r := by linarith [(hur r).2, hδℓ r]
  obtain ⟨⟨ej, mj, hrj, hlj, hmj1, hmj2⟩, ⟨ek, mk, hrk, hlk, hmk1, hmk2⟩, hineq⟩ :=
    transfer_core hBj hBk hav (hrun r) hu0 h2u hyB hzB (by simp only [z']; ring)
  -- missing measure on `[a − u, a]` is at most the budget
  have hmono : volume (Icc (ar r - u) (ar r) \ π ⁻¹' A) ≤
      ENNReal.ofReal (FA.budget hj hk sj sk (ℓr r)) :=
    (measure_mono (sdiff_subset_sdiff_left (Icc_subset_Icc (by linarith) le_rfl))).trans (hmiss r)
  have hineq' := hineq.trans hmono
  -- survival past paying gaps
  have hyj : hj ≤ ℓr r → ENNReal.ofReal sj < volume ((π ⁻¹' Bj) ∩ Icc (y' - u) y') := by
    intro hh
    obtain ⟨g, n, hgn⟩ := hgj ej mj hrj (hh.trans hlj)
    have := survive hgn hmj2 (by linarith [(hur r).2]) hyB (fun h => hyD (mem_iUnion.2 ⟨g, h⟩))
    exact this.trans_le (measure_mono (inter_subset_inter_right _ (Icc_subset_Icc hmj1 le_rfl)))
  have hzk : hk ≤ ℓr r → ENNReal.ofReal sk < volume ((π ⁻¹' Bk) ∩ Icc (z' - u) z') := by
    intro hh
    obtain ⟨g, n, hgn⟩ := hgk ek mk hrk (hh.trans hlk)
    have := survive hgn hmk2 (by linarith [(hur r).2]) hzB (fun h => hzD (mem_iUnion.2 ⟨g, h⟩))
    exact this.trans_le (measure_mono (inter_subset_inter_right _ (Icc_subset_Icc hmk1 le_rfl)))
  unfold FA.budget at hb hineq'
  split_ifs at hb hineq' with h1 h2 h2
  · rw [ENNReal.ofReal_add hsj hsk] at hineq'
    exact absurd hineq' (not_le.2 (ENNReal.add_lt_add (hyj h1) (hzk h2)))
  · rw [add_zero] at hineq'
    exact absurd hineq' (not_le.2 ((hyj h1).trans_le le_self_add))
  · rw [zero_add] at hineq'
    exact absurd hineq' (not_le.2 ((hzk h2).trans_le le_add_self))
  · simp at hb

/-- Missing measure on `[a − u, a]`, in real numbers. -/
noncomputable def missing (A : Set UnitAddCircle) (a u : ℝ) : ℝ :=
  (volume (Icc (a - u) a \ π ⁻¹' A)).toReal

lemma missing_mono (A : Set UnitAddCircle) (a : ℝ) {u u' : ℝ} (h : u ≤ u') :
    missing A a u ≤ missing A a u' := by
  unfold missing
  apply ENNReal.toReal_mono
  · exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono sdiff_subset)
  · exact measure_mono (sdiff_subset_sdiff_left (Icc_subset_Icc (by linarith) le_rfl))

lemma missing_lip (A : Set UnitAddCircle) (a : ℝ) {u u' : ℝ} (h0 : 0 ≤ u) (h : u ≤ u') :
    missing A a u' ≤ missing A a u + (u' - u) := by
  unfold missing
  have hfin : ∀ v, volume (Icc (a - v) a \ π ⁻¹' A) ≠ ⊤ := fun v =>
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono sdiff_subset)
  have hsub : Icc (a - u') a \ π ⁻¹' A ⊆ (Icc (a - u) a \ π ⁻¹' A) ∪ Icc (a - u') (a - u) := by
    rintro x ⟨hx, hxA⟩
    by_cases hxu : a - u ≤ x
    · exact Or.inl ⟨⟨hxu, hx.2⟩, hxA⟩
    · exact Or.inr ⟨hx.1, by linarith⟩
  have := (measure_mono (μ := (volume : Measure ℝ)) hsub).trans (measure_union_le _ _)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin u, by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top⟩) this
  rw [ENNReal.toReal_add (hfin u) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top), Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)] at h2
  linarith

lemma continuous_missing (A : Set UnitAddCircle) (a : ℝ) :
    ContinuousOn (missing A a) (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  refine ⟨ε, hε, fun u' hu' hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  rcases le_total u u' with h | h
  · have h1 := missing_lip A a hu h
    have h2 := missing_mono A a h
    rw [abs_lt] at hd ⊢; constructor <;> linarith [hd.1, hd.2]
  · have h1 := missing_lip A a hu' h
    have h2 := missing_mono A a h
    rw [abs_lt] at hd ⊢; constructor <;> linarith [hd.1, hd.2]

/-- **Choice of the extension**: if the missing measure on `[a − δ, a]` is at least `b ≥ 0`, some
`u ∈ [0, δ]` has missing measure exactly `b`. -/
lemma exists_extension (A : Set UnitAddCircle) (a : ℝ) {δ b : ℝ} (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (hbδ : b ≤ missing A a δ) : ∃ u ∈ Icc 0 δ, missing A a u = b := by
  have h0 : missing A a 0 = 0 := by
    unfold missing
    have : volume (Icc (a - 0) a \ π ⁻¹' A) = 0 := by
      apply measure_mono_null (sdiff_subset) ; rw [sub_zero, Icc_self, Real.volume_singleton]
    rw [this, ENNReal.toReal_zero]
  have hcont : ContinuousOn (missing A a) (Icc 0 δ) := (continuous_missing A a).mono Icc_subset_Ici_self
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hδ hcont ⟨by rw [h0]; exact hb, hbδ⟩
  exact ⟨u, hu, hue⟩

/-- **Missing measure left of a run start is positive** (regular openness). -/
lemma missing_pos {O : Set UnitAddCircle} (hreg : interior (closure O) = O) {a b : ℝ}
    (hrun : IsRun (π ⁻¹' O) a b) {δ : ℝ} (hδ : 0 < δ) : 0 < missing O a δ := by
  have hfin : volume (Icc (a - δ) a \ π ⁻¹' O) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono sdiff_subset)
  by_contra hle; push Not at hle
  have h0 : volume (Icc (a - δ) a \ π ⁻¹' O) = 0 := by
    have := ENNReal.toReal_nonneg (a := volume (Icc (a - δ) a \ π ⁻¹' O))
    exact (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hle this) |>.resolve_right hfin
  -- every point of `(a − δ, a)` is in the closure of the lift
  have hcl : Ioo (a - δ) a ⊆ closure (π ⁻¹' O) := by
    intro p hp
    by_contra hpc
    have ho : IsOpen (closure (π ⁻¹' O))ᶜ := isClosed_closure.isOpen_compl
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 ho p hpc
    set η' := min η (min (p - (a - δ)) (a - p))
    have hη' : 0 < η' := lt_min hη (lt_min (by linarith [hp.1]) (by linarith [hp.2]))
    have hsub : Ioo (p - η') (p + η') ⊆ Icc (a - δ) a \ π ⁻¹' O := by
      intro q hq
      have h1 := min_le_left η (min (p - (a - δ)) (a - p))
      have h2 := (min_le_right η (min (p - (a - δ)) (a - p))).trans (min_le_left _ _)
      have h3 := (min_le_right η (min (p - (a - δ)) (a - p))).trans (min_le_right _ _)
      refine ⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, fun hqO => ?_⟩
      have : q ∈ (closure (π ⁻¹' O))ᶜ := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2])
      exact this (subset_closure hqO)
    have := measure_mono (μ := (volume : Measure ℝ)) hsub
    rw [h0, Real.volume_Ioo, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    linarith
  -- so `π a` is interior to the closure of `O`
  have hsub2 : π '' Ioo (a - δ) b ⊆ closure O := by
    rintro _ ⟨q, hq, rfl⟩
    rw [← mem_preimage, preimage_closure]
    rcases lt_trichotomy q a with h | rfl | h
    · exact hcl ⟨hq.1, h⟩
    · have : q ∈ closure (Ioo (q - δ) q) := by rw [closure_Ioo (by linarith)]; exact ⟨by linarith, le_rfl⟩
      exact closure_mono hcl this |> fun h => by rwa [closure_closure] at h
    · exact subset_closure (hrun.2.1 ⟨h, hq.2⟩)
  have : π a ∈ interior (closure O) :=
    interior_maximal hsub2 (isOpenMap_π _ isOpen_Ioo) ⟨a, ⟨by linarith, hrun.1⟩, rfl⟩
  rw [hreg] at this
  exact hrun.2.2.1 this

/-- `F(p) = |π⁻¹ B ∩ [c, p]|` (real-valued, locally finite). -/
noncomputable def cumul (B : Set UnitAddCircle) (c p : ℝ) : ℝ := (volume ((π ⁻¹' B) ∩ Icc c p)).toReal

lemma cumul_ne_top (B : Set UnitAddCircle) (c p : ℝ) : volume ((π ⁻¹' B) ∩ Icc c p) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)

lemma cumul_mono (B : Set UnitAddCircle) (c : ℝ) {p p' : ℝ} (h : p ≤ p') : cumul B c p ≤ cumul B c p' :=
  ENNReal.toReal_mono (cumul_ne_top B c p') (measure_mono (inter_subset_inter_right _ (Icc_subset_Icc le_rfl h)))

lemma cumul_lip (B : Set UnitAddCircle) (c : ℝ) {p p' : ℝ} (h : p ≤ p') :
    cumul B c p' ≤ cumul B c p + (p' - p) := by
  unfold cumul
  have hsub : (π ⁻¹' B) ∩ Icc c p' ⊆ ((π ⁻¹' B) ∩ Icc c p) ∪ Icc p p' := by
    rintro x ⟨hxB, hx⟩
    by_cases hxp : x ≤ p
    · exact Or.inl ⟨hxB, hx.1, hxp⟩
    · exact Or.inr ⟨by linarith, hx.2⟩
  have := (measure_mono (μ := (volume : Measure ℝ)) hsub).trans (measure_union_le _ _)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨cumul_ne_top B c p, by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top⟩) this
  rw [ENNReal.toReal_add (cumul_ne_top B c p) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top),
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h2
  linarith

/-- **A deletion costs at most `s`.** -/
lemma volume_delSet_le (B : Set UnitAddCircle) (hB : IsOpen B) (c : ℝ) {δ s : ℝ} (hδ : δ < 1 / 2)
    (hs : 0 ≤ s) : volume (delSet B c δ s) ≤ ENNReal.ofReal s := by
  set S := {p ∈ Icc c (c + δ) | π p ∈ B ∧ volume ((π ⁻¹' B) ∩ Icc c p) ≤ ENNReal.ofReal s}
  -- `S` is `π⁻¹ B` intersected with an initial segment of `[c, c + δ]`
  have hS : ∀ p ∈ S, ∀ q ∈ Icc c p, π q ∈ B → q ∈ S := by
    intro p hp q hq hqB
    refine ⟨⟨hq.1, by linarith [hq.2, hp.1.2]⟩, hqB, ?_⟩
    exact (measure_mono (inter_subset_inter_right _ (Icc_subset_Icc le_rfl hq.2))).trans hp.2.2
  by_cases hne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hne
    simp only [delSet]; rw [show {p ∈ Icc c (c + δ) | π p ∈ B ∧ _} = S from rfl, hne, image_empty,
      measure_empty]; exact zero_le
  have hbdd : BddAbove S := ⟨c + δ, fun p hp => hp.1.2⟩
  set p₀ := sSup S
  have hc : c ≤ p₀ := let ⟨p, hp⟩ := hne; hp.1.1.trans (le_csSup hbdd hp)
  have hp₀δ : p₀ ≤ c + δ := csSup_le hne fun p hp => hp.1.2
  -- `F(p₀) ≤ s`
  have hF : cumul B c p₀ ≤ s := by
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨p, hp, hpη⟩ := exists_lt_of_lt_csSup hne (show p₀ - η < p₀ by linarith)
    have h1 := cumul_lip B c (le_csSup hbdd hp)
    have h2 : cumul B c p ≤ s := by
      unfold cumul
      exact (ENNReal.toReal_le_toReal (cumul_ne_top B c p) ENNReal.ofReal_ne_top).2 hp.2.2 |>.trans
        (by rw [ENNReal.toReal_ofReal hs])
    linarith
  have hSsub : S ⊆ (π ⁻¹' B) ∩ Icc c p₀ := fun p hp => ⟨hp.2.1, hp.1.1, le_csSup hbdd hp⟩
  have hSsub' : (π ⁻¹' B) ∩ Ico c p₀ ⊆ S := by
    rintro q ⟨hqB, hq⟩
    obtain ⟨p, hp, hpq⟩ := exists_lt_of_lt_csSup hne hq.2
    exact hS p hp q ⟨hq.1, hpq.le⟩ hqB
  -- `S` is measurable up to one point; compare measures through `π⁻¹ B ∩ [c, p₀]`
  have hwin : (π ⁻¹' B) ∩ Icc c p₀ ⊆ Ioc (c - 1 / 2) (c - 1 / 2 + 1) := by
    rintro q ⟨-, hq⟩; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hmeas : MeasurableSet ((π ⁻¹' B) ∩ Icc c p₀) :=
    (isOpen_preimage hB).measurableSet.inter measurableSet_Icc
  calc volume (delSet B c δ s) ≤ volume (π '' ((π ⁻¹' B) ∩ Icc c p₀)) := measure_mono (image_mono hSsub)
    _ = volume ((π ⁻¹' B) ∩ Icc c p₀) := volume_image_of_subset_Ioc hmeas hwin
    _ = ENNReal.ofReal (cumul B c p₀) := (ENNReal.ofReal_toReal (cumul_ne_top B c p₀)).symm
    _ ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hF

/-- New measure of an extension piece = its missing measure. -/
lemma volume_piece_diff {A : Set UnitAddCircle} (hA : IsOpen A) (a : ℝ) {u : ℝ} (hu : u < 1) :
    volume (π '' Icc (a - u) a \ A) = volume (Icc (a - u) a \ π ⁻¹' A) := by
  have e : π '' Icc (a - u) a \ A = π '' (Icc (a - u) a \ π ⁻¹' A) := by
    ext q; constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩; exact ⟨p, ⟨hp, hq⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpA⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hpA⟩
  rw [e]
  apply volume_image_of_subset_Ioc (a := a - 1)
    (measurableSet_Icc.diff (isOpen_preimage hA).measurableSet)
  rintro p ⟨hp, -⟩; exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

/-- Extension pieces left of distinct run starts (mod 1) are disjoint. -/
lemma pieces_disjoint {O : Set UnitAddCircle} {a b a' b' u u' δ : ℝ}
    (hr : IsRun (π ⁻¹' O) a b) (hr' : IsRun (π ⁻¹' O) a' b') (hu : 0 ≤ u ∧ u ≤ δ) (hu' : 0 ≤ u' ∧ u' ≤ δ)
    (hδ : δ < b - a) (hδ' : δ < b' - a') (hne : ∀ n : ℤ, a' ≠ a + n) :
    Disjoint (π '' Icc (a - u) a) (π '' Icc (a' - u') a') := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', hpp'⟩
  obtain ⟨n, hn⟩ := exists_int_of_π_eq hpp'
  have hper := per_preimage O
  -- the translated start `a' − n` is within `δ` of `a`
  have h1 : a - δ ≤ a' - n := by linarith [hp.1, hp'.2]
  have h2 : a' - n ≤ a + δ := by linarith [hp.2, hp'.1, hu'.2]
  rcases lt_trichotomy (a' - n) a with h | h | h
  · -- `a` lies in the translated run `(a' − n, b' − n)`
    have := hr'.2.1 (show a + n ∈ Ioo a' b' from ⟨by linarith, by linarith⟩)
    exact hr.2.2.1 ((hper.add_int a n).1 this)
  · exact hne n (by linarith)
  · -- `a' − n` lies in the run `(a, b)`
    have := hr.2.1 (show a' - n ∈ Ioo a b from ⟨h, by linarith⟩)
    have h3 : a' + ((-n : ℤ) : ℝ) ∈ π ⁻¹' O := by push_cast; rwa [← sub_eq_add_neg]
    exact hr'.2.2.1 ((hper.add_int a' (-n)).1 h3)

end BridgePlan.FA

end

/-! ## Part `FA.Conclude` -/

section

/-!
# Block `Reduce`, 5.10: from bounded counts to finitely many arcs

`isArcUnion_of_cnt_bounded`: if the numbers of components of measure `≥ h` of a regular open
`O ⊊ 𝕋` are bounded independently of `h`, then `closure O` is a finite union of pairwise disjoint
nondegenerate closed arcs (paper, end of the proof of Prop. `prop:finitearcs`).
-/

open Set MeasureTheory Topology
open scoped ENNReal

namespace BridgePlan.FA

variable {O : Set UnitAddCircle} (hO : IsOpen O) {c : UnitAddCircle} (hc : c ∉ O)
include hO hc

lemma comps_vol_pos {C : Set UnitAddCircle} (hC : C ∈ comps O) : 0 < (volume C).toReal := by
  obtain ⟨a, b, hr, he⟩ := comps_arc hO hc hC
  have hlen := hr.length_le_one (per_preimage O) (show (c.out : ℝ) ∉ π ⁻¹' O by
    simpa [π] using hc)
  rw [he, volume_image_of_subset_Ioc (a := a) measurableSet_Ioo
    (fun x hx => ⟨hx.1, by linarith [hx.2]⟩), Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hr.1])]
  linarith [hr.1]

/-- Bounded counts force finitely many components. -/
lemma comps_finite_of_cnt_bounded {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ h > 0, cnt (fun C : comps O => (volume (C : Set UnitAddCircle)).toReal) h ≤ M) :
    (comps O).Finite := by
  by_contra hinf
  have : Countable (comps O) := (comps_countable hO hc).to_subtype
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hM
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  -- the least measure in `F`
  by_cases hF : F.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF; simp at hFcard; subst hFcard; simp at hN
  set h := F.inf' hF fun C => (volume C).toReal
  have hh : 0 < h := (Finset.lt_inf'_iff _).2 fun C hC => comps_vol_pos hO hc (hFsub hC)
  classical
  set F' : Finset (comps O) := F.subtype (· ∈ comps O)
  have hF'card : F'.card = N := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun C hC => hFsub hC), hFcard]
  have hle : (N : ℝ≥0∞) ≤ cnt (fun C : comps O => (volume (C : Set UnitAddCircle)).toReal) h := by
    unfold cnt
    have hsum : ∑ C ∈ F', (if h ≤ (volume (C : Set UnitAddCircle)).toReal then (1 : ℝ≥0∞) else 0)
        = N := by
      rw [Finset.sum_congr rfl (fun C hC => by
        rw [if_pos (Finset.inf'_le (fun C => (volume C).toReal) (Finset.mem_subtype.1 hC))])]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hF'card]
    rw [← hsum]
    exact ENNReal.sum_le_tsum _
  exact absurd ((hle.trans (hb h hh))) (not_le.2 hN)

/-- **Finitely many components give finitely many arcs.** -/
theorem isArcUnion_of_finite (hreg : interior (closure O) = O) (hfin : (comps O).Finite) :
    ∃ m, CirclePlan.IsArcUnion 1 (closure O) m true := by
  classical
  set F := hfin.toFinset
  set e := F.equivFin
  refine ⟨F.card, fun i => (rep O (e.symm i : Set UnitAddCircle)).1,
    fun i => (rep O (e.symm i : Set UnitAddCircle)).2 - (rep O (e.symm i : Set UnitAddCircle)).1,
    fun i => ?_, fun i j hij => ?_, ?_⟩
  · have hC : (e.symm i : Set UnitAddCircle) ∈ comps O := hfin.mem_toFinset.1 (e.symm i).2
    have := (rep_spec hO hc hC).1.1
    exact ⟨by linarith, fun _ => by linarith⟩
  · have hCi : (e.symm i : Set UnitAddCircle) ∈ comps O := hfin.mem_toFinset.1 (e.symm i).2
    have hCj : (e.symm j : Set UnitAddCircle) ∈ comps O := hfin.mem_toFinset.1 (e.symm j).2
    have hne : (e.symm i : Set UnitAddCircle) ≠ e.symm j := fun h =>
      hij (e.symm.injective (Subtype.ext h))
    have hd := closure_disjoint hO hreg hc hCi hCj hne
    obtain ⟨hri, hei⟩ := rep_spec hO hc hCi
    obtain ⟨hrj, hej⟩ := rep_spec hO hc hCj
    rw [hei, closure_arc hri.1] at hd
    rw [hej, closure_arc hrj.1] at hd
    simp only [CirclePlan.arc, add_sub_cancel]
    exact hd
  · conv_lhs => rw [← sUnion_comps (O := O), hfin.closure_sUnion]
    ext x; simp only [mem_iUnion, CirclePlan.arc, add_sub_cancel]
    constructor
    · rintro ⟨C, hC, hx⟩
      have hCF : C ∈ F := hfin.mem_toFinset.2 hC
      refine ⟨e ⟨C, hCF⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      obtain ⟨hr, he⟩ := rep_spec hO hc hC
      rw [he, closure_arc hr.1] at hx
      exact hx
    · rintro ⟨i, hx⟩
      have hC : (e.symm i : Set UnitAddCircle) ∈ comps O := hfin.mem_toFinset.1 (e.symm i).2
      obtain ⟨hr, he⟩ := rep_spec hO hc hC
      refine ⟨e.symm i, hC, ?_⟩
      rw [he, closure_arc hr.1]
      exact hx

end BridgePlan.FA

end
