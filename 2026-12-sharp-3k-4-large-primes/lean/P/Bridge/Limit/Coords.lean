import P.Bridge.Limit.Gain
import P.Bridge.Limit.Haar
import Mathlib.Topology.UrysohnsLemma

/-!
# Block `Limit`: coordinates and the limit group (3.0, LARGEPRIMES l.334–352)

Coordinates without sorting: coordinate `Nat.pair m r` of grid `n` is the `r`-th element (in any fixed
list order) of `S_n(m) = {k ≠ 0 : some side has |X̂_i(k)| ≥ p/(m+1)}`, padded by `0`. Parseval gives
`|S_n(m)| ≤ 3(m+1)²` (`card_bigFreq_le`), hence the spectral property with
`J = Nat.pair m (3(m+1)²)`. `exists_limitGroup'` then assembles `LimitGroup` from `limSubgroup`
(closed, Hausdorff, dense; connected by `isConnected_limSubgroup` with the shifts of
`exists_small_shift`) and the limit measure of `exists_limMeasure`. No hypothesis is used.
-/

open Filter Topology MeasureTheory Finset
open scoped Pointwise

namespace BridgePlan

open LowDensity

section Finite

variable {p : ℕ} [Fact p.Prime]

/-- The frequencies of level `m`. -/
noncomputable def bigFreq (X : Fin 3 → Finset (ZMod p)) (m : ℕ) : Finset (ZMod p) := by
  classical
  exact univ.filter fun k => k ≠ 0 ∧ ∃ i, (p : ℝ) / (m + 1) ≤ ‖∑ x ∈ X i, chi k x‖

theorem card_bigFreq_le (X : Fin 3 → Finset (ZMod p)) (m : ℕ) :
    (bigFreq X m).card ≤ 3 * (m + 1) ^ 2 := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hk : ∀ k ∈ bigFreq X m, (p : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2 ≤ ∑ i, ‖fhat (X i) k‖ ^ 2 := by
    intro k hk
    simp only [bigFreq, mem_filter, mem_univ, true_and] at hk
    obtain ⟨-, i, hi⟩ := hk
    have h1 : ((p : ℝ) / (m + 1)) ^ 2 ≤ ‖fhat (X i) k‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hi 2
    have h2 : ‖fhat (X i) k‖ ^ 2 ≤ ∑ i, ‖fhat (X i) k‖ ^ 2 :=
      single_le_sum (f := fun i => ‖fhat (X i) k‖ ^ 2) (fun _ _ => by positivity) (mem_univ i)
    rw [div_pow] at h1
    linarith
  have htot : ∑ k : ZMod p, ∑ i, ‖fhat (X i) k‖ ^ 2 ≤ 3 * (p : ℝ) ^ 2 := by
    rw [sum_comm]
    simp only [lim_sum_fhat_sq]
    have : ∀ i, (p : ℝ) * (X i).card ≤ (p : ℝ) ^ 2 := by
      intro i
      have := lim_card_le (X i)
      nlinarith
    calc ∑ i, (p : ℝ) * (X i).card ≤ ∑ _i : Fin 3, (p : ℝ) ^ 2 := sum_le_sum fun i _ => this i
      _ = 3 * (p : ℝ) ^ 2 := by simp
  have hsum : ((bigFreq X m).card : ℝ) * ((p : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) ≤ 3 * (p : ℝ) ^ 2 := by
    calc ((bigFreq X m).card : ℝ) * ((p : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2)
        = ∑ _k ∈ bigFreq X m, (p : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2 := by simp
      _ ≤ ∑ k ∈ bigFreq X m, ∑ i, ‖fhat (X i) k‖ ^ 2 := sum_le_sum hk
      _ ≤ ∑ k : ZMod p, ∑ i, ‖fhat (X i) k‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ 3 * (p : ℝ) ^ 2 := htot
  have h3 : ((bigFreq X m).card : ℝ) ≤ 3 * ((m : ℝ) + 1) ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at hsum
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc (pow_pos hp 2)
    nlinarith
  exact_mod_cast h3

/-- The coordinates of one grid. -/
noncomputable def coordFreq (X : Fin 3 → Finset (ZMod p)) (j : ℕ) : ZMod p :=
  ((bigFreq X (Nat.unpair j).1).toList).getD (Nat.unpair j).2 0

/-- Every big frequency of level `m` is a coordinate of index `< Nat.pair m (3(m+1)²)`. -/
theorem exists_coord (X : Fin 3 → Finset (ZMod p)) (m : ℕ) {k : ZMod p} (hk : k ∈ bigFreq X m) :
    ∃ j < Nat.pair m (3 * (m + 1) ^ 2), coordFreq X j = k := by
  classical
  set l := (bigFreq X m).toList
  have hkl : k ∈ l := Finset.mem_toList.2 hk
  set r := l.idxOf k
  have hr : r < l.length := List.idxOf_lt_length_iff.2 hkl
  have hlen : l.length ≤ 3 * (m + 1) ^ 2 := by
    rw [Finset.length_toList]; exact card_bigFreq_le X m
  refine ⟨Nat.pair m r, Nat.pair_lt_pair_right m (by omega), ?_⟩
  simp only [coordFreq, Nat.unpair_pair]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  exact List.getElem_idxOf hr

end Finite

/-- The coordinates of the sequence. -/
noncomputable def seqFreq (F : FailSeq) : (n : ℕ) → ℕ → ZMod (F.p n) := fun n =>
  @coordFreq (F.p n) (F.fact n) (F.X · n)

/-- The spectral property of the coordinates (holds at every index). -/
theorem seqFreq_spectral (F : FailSeq) : ∀ ε > 0, ∃ J : ℕ, ∀ᶠ n in Uf, ∀ k : ZMod (F.p n), k ≠ 0 →
    (∃ i, ε * F.p n ≤ ‖∑ x ∈ F.X i n, @chi (F.p n) (F.fact n) k x‖) → ∃ j < J, seqFreq F n j = k := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine ⟨Nat.pair m (3 * (m + 1) ^ 2), Eventually.of_forall fun n k hk0 ⟨i, hi⟩ => ?_⟩
  have := F.fact n
  have hp : (0 : ℝ) < F.p n := by exact_mod_cast (F.fact n).out.pos
  apply exists_coord
  simp only [bigFreq, mem_filter, mem_univ, true_and]
  refine ⟨hk0, i, le_trans ?_ hi⟩
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right hm.le hp.le

/-- The limit group built here (coordinates `seqFreq F`): every coordinate is either padding (`0`) or
a frequency with a coefficient `≥ p/(m+1)` on some side. -/
noncomputable def theLimitGroup (F : FailSeq) : LimitGroup F :=
  have : ∀ n, Fact (F.p n).Prime := F.fact
  { G := limSubgroup (gridMap F (seqFreq F))
    closed := isClosed_limSet _
    connected := isConnected_limSubgroup (gridMap F (seqFreq F))
      (exists_small_shift F (seqFreq F)).choose (exists_small_shift F (seqFreq F)).choose_spec.1
      (exists_small_shift F (seqFreq F)).choose_spec.2
    μ := (exists_limMeasure F (seqFreq F)).choose
    carried := (exists_limMeasure F (seqFreq F)).choose_spec.2.1
    invariant := (exists_limMeasure F (seqFreq F)).choose_spec.2.2
    freq := seqFreq F
    equidist := (exists_limMeasure F (seqFreq F)).choose_spec.1
    hausdorff := fun U hU hGU => eventually_subset_of_limSet _ hU hGU
    dense := fun U hU hUG => limSet_dense _ hU hUG }

theorem theLimitGroup_freq (F : FailSeq) : (theLimitGroup F).freq = seqFreq F := rfl

theorem theLimitGroup_spectral (F : FailSeq) : ∀ ε > 0, ∃ J : ℕ, ∀ᶠ n in Uf, ∀ k : ZMod (F.p n),
    k ≠ 0 → (∃ i, ε * F.p n ≤ ‖∑ x ∈ F.X i n, @chi (F.p n) (F.fact n) k x‖) →
      ∃ j < J, (theLimitGroup F).freq n j = k := by
  rw [theLimitGroup_freq]; exact seqFreq_spectral F

/-- **3.0**: the statement of `exists_limitGroup`, with no hypothesis. -/
theorem exists_limitGroup' (F : FailSeq) :
    ∃ L : LimitGroup F, ∀ ε > 0, ∃ J : ℕ, ∀ᶠ n in Uf, ∀ k : ZMod (F.p n), k ≠ 0 →
      (∃ i, ε * F.p n ≤ ‖∑ x ∈ F.X i n, @chi (F.p n) (F.fact n) k x‖) → ∃ j < J, L.freq n j = k :=
  ⟨theLimitGroup F, theLimitGroup_spectral F⟩

end BridgePlan


/-!
# Block `Limit`: side measures and the pair inequality (3.3, first part)

`sideMeas φ S` is `(1/p) ∑_{x ∈ S} δ_{φ x}`; its integrals are the grid averages `gridAvg φ S`.
`pair_sum_ge` is the finite inequality behind strong approximation: if every shift whose image lies
in `V` has at most `εp` exits from `X`, then for a kernel `k ≥ 0` vanishing off `V`,
`(|X| − εp) ∑_y k(φ y) ≤ ∑_{x,z ∈ X} k(φ x − φ z)`.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal

namespace BridgePlan

open LowDensity

section Grid

variable {p : ℕ} [Fact p.Prime]

/-- The restricted grid measure of a side. -/
noncomputable def sideMeas (φ : ZMod p →+ Amb) (S : Finset (ZMod p)) : Measure Amb :=
  Measure.sum fun x : ZMod p => if x ∈ S then (p : ℝ≥0∞)⁻¹ • Measure.dirac (φ x) else 0

theorem sideMeas_univ (φ : ZMod p →+ Amb) (S : Finset (ZMod p)) :
    sideMeas φ S univ = (p : ℝ≥0∞)⁻¹ * S.card := by
  classical
  rw [sideMeas, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [apply_ite (fun m : Measure Amb => m univ), Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one, Measure.coe_zero, Pi.zero_apply]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem sideMeas_univ_le (φ : ZMod p →+ Amb) (S : Finset (ZMod p)) : sideMeas φ S univ ≤ 1 := by
  rw [sideMeas_univ]
  have hp : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : (S.card : ℝ≥0∞) ≤ p := by
    have := Finset.card_le_univ S
    rw [ZMod.card] at this
    exact_mod_cast this
  calc (p : ℝ≥0∞)⁻¹ * S.card ≤ (p : ℝ≥0∞)⁻¹ * p := mul_le_mul_right hS _
    _ = 1 := ENNReal.inv_mul_cancel hp (ENNReal.natCast_ne_top p)

instance (φ : ZMod p →+ Amb) (S : Finset (ZMod p)) : IsFiniteMeasure (sideMeas φ S) :=
  ⟨(sideMeas_univ_le φ S).trans_lt ENNReal.one_lt_top⟩

theorem integral_sideMeas (φ : ZMod p →+ Amb) (S : Finset (ZMod p)) (f : C(Amb, ℝ)) :
    ∫ v, f v ∂(sideMeas φ S) = gridAvg φ S f := by
  classical
  have hint : Integrable (fun v => f v) (sideMeas φ S) :=
    (BoundedContinuousFunction.mkOfCompact f).integrable _
  rw [sideMeas, integral_sum_measure hint, tsum_fintype]
  have : ∀ x : ZMod p, ∫ v, f v ∂(if x ∈ S then (p : ℝ≥0∞)⁻¹ • Measure.dirac (φ x) else 0) =
      if x ∈ S then (p : ℝ)⁻¹ * f (φ x) else 0 := by
    intro x
    split_ifs
    · simp [integral_smul_measure, integral_dirac]
    · simp
  simp only [this, gridAvg, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

/-- `ovl X y` counts the `x ∈ X` with `x - y ∈ X`. -/
theorem ovl_eq_filter (X : Finset (ZMod p)) (y : ZMod p) :
    ovl X y = (X.filter fun x => x - y ∈ X).card := by
  classical
  unfold ovl
  congr 1
  ext x
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨hx, z, hz, rfl⟩; exact ⟨hx, by simpa using hz⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, x - y, h, by abel⟩

/-- `∑_{x,z ∈ X} g(x - z) = ∑_y g(y) ovl(X, y)`. -/
theorem sum_pairs_eq (X : Finset (ZMod p)) (g : ZMod p → ℝ) :
    ∑ x ∈ X, ∑ z ∈ X, g (x - z) = ∑ y : ZMod p, g y * ovl X y := by
  classical
  simp only [ovl_eq_filter, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (Equiv.subLeft x).sum_comp]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **The pair inequality.** -/
theorem pair_sum_ge (φ : ZMod p →+ Amb) (X : Finset (ZMod p)) (k : Amb → ℝ)
    (hk0 : ∀ v, 0 ≤ k v) (V : Set Amb) (hkV : ∀ v, k v ≠ 0 → v ∈ V) {ε : ℝ}
    (hex : ∀ y, φ y ∈ V → (exits X y : ℝ) ≤ ε * p) :
    ((X.card : ℝ) - ε * p) * ∑ y : ZMod p, k (φ y) ≤ ∑ x ∈ X, ∑ z ∈ X, k (φ x - φ z) := by
  have e : ∑ x ∈ X, ∑ z ∈ X, k (φ x - φ z) = ∑ y : ZMod p, k (φ y) * ovl X y := by
    rw [← sum_pairs_eq X (fun y => k (φ y))]
    simp [map_sub]
  rw [e, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : k (φ y) = 0
  · rw [hy]; simp
  · have h1 := hex y (hkV _ hy)
    have h2 := exits_add_ovl X y
    have h3 : ((X.card : ℝ) - ε * p) ≤ ovl X y := by
      have : ((exits X y : ℕ) : ℝ) + (ovl X y : ℝ) = X.card := by exact_mod_cast h2
      linarith
    nlinarith [hk0 (φ y)]

/-- The double integral of a kernel against a side measure is the pair sum. -/
theorem double_integral_sideMeas (φ : ZMod p →+ Amb) (S : Finset (ZMod p)) (k : C(Amb, ℝ)) :
    ∫ w, (∫ v, k (v - w) ∂(sideMeas φ S)) ∂(sideMeas φ S) =
      ((p : ℝ)⁻¹) ^ 2 * ∑ x ∈ S, ∑ z ∈ S, k (φ x - φ z) := by
  have inner : ∀ w, ∫ v, k (v - w) ∂(sideMeas φ S) = (p : ℝ)⁻¹ * ∑ x ∈ S, k (φ x - w) := fun w =>
    integral_sideMeas φ S ⟨fun v => k (v - w), k.continuous.comp (continuous_id.sub continuous_const)⟩
  simp only [inner]
  have hc : Continuous fun w => (p : ℝ)⁻¹ * ∑ x ∈ S, k (φ x - w) :=
    continuous_const.mul (continuous_finsetSum _ fun x _ =>
      k.continuous.comp (continuous_const.sub continuous_id))
  have h2 := integral_sideMeas φ S ⟨_, hc⟩
  simp only [ContinuousMap.coe_mk] at h2
  rw [h2]
  simp only [gridAvg, ContinuousMap.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring

end Grid

end BridgePlan
