import P.Bridge.Limit.Base
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions

/-!
# Block `Limit`: nonzero shifts tending to zero (3.0/3.2, LARGEPRIMES l.369–370)

"Nonzero such shifts exist by putting the first finitely many phases into small boxes and
subtracting two points in one box, then diagonalizing." `pigeon_shift` is the box step at one prime;
`exists_small_shift` diagonalizes along `Uf` (`exists_diag`), for any frequency sequence.
-/

open Filter Topology

namespace BridgePlan

/-- Pigeonhole: `K` phases in `M` boxes, `M ^ K < p`. -/
theorem pigeon_shift {p : ℕ} [Fact p.Prime] (f : ℕ → ZMod p) (K M : ℕ) (hM : 0 < M)
    (hp : M ^ K < p) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∀ j < K, ∃ t : ℝ, |t| < 1 / M ∧
      ZMod.toAddCircle (f j * d) = (t : UnitAddCircle) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  let b : ZMod p → (Fin K → Fin M) := fun x j =>
    ⟨M * (f j * x).val / p, by
      rw [Nat.div_lt_iff_lt_mul hp0]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hM⟩
  have hcard : Fintype.card (Fin K → Fin M) < Fintype.card (ZMod p) := by
    simpa [ZMod.card] using hp
  obtain ⟨x, y, hxy, hb⟩ := Fintype.exists_ne_map_eq_of_card_lt b hcard
  refine ⟨x - y, sub_ne_zero.2 hxy, fun j hj => ?_⟩
  set vx := (f j * x).val
  set vy := (f j * y).val
  have hq : M * vx / p = M * vy / p := congrArg Fin.val (congrFun hb ⟨j, hj⟩)
  refine ⟨(vx : ℝ) / p - (vy : ℝ) / p, ?_, ?_⟩
  · have h1 := Nat.div_mul_le_self (M * vx) p
    have h2 := Nat.lt_div_mul_add (a := M * vx) hp0
    have h3 := Nat.div_mul_le_self (M * vy) p
    have h4 := Nat.lt_div_mul_add (a := M * vy) hp0
    rw [hq] at h1 h2
    have h5 : ((M * vx : ℕ) : ℝ) < ((M * vy : ℕ) : ℝ) + p := by
      have : M * vx < M * vy + p := by omega
      exact_mod_cast this
    have h6 : ((M * vy : ℕ) : ℝ) < ((M * vx : ℕ) : ℝ) + p := by
      have : M * vy < M * vx + p := by omega
      exact_mod_cast this
    push_cast at h5 h6
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    have hA : |((vx : ℝ) - vy)| * M < p := by
      have : |(M : ℝ) * vx - M * vy| < p := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
      rw [← mul_sub, abs_mul, abs_of_pos hMR] at this
      linarith
    rw [← sub_div, abs_div, abs_of_pos hpR, div_lt_div_iff₀ hpR hMR, one_mul]
    exact hA
  · rw [mul_sub, map_sub, ZMod.toAddCircle_apply, ZMod.toAddCircle_apply, AddCircle.coe_sub]

/-- A real number of small absolute value is close to `0` on the circle. -/
theorem small_mem_nhds {W : Set UnitAddCircle} (hW : W ∈ 𝓝 (0 : UnitAddCircle)) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → (t : UnitAddCircle) ∈ W := by
  have hc : Tendsto (fun t : ℝ => (t : UnitAddCircle)) (𝓝 0) (𝓝 0) := by
    have := (AddCircle.continuous_mk' (1 : ℝ)).tendsto 0
    simpa using this
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hc hW)
  exact ⟨δ, hδ, fun t ht => hball (by simpa [Real.dist_eq] using ht)⟩

/-- **Small shifts exist** for every frequency sequence, along `Uf`. -/
theorem exists_small_shift (F : FailSeq) (freq : (n : ℕ) → ℕ → ZMod (F.p n)) :
    ∃ d : (n : ℕ) → ZMod (F.p n), (∀ᶠ n in Uf, d n ≠ 0) ∧
      Tendsto (fun n => gridMap F freq n (d n)) Uf (𝓝 0) := by
  classical
  -- stage `K`: a nonzero shift with the first `K` phases within `1/(K+1)` of `0`
  set C : ℕ → ℕ → Prop := fun K n => ∃ d : ZMod (F.p n), d ≠ 0 ∧ ∀ j < K, ∃ t : ℝ,
    |t| < 1 / ((K : ℝ) + 1) ∧ @ZMod.toAddCircle (F.p n) ⟨(F.fact n).out.ne_zero⟩ (freq n j * d) =
      (t : UnitAddCircle) with hC
  have hCev : ∀ K, ∀ᶠ n in Uf, C K n := by
    intro K
    have hlarge := (StrictMono.tendsto_Uf F.mono).eventually (eventually_gt_atTop ((K + 1) ^ K))
    filter_upwards [hlarge] with n hn
    have := F.fact n
    obtain ⟨d, hd, hdj⟩ := pigeon_shift (freq n) K (K + 1) (Nat.succ_pos K) hn
    refine ⟨d, hd, fun j hj => ?_⟩
    obtain ⟨t, ht, he⟩ := hdj j hj
    exact ⟨t, by exact_mod_cast ht, he⟩
  obtain ⟨κ, hκ, hκC⟩ := exists_diag C hCev
  let d : (n : ℕ) → ZMod (F.p n) := fun n => if h : C (κ n) n then h.choose else 0
  have hd : ∀ᶠ n in Uf, ∃ h : C (κ n) n, d n = h.choose := by
    filter_upwards [hκC] with n hn
    exact ⟨hn _ le_rfl, by simp only [d]; rw [dif_pos (hn _ le_rfl)]⟩
  refine ⟨d, ?_, ?_⟩
  · filter_upwards [hd] with n hn
    obtain ⟨h, he⟩ := hn
    rw [he]; exact h.choose_spec.1
  · rw [tendsto_pi_nhds]
    intro j
    rw [Filter.tendsto_def]
    intro W hW
    obtain ⟨δ, hδ, hδW⟩ := small_mem_nhds hW
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
    filter_upwards [hd, hκ (max K (j + 1))] with n hn hκn
    obtain ⟨h, he⟩ := hn
    obtain ⟨t, ht, hte⟩ := h.choose_spec.2 j (by omega)
    show (gridMap F freq n (d n)) j ∈ W
    have e : (gridMap F freq n (d n)) j = (t : UnitAddCircle) := by
      rw [he, ← hte]; rfl
    rw [e]
    apply hδW
    have h1 : 1 / ((κ n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right ((le_max_left K (j + 1)).trans hκn) 1)
    linarith

end BridgePlan


/-!
# Block `Limit`: the limit measure (3.0, MISSING G6)

The grid probability measures (`gridMeasure`) have a `Uf`-limit `μ` in the compact space
`ProbabilityMeasure Amb` (Prokhorov). By construction the grid averages of every continuous function
converge to its `μ`-integral (field `equidist`). `μ` is carried by the limit group
(`limMeasure_compl`, portmanteau for open sets plus Lindelöf) and invariant under it
(`limMeasure_invariant`: approximate `g ∈ G` by grid points `φ_n(z_n)`, use that the grid measures are
invariant under `φ_n(z_n)` and uniform continuity on the compact group). No Weyl criterion or
Stone–Weierstrass is needed (G6 is avoided).
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal

namespace BridgePlan

section Grid

variable {p : ℕ} [Fact p.Prime]

/-- The uniform probability on the grid, pushed to `Amb`, as a measure. -/
noncomputable def gridMeas (φ : ZMod p →+ Amb) : Measure Amb :=
  Measure.sum fun x : ZMod p => (p : ℝ≥0∞)⁻¹ • Measure.dirac (φ x)

instance (φ : ZMod p →+ Amb) : IsProbabilityMeasure (gridMeas φ) := by
  constructor
  have hp : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [gridMeas, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel hp (ENNReal.natCast_ne_top p)

/-- The uniform probability on the grid, pushed to `Amb`. -/
noncomputable def gridMeasure (φ : ZMod p →+ Amb) : ProbabilityMeasure Amb :=
  ⟨gridMeas φ, inferInstance⟩

theorem integral_gridMeasure (φ : ZMod p →+ Amb) (f : C(Amb, ℝ)) :
    ∫ v, f v ∂(gridMeasure φ : Measure Amb) = gridAvg φ Finset.univ f := by
  have hint : Integrable (fun v => f v) (gridMeas φ) :=
    (BoundedContinuousFunction.mkOfCompact f).integrable _
  show ∫ v, f v ∂(gridMeas φ) = _
  rw [gridMeas, integral_sum_measure hint, tsum_fintype]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, gridAvg, Finset.mul_sum]

/-- Grid averages are invariant under grid translations. -/
theorem gridAvg_translate (φ : ZMod p →+ Amb) (f : C(Amb, ℝ)) (z : ZMod p) :
    (p : ℝ)⁻¹ * ∑ x : ZMod p, f (φ x + φ z) = gridAvg φ Finset.univ f := by
  unfold gridAvg
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight z) _ _ (fun x => by simp [map_add])

end Grid

/-- Uniform continuity on the compact group `Amb`. -/
theorem unif_shift (f : C(Amb, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 (0 : Amb), ∀ v h, h ∈ W → |f (v + h) - f v| < ε := by
  have hu := CompactSpace.uniformContinuous_of_continuous f.continuous
  have hmem := hu (Metric.dist_mem_uniformity hε)
  rw [uniformity_eq_comap_nhds_zero Amb, Filter.mem_map, Filter.mem_comap] at hmem
  obtain ⟨W, hW, hsub⟩ := hmem
  refine ⟨W, hW, fun v h hh => ?_⟩
  have := hsub (show (v, v + h) ∈ (fun q : Amb × Amb => q.2 - q.1) ⁻¹' W by simpa using hh)
  simp only [mem_preimage, mem_ofPred_eq] at this
  rw [Real.dist_eq, abs_sub_comm] at this
  exact this

/-- A point of a limit set is a limit of points of the sets, along `Uf`. -/
theorem exists_seq_of_mem_limSet {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    {S : ℕ → Set T} {v : T} (hv : v ∈ limSet S) :
    ∃ s : ℕ → T, (∀ᶠ n in Uf, s n ∈ S n) ∧ Tendsto s Uf (𝓝 v) := by
  classical
  obtain ⟨u, hu⟩ := (𝓝 v).exists_antitone_basis
  obtain ⟨κ, hκ, hκP⟩ := exists_diag (fun k n => (u k ∩ S n).Nonempty)
    (fun k => hv (u k) (hu.1.mem_of_mem trivial))
  let s : ℕ → T := fun n => if h : (u (κ n) ∩ S n).Nonempty then h.choose else v
  have hs : ∀ᶠ n in Uf, s n ∈ u (κ n) ∩ S n := by
    filter_upwards [hκP] with n hn
    have h := hn (κ n) le_rfl
    simp only [s, dif_pos h]
    exact h.choose_spec
  refine ⟨s, hs.mono fun n hn => hn.2, ?_⟩
  rw [hu.1.tendsto_right_iff]
  intro K _
  filter_upwards [hs, hκ K] with n hn hKn
  exact hu.antitone hKn hn.1

/-- A grid measure gives no mass to a set missing the grid. -/
theorem gridMeas_eq_zero {p : ℕ} [Fact p.Prime] (φ : ZMod p →+ Amb) {t : Set Amb}
    (ht : MeasurableSet t) (h : ∀ x, φ x ∉ t) : gridMeas φ t = 0 := by
  rw [gridMeas, Measure.sum_apply _ ht, tsum_fintype]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp [Measure.dirac_apply' _ ht, h x]

/-- **The limit measure (3.0, G6 avoided).** -/
theorem exists_limMeasure (F : FailSeq) (freq : (n : ℕ) → ℕ → ZMod (F.p n)) :
    ∃ μ : ProbabilityMeasure Amb,
      (∀ f : C(Amb, ℝ), Tendsto (fun n => letI := F.fact n; gridAvg (gridMap F freq n)
        Finset.univ f) Uf (𝓝 (∫ x, f x ∂(μ : Measure Amb)))) ∧
      (μ : Measure Amb) (limSubgroup (gridMap F freq) : Set Amb)ᶜ = 0 ∧
      ∀ g ∈ limSubgroup (gridMap F freq), (μ : Measure Amb).map (fun x => x + g) = μ := by
  classical
  set ν : ℕ → ProbabilityMeasure Amb := fun n => @gridMeasure (F.p n) (F.fact n) (gridMap F freq n)
  obtain ⟨μ, hμ⟩ := exists_tendsto_Uf ν
  have heq : ∀ f : C(Amb, ℝ), Tendsto (fun n => letI := F.fact n; gridAvg (gridMap F freq n)
      Finset.univ f) Uf (𝓝 (∫ x, f x ∂(μ : Measure Amb))) := by
    intro f
    have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ
      (BoundedContinuousFunction.mkOfCompact f)
    simp only [BoundedContinuousFunction.mkOfCompact_apply] at this
    refine this.congr fun n => ?_
    have := F.fact n
    exact integral_gridMeasure _ f
  set G := (limSubgroup (gridMap F freq) : Set Amb) with hG
  have hGc : IsClosed G := isClosed_limSet _
  refine ⟨μ, heq, ?_, ?_⟩
  · -- carried by `G`
    have hloc : ∀ v ∈ Gᶜ, ∃ t, IsClosed t ∧ t ⊆ Gᶜ ∧ v ∈ interior t := by
      intro v hv
      obtain ⟨t, ht, htc, hts⟩ := exists_mem_nhds_isClosed_subset (hGc.isOpen_compl.mem_nhds hv)
      exact ⟨t, htc, hts, mem_interior_iff_mem_nhds.2 ht⟩
    choose! t htc hts hvt using hloc
    have hnull : ∀ v ∈ Gᶜ, (μ : Measure Amb) (interior (t v)) = 0 := by
      intro v hv
      have hsub := eventually_subset_of_limSet (fun n => Set.range (gridMap F freq n))
        (htc v hv).isOpen_compl (fun x hx hxt => hts v hv hxt hx)
      have hzero : ∀ᶠ n in Uf, (ν n : Measure Amb) (interior (t v)) = 0 := by
        filter_upwards [hsub] with n hn
        have := F.fact n
        have h0 : gridMeas (gridMap F freq n) (t v) = 0 :=
          gridMeas_eq_zero _ (htc v hv).measurableSet fun x hx => hn ⟨x, rfl⟩ hx
        exact measure_mono_null interior_subset h0
      have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ
        (isOpen_interior (s := t v))
      rw [Filter.liminf_congr hzero, Filter.liminf_const] at hle
      exact le_antisymm hle zero_le
    obtain ⟨T, hTsub, hTc, hTeq⟩ := TopologicalSpace.isOpen_biUnion_countable Gᶜ
      (fun v => interior (t v)) (fun v _ => isOpen_interior)
    have hcover : Gᶜ ⊆ ⋃ v ∈ T, interior (t v) := by
      rw [hTeq]
      intro v hv
      exact mem_biUnion hv (hvt v hv)
    refine measure_mono_null hcover ((measure_biUnion_null_iff hTc).2 fun v hv => hnull v (hTsub hv))
  · -- invariance
    intro g hg
    obtain ⟨s, hsS, hs⟩ := exists_seq_of_mem_limSet (S := fun n => Set.range (gridMap F freq n)) hg
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (measurable_add_const g).aemeasurable
      f.continuous.aestronglyMeasurable]
    set f₀ : C(Amb, ℝ) := f.toContinuousMap
    set f₁ : C(Amb, ℝ) := ⟨fun v => f (v + g), f.continuous.comp (continuous_id.add continuous_const)⟩
    have hA := heq f₁
    have hB := heq f₀
    have hdiff : ∀ ε > 0, |∫ x, f₁ x ∂(μ : Measure Amb) - ∫ x, f₀ x ∂(μ : Measure Amb)| ≤ ε := by
      intro ε hε
      obtain ⟨W, hW, hWf⟩ := unif_shift f₀ hε
      have hsg : Tendsto (fun n => s n - g) Uf (𝓝 0) := by
        simpa using hs.sub_const g
      have hev : ∀ᶠ n in Uf, |(letI := F.fact n; gridAvg (gridMap F freq n) Finset.univ f₁) -
          (letI := F.fact n; gridAvg (gridMap F freq n) Finset.univ f₀)| ≤ ε := by
        filter_upwards [hsS, hsg hW] with n hn hnW
        have := F.fact n
        obtain ⟨z, hz⟩ := hn
        rw [← gridAvg_translate _ f₀ z]
        unfold gridAvg
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
        have hp : (0 : ℝ) < F.p n := by exact_mod_cast (F.fact n).out.pos
        have hsum : |∑ x : ZMod (F.p n), (f₁ (gridMap F freq n x) -
            f₀ (gridMap F freq n x + gridMap F freq n z))| ≤ (F.p n : ℝ) * ε := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have : ∀ x : ZMod (F.p n), |f₁ (gridMap F freq n x) -
              f₀ (gridMap F freq n x + gridMap F freq n z)| ≤ ε := by
            intro x
            have h := hWf (gridMap F freq n x + g) (s n - g) hnW
            rw [abs_sub_comm]
            have e : gridMap F freq n x + g + (s n - g) = gridMap F freq n x + gridMap F freq n z := by
              rw [hz]; abel
            rw [e] at h
            exact h.le
          refine (Finset.sum_le_sum fun x _ => this x).trans ?_
          simp [ZMod.card]
        rw [inv_mul_le_iff₀ hp]
        exact hsum
      exact le_of_tendsto ((hA.sub hB).abs) hev
    have h0 : ∫ x, f₁ x ∂(μ : Measure Amb) = ∫ x, f₀ x ∂(μ : Measure Amb) := by
      have : |∫ x, f₁ x ∂(μ : Measure Amb) - ∫ x, f₀ x ∂(μ : Measure Amb)| = 0 :=
        le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hdiff ε hε) (abs_nonneg _)
      exact sub_eq_zero.1 (abs_eq_zero.1 this)
    exact h0

end BridgePlan
