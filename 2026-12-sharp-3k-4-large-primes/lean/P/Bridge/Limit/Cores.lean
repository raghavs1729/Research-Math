import P.Bridge.Limit.Indicator

/-!
# Block `Limit`: cores, densities and traces (3.3; LARGEPRIMES l.374–402)

`exists_limitCores'` follows from the hypotheses of
`small_shift_exits'`. For each side the restricted grid measures and those of the complement have
`Uf`-limits `m`, `m'` in the compact set of finite measures of mass `≤ 1`; `m + m' = μ`, so `m ≤ μ`.
The uniform exit lemma (`exits_uniform_all`) and the pair inequality give, for every `ε`, a
kernel with `(m(Amb) − ε) κ ≤ ∬ k dm dm`; `indicator_of_pairs` then gives `m = μ|_D`. Traces are the
`Uf`-limit sets of the sides.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal

namespace BridgePlan

open LowDensity

theorem exists_tendsto_Uf_mem {T : Type*} [TopologicalSpace T] {K : Set T} (hK : IsCompact K)
    (x : ℕ → T) (hx : ∀ n, x n ∈ K) : ∃ y ∈ K, Tendsto x Uf (𝓝 y) := by
  obtain ⟨y, hy, hle⟩ := hK.ultrafilter_le_nhds ((hyperfilter ℕ).map x)
    (by rw [Filter.le_principal_iff]; exact Filter.mem_map.2 (Eventually.of_forall hx))
  exact ⟨y, hy, hle⟩

/-- The `Uf`-limit of the restricted grid measures of a sequence of subsets. -/
theorem exists_side_limit (F : FailSeq) (L : LimitGroup F) (S : (n : ℕ) → Finset (ZMod (F.p n))) :
    ∃ m : Measure Amb, IsFiniteMeasure m ∧ m univ ≤ 1 ∧ ∀ f : C(Amb, ℝ),
      Tendsto (fun n => gridAvg (L.φ n) (S n) f) Uf (𝓝 (∫ v, f v ∂m)) := by
  set FM : ℕ → FiniteMeasure Amb := fun n =>
    letI := F.fact n; ⟨sideMeas (L.φ n) (S n), inferInstance⟩
  have hK := isCompact_setOfPred_finiteMeasure_le_of_compactSpace Amb 1
  obtain ⟨y, hy, hlim⟩ := exists_tendsto_Uf_mem hK FM fun n => by
    have := F.fact n
    show (FM n).mass ≤ 1
    have h := sideMeas_univ_le (L.φ n) (S n)
    have : ((FM n).mass : ℝ≥0∞) ≤ 1 := by rw [FiniteMeasure.ennreal_mass]; exact h
    exact_mod_cast this
  refine ⟨y, inferInstance, ?_, fun f => ?_⟩
  · have : (y.mass : ℝ≥0∞) ≤ 1 := by exact_mod_cast hy
    rwa [FiniteMeasure.ennreal_mass] at this
  · have := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
      (BoundedContinuousFunction.mkOfCompact f)
    simp only [BoundedContinuousFunction.mkOfCompact_apply] at this
    refine this.congr fun n => ?_
    have := F.fact n
    exact integral_sideMeas (L.φ n) (S n) f

theorem gridAvg_add_compl {p : ℕ} [Fact p.Prime] (φ : ZMod p →+ Amb) (S : Finset (ZMod p))
    (f : C(Amb, ℝ)) : gridAvg φ S f + gridAvg φ (Finset.univ \ S) f = gridAvg φ Finset.univ f := by
  unfold gridAvg
  rw [← mul_add, add_comm, Finset.sum_sdiff (Finset.subset_univ S)]

theorem gridAvg_one {p : ℕ} [Fact p.Prime] (φ : ZMod p →+ Amb) (S : Finset (ZMod p)) :
    gridAvg φ S (1 : C(Amb, ℝ)) = (S.card : ℝ) / p := by
  unfold gridAvg; simp [div_eq_inv_mul]

/-- **3.3**: the statement of `exists_limitCores`. -/
theorem exists_limitCores' (hR : RemovalHyp) (hB : BalanceCoversHyp) (hRE : RunExchangeHyp)
    (hLD : LowDensityHyp) (F : FailSeq) (hHT : ¬ HalfTurn F) (L : LimitGroup F)
    (hL : ∀ ε > 0, ∃ J : ℕ, ∀ᶠ n in Uf, ∀ k : ZMod (F.p n), k ≠ 0 →
      (∃ i, ε * F.p n ≤ ‖∑ x ∈ F.X i n, @chi (F.p n) (F.fact n) k x‖) → ∃ j < J, L.freq n j = k) :
    Nonempty (LimitCores F L) := by
  classical
  set μ' : Measure Amb := (L.μ : Measure Amb)
  -- the uniform exit lemma
  have hunif := exits_uniform_all F L (fun i d hd => small_shift_exits' hR hB hRE hLD F hHT L hL d hd i)
  have hD : ∀ i : Fin 3, ∃ D : Set Amb, MeasurableSet D ∧ ∀ f : C(Amb, ℝ),
      Tendsto (fun n => gridAvg (L.φ n) (F.X i n) f) Uf (𝓝 (∫ x in D, f x ∂μ')) := by
    intro i
    obtain ⟨m, hmf, hm1, hm⟩ := exists_side_limit F L (F.X i)
    obtain ⟨m', hmf', hm1', hm'⟩ := exists_side_limit F L (fun n => letI := F.fact n; Finset.univ \ F.X i n)
    have hsum : m + m' = μ' := by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
      set g : C(Amb, ℝ) := f.toContinuousMap
      have i1 : Integrable (fun v => f v) m := (BoundedContinuousFunction.integrable _ f)
      have i2 : Integrable (fun v => f v) m' := (BoundedContinuousFunction.integrable _ f)
      rw [integral_add_measure i1 i2]
      refine tendsto_nhds_unique ((hm g).add (hm' g)) ?_
      refine (L.equidist g).congr fun n => ?_
      have := F.fact n
      exact (gridAvg_add_compl (L.φ n) (F.X i n) g).symm
    have hle : m ≤ μ' := hsum ▸ Measure.le_add_right le_rfl
    obtain ⟨D, hDm, hDeq⟩ := indicator_of_pairs L m hle (fun ε hε => by
      obtain ⟨V, hV, hVev⟩ := hunif ε hε
      obtain ⟨k, hk01, hk0, hksym, hkV⟩ := exists_kernel hV
      have hκ : 0 < ∫ v, k v ∂μ' := by
        have hki : Integrable (fun v => k v) μ' :=
          (BoundedContinuousFunction.mkOfCompact k).integrable _
        rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun v => (hk01 v).1) hki]
        refine L.measure_pos (IsOpen.mem_nhds ?_ ?_)
        · exact isOpen_ne_fun k.continuous continuous_const
        · show k 0 ≠ 0; rw [hk0]; exact one_ne_zero
      refine ⟨k, hk01, hksym, hκ, ?_⟩
      -- grid inequality, then limits
      have hgrid : ∀ᶠ n in Uf, (gridAvg (L.φ n) (F.X i n) 1 - ε) *
            (letI := F.fact n; gridAvg (L.φ n) Finset.univ k) ≤
          ∫ w, (∫ v, k (v - w) ∂(@sideMeas _ (F.fact n) (L.φ n) (F.X i n)))
            ∂(@sideMeas _ (F.fact n) (L.φ n) (F.X i n)) := by
        filter_upwards [hVev] with n hn
        have := F.fact n
        have hp : (0 : ℝ) < F.p n := by exact_mod_cast (F.fact n).out.pos
        rw [double_integral_sideMeas, gridAvg_one]
        have h := pair_sum_ge (L.φ n) (F.X i n) k (fun v => (hk01 v).1) V hkV (hn i)
        unfold gridAvg
        have e : ((F.X i n).card / (F.p n : ℝ) - ε) * ((F.p n : ℝ)⁻¹ * ∑ x : ZMod (F.p n), k (L.φ n x)) =
            ((F.p n : ℝ)⁻¹) ^ 2 * (((F.X i n).card - ε * F.p n) * ∑ y : ZMod (F.p n), k (L.φ n y)) := by
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left h (by positivity)
      have hlhs := ((hm 1).sub_const ε).mul (L.equidist k)
      have hrhs := tendsto_double_integral
        (fun n => @sideMeas _ (F.fact n) (L.φ n) (F.X i n))
        (fun n => @sideMeas_univ_le _ (F.fact n) _ _) m hm1
        (fun f => by simpa only [integral_sideMeas] using hm f) k
      have h1 : ∫ v, (1 : C(Amb, ℝ)) v ∂m = (m univ).toReal := by
        simp [measureReal_def]
      rw [h1] at hlhs
      exact le_of_tendsto_of_tendsto hlhs hrhs hgrid)
    exact ⟨D, hDm, fun f => by rw [← hDeq]; exact hm f⟩
  choose D hDm hDw using hD
  exact ⟨{ D := D
           measD := hDm
           weak := hDw
           K := fun i => limSet (fun n => ((F.X i n : Set (ZMod (F.p n)))).image (L.φ n))
           traceIn := fun i U hU hKU => eventually_subset_of_limSet _ hU hKU
           traceDense := fun i U hU hUK => limSet_dense _ hU hUK
           compactK := fun i => (isClosed_limSet _).isCompact }⟩

end BridgePlan


/-!
# Block `Limit`: assembling `GoodLimit` (3.4–3.8 interface)

Pieces of `GoodLimit` beyond 3.0–3.3: the limit `α` of `(r+3)/p` and its range (`α ≤ 1/4` from
`4r + 9 ≤ p`, `α ≥ 4/63` from lowdensity's `trio_T63`) and `coreSubTrace` (`core_subset_trace`).
The assembly is in `Assemble.lean`.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace BridgePlan

open LowDensity

/-- lowdensity `trio_T63`, restated (with its threshold `p0T63` existentially quantified): an
admissible trio with `63 (r+3) ≤ 4p` at a large prime is solved. The same `Prop` (same body) as
`BridgePlan.T63Hyp` of the Extremal block (`Extremal/Hyps.lean`); named `Limit.T63Hyp` so that the two
blocks can be imported together. -/
def Limit.T63Hyp : Prop :=
  ∃ P0 : ℕ, ∀ (p : ℕ) [Fact p.Prime], P0 ≤ p → ∀ A B C : Finset (ZMod p),
    Admissible A B C → 63 * (trioR A B C + 3) ≤ 4 * (p : ℤ) → Solved (trioR A B C) A B C

/-- The core of a side lies in its trace (l.410: `X_i ⊆ K_i`). -/
theorem core_subset_trace (F : FailSeq) (L : LimitGroup F) (Cr : LimitCores F L) (i : Fin 3) :
    Cr.core i ⊆ Cr.K i := by
  intro x hx
  by_contra hxK
  -- an open neighbourhood of `x` that the sides eventually miss
  have hK : IsClosed (Cr.K i) := (Cr.compactK i).isClosed
  obtain ⟨g, hg0, hg1, hgI⟩ := exists_continuous_zero_one_of_isClosed hK isClosed_singleton
    (disjoint_singleton_right.2 hxK)
  have hmiss := Cr.traceIn i {v | g v < 1 / 2} (isOpen_lt g.continuous continuous_const)
    (fun v hv => by simp [hg0 hv])
  set h : C(Amb, ℝ) := ⟨fun v => max (g v - 1 / 2) 0, by fun_prop⟩
  have hpos : 0 < ∫ v in Cr.D i, h v ∂(L.μ : Measure Amb) := by
    have hhi : Integrable (fun v => h v) ((L.μ : Measure Amb).restrict (Cr.D i)) :=
      (BoundedContinuousFunction.mkOfCompact h).integrable _
    have hnn : (0 : Amb → ℝ) ≤ᵐ[(L.μ : Measure Amb).restrict (Cr.D i)] fun v => h v :=
      Eventually.of_forall fun v => le_max_right (g v - 1 / 2) 0
    rw [integral_pos_iff_support_of_nonneg_ae hnn hhi]
    refine (Measure.mem_support_iff_forall x).1 hx _ (IsOpen.mem_nhds ?_ ?_)
    · exact isOpen_ne_fun h.continuous continuous_const
    · show max (g x - 1 / 2) 0 ≠ 0
      rw [hg1 (mem_singleton x)]; norm_num
  have hzero : ∀ᶠ n in Uf, gridAvg (L.φ n) (F.X i n) h = 0 := by
    filter_upwards [hmiss] with n hn
    unfold gridAvg
    rw [Finset.sum_eq_zero fun y hy => ?_, mul_zero]
    have := hn ⟨y, Finset.mem_coe.2 hy, rfl⟩
    simp only [mem_setOf_eq] at this
    show max (g (L.φ n y) - 1 / 2) 0 = 0
    exact max_eq_right (by linarith)
  have := tendsto_nhds_unique tendsto_const_nhds ((Cr.weak i h).congr' hzero)
  linarith

/-- The ratio `α = lim_Uf (r+3)/p` exists and lies in `[4/63, 1/4]`. -/
theorem exists_alpha (hT : Limit.T63Hyp) (F : FailSeq) :
    ∃ α : ℝ, Tendsto (fun n => ((F.r n : ℝ) + 3) / F.p n) Uf (𝓝 α) ∧ 4 / 63 ≤ α ∧ α ≤ 1 / 4 := by
  have hp := F.p_pos
  have hb : ∀ n, ((F.r n : ℝ) + 3) / F.p n ∈ Icc (-2 : ℝ) 1 := by
    intro n
    have := F.fact n
    have hRA : ((F.r n : ℝ) + 3) ≤ (F.A n).card := by exact_mod_cast F.R_le_A n
    have hc : ∀ X : Finset (ZMod (F.p n)), (X.card : ℝ) ≤ F.p n := fun X => lim_card_le X
    have he := F.p_eq n
    constructor
    · rw [le_div_iff₀ (hp n)]
      have := hc (F.A n); have := hc (F.B n); have := hc (F.C n)
      linarith
    · rw [div_le_one (hp n)]; linarith [hc (F.A n)]
  obtain ⟨α, -, hα⟩ := exists_tendsto_Uf_mem isCompact_Icc _ hb
  refine ⟨α, hα, ?_, ?_⟩
  · obtain ⟨P0, hP0⟩ := hT
    refine ge_of_tendsto hα ?_
    filter_upwards [(StrictMono.tendsto_Uf F.mono).eventually (eventually_ge_atTop P0)] with n hn
    have := F.fact n
    have h1 : 4 * (F.p n : ℤ) < 63 * (trioR (F.A n) (F.B n) (F.C n) + 3) := by
      by_contra hc
      exact (F.extremal n).bad.2 (hP0 (F.p n) hn _ _ _ (F.extremal n).bad.1 (not_lt.1 hc))
    have h2 : 4 * (F.p n : ℝ) < 63 * ((F.r n : ℝ) + 3) := by exact_mod_cast h1
    rw [le_div_iff₀ (hp n)]; linarith
  · have h3 : Tendsto (fun n => ((F.r n : ℝ) + 3) / F.p n - 3 / (4 * F.p n)) Uf (𝓝 (α - 0)) :=
      hα.sub (tendsto_const_nhds.div_atTop (F.tendsto_p.const_mul_atTop (by norm_num)))
    rw [sub_zero] at h3
    refine le_of_tendsto' h3 fun n => ?_
    have := F.fact n
    have h4 := four_r_le (F.extremal n).bad.1
    have h5 : 4 * (F.r n : ℝ) + 9 ≤ F.p n := by exact_mod_cast h4
    have hp4 : (0 : ℝ) < 4 * F.p n := by have := hp n; positivity
    rw [div_sub_div _ _ (hp n).ne' hp4.ne', div_le_iff₀ (mul_pos (hp n) hp4)]
    nlinarith [hp n]

end BridgePlan
