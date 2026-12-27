import P.Bridge.Limit.Regular
import P.Bridge.Limit.Assemble
/-!
# Block `Limit`: the trace identity `K_i + X_j = G ∖ (−O_k)` (3.8, l.474–486)

* `⊆` (`trace_subset`): from `traceSub'` and the regularity of the cores (`X_j = cl O_j`, `O_k ⊆ X_k`).
* `⊇` (`trace_supset`): if `x ∉ K_i + X_j`, open sets `A ∋ x`, `O ⊇ K_i`, `B ⊇ X_j` with
  `(O + B) ∩ A = ∅` exist (`sep_sum`). Trim side `j` to `X'_j = X_j ∩ φ⁻¹(B)` (losing `ℓ = o(p)`
  points). By saturation and exchange (`trim_count`) all but `2ℓ` points outside `−X_k` lie in
  `X_i + X'_j`, whose image misses `A`. So `1_{(−D_k)ᶜ} μ` gives no mass to a neighbourhood of `x`,
  while `−x ∈ supp 1_{D_kᶜ} μ`. This replaces the source's weak limit `τ` of the sums
  `X_i + X'_j` by a direct count.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace BridgePlan

open LowDensity

variable {F : FailSeq} {L : LimitGroup F}

/-- **Trimming one side** (exchange + saturation): all but `2 |Y ∖ Y'|` points outside `−Z` lie in
`X + Y'`. -/
theorem trim_count {p : ℕ} [Fact p.Prime] {X Y Z Y' : Finset (ZMod p)} (hav : Avoids X Y Z)
    (hsat : ∀ c ∉ Z, ∃ a ∈ X, ∃ b ∈ Y, c + a + b = 0) (hE : Exch Y Z X) (hY' : Y' ⊆ Y)
    (hne : Y'.Nonempty) :
    (Finset.univ \ (Z.image (fun z => -z) ∪ (X + Y'))).card ≤ 2 * (Y \ Y').card := by
  classical
  set Δ := (X + Y) \ (X + Y')
  have hsub : Finset.univ \ (Z.image (fun z => -z) ∪ (X + Y')) ⊆ Δ := by
    intro y hy
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      not_or, not_exists, not_and] at hy
    have hyZ : -y ∉ Z := fun h => hy.1 (-y) h (neg_neg y)
    obtain ⟨a, ha, b, hb, e⟩ := hsat (-y) hyZ
    refine Finset.mem_sdiff.2 ⟨Finset.mem_add.2 ⟨a, ha, b, hb, by linear_combination e⟩, hy.2⟩
  have hdisj : Disjoint Z (Δ.image fun d => -d) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc'
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (Finset.mem_sdiff.1 hd).1
    exact hav a ha b hb _ hc (by ring)
  have key := hE Y' (Z ∪ Δ.image fun d => -d) hY' hne Finset.subset_union_left (by
    intro b hb u hu a ha h0
    rcases Finset.mem_union.1 hu with hu | hu
    · exact hav a ha b (hY' hb) u hu (by linear_combination h0)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hu
      exact (Finset.mem_sdiff.1 hd).2 (Finset.mem_add.2 ⟨a, ha, b, hb, by linear_combination h0⟩))
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ neg_injective] at key
  have h2 := Finset.card_sdiff_of_subset hY'
  have h3 := Finset.card_le_card hY'
  have := Finset.card_le_card hsub
  omega

/-- Separation of a point from a sum of compact sets by open sets. -/
theorem sep_sum {K X : Set Amb} (hK : IsCompact K) (hX : IsCompact X) {x : Amb} (hx : x ∉ K + X) :
    ∃ A O B : Set Amb, IsOpen A ∧ IsOpen O ∧ IsOpen B ∧ x ∈ A ∧ K ⊆ O ∧ X ⊆ B ∧
      ∀ a ∈ O, ∀ b ∈ B, a + b ∉ A := by
  have hS : IsCompact (K + X) := hK.add hX
  obtain ⟨C, hC, hCc, hCS⟩ := exists_mem_nhds_isClosed_subset (hS.isClosed.isOpen_compl.mem_nhds hx)
  obtain ⟨V, hV, hVS⟩ := compact_open_separated_add_right hS hCc.isOpen_compl
    (fun y hy hyC => hCS hyC hy)
  obtain ⟨V', hV'o, hV'0, hV'⟩ := exists_open_nhds_zero_half hV
  refine ⟨interior C, K + V', X + V', isOpen_interior, hV'o.add_left, hV'o.add_left,
    mem_interior_iff_mem_nhds.2 hC, fun k hk => ⟨k, hk, 0, hV'0, add_zero k⟩,
    fun y hy => ⟨y, hy, 0, hV'0, add_zero y⟩, ?_⟩
  rintro _ ⟨k, hk, v, hv, rfl⟩ _ ⟨y, hy, w, hw, rfl⟩ hA
  have : k + v + (y + w) ∈ K + X + V := ⟨k + y, ⟨k, hk, y, hy, rfl⟩, v + w, hV' v hv w hw, add_add_add_comm k y v w⟩
  exact hVS this (interior_subset hA)

theorem openCore_subset_core (Cr : LimitCores F L) (i : Fin 3)
    (h : Subtype.val '' interior (rel L.G (Cr.core i)) = Cr.openCore i) : Cr.openCore i ⊆ Cr.core i := by
  rw [← h]
  rintro _ ⟨y, hy, rfl⟩
  exact (interior_subset hy : y ∈ rel L.G (Cr.core i))

/-- **First half**: `K_i + X_j ⊆ G ∖ (−O_k)`. -/
theorem trace_subset (Cr : LimitCores F L) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hregj : IsRegularClosed (rel L.G (Cr.core j)))
    (hintj : Subtype.val '' interior (rel L.G (Cr.core j)) = Cr.openCore j)
    (hintk : Subtype.val '' interior (rel L.G (Cr.core k)) = Cr.openCore k) :
    Cr.K i + Cr.core j ⊆ (L.G : Set Amb) \ (-(Cr.openCore k)) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have haG := Cr.K_subset_G i ha
  have hbG : b ∈ (L.G : Set Amb) := Supp_subset_G L (Cr.D j) hb
  refine ⟨L.G.add_mem haG hbG, fun hz => ?_⟩
  rw [Set.mem_neg, openCore_eq_compl] at hz
  set T := Supp L (Cr.D k)ᶜ
  set U := Tᶜ
  have hU : IsOpen U := (isClosed_Supp L _).isOpen_compl
  -- `b` is in the closure of `O_j`
  have hbcl : b ∈ closure (Cr.openCore j) := by
    have h1 : (⟨b, hbG⟩ : L.G) ∈ closure (interior (rel L.G (Cr.core j))) := by
      rw [hregj]; exact hb
    have h2 := image_closure_subset_closure_image continuous_subtypeVal ⟨_, h1, rfl⟩
    rwa [hintj] at h2
  set V := {b' : Amb | -(a + b') ∈ U}
  have hV : IsOpen V := hU.preimage ((continuous_const.add continuous_id).neg)
  obtain ⟨b', hb'V, hb'O⟩ := (mem_closure_iff.1 hbcl) V hV hz.2
  have hb'G : b' ∈ (L.G : Set Amb) := hb'O.1
  have hmem : -(a + b') ∈ Cr.openCore k := by
    rw [openCore_eq_compl]; exact ⟨L.G.neg_mem (L.G.add_mem haG hb'G), hb'V⟩
  have := traceSub' Cr i j k hij hjk hik ⟨a, ha, b', hb'O, rfl⟩
  exact this.2 (by rw [Set.mem_neg]; exact openCore_subset_core Cr k hintk hmem)

/-- **Second half**: `G ∖ (−O_k) ⊆ K_i + X_j`. -/
theorem trace_supset (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211 p) (hLD : LowDensityHyp)
    (Cr : LimitCores F L) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (L.G : Set Amb) \ (-(Cr.openCore k)) ⊆ Cr.K i + Cr.core j := by
  classical
  intro x hx
  by_contra hxK
  set μ' : Measure Amb := (L.μ : Measure Amb)
  obtain ⟨A, O, B, hA, hO, hB, hxA, hKO, hXB, hsep⟩ :=
    sep_sum (Cr.compactK i) (isClosed_Supp L (Cr.D j)).isCompact hxK
  -- the trimming function
  obtain ⟨h, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed (isClosed_Supp L (Cr.D j))
    hB.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 hXB)
  have hlim_h : ∫ v in Cr.D j, h v ∂μ' = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hn : μ' (Cr.D j \ Supp L (Cr.D j)) = 0 := measure_diff_Supp L _
    rw [Filter.EventuallyEq, ae_restrict_iff' (Cr.measD j)]
    refine (measure_eq_zero_iff_ae_notMem.1 hn).mono fun v hv hvD => ?_
    exact h0 (by by_contra hc; exact hv ⟨hvD, hc⟩)
  have hℓ := (Cr.weak j h)
  rw [hlim_h] at hℓ
  -- the test function at `x`
  obtain ⟨f, f0, f1, f01⟩ := exists_continuous_zero_one_of_isClosed hA.isClosed_compl isClosed_singleton
    (Set.disjoint_singleton_right.2 (fun h => h hxA))
  -- weak limit of the complement of `−X_k`
  have hnegk : IndLim L (fun n => (F.X k n).image fun z => -z) (-(Cr.D k)) :=
    ⟨(Cr.measD k).neg, q_weak_neg L (F.X k) (Cr.measD k) (Cr.weak k)⟩
  have hw := hnegk.compl.weak f
  -- positivity of the limit
  have hpos : 0 < ∫ v in (-(Cr.D k))ᶜ, f v ∂μ' := by
    have hxG : x ∈ (L.G : Set Amb) := hx.1
    have hxT : -x ∈ Supp L (Cr.D k)ᶜ := by
      by_contra hc
      exact hx.2 (by rw [Set.mem_neg, openCore_eq_compl]; exact ⟨L.G.neg_mem hxG, hc⟩)
    set U' := {v : Amb | 1 / 2 < f v}
    have hU' : IsOpen U' := isOpen_lt continuous_const f.continuous
    have hxU' : x ∈ U' := by show 1 / 2 < f x; rw [f1 (mem_singleton x)]; norm_num
    have hneg : IsOpen (-U') := hU'.neg
    have h1 := mem_Supp L hxT hneg (by simpa using hxU')
    have hm : MeasurableSet (U' ∩ (-(Cr.D k))ᶜ) := hU'.measurableSet.inter (Cr.measD k).neg.compl
    have h2 : μ' (U' ∩ (-(Cr.D k))ᶜ) = μ' (-U' ∩ (Cr.D k)ᶜ) := by
      have e : -U' ∩ (Cr.D k)ᶜ = (fun v => -v) ⁻¹' (U' ∩ (-(Cr.D k))ᶜ) := by
        ext v; simp
      rw [e, ← Measure.map_apply measurable_neg hm, L.q_map_neg]
    have h3 : 0 < μ'.real (U' ∩ (-(Cr.D k))ᶜ) := ENNReal.toReal_pos (by rw [h2]; exact h1.ne')
      (measure_ne_top _ _)
    have h4 : (1 / 2) * μ'.real (U' ∩ (-(Cr.D k))ᶜ) ≤ ∫ v in (-(Cr.D k))ᶜ, f v ∂μ' := by
      rw [← integral_indicator (Cr.measD k).neg.compl, ← integral_indicator_one hm, ← integral_const_mul]
      refine integral_mono (((integrable_const (1 : ℝ)).indicator hm).const_mul _)
        ((integrable_cont (L := L) f).indicator (Cr.measD k).neg.compl) fun v => ?_
      by_cases hv : v ∈ U' ∩ (-(Cr.D k))ᶜ
      · rw [indicator_of_mem hv, indicator_of_mem hv.2]
        have : 1 / 2 < f v := hv.1
        simp only [Pi.one_apply, mul_one]; linarith
      · rw [indicator_of_notMem hv, mul_zero]
        by_cases hv2 : v ∈ (-(Cr.D k))ᶜ
        · rw [indicator_of_mem hv2]; exact (f01 v).1
        · rw [indicator_of_notMem hv2]
    nlinarith
  -- eventual bounds on the grid
  have hsize := ((Cr.indLim j).card)
  have hmass := mass_pos hLD Cr j
  have ev1 := (tendsto_order.1 hsize).1 (1 / 460) (by linarith)
  have ev2 := (tendsto_order.1 hℓ).2 (1 / 460) (by norm_num)
  have ev3 := Cr.traceIn i O hO hKO
  have hbound : ∀ᶠ n in Uf, gridAvg (L.φ n) (letI := F.fact n;
      Finset.univ \ (F.X k n).image fun z => -z) f ≤ 2 * gridAvg (L.φ n) (F.X j n) h := by
    filter_upwards [ev1, ev2, ev3] with n hn1 hn2 hn3
    have := F.fact n
    have hp := F.p_pos n
    set Xj' := (F.X j n).filter fun b => L.φ n b ∈ B
    have hlost : (((F.X j n) \ Xj').card : ℝ) ≤ ∑ b ∈ F.X j n, h (L.φ n b) := by
      have e : (F.X j n) \ Xj' = (F.X j n).filter fun b => L.φ n b ∉ B := by
        ext b; simp only [Xj', Finset.mem_sdiff, Finset.mem_filter]; tauto
      rw [e, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : L.φ n b ∈ B
      · simp [hb, (h01 _).1]
      · have := h1 (show L.φ n b ∈ Bᶜ from hb); simp [hb, this]
    have hne : Xj'.Nonempty := by
      rw [← Finset.card_pos]
      have h2 : (F.X j n).card = ((F.X j n) \ Xj').card + Xj'.card :=
        (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).symm
      have h3 : (((F.X j n) \ Xj').card : ℝ) < (F.X j n).card := by
        unfold gridAvg at hn2
        rw [lt_div_iff₀ hp] at hn1
        rw [inv_mul_lt_iff₀ hp] at hn2
        linarith
      by_contra hc
      push Not at hc
      have : Xj'.card = 0 := by omega
      rw [this, add_zero] at h2
      rw [h2] at h3
      exact lt_irrefl _ h3
    have hsat : ∀ c ∉ F.X k n, ∃ a ∈ F.X i n, ∃ b ∈ F.X j n, c + a + b = 0 :=
      lim_saturated (extremal_perm (F.extremal n) (Ne.symm hik) hij (Ne.symm hjk))
    have htc := trim_count (F.avoid3' n hij hjk hik) hsat (exch_sides hP n hjk (Ne.symm hik) (Ne.symm hij))
      (Finset.filter_subset _ _) hne
    -- the grid sum
    unfold gridAvg
    rw [← mul_assoc, mul_comm 2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hp).le
    calc ∑ y ∈ Finset.univ \ (F.X k n).image (fun z => -z), f (L.φ n y)
        ≤ ∑ y ∈ Finset.univ \ ((F.X k n).image (fun z => -z) ∪ (F.X i n + Xj')), (1 : ℝ) := by
          rw [← Finset.sum_sdiff (s₁ := Finset.univ \ ((F.X k n).image (fun z => -z) ∪
            (F.X i n + Xj'))) (s₂ := Finset.univ \ (F.X k n).image (fun z => -z)) (by
              intro y hy; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
                not_or] at hy ⊢; exact hy.1)]
          have hz : ∑ y ∈ (Finset.univ \ (F.X k n).image (fun z => -z)) \
              (Finset.univ \ ((F.X k n).image (fun z => -z) ∪ (F.X i n + Xj'))), f (L.φ n y) = 0 := by
            refine Finset.sum_eq_zero fun y hy => ?_
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or,
              not_and, not_not] at hy
            obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (hy.2 hy.1)
            refine f0 fun hA' => hsep _ (hn3 ⟨a, ha, rfl⟩) _ (Finset.mem_filter.1 hb).2 ?_
            rw [← map_add]; exact hA'
          rw [hz, zero_add]
          exact Finset.sum_le_sum fun y _ => (f01 _).2
      _ = (Finset.univ \ ((F.X k n).image (fun z => -z) ∪ (F.X i n + Xj'))).card := by simp
      _ ≤ 2 * ((F.X j n) \ Xj').card := by exact_mod_cast htc
      _ ≤ 2 * ∑ b ∈ F.X j n, h (L.φ n b) := by linarith
  have hle := le_of_tendsto_of_tendsto hw (hℓ.const_mul 2) hbound
  rw [mul_zero] at hle
  linarith

/-- **3.8, the trace identity.** -/
theorem traceEq' (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211 p) (hLD : LowDensityHyp)
    (Cr : LimitCores F L) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hregj : IsRegularClosed (rel L.G (Cr.core j)))
    (hintj : Subtype.val '' interior (rel L.G (Cr.core j)) = Cr.openCore j)
    (hintk : Subtype.val '' interior (rel L.G (Cr.core k)) = Cr.openCore k) :
    Cr.K i + Cr.core j = (L.G : Set Amb) \ (-(Cr.openCore k)) :=
  subset_antisymm (trace_subset Cr hij hjk hik hregj hintj hintk)
    (trace_supset hP hLD Cr hij hjk hik)

end BridgePlan


/-!
# Block `Limit`: `GoodLimit` without `Regularity38` (§3 output)

`regularity38`: the named hypothesis `Regularity38` of `Assemble.lean` holds for **every** limit data
(any limit group with cores), from `Prop211`, `LowDensityHyp`, `RemovalHyp`, `BalanceCoversHyp` and
the exclusion of half turns. `goodLimit_exists_ld` is the statement of `BridgePlan.goodLimit_existsStatement`
with only the lowdensity theorems as named hypotheses (`RunExchangeHyp` is no longer assumed: it is
derived from `Prop211`, `runExchange_of_prop211`).
-/

open Filter Topology MeasureTheory Set

namespace BridgePlan

open LowDensity

/-- **3.5–3.8 for any limit data.** -/
theorem regularity38 (hR : RemovalHyp) (hB : BalanceCoversHyp)
    (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211 p) (hLD : LowDensityHyp) {F : FailSeq}
    (hHT : ¬ HalfTurn F) (L : LimitGroup F) (Cr : LimitCores F L) : Regularity38 F L Cr := by
  have hreg := fun i => regular_of_noDefect Cr i (all_noDefect hR hB hP hLD hHT Cr i).1
    (all_noDefect hR hB hP hLD hHT Cr i).2
  exact ⟨fun i => (hreg i).1, fun i => (hreg i).2.1, fun i => (hreg i).2.2.1, fun i => (hreg i).2.2.2,
    fun i j k hij hjk hik => traceEq' hP hLD Cr i j k hij hjk hik (hreg j).1 (hreg j).2.2.2
      (hreg k).2.2.2⟩

/-- **§3 output**: the statement of `goodLimit_exists`, from the lowdensity theorems only. -/
theorem goodLimit_exists_ld (hR : RemovalHyp) (hB : BalanceCoversHyp)
    (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211 p) (hLD : LowDensityHyp) (hSS : SmallSidesHyp)
    (hT : Limit.T63Hyp) (F : FailSeq) (hHT : ∀ F' : FailSeq, ¬ HalfTurn F') :
    Nonempty (GoodLimit F) :=
  goodLimit_exists' hR hB (runExchange_of_prop211 hP) hLD hSS hT F hHT
    (fun Cr => regularity38 hR hB hP hLD (hHT F) _ Cr)

end BridgePlan

#print axioms BridgePlan.goodLimit_exists_ld
#print axioms BridgePlan.regularity38
#print axioms BridgePlan.runExchange_of_prop211
