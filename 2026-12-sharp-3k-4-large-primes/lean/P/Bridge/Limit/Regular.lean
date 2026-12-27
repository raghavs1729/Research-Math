import P.Bridge.Limit.Triple
/-!
# Block `Limit`: some core has no defect (Lemma oneu, l.411–423)

If every `u_i = μ(X_i ∖ D_i)` were positive, enlarging each side by finitely many small grid translates
(`cover`: they fill `X_i` up to `ε`; `thin_supp`: they add at most `ε` outside `X_i`) gives gains
`≥ (u/2) p` on all three sides with `trip/p² → Θ(W₀,W₁,W₂) ≤ Θ(X₀,X₁,X₂) + 3ε = 3ε`
(`Θ(X₀,X₁,X₂) = 0` by `theta_supp` from `Θ(D₀,D₁,D₂) = 0`). A diagonal in `ε → 0` contradicts 3.1.
Instead of the source's thickenings `N_ρ(X_i)` with null boundary we use unions of translates, whose
counts converge by `IndLim` (no continuity sets needed).
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace BridgePlan

open LowDensity

variable {F : FailSeq} {L : LimitGroup F}

/-- Unions of small translates add little outside the support. -/
theorem thin_supp (L : LimitGroup F) {ι : Type*} {E : Set Amb} (hE : MeasurableSet E) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ V ∈ 𝓝 (0 : Amb), ∀ (P : Finset ι) (g : ι → Amb), (∀ i ∈ P, g i ∈ L.G ∧ g i ∈ V) →
      (L.μ : Measure Amb).real ((⋃ i ∈ P, {v | v - g i ∈ E}) \ Supp L E) ≤ ε := by
  set μ' : Measure Amb := (L.μ : Measure Amb)
  set Y := Supp L E
  have hY : IsClosed Y := isClosed_Supp L E
  obtain ⟨O, hYO, hO, hOμ⟩ := Y.exists_isOpen_lt_add (measure_ne_top μ' Y)
    (ε := ENNReal.ofReal ε) (by simpa using hε)
  obtain ⟨V, hV, hVO⟩ := compact_open_separated_add_right hY.isCompact hO hYO
  refine ⟨V, hV, fun P g hg => ?_⟩
  have hsub : (⋃ i ∈ P, {v | v - g i ∈ E}) \ Y ⊆ (O \ Y) ∪ ⋃ i ∈ P, {v | v - g i ∈ E \ Y} := by
    rintro v ⟨hv, hvY⟩
    simp only [mem_iUnion, exists_prop] at hv
    obtain ⟨i, hi, hvi⟩ := hv
    by_cases h1 : v - g i ∈ Y
    · exact Or.inl ⟨hVO ⟨v - g i, h1, g i, (hg i hi).2, by simp⟩, hvY⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨i, hi, hvi, h1⟩)
  have hnull : μ' (⋃ i ∈ P, {v | v - g i ∈ E \ Y}) = 0 := by
    refine (measure_biUnion_null_iff P.countable_toSet).2 fun i hi => ?_
    rw [measure_preimage_sub L (hg i hi).1 (hE.diff hY.measurableSet)]
    exact measure_diff_Supp L E
  have hOY : μ' (O \ Y) ≤ ENNReal.ofReal ε := by
    rw [measure_sdiff hYO hY.nullMeasurableSet (measure_ne_top _ _)]
    exact tsub_le_iff_left.2 hOμ.le
  refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
  calc μ' _ ≤ μ' (O \ Y) + μ' (⋃ i ∈ P, {v | v - g i ∈ E \ Y}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ε := by rw [hnull, add_zero]; exact hOY

/-- `Θ(D₀,D₁,D₂) = 0` and then `Θ(X₀,X₁,X₂) = 0` for the cores. -/
theorem theta_cores_zero (Cr : LimitCores F L) :
    theta L (Supp L (Cr.D 0)) (Supp L (Cr.D 1)) (Supp L (Cr.D 2)) = 0 := by
  have m := Cr.measD
  have ms : ∀ i, MeasurableSet (Supp L (Cr.D i)) := fun i => (isClosed_Supp L _).measurableSet
  have h0 : theta L (Cr.D 0) (Cr.D 1) (Cr.D 2) = 0 := by
    refine tendsto_nhds_unique (tendsto_trip (Cr.indLim 0) (Cr.indLim 1) (Cr.indLim 2))
      (tendsto_const_nhds.congr fun n => ?_)
    have := F.fact n
    have h := trip_zero_of_avoids (F.extremal n).bad.1.2.2.2.1
    simp only [FailSeq.X, side]
    rw [h]; simp
  have h1 := theta_supp (m 0) (m 1) (m 2) h0
  rw [theta_swap (ms 0) (m 1) (m 2)] at h1
  have h2 := theta_supp (m 1) (ms 0) (m 2) h1
  rw [theta_perm13 (ms 1) (ms 0) (m 2)] at h2
  have h3 := theta_supp (m 2) (ms 0) (ms 1) h2
  rw [theta_perm13 (ms 2) (ms 0) (ms 1), theta_swap (ms 1) (ms 0) (ms 2)] at h3
  exact h3

/-- One stage: enlargements with gains `≥ (u/2)p` and at most `4εp²` zero triples. -/
theorem oneu_stage (Cr : LimitCores F L) {u : ℝ}
    (hu : ∀ i, u ≤ (L.μ : Measure Amb).real (Supp L (Cr.D i) \ Cr.D i)) {ε : ℝ} (hε : 0 < ε)
    (hεu : ε ≤ u / 4) :
    ∃ Y : Fin 3 → (n : ℕ) → Finset (ZMod (F.p n)), (∀ i n, F.X i n ⊆ Y i n) ∧ ∀ᶠ n in Uf,
      (∀ i, u / 2 * F.p n ≤ ((Y i n).card : ℝ) - (F.X i n).card) ∧
      (@trip _ (F.fact n) (Y 0 n) (Y 1 n) (Y 2 n) 0 : ℝ) ≤ 4 * ε * (F.p n : ℝ) ^ 2 := by
  classical
  set μ' : Measure Amb := (L.μ : Measure Amb)
  set S : Fin 3 → Set Amb := fun i => Supp L (Cr.D i)
  have ms : ∀ i, MeasurableSet (S i) := fun i => (isClosed_Supp L _).measurableSet
  have m := Cr.measD
  -- neighbourhoods and covers
  have hV : ∀ i : Fin 3, ∃ V ∈ 𝓝 (0 : Amb), ∀ (P : Finset Amb), (∀ g ∈ P, g ∈ L.G ∧ g ∈ V) →
      μ'.real ((⋃ g ∈ P, {v | v - g ∈ Cr.D i}) \ S i) ≤ ε := fun i => by
    obtain ⟨V, hV, h⟩ := thin_supp (ι := Amb) L (m i) hε
    exact ⟨V, hV, fun P hP => h P (fun g => g) hP⟩
  choose V hV hVt using hV
  set V' := V 0 ∩ V 1 ∩ V 2
  have hV' : V' ∈ 𝓝 (0 : Amb) := inter_mem (inter_mem (hV 0) (hV 1)) (hV 2)
  have hP : ∀ i : Fin 3, ∃ P : Finset Amb, (∀ g ∈ P, g ∈ L.G ∧ g ∈ V') ∧
      μ'.real (S i \ ⋃ g ∈ P, {v | v - g ∈ Cr.D i}) ≤ ε := fun i => cover L (m i) hV' hε
  choose P hPG hPc using hP
  have hVi : ∀ i, ∀ g ∈ P i, g ∈ L.G ∧ g ∈ V i := fun i g hg => by
    refine ⟨(hPG i g hg).1, ?_⟩
    have := (hPG i g hg).2
    fin_cases i
    · exact this.1.1
    · exact this.1.2
    · exact this.2
  -- grid shifts
  have hz : ∀ g : Amb, ∃ z : (n : ℕ) → ZMod (F.p n), g ∈ L.G →
      Tendsto (fun n => L.φ n (z n)) Uf (𝓝 g) := by
    intro g
    by_cases hg : g ∈ L.G
    · obtain ⟨z, hz⟩ := L.q_exists_grid_seq hg; exact ⟨z, fun _ => hz⟩
    · exact ⟨fun _ => 0, fun h => absurd h hg⟩
  choose z hz using hz
  set W : Fin 3 → Set Amb := fun i => Cr.D i ∪ ⋃ g ∈ P i, {v | v - g ∈ Cr.D i}
  set Y : Fin 3 → (n : ℕ) → Finset (ZMod (F.p n)) := fun i n =>
    F.X i n ∪ (P i).biUnion fun g => (F.X i n).image fun x => x + z g n
  have hY : ∀ i, IndLim L (Y i) (W i) := fun i =>
    (Cr.indLim i).union ((Cr.indLim i).biUnion_shift (P i) z (fun g => g)
      fun g hg => hz g (hPG i g hg).1)
  have mW : ∀ i, MeasurableSet (W i) := fun i => (hY i).meas
  -- masses
  have hmass : ∀ i, μ'.real (Cr.D i) + u - ε ≤ μ'.real (W i) := by
    intro i
    have h1 : μ'.real (Cr.D i ∪ S i) = μ'.real (Cr.D i) + μ'.real (S i \ Cr.D i) := by
      rw [← measureReal_union disjoint_sdiff_right ((ms i).diff (m i)), Set.union_sdiff_self]
    have h2 : μ'.real (Cr.D i ∪ S i) ≤ μ'.real (W i) + ε := by
      refine (measureReal_mono (s₂ := W i ∪ (S i \ ⋃ g ∈ P i, {v | v - g ∈ Cr.D i}))
        fun v hv => ?_).trans ((measureReal_union_le _ _).trans (by linarith [hPc i]))
      rcases hv with hv | hv
      · exact Or.inl (Or.inl hv)
      · by_cases h : v ∈ ⋃ g ∈ P i, {v | v - g ∈ Cr.D i}
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨hv, h⟩
    linarith [hu i]
  have hout : ∀ i, μ'.real (W i \ S i) ≤ ε := by
    intro i
    have h1 := hVt i (P i) (hVi i)
    calc μ'.real (W i \ S i) ≤ μ'.real ((Cr.D i \ S i) ∪ ((⋃ g ∈ P i, {v | v - g ∈ Cr.D i}) \ S i)) :=
          measureReal_mono fun v hv => by
            rcases hv.1 with h | h
            · exact Or.inl ⟨h, hv.2⟩
            · exact Or.inr ⟨h, hv.2⟩
      _ ≤ μ'.real (Cr.D i \ S i) + μ'.real ((⋃ g ∈ P i, {v | v - g ∈ Cr.D i}) \ S i) :=
          measureReal_union_le _ _
      _ ≤ ε := by
          rw [measureReal_def, show μ' (Cr.D i \ S i) = 0 from measure_diff_Supp L (Cr.D i)]
          simpa using h1
  -- the limit of the triple counts
  have hθ : theta L (W 0) (W 1) (W 2) ≤ 3 * ε := by
    have z0 := theta_cores_zero Cr
    have a1 := theta_le_add (L := L) (mW 0) (ms 0) (mW 1) (mW 2)
    rw [theta_swap (ms 0) (mW 1) (mW 2)] at a1
    have a2 := theta_le_add (L := L) (mW 1) (ms 1) (ms 0) (mW 2)
    rw [theta_perm13 (ms 1) (ms 0) (mW 2)] at a2
    have a3 := theta_le_add (L := L) (mW 2) (ms 2) (ms 0) (ms 1)
    rw [theta_perm13 (ms 2) (ms 0) (ms 1), theta_swap (ms 1) (ms 0) (ms 2)] at a3
    have := hout 0; have := hout 1; have := hout 2
    simp only [S] at z0 a1 a2 a3 this ⊢
    linarith
  have htrip := (tendsto_order.1 (tendsto_trip (hY 0) (hY 1) (hY 2))).2 (4 * ε) (by linarith)
  have hgain : ∀ i, ∀ᶠ n in Uf, u / 2 * F.p n ≤ ((Y i n).card : ℝ) - (F.X i n).card := by
    intro i
    have h := ((hY i).card.sub (Cr.indLim i).card)
    have h2 := (tendsto_order.1 h).1 (u / 2) (by linarith [hmass i])
    filter_upwards [h2] with n hn
    have hp := F.p_pos n
    rw [← sub_div, lt_div_iff₀ hp] at hn
    linarith
  refine ⟨Y, fun i n => Finset.subset_union_left, ?_⟩
  filter_upwards [hgain 0, hgain 1, hgain 2, htrip] with n h0 h1 h2 ht
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · have hp := F.p_pos n
    rw [div_lt_iff₀ (by positivity)] at ht
    exact ht.le

/-- **Some core has no defect.** -/
theorem exists_noDefect (hR : RemovalHyp) (hB : BalanceCoversHyp) (hHT : ¬ HalfTurn F)
    (Cr : LimitCores F L) : ∃ i, (L.μ : Measure Amb) (Supp L (Cr.D i) \ Cr.D i) = 0 := by
  classical
  by_contra hne
  push Not at hne
  set μ' : Measure Amb := (L.μ : Measure Amb)
  have hpos : ∀ i, 0 < μ'.real (Supp L (Cr.D i) \ Cr.D i) := fun i =>
    ENNReal.toReal_pos (hne i) (measure_ne_top _ _)
  set u := min (μ'.real (Supp L (Cr.D 0) \ Cr.D 0))
    (min (μ'.real (Supp L (Cr.D 1) \ Cr.D 1)) (μ'.real (Supp L (Cr.D 2) \ Cr.D 2)))
  have hu0 : 0 < u := lt_min (hpos 0) (lt_min (hpos 1) (hpos 2))
  have hu : ∀ i, u ≤ μ'.real (Supp L (Cr.D i) \ Cr.D i) := fun i => by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  set ε : ℕ → ℝ := fun k => u / (4 * ((k : ℝ) + 1))
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hεu : ∀ k, ε k ≤ u / 4 := fun k => by
    simp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  choose Y hYsub hYev using fun k => oneu_stage Cr hu (hε k) (hεu k)
  obtain ⟨κ, hκ, hκP⟩ := exists_diag (fun k n => (∀ i, u / 2 * F.p n ≤
      ((Y k i n).card : ℝ) - (F.X i n).card) ∧
      (@trip _ (F.fact n) (Y k 0 n) (Y k 1 n) (Y k 2 n) 0 : ℝ) ≤ 4 * ε k * (F.p n : ℝ) ^ 2) hYev
  refine no_simultaneous_gain' hR hB F hHT (u / 2) (by linarith) (fun n => Y (κ n) 0 n)
    (fun n => Y (κ n) 1 n) (fun n => Y (κ n) 2 n)
    (fun n => ⟨hYsub _ 0 n, hYsub _ 1 n, hYsub _ 2 n⟩) ?_ ?_
  · filter_upwards [hκP] with n hn
    obtain ⟨hg, -⟩ := hn (κ n) le_rfl
    exact ⟨hg 0, hg 1, hg 2⟩
  · intro η hη
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show 0 < η / u by positivity)
    filter_upwards [hκP, hκ K] with n hn hKn
    have := F.fact n
    obtain ⟨-, ht⟩ := hn (κ n) le_rfl
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    refine ht.trans ?_
    have hp := F.p_pos n
    have h1 : 4 * ε (κ n) ≤ η := by
      simp only [ε]
      have h2 : 1 / ((κ n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hKn 1)
      rw [lt_div_iff₀ hu0] at hK
      have e : 4 * (u / (4 * ((κ n : ℝ) + 1))) = u * (1 / ((κ n : ℝ) + 1)) := by field_simp
      rw [e]
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)

end BridgePlan


/-!
# Block `Limit`: all defects vanish; regularity of the cores (3.5–3.7, l.424–473)

* `transfer_uv`, `transfer_vu`: FIRSTEXIT (1), (2) (`spill_compl_le`, `spill_le`) through
  `noDefect_transfer`: no defect of `D_i` ⇒ no defect of `D_jᶜ`; no defect of `D_iᶜ` ⇒ none of `D_j`.
* `all_noDefect`: with `exists_noDefect` (Lemma oneu), every `D_i` and `D_iᶜ` has no defect.
* `regular_of_noDefect`: the four regularity fields of `GoodLimit` for one side.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace BridgePlan

open LowDensity

variable {F : FailSeq} {L : LimitGroup F}

/-- Every side has limit mass at least `1/230`. -/
theorem mass_pos (hLD : LowDensityHyp) (Cr : LimitCores F L) (i : Fin 3) :
    (1 : ℝ) / 230 ≤ (L.μ : Measure Amb).real (Cr.D i) := by
  have hp := F.p_pos
  refine ge_of_tendsto ((Cr.indLim i).card) (Eventually.of_forall fun n => ?_)
  have := F.fact n
  have hR := F.R_le_X n i
  have hlow : (F.p n : ℤ) < 230 * (F.r n + 3) := by
    by_contra hc
    exact (F.extremal n).bad.2 (hLD _ _ _ _ (F.extremal n).bad.1 (not_lt.1 hc))
  have h1 : (F.p n : ℝ) < 230 * ((F.X i n).card : ℝ) := by
    have : (F.p n : ℤ) < 230 * ((F.X i n).card : ℤ) := by linarith
    exact_mod_cast this
  rw [div_le_div_iff₀ (by norm_num) (hp n)]; linarith

/-- Avoidance for every ordering of the three sides. -/
theorem FailSeq.avoid3' (F : FailSeq) (n : ℕ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : @Avoids _ (F.fact n) (F.X i n) (F.X j n) (F.X k n) := by
  have := F.fact n
  have av := (F.extremal n).bad.1.2.2.2.1
  intro x hx b hb c hc h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk hik <;>
    simp only [FailSeq.X, side] at hx hb hc
  all_goals first
    | exact av x hx b hb c hc h
    | exact av x hx c hc b hb (by linear_combination h)
    | exact av b hb x hx c hc (by linear_combination h)
    | exact av b hb c hc x hx (by linear_combination h)
    | exact av c hc x hx b hb (by linear_combination h)
    | exact av c hc b hb x hx (by linear_combination h)

theorem exists_other (a c : Fin 3) : ∃ b : Fin 3, b ≠ a ∧ b ≠ c := by
  revert a c; decide

theorem exists_third (i j : Fin 3) (h : i ≠ j) : ∃ k : Fin 3, j ≠ k ∧ i ≠ k := by
  revert i j; decide

theorem exch_sides (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211 p) (n : ℕ) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    @Exch _ (F.fact n) (F.X i n) (F.X j n) (F.X k n) :=
  @exch_of_extremal _ (F.fact n) (@hP (F.p n) (F.fact n)) _ _ _ (@extremal_perm _ (F.fact n) _ _ _ (F.extremal n) _ _ _
    hij hjk hik)

/-- FIRSTEXIT (1) in the limit: `u_i = 0 ⇒ v_j = 0`. -/
theorem transfer_uv (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211 p) (hLD : LowDensityHyp)
    (Cr : LimitCores F L) {i j : Fin 3} (hij : i ≠ j)
    (h : (L.μ : Measure Amb) (Supp L (Cr.D i) \ Cr.D i) = 0) :
    (L.μ : Measure Amb) (Supp L (Cr.D j)ᶜ \ (Cr.D j)ᶜ) = 0 := by
  obtain ⟨k, hjk, hik⟩ := exists_third i j hij
  refine noDefect_transfer (Cr.indLim i) (Cr.indLim j).compl
    (lt_of_lt_of_le (by norm_num) (mass_pos hLD Cr i)) (Cr.indLim i).card (fun n P z hs => ?_) h
  have := F.fact n
  exact spill_compl_le (F.avoid3' n hij hjk hik) (exch_sides hP n hij hjk hik) P z hs

/-- FIRSTEXIT (2) in the limit: `v_i = 0 ⇒ u_j = 0`. -/
theorem transfer_vu (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211 p) (hLD : LowDensityHyp)
    (Cr : LimitCores F L) {i j : Fin 3} (hij : i ≠ j)
    (h : (L.μ : Measure Amb) (Supp L (Cr.D i)ᶜ \ (Cr.D i)ᶜ) = 0) :
    (L.μ : Measure Amb) (Supp L (Cr.D j) \ Cr.D j) = 0 := by
  obtain ⟨k, hjk, hik⟩ := exists_third i j hij
  refine noDefect_transfer (Cr.indLim i).compl (Cr.indLim j)
    (lt_of_lt_of_le (by norm_num) (mass_pos hLD Cr i)) (Cr.indLim i).card (fun n P z hs => ?_) h
  have := F.fact n
  exact spill_le (F.avoid3' n hij hjk hik) (exch_sides hP n hij hjk hik) P z hs

/-- **All defects vanish** (Lemma uv). -/
theorem all_noDefect (hR : RemovalHyp) (hB : BalanceCoversHyp) (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211 p)
    (hLD : LowDensityHyp) (hHT : ¬ HalfTurn F) (Cr : LimitCores F L) (i : Fin 3) :
    (L.μ : Measure Amb) (Supp L (Cr.D i) \ Cr.D i) = 0 ∧
    (L.μ : Measure Amb) (Supp L (Cr.D i)ᶜ \ (Cr.D i)ᶜ) = 0 := by
  obtain ⟨a, ha⟩ := exists_noDefect hR hB hHT Cr
  have hu : ∀ c, (L.μ : Measure Amb) (Supp L (Cr.D c) \ Cr.D c) = 0 := by
    intro c
    obtain ⟨b, hb1, hb2⟩ := exists_other a c
    exact transfer_vu hP hLD Cr hb2 (transfer_uv hP hLD Cr (Ne.symm hb1) ha)
  refine ⟨hu i, ?_⟩
  obtain ⟨c, hc, -⟩ := exists_other i i
  exact transfer_uv hP hLD Cr hc (hu c)

/-! ### From vanishing defects to regularity -/

/-- Open sets meeting `G` have positive measure. -/
theorem measure_open_pos {U : Set Amb} (hU : IsOpen U) {x : Amb} (hxG : x ∈ L.G) (hxU : x ∈ U) :
    0 < (L.μ : Measure Amb) U := by
  set A := (fun v => x + v) ⁻¹' U
  have hA : IsOpen A := hU.preimage (continuous_const.add continuous_id)
  have h0 : A ∈ 𝓝 (0 : Amb) := hA.mem_nhds (by simpa [A] using hxU)
  have := L.q_measure_pos h0
  rwa [← L.q_measure_vadd hxG hA.measurableSet,
    Set.image_preimage_eq _ (fun y => ⟨y - x, by simp⟩)] at this

theorem openCore_eq_compl (Cr : LimitCores F L) (i : Fin 3) :
    Cr.openCore i = (L.G : Set Amb) \ Supp L (Cr.D i)ᶜ := by
  unfold LimitCores.openCore Supp
  congr 2
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · exact measure_mono_null (fun v hv => (hv.2 hv.1.2).elim) measure_empty
  · exact measure_mono_null (fun v hv => show v ∈ (L.G : Set Amb)ᶜ from fun hG => hv.2 ⟨hG, hv.1⟩)
      L.carried

/-- The interior of a core in `G`, when the core has no defects. -/
theorem interior_core (Cr : LimitCores F L) (i : Fin 3)
    (hu : (L.μ : Measure Amb) (Supp L (Cr.D i) \ Cr.D i) = 0) :
    Subtype.val '' interior (rel L.G (Supp L (Cr.D i))) = (L.G : Set Amb) \ Supp L (Cr.D i)ᶜ := by
  have hGc : (L.μ : Measure Amb) (L.G : Set Amb)ᶜ = 0 := L.carried
  have mD := Cr.measD i
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, fun hyT => ?_⟩
    rw [mem_interior_iff_mem_nhds, mem_nhds_subtype] at hy
    obtain ⟨U, hU, hUS⟩ := hy
    obtain ⟨U', hU'U, hU'o, hyU'⟩ := mem_nhds_iff.1 hU
    have hpos := mem_Supp L hyT hU'o hyU'
    have h0 : (L.μ : Measure Amb) (U' ∩ (Cr.D i)ᶜ) = 0 := by
      refine measure_mono_null (t := (Supp L (Cr.D i) \ Cr.D i) ∪ (L.G : Set Amb)ᶜ)
        (fun v hv => ?_) (measure_union_null hu hGc)
      have hv1 : v ∈ U' := hv.1
      have hv2 : v ∉ Cr.D i := hv.2
      by_cases hvG : v ∈ (L.G : Set Amb)
      · have h3 : (⟨v, hvG⟩ : L.G) ∈ Subtype.val ⁻¹' U := hU'U hv1
        have h4 : (⟨v, hvG⟩ : L.G) ∈ rel L.G (Supp L (Cr.D i)) := hUS h3
        exact Or.inl ⟨h4, hv2⟩
      · exact Or.inr hvG
    rw [h0] at hpos; exact lt_irrefl _ hpos
  · rintro ⟨hxG, hxT⟩
    obtain ⟨U, hU, hU0⟩ := (Measure.notMem_support_iff_exists).1 hxT
    have hU0' : (L.μ : Measure Amb) (U ∩ (Cr.D i)ᶜ) = 0 := by
      rwa [Measure.restrict_apply' mD.compl] at hU0
    obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.1 hU
    refine ⟨⟨x, hxG⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds, mem_nhds_subtype]
    refine ⟨U', hU'o.mem_nhds hxU', fun y hy => ?_⟩
    simp only [rel, mem_preimage]
    rw [Supp, Measure.mem_support_iff_forall]
    intro N hN
    obtain ⟨N', hN'N, hN'o, hyN'⟩ := mem_nhds_iff.1 hN
    rw [Measure.restrict_apply' mD]
    have h1 : 0 < (L.μ : Measure Amb) (N' ∩ U') := measure_open_pos (hN'o.inter hU'o) y.2 ⟨hyN', hy⟩
    have h2 : (L.μ : Measure Amb) (N' ∩ U' ∩ (Cr.D i)ᶜ) = 0 :=
      measure_mono_null (t := U ∩ (Cr.D i)ᶜ) (fun v hv => ⟨hU'U hv.1.2, hv.2⟩) hU0'
    have h3 : (L.μ : Measure Amb) (N' ∩ U') ≤ (L.μ : Measure Amb) (N ∩ Cr.D i) := by
      calc (L.μ : Measure Amb) (N' ∩ U')
          ≤ (L.μ : Measure Amb) (N' ∩ U' ∩ Cr.D i ∪ N' ∩ U' ∩ (Cr.D i)ᶜ) := measure_mono fun v hv => by
            by_cases hvD : v ∈ Cr.D i
            · exact Or.inl ⟨hv, hvD⟩
            · exact Or.inr ⟨hv, hvD⟩
        _ ≤ (L.μ : Measure Amb) (N' ∩ U' ∩ Cr.D i) + (L.μ : Measure Amb) (N' ∩ U' ∩ (Cr.D i)ᶜ) :=
            measure_union_le _ _
        _ = (L.μ : Measure Amb) (N' ∩ U' ∩ Cr.D i) := by rw [h2, add_zero]
        _ ≤ (L.μ : Measure Amb) (N ∩ Cr.D i) := measure_mono fun v hv => ⟨hN'N hv.1.1, hv.2⟩
    exact lt_of_lt_of_le h1 h3

/-- **Regularity from vanishing defects.** -/
theorem regular_of_noDefect (Cr : LimitCores F L) (i : Fin 3)
    (hu : (L.μ : Measure Amb) (Supp L (Cr.D i) \ Cr.D i) = 0)
    (hv : (L.μ : Measure Amb) (Supp L (Cr.D i)ᶜ \ (Cr.D i)ᶜ) = 0) :
    IsRegularClosed (rel L.G (Cr.core i)) ∧
    (L.μ : Measure Amb) (Subtype.val '' frontier (rel L.G (Cr.core i))) = 0 ∧
    Cr.D i =ᵐ[(L.μ : Measure Amb)] Cr.core i ∧
    Subtype.val '' interior (rel L.G (Cr.core i)) = Cr.openCore i := by
  have hcore : Cr.core i = Supp L (Cr.D i) := rfl
  have hGc : (L.μ : Measure Amb) (L.G : Set Amb)ᶜ = 0 := L.carried
  have hDT : (L.μ : Measure Amb) (Cr.D i ∩ Supp L (Cr.D i)ᶜ) = 0 :=
    measure_mono_null (t := Supp L (Cr.D i)ᶜ \ (Cr.D i)ᶜ) (fun v hv => ⟨hv.2, fun h => h hv.1⟩) hv
  have hint := interior_core Cr i hu
  have hSc : IsClosed (rel L.G (Supp L (Cr.D i))) :=
    (isClosed_Supp L _).preimage continuous_subtypeVal
  rw [hcore]
  refine ⟨?_, ?_, ae_eq_set.2 ⟨measure_diff_Supp L _, hu⟩, by rw [hint, openCore_eq_compl]⟩
  · refine subset_antisymm (closure_minimal interior_subset hSc) fun y hy => ?_
    rw [mem_closure_iff]
    intro o ho hyo
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 ho
    have h1 := mem_Supp L hy ht hyo
    have h2 : (L.μ : Measure Amb) (t ∩ Cr.D i) ≤ (L.μ : Measure Amb) (t ∩ ((L.G : Set Amb) \
        Supp L (Cr.D i)ᶜ)) := by
      calc (L.μ : Measure Amb) (t ∩ Cr.D i)
          ≤ (L.μ : Measure Amb) (t ∩ ((L.G : Set Amb) \ Supp L (Cr.D i)ᶜ) ∪
              (Cr.D i ∩ Supp L (Cr.D i)ᶜ ∪ (L.G : Set Amb)ᶜ)) := measure_mono fun v hv => by
            by_cases hG : v ∈ (L.G : Set Amb)
            · by_cases hT : v ∈ Supp L (Cr.D i)ᶜ
              · exact Or.inr (Or.inl ⟨hv.2, hT⟩)
              · exact Or.inl ⟨hv.1, hG, hT⟩
            · exact Or.inr (Or.inr hG)
        _ ≤ _ + _ := measure_union_le _ _
        _ = _ := by rw [measure_union_null hDT hGc, add_zero]
    obtain ⟨v, hvt, hvG, hvT⟩ := nonempty_of_measure_ne_zero (lt_of_lt_of_le h1 h2).ne'
    have : v ∈ Subtype.val '' interior (rel L.G (Supp L (Cr.D i))) := by rw [hint]; exact ⟨hvG, hvT⟩
    obtain ⟨w, hw, rfl⟩ := this
    exact ⟨w, hvt, hw⟩
  · refine measure_mono_null (fun v hv => ?_) (measure_union_null (measure_union_null hu hDT) hGc)
    show v ∈ (Supp L (Cr.D i) \ Cr.D i ∪ Cr.D i ∩ Supp L (Cr.D i)ᶜ) ∪ (L.G : Set Amb)ᶜ
    obtain ⟨w, hw, rfl⟩ := hv
    rw [frontier, hSc.closure_eq] at hw
    obtain ⟨hwS, hwi⟩ := hw
    by_cases hT : (w : Amb) ∈ Supp L (Cr.D i)ᶜ
    · by_cases hD : (w : Amb) ∈ Cr.D i
      · exact Or.inl (Or.inr ⟨hD, hT⟩)
      · exact Or.inl (Or.inl ⟨hwS, hD⟩)
    · exfalso
      have : (w : Amb) ∈ Subtype.val '' interior (rel L.G (Supp L (Cr.D i))) := by
        rw [hint]; exact ⟨w.2, hT⟩
      obtain ⟨w', hw', he⟩ := this
      exact hwi (Subtype.ext he ▸ hw')

end BridgePlan
