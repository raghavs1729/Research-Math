import P.Bridge.Windows.ThreeTight8

/-!
# Compact groups: invariant slices are cosets of an index-two subgroup (w5 Step 7)

In a compact additive group `K` (with a left-invariant probability `m`):
`neg_mem_closure_nsmul`: `-s` is a limit of positive multiples of `s`; `shift_back`: a closed set with
`F + s ⊆ F` has `F - s ⊆ F`; `stab F`: the closed stabilizer subgroup; `coset_of_half`: if `m F = 1/2`
and `m (stab F) ≥ 1/2`, then `F` is one coset of `stab F` and `stab F` has index two.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

namespace CptGrp

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]

/-- **`-s` is a limit of positive multiples of `s`.** -/
theorem neg_mem_closure_nsmul (s : K) : -s ∈ closure {x | ∃ k : ℕ, 1 ≤ k ∧ x = k • s} := by
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_mapClusterPt (f := (atTop : Filter ℕ))
    (u := fun k : ℕ => k • s) (by simp)
  rw [mem_closure_iff_nhds]
  intro W hW
  -- a neighbourhood `V` of `z` with `b - a - s ∈ W` for `a, b ∈ V`
  have hc : Continuous fun p : K × K => p.2 - p.1 - s :=
    (continuous_snd.sub continuous_fst).sub continuous_const
  have hzz : (fun p : K × K => p.2 - p.1 - s) (z, z) = -s := by simp
  have hpre : (fun p : K × K => p.2 - p.1 - s) ⁻¹' W ∈ 𝓝 z ×ˢ 𝓝 z := by
    rw [← nhds_prod_eq]; exact hc.continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨V, hV, hVV⟩ := mem_prod_self_iff.1 hpre
  have hfr := (mapClusterPt_iff_frequently.1 hz) V hV
  rw [frequently_atTop] at hfr
  obtain ⟨k₁, -, hk₁⟩ := hfr 0
  obtain ⟨k₂, hk₂, hk₂V⟩ := hfr (k₁ + 2)
  have hmem := hVV (mk_mem_prod hk₁ hk₂V)
  refine ⟨(k₂ - k₁ - 1) • s, ?_, k₂ - k₁ - 1, by omega, rfl⟩
  have e : k₂ = k₁ + (k₂ - k₁ - 1) + 1 := by omega
  have : (k₂ - k₁ - 1) • s = k₂ • s - k₁ • s - s := by
    conv_rhs => rw [e]
    rw [add_nsmul, add_nsmul, one_nsmul]; abel
  rw [this]; exact hmem

/-- **Invariance in one direction forces invariance in both.** -/
theorem shift_back {F : Set K} (hF : IsClosed F) {s : K} (hs : ∀ f ∈ F, f + s ∈ F) :
    ∀ f ∈ F, f - s ∈ F := by
  intro f hf
  have hk : ∀ k : ℕ, f + k • s ∈ F := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ k ih => rw [succ_nsmul, ← add_assoc]; exact hs _ ih
  have hcl : IsClosed {x | f + x ∈ F} := hF.preimage (continuous_const.add continuous_id)
  have hsub : {x | ∃ k : ℕ, 1 ≤ k ∧ x = k • s} ⊆ {x | f + x ∈ F} := by
    rintro _ ⟨k, -, rfl⟩; exact hk k
  have := closure_minimal hsub hcl (neg_mem_closure_nsmul s)
  simpa [sub_eq_add_neg] using this

/-- The stabilizer of a set. -/
def stab (F : Set K) : AddSubgroup K where
  carrier := {γ | ∀ f ∈ F, f + γ ∈ F ∧ f - γ ∈ F}
  zero_mem' := fun f hf => by simp [hf]
  add_mem' := fun {a b} ha hb f hf => by
    refine ⟨?_, ?_⟩
    · rw [← add_assoc]; exact (hb _ (ha f hf).1).1
    · rw [sub_add_eq_sub_sub]; exact (hb _ (ha f hf).2).2
  neg_mem' := fun {a} ha f hf => by
    refine ⟨?_, ?_⟩
    · rw [← sub_eq_add_neg]; exact (ha f hf).2
    · rw [sub_neg_eq_add]; exact (ha f hf).1

lemma mem_stab {F : Set K} {γ : K} : γ ∈ stab F ↔ ∀ f ∈ F, f + γ ∈ F ∧ f - γ ∈ F := Iff.rfl

lemma isClosed_stab {F : Set K} (hF : IsClosed F) : IsClosed (stab F : Set K) := by
  have : (stab F : Set K) = ⋂ f ∈ F, ({γ | f + γ ∈ F} ∩ {γ | f - γ ∈ F}) := by
    ext γ; simp [mem_stab]
  rw [this]
  exact isClosed_biInter fun f _ =>
    (hF.preimage (continuous_const.add continuous_id)).inter
      (hF.preimage (continuous_const.sub continuous_id))

lemma mem_stab_of_forward {F : Set K} (hF : IsClosed F) {s : K} (hs : ∀ f ∈ F, f + s ∈ F) :
    s ∈ stab F := fun f hf => ⟨hs f hf, shift_back hF hs f hf⟩

variable [MeasurableSpace K] [BorelSpace K] (m : Measure K) [m.IsAddLeftInvariant] [IsFiniteMeasure m]

lemma measure_coset (x : K) (S : Set K) : m {h | h - x ∈ S} = m S := by
  have : {h | h - x ∈ S} = (fun h => -x + h) ⁻¹' S := by ext h; simp [sub_eq_neg_add]
  rw [this, MeasureTheory.measure_preimage_add]

lemma measure_coset' (x : K) (Γ : AddSubgroup K) : m {h | h - x ∈ Γ} = m (Γ : Set K) :=
  measure_coset m x (Γ : Set K)

/-- **A slice of mass `1/2` with a large stabilizer is one coset of an index-two subgroup.** -/
theorem coset_of_half (hm1 : m univ = 1) {F : Set K} (hF : IsClosed F)
    (hmF : m F = ENNReal.ofReal (1 / 2)) (hst : ENNReal.ofReal (1 / 2) ≤ m (stab F)) :
    ∃ h₀ ∈ F, (∀ h, h ∈ F ↔ h - h₀ ∈ stab F) ∧ (stab F).index = 2 := by
  set Γ := stab F
  have hΓc := isClosed_stab hF
  have hhalf : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hhalf0 : ENNReal.ofReal (1 / 2) ≠ 0 := by simp
  -- `F` is nonempty
  have hne : F.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, measure_empty] at hmF
    exact hhalf0 hmF.symm
  obtain ⟨h₀, hh₀⟩ := hne
  have hcos_sub : ∀ x ∈ F, {h | h - x ∈ Γ} ⊆ F := fun x hx h hh => by
    have := (hh x hx).1; simpa using this
  have hmeasΓ : MeasurableSet (Γ : Set K) := hΓc.measurableSet
  have hcm : ∀ x : K, MeasurableSet {h | h - x ∈ Γ} := fun x =>
    hmeasΓ.preimage (continuous_id.sub continuous_const).measurable
  -- disjoint cosets
  have hdisj : ∀ x y : K, x - y ∉ Γ → Disjoint {h | h - x ∈ Γ} {h | h - y ∈ Γ} := by
    intro x y hxy
    rw [Set.disjoint_left]
    intro h hx hy
    apply hxy
    have := Γ.sub_mem hy hx
    rwa [show h - y - (h - x) = x - y by abel] at this
  refine ⟨h₀, hh₀, fun h => ⟨fun hh => ?_, fun hh => ?_⟩, ?_⟩
  · by_contra hn
    have hd := hdisj h h₀ hn
    have hsub : {x | x - h ∈ Γ} ∪ {x | x - h₀ ∈ Γ} ⊆ F := union_subset (hcos_sub h hh) (hcos_sub h₀ hh₀)
    have := measure_mono (μ := m) hsub
    rw [measure_union hd (hcm h₀), measure_coset', measure_coset', hmF] at this
    have h2 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤ m Γ + m Γ := add_le_add hst hst
    rw [hhalf] at h2
    have := h2.trans this
    have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) := this
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
    norm_num at this
  · exact hcos_sub h₀ hh₀ hh
  · -- index two
    have hΓF : m Γ ≤ ENNReal.ofReal (1 / 2) := by
      rw [← hmF, ← measure_coset' m h₀ Γ]; exact measure_mono (hcos_sub h₀ hh₀)
    have hΓ : m Γ = ENNReal.ofReal (1 / 2) := le_antisymm hΓF hst
    rw [AddSubgroup.index_eq_two_iff_exists_notMem_and]
    have hnt : ∃ a, a ∉ Γ := by
      by_contra h; push_neg at h
      have : (Γ : Set K) = univ := eq_univ_of_forall h
      rw [this, hm1] at hΓ
      have : (1 : ℝ) ≤ 1 / 2 := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num), ENNReal.ofReal_one, hΓ]
      norm_num at this
    obtain ⟨a, ha⟩ := hnt
    refine ⟨a, ha, fun b => ?_⟩
    by_contra hb
    push_neg at hb
    obtain ⟨hba, hb⟩ := hb
    -- three disjoint cosets `Γ`, `b + Γ`, `b + a + Γ`
    have d1 := hdisj 0 b (by simpa using fun h => hb (by simpa using Γ.neg_mem h))
    have d2 := hdisj 0 (b + a) (by simpa using fun h => hba (by simpa using Γ.neg_mem h))
    have d3 := hdisj b (b + a) (by
      rw [show b - (b + a) = -a by abel]; exact fun h => ha (by simpa using Γ.neg_mem h))
    have hU := measure_mono (μ := m) (subset_univ ({h | h - 0 ∈ Γ} ∪ {h | h - b ∈ Γ} ∪ {h | h - (b + a) ∈ Γ}))
    rw [measure_union (disjoint_union_left.2 ⟨d2, d3⟩) (hcm _), measure_union d1 (hcm _),
      measure_coset', measure_coset', measure_coset', hΓ, hm1, hhalf] at hU
    have : (1 : ℝ≥0∞) + ENNReal.ofReal (1 / 2) ≤ 1 := hU
    have h3 : (1 : ℝ≥0∞) + ENNReal.ofReal (1 / 2) = ENNReal.ofReal (3 / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [h3, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
    norm_num at this

end CptGrp

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

attribute [local instance] compact_kerIn

/-- A closed index-two subgroup of `H`, pushed to `Amb`. -/
lemma push_index_two {Γ : AddSubgroup (kerIn hG.L.G χ)} (hΓc : IsClosed (Γ : Set (kerIn hG.L.G χ)))
    (hΓ2 : Γ.index = 2) :
    IsClosed ((Γ.map (kerIn hG.L.G χ).subtype : AddSubgroup Amb) : Set Amb) ∧
      Γ.map (kerIn hG.L.G χ).subtype ≤ kerIn hG.L.G χ ∧
      (Γ.map (kerIn hG.L.G χ).subtype).relIndex (kerIn hG.L.G χ) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have : ((Γ.map (kerIn hG.L.G χ).subtype : AddSubgroup Amb) : Set Amb) =
        Subtype.val '' (Γ : Set (kerIn hG.L.G χ)) := by
      ext x; simp [AddSubgroup.mem_map]
    rw [this]
    exact (hΓc.isCompact.image continuous_subtypeVal).isClosed
  · rintro _ ⟨x, -, rfl⟩; exact x.2
  · rw [AddSubgroup.relIndex, AddSubgroup.addSubgroupOf,
      AddSubgroup.comap_map_eq_self_of_injective Subtype.val_injective]
    exact hΓ2

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- **The end fibre of `Y` at phase `0` has mass at least `1/2`** (upper semicontinuity). -/
lemma end_fibre_half (ht : theta χ q ≤ 1 / 2) (hLc : D.Lc) (htpos : 0 < theta χ q) :
    ENNReal.ofReal (1 / 2) ≤ haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) 0 Y) := by
  set H := kerIn hG.L.G χ
  by_contra hlt
  push_neg at hlt
  have hev := fibre_measure_usc H D.Ycl 0 hlt
  obtain ⟨U, hU, hUev⟩ := hev.exists_mem
  obtain ⟨V, hVU, hVo, h0V⟩ := mem_nhds_iff.1 hU
  have hnear := exists_near' D.surj hG.L.G.zero_mem hVo h0V
  have hθ0 : theta χ (0 : Amb) = 0 := theta_eq_of_chi χ le_rfl one_pos (by rw [map_zero]; simp)
  rw [hθ0] at hnear
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  set s := min (ε / 2) (theta χ q / 2) with hs
  have hs0 : 0 < s := lt_min (by linarith) (by linarith)
  have hsε : s < ε := by have := min_le_left (ε / 2) (theta χ q / 2); linarith
  have hst : s < theta χ q := by have := min_le_right (ε / 2) (theta χ q / 2); linarith
  obtain ⟨y, ⟨hyV, hyG⟩, hχy⟩ := hball (y := s) (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith)
  have hyθ : theta χ y = s := theta_eq_of_chi χ hs0.le (by linarith [theta_lt_one χ q]) hχy
  have hfib : fibre H y Y = fibre H y X := by
    ext h
    have hm := D.lower_eq' ht (y + (h : Amb)) (hG.L.G.add_mem hyG h.2.1)
      (by rw [theta_add_ker hG χ h, hyθ]; exact ⟨hs0, hst⟩)
    exact hm.1.symm
  have := hUev y (hVU hyV)
  rw [hfib, D.slice_half ht hLc hyG (by rw [hyθ]; exact ⟨hs0, hst⟩)] at this
  exact lt_irrefl _ this

/-- Entries of the end fibre stabilize the lower slices. -/
lemma stab_contains (ht : theta χ q ≤ 1 / 2) {g : Amb} (hg : g ∈ hG.L.G)
    (hθ : theta χ g ∈ Ioo 0 (theta χ q)) :
    fibre (kerIn hG.L.G χ) 0 Y ⊆ CptGrp.stab (fibre (kerIn hG.L.G χ) g X) := by
  intro e he
  refine CptGrp.mem_stab_of_forward (isClosed_fibre _ g D.Xcl) fun f hf => ?_
  have hf' : g + (f : Amb) ∈ X := hf
  have he' : (e : Amb) ∈ Y := by simpa [fibre] using he
  show g + ((f + e : kerIn hG.L.G χ) : Amb) ∈ X
  rw [AddSubgroup.coe_add, ← add_assoc]
  refine D.motion_low' ht hf' he' ?_
  rw [theta_add_ker hG χ e, theta_add_ker hG χ f]; exact hθ

/-- **Each lower slice is one coset of an index-two closed subgroup** (its stabilizer). -/
theorem slice_coset (ht : theta χ q ≤ 1 / 2) (hLc : D.Lc) (htpos : 0 < theta χ q) {g : Amb}
    (hg : g ∈ hG.L.G) (hθ : theta χ g ∈ Ioo 0 (theta χ q)) :
    ∃ h₀ ∈ fibre (kerIn hG.L.G χ) g X,
      (∀ h, h ∈ fibre (kerIn hG.L.G χ) g X ↔ h - h₀ ∈ CptGrp.stab (fibre (kerIn hG.L.G χ) g X)) ∧
      (CptGrp.stab (fibre (kerIn hG.L.G χ) g X)).index = 2 :=
  CptGrp.coset_of_half (haarH (kerIn hG.L.G χ)) (haarH_univ _) (isClosed_fibre _ g D.Xcl)
    (D.slice_half ht hLc hg hθ)
    ((D.end_fibre_half ht hLc htpos).trans (measure_mono (D.stab_contains ht hg hθ)))

end T3Data

end BridgePlan.Windows
