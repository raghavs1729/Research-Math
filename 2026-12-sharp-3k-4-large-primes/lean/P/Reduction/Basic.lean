import P.Circle.B1Statements
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Small circle lemmas for the reduction (copies of lemmas of `P/Kneser/`)

Kept here so that `lean/P/Reduction/` does not import the long chain of `P/Kneser/` files (lake's
memory and stack grow with the import depth): `coe_eq_coe_iff_int`, `dil_coe` (from
`P/Kneser/RectLift.lean`), `inArc_of_forall_pos` (from `P/Kneser/Rectification.lean`), and the
volume and compactness of arcs.
-/

open Set Pointwise MeasureTheory Filter Topology

noncomputable section

namespace Reduction

open Circle

lemma coe_eq_coe_iff_int {x y : ℝ} : ((x : 𝕋) = (y : 𝕋)) ↔ ∃ k : ℤ, x - y = k := by
  constructor
  · intro hxy
    have := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).1 hxy
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 this
    refine ⟨-k, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hk
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    rw [show x = y + k by linarith, AddCircle.coe_add]
    simp

lemma dil_coe (h : ℕ) {X : Set 𝕋} {x : ℝ} (hx : (x : 𝕋) ∈ X) : ((h * x : ℝ) : 𝕋) ∈ dil h X :=
  ⟨x, hx, by show h • (x : 𝕋) = _; rw [← AddCircle.coe_nsmul, nsmul_eq_mul]⟩

/-- arcs of length `ℓ + ε` for every `ε > 0` give an arc of length `ℓ` (compactness) -/
lemma inArc_of_forall_pos {D : Set 𝕋} {ℓ : ℝ}
    (hD : ∀ ε > 0, ∃ q : ℝ, D ⊆ ((↑) : ℝ → 𝕋) '' Icc q (q + (ℓ + ε))) : InArc D ℓ := by
  have hD' : ∀ n : ℕ, ∃ q ∈ Icc (0 : ℝ) 1,
      D ⊆ ((↑) : ℝ → 𝕋) '' Icc q (q + (ℓ + 1 / ((n : ℝ) + 1))) := by
    intro n
    obtain ⟨q, hq⟩ := hD (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨Int.fract q, ⟨Int.fract_nonneg q, (Int.fract_lt_one q).le⟩, ?_⟩
    intro w hw
    obtain ⟨t, ht, rfl⟩ := hq hw
    refine ⟨t - ⌊q⌋, ⟨?_, ?_⟩, ?_⟩
    · rw [Int.fract]; linarith [ht.1]
    · rw [Int.fract]; linarith [ht.2]
    · rw [coe_eq_coe_iff_int]; exact ⟨-⌊q⌋, by push_cast; ring⟩
  choose q hq hqD using hD'
  obtain ⟨q₀, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc (0 : ℝ) 1) hq
  refine ⟨q₀, fun w hw => ?_⟩
  have hex : ∀ n, ∃ t ∈ Icc (q (φ n)) (q (φ n) + (ℓ + 1 / ((φ n : ℝ) + 1))),
      ((t : ℝ) : 𝕋) = w := fun n => hqD (φ n) hw
  choose t ht htw using hex
  have hbd : ∀ n, t n ∈ Icc (-|ℓ| - 1) (2 + |ℓ|) := by
    intro n
    have h1 := (hq (φ n)).1
    have h2 := (hq (φ n)).2
    have h3 : 1 / ((φ n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg (φ n) : (0 : ℝ) ≤ φ n)]
    have h4 : 0 < 1 / ((φ n : ℝ) + 1) := by positivity
    constructor <;> linarith [(ht n).1, (ht n).2, le_abs_self ℓ, neg_abs_le ℓ]
  obtain ⟨t₀, -, ψ, hψ, htlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc _ _) hbd
  have hqψ : Tendsto (fun n => q (φ (ψ n))) atTop (𝓝 q₀) := hlim.comp hψ.tendsto_atTop
  have hε : Tendsto (fun n => 1 / ((φ (ψ n) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ((hφ.comp hψ).tendsto_atTop)
  refine ⟨t₀, ⟨?_, ?_⟩, ?_⟩
  · exact le_of_tendsto_of_tendsto' hqψ htlim fun n => (ht (ψ n)).1
  · have hr : Tendsto (fun n => q (φ (ψ n)) + (ℓ + 1 / ((φ (ψ n) : ℝ) + 1))) atTop
        (𝓝 (q₀ + (ℓ + 0))) := hqψ.add (tendsto_const_nhds.add hε)
    rw [add_zero] at hr
    exact le_of_tendsto_of_tendsto' htlim hr fun n => (ht (ψ n)).2
  · have h1 : Tendsto (fun n => ((t (ψ n) : ℝ) : 𝕋)) atTop (𝓝 (t₀ : 𝕋)) :=
      ((AddCircle.continuous_mk' 1).tendsto t₀).comp htlim
    have h2 : (fun n => ((t (ψ n) : ℝ) : 𝕋)) = fun _ => w := funext fun n => htw (ψ n)
    rw [h2] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1 |>.symm

lemma volume_image_Icc_le {q δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    volume (((↑) : ℝ → 𝕋) '' Icc q (q + δ)) ≤ ENNReal.ofReal δ := by
  have := CirclePlan.volume_arc (N := 1) q δ hδ0 hδ
  simp only [CirclePlan.arc] at this
  rw [this]

lemma arc_measurableSet' {N : ℝ} [Fact (0 < N)] (c ℓ : ℝ) : MeasurableSet (CirclePlan.arc N c ℓ) :=
  (isCompact_Icc.image (AddCircle.continuous_mk' N)).isClosed.measurableSet

lemma isCompact_of_isArcUnion' {N : ℝ} [Fact (0 < N)] {X : Set (AddCircle N)} {m : ℕ}
    (hX : CirclePlan.IsArcUnion N X m) : IsCompact X := by
  obtain ⟨c, ℓ, -, -, rfl⟩ := hX
  exact isCompact_iUnion fun i => isCompact_Icc.image (AddCircle.continuous_mk' N)

end Reduction
