import P.Kneser.RectStep
import Mathlib.Topology.MetricSpace.Sequences

/-!
# The rectification lemma by the strip route (BLUEPRINT B1.4; PROOF.md l.62–88; U2, U4)

`Circle.rectification_prescribed'` is `Circle.rectification_prescribed` of
`P/Circle/B1Statements.lean` with the strip theorem proved (no hypothesis) and with the two
hypotheses `0 < m₁`, `0 < m₂` added: without them the statement is false for empty `A`.
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Circle

open Filter Topology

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

/-- **B1.4, prescribed form**, corrected (`A`, `B` nonempty). -/
theorem rectification_prescribed' {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (pts : Finset 𝕋) (havoid : (0 : 𝕋) ∉ T.A.interiorSet + T.B.interiorSet + (T.C.toSet ∪ pts))
    (hstrict : T.deficit < T.A.mass ∧ T.deficit < T.B.mass ∧ T.deficit < T.C.mass)
    (h : ℕ) (hh : 0 < h) (cA cB u v : ℝ) (huv : u + v < 1)
    (hwA : dil h T.A.toSet ⊆ ((↑) : ℝ → 𝕋) '' Icc (h * cA) (h * cA + u))
    (hwB : dil h T.B.toSet ⊆ ((↑) : ℝ → 𝕋) '' Icc (h * cB) (h * cB + v))
    (hgen : AddSubgroup.closure
      ({x | ∃ j ∈ labels h cA u T.A.toSet, ∃ j' ∈ labels h cA u T.A.toSet, x = j - j'} ∪
       {x | ∃ j ∈ labels h cB v T.B.toSet, ∃ j' ∈ labels h cB v T.B.toSet, x = j - j'}) = ⊤) :
    InArc (dil h T.A.toSet) (T.A.mass + T.deficit) ∧
    InArc (dil h T.B.toSet) (T.B.mass + T.deficit) ∧
    InArc (dil h (T.C.toSet ∪ pts)) (T.C.mass + T.deficit) := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  -- the windows are nonnegative
  have hu0 : 0 ≤ u := by
    obtain ⟨t, ht, -⟩ := hwA (dil_coe h (mem_iUnion.2 ⟨⟨0, hm₁⟩, T.A.b _, ⟨le_rfl,
      (T.A.pos _).le⟩, rfl⟩))
    linarith [ht.1, ht.2]
  have hv0 : 0 ≤ v := by
    obtain ⟨t, ht, -⟩ := hwB (dil_coe h (mem_iUnion.2 ⟨⟨0, hm₂⟩, T.B.b _, ⟨le_rfl,
      (T.B.pos _).le⟩, rfl⟩))
    linarith [ht.1, ht.2]
  have hu : u < 1 := by linarith
  have hv : v < 1 := by linarith
  choose kA hkA using exists_sheet T.A hh hu hwA
  choose kB hkB using exists_sheet T.B hh hv hwB
  have hgen' : AddSubgroup.closure (((range fun i => (kA i : ZMod h)) - range fun i => (kA i : ZMod h)) ∪
      ((range fun i => (kB i : ZMod h)) - range fun i => (kB i : ZMod h))) = ⊤ := by
    rw [← labels_eq T.A hh cA u hu kA hkA, ← labels_eq T.B hh cB v hv kB hkB, ← hgen]
    congr 1
    ext x
    simp only [mem_union, Set.mem_sub, mem_ofPred_eq]
    constructor <;> rintro (⟨f, hf, f', hf', e⟩ | ⟨f, hf, f', hf', e⟩)
    · exact Or.inl ⟨f, hf, f', hf', e.symm⟩
    · exact Or.inr ⟨f, hf, f', hf', e.symm⟩
    · exact Or.inl ⟨f, hf, f', hf', e.symm⟩
    · exact Or.inr ⟨f, hf, f', hf', e.symm⟩
  -- small shortenings
  obtain ⟨iA, -, hiA⟩ := Finset.exists_min_image Finset.univ T.A.width ⟨⟨0, hm₁⟩, Finset.mem_univ _⟩
  obtain ⟨iB, -, hiB⟩ := Finset.exists_min_image Finset.univ T.B.width ⟨⟨0, hm₂⟩, Finset.mem_univ _⟩
  set K : ℝ := 4 * (m₁ + m₂) + 1
  have hK : 0 < K := by positivity
  have hga : 0 < T.A.mass - T.deficit := by linarith [hstrict.1]
  have hgb : 0 < T.B.mass - T.deficit := by linarith [hstrict.2.1]
  have hsmall : ∀ ε > 0, ∃ δ, 0 < δ ∧ δ ≤ ε ∧ (∀ i, 2 * δ < T.A.width i) ∧
      (∀ i, 2 * δ < T.B.width i) ∧
      T.deficit + 2 * (m₁ + m₂) * δ < min (T.A.mass - 2 * m₁ * δ) (T.B.mass - 2 * m₂ * δ) := by
    intro ε hε
    set δ := min (min ε (T.A.width iA / 4)) (min (T.B.width iB / 4)
      (min (T.A.mass - T.deficit) (T.B.mass - T.deficit) / (2 * K)))
    have hwA := T.A.width_pos iA
    have hwB := T.B.width_pos iB
    have hδ0 : 0 < δ := lt_min (lt_min hε (by linarith)) (lt_min (by linarith)
      (div_pos (lt_min hga hgb) (by positivity)))
    have h1 : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ ≤ T.A.width iA / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : δ ≤ T.B.width iB / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : δ ≤ min (T.A.mass - T.deficit) (T.B.mass - T.deficit) / (2 * K) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h4' : 2 * K * δ ≤ min (T.A.mass - T.deficit) (T.B.mass - T.deficit) := by
      rw [le_div_iff₀ (by positivity)] at h4; linarith
    have hm1 := min_le_left (T.A.mass - T.deficit) (T.B.mass - T.deficit)
    have hm2 := min_le_right (T.A.mass - T.deficit) (T.B.mass - T.deficit)
    refine ⟨δ, hδ0, h1, fun i => by linarith [hiA i (Finset.mem_univ _)],
      fun i => by linarith [hiB i (Finset.mem_univ _)], ?_⟩
    rw [lt_min_iff]
    have hm₁' : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg _
    have hm₂' : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg _
    constructor <;> nlinarith
  have hstep := fun δ (hδ : 0 < δ) hδA hδB hstr =>
    rect_step T hm₁ hm₂ pts havoid hh huv hu0 hv0 kA hkA kB hkB hgen' (δ := δ) hδ hδA hδB hstr
  have hd : T.deficit = 1 - T.A.mass - T.B.mass - T.C.mass := rfl
  refine ⟨?_, ?_, ?_⟩
  · -- the list `A`
    have hlr : ∀ i₀ i₁, (h * T.A.e i₁ - h * cA - kA i₁) - (h * T.A.b i₀ - h * cA - kA i₀) ≤
        1 - T.C.mass - T.B.mass := by
      intro i₀ i₁
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨δ, hδ, hδε, hδA, hδB, hstr⟩ := hsmall (ε / (2 * m₂ + 2 * h + 1)) (by positivity)
      have := (hstep δ hδ hδA hδB hstr).1 i₀ i₁
      have : (2 * m₂ + 2 * h) * δ ≤ ε := by
        rw [le_div_iff₀ (by positivity)] at hδε
        nlinarith
      linarith
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ
      (fun i => h * T.A.b i - h * cA - kA i) ⟨⟨0, hm₁⟩, Finset.mem_univ _⟩
    refine ⟨h * cA + (h * T.A.b i₀ - h * cA - kA i₀), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
    refine ⟨h * x - kA i, ⟨?_, ?_⟩, ?_⟩
    · have := hi₀ i (Finset.mem_univ _)
      nlinarith [hx.1]
    · have := hlr i₀ i
      nlinarith [hx.2]
    · show ((h * x - kA i : ℝ) : 𝕋) = h • (x : 𝕋)
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, coe_eq_coe_iff_int]
      exact ⟨-kA i, by push_cast; ring⟩
  · -- the list `B`
    have hlr : ∀ i₀ i₁, (h * T.B.e i₁ - h * cB - kB i₁) - (h * T.B.b i₀ - h * cB - kB i₀) ≤
        1 - T.C.mass - T.A.mass := by
      intro i₀ i₁
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨δ, hδ, hδε, hδA, hδB, hstr⟩ := hsmall (ε / (2 * m₁ + 2 * h + 1)) (by positivity)
      have := (hstep δ hδ hδA hδB hstr).2.1 i₀ i₁
      have : (2 * m₁ + 2 * h) * δ ≤ ε := by
        rw [le_div_iff₀ (by positivity)] at hδε
        nlinarith
      linarith
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ
      (fun i => h * T.B.b i - h * cB - kB i) ⟨⟨0, hm₂⟩, Finset.mem_univ _⟩
    refine ⟨h * cB + (h * T.B.b i₀ - h * cB - kB i₀), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
    refine ⟨h * x - kB i, ⟨?_, ?_⟩, ?_⟩
    · have := hi₀ i (Finset.mem_univ _)
      nlinarith [hx.1]
    · have := hlr i₀ i
      nlinarith [hx.2]
    · show ((h * x - kB i : ℝ) : 𝕋) = h • (x : 𝕋)
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, coe_eq_coe_iff_int]
      exact ⟨-kB i, by push_cast; ring⟩
  · -- the list `C` with the isolated points
    refine inArc_of_forall_pos fun ε hε => ?_
    obtain ⟨δ, hδ, hδε, hδA, hδB, hstr⟩ := hsmall (ε / (2 * (m₁ + m₂) + 1)) (by positivity)
    obtain ⟨q, hq⟩ := (hstep δ hδ hδA hδB hstr).2.2
    refine ⟨q, hq.trans (image_mono (Icc_subset_Icc le_rfl ?_))⟩
    have : 2 * (m₁ + m₂) * δ ≤ ε := by
      rw [le_div_iff₀ (by positivity)] at hδε
      nlinarith
    linarith

end Circle
