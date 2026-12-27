import P.Reduction.Normalize

/-!
# B1.12: assembly of the reduction (PROOF.md l.33–41)

`circleTheorem_of_no_matchedMinimum'`: the circle theorem holds if no matched minimum exists, given
`ExistsMatchedMinimum` (the statement of `Circle.exists_matchedMinimum`, B1.6–B1.11, without its two
library hypotheses, which are proved: `Circle.circleSumsetIneq_holds`, `Circle.stripTheorem_holds`).
Route: rescale to `𝕋` (`scale`), sort the arcs (`exists_warcList`), enlarge (B1.2,
`enlargement_strict_proof`); if the enlarged trios are good along `ε → 0` the corrected limit step
(B1.3, `limit_step'`) concludes; otherwise one is strict and bad, and `ExistsMatchedMinimum` gives a
matched minimum.
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Reduction

open Circle

/-- the statement of `Circle.exists_matchedMinimum` without its (proved) library hypotheses -/
def ExistsMatchedMinimum : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃), 0 < m₁ → 0 < m₂ → 0 < m₃ → T.Strict → ¬ T.Good →
    ∃ (n₁ n₂ n₃ : ℕ), n₁ + n₂ + n₃ ≤ m₁ + m₂ + m₃ ∧ Nonempty (MatchedMinimum n₁ n₂ n₃)

lemma WArcList.volume_toSet {m : ℕ} (X : WArcList m) :
    volume X.toSet = ENNReal.ofReal X.mass := by
  have hdisj : ∀ {i j : Fin m}, i < j → Disjoint (((↑) : ℝ → 𝕋) '' Icc (X.b i) (X.e i))
      (((↑) : ℝ → 𝕋) '' Icc (X.b j) (X.e j)) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨k, hk⟩ := coe_eq_coe_iff_int.1 hxy
    have h1 := X.ordered i j hij
    have h2 := X.wrap i j
    have hk1 : (0 : ℝ) < k := by rw [← hk]; linarith [hx.2, hy.1]
    have hk2 : (k : ℝ) < 1 := by rw [← hk]; linarith [hx.1, hy.2]
    have : (0 : ℤ) < k := by exact_mod_cast hk1
    have : k < (1 : ℤ) := by exact_mod_cast hk2
    omega
  have hd : Pairwise (Function.onFun Disjoint fun i => ((↑) : ℝ → 𝕋) '' Icc (X.b i) (X.e i)) :=
    fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hdisj h
      · exact (hdisj h).symm
  rw [WArcList.toSet, measure_iUnion hd (fun i => (isCompact_Icc.image
    (AddCircle.continuous_mk' 1)).isClosed.measurableSet), tsum_fintype, WArcList.mass,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.2 (X.le i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := CirclePlan.volume_arc (N := 1) (X.b i) (X.e i - X.b i) (sub_nonneg.2 (X.le i))
    (by linarith [X.wrap i i])
  simpa [CirclePlan.arc] using this

lemma natCard_connectedComponents_congr {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) : Nat.card (ConnectedComponents α) = Nat.card (ConnectedComponents β) := by
  let f := e.continuous.connectedComponentsMap
  let g := e.symm.continuous.connectedComponentsMap
  have hgf : ∀ c, g (f c) = c := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [f, g, Continuous.connectedComponentsMap_mk, Homeomorph.symm_apply_apply]
  have hfg : ∀ c, f (g c) = c := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [f, g, Continuous.connectedComponentsMap_mk, Homeomorph.apply_symm_apply]
  exact Nat.card_congr ⟨f, g, hgf, hfg⟩

/-- **B1.12**, from `ExistsMatchedMinimum` -/
theorem circleTheorem_of_no_matchedMinimum' (hMM : ExistsMatchedMinimum)
    (h : ∀ m₁ m₂ m₃, IsEmpty (MatchedMinimum m₁ m₂ m₃)) : CirclePlan.CircleTheorem := by
  intro N hN
  have hNf : Fact (0 < N) := ⟨by linarith⟩
  show CirclePlan.CircleTheoremAt N
  intro A B m n l hA hB hvA hvB hvAB hl hratio
  have hN0 : 0 < N := hNf.out
  -- the normalized lists
  have hnorm : ∀ (X : Set (AddCircle N)) (k : ℕ), CirclePlan.IsArcUnion N X k → volume X = 1 →
      0 < k ∧ ∃ Y : WArcList k, Y.toSet = scale N '' X ∧ Y.mass = 1 / N := by
    intro X k hX hvX
    obtain ⟨c, ℓ, hℓ, hdis, rfl⟩ := hX
    have hmeas : MeasurableSet (⋃ i, CirclePlan.arc N (c i) (ℓ i)) :=
      MeasurableSet.iUnion fun i => arc_measurableSet' _ _
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hvX
      · exact h0
    have himg : scale N '' (⋃ i, CirclePlan.arc N (c i) (ℓ i)) =
        ⋃ i, ((↑) : ℝ → 𝕋) '' Icc (c i / N) (c i / N + ℓ i / N) := by
      rw [image_iUnion]; exact iUnion_congr fun i => scale_image_arc _ _
    have hvol : volume (scale N '' ⋃ i, CirclePlan.arc N (c i) (ℓ i)) = ENNReal.ofReal (1 / N) := by
      rw [volume_scale _ hmeas, hvX, mul_one]
    obtain ⟨Y, hY, -⟩ := exists_warcList hk (fun i => c i / N) (fun i => ℓ i / N)
      (fun i => div_nonneg (hℓ i).1 hN0.le) (fun i j hij => by
        have := (Set.disjoint_image_iff (scale N).injective).2 (hdis hij)
        rwa [scale_image_arc, scale_image_arc] at this) (by
        by_contra hc
        push Not at hc
        have : volume (univ : Set 𝕋) ≤ volume (scale N '' ⋃ i, CirclePlan.arc N (c i) (ℓ i)) := by
          rw [himg]; exact measure_mono fun x _ => hc x
        rw [hvol, AddCircle.measure_univ, ENNReal.ofReal_one, ENNReal.one_le_ofReal,
          le_div_iff₀ hN0] at this
        linarith)
    refine ⟨hk, Y, hY.trans himg.symm, ?_⟩
    have := WArcList.volume_toSet Y
    rw [hY, ← himg, hvol] at this
    exact ((ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun i _ => sub_nonneg.2 (Y.le i))
      (by positivity)).1 this.symm)
  obtain ⟨hm, A', hA'set, hA'm⟩ := hnorm A m hA hvA
  obtain ⟨hn, B', hB'set, hB'm⟩ := hnorm B n hB hvB
  have hsum : A'.toSet + B'.toSet = scale N '' (A + B) := by
    rw [hA'set, hB'set, scale_image_add]
  have hmAB : MeasurableSet (A + B) :=
    ((isCompact_of_isArcUnion' hA).add
      (isCompact_of_isArcUnion' hB)).isClosed.measurableSet
  have hvol : volume (A'.toSet + B'.toSet) = ENNReal.ofReal (3 / N) := by
    rw [hsum, volume_scale _ hmAB, hvAB, show (3 : ENNReal) = ENNReal.ofReal 3 by simp,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hcomp : Nat.card (ConnectedComponents (A'.toSet + B'.toSet : Set 𝕋)) = l := by
    rw [← hl, hsum]
    exact (natCard_connectedComponents_congr ((scale N).image (A + B))).symm
  obtain ⟨ε₀, hε₀, henl⟩ := enlargement_strict_proof N hN A' B' hA'm hB'm hvol hcomp hratio
  set ρ := (l : ℝ) / m + (l : ℝ) / n
  by_cases hgood : ∀ ε₁ > 0, ∃ ε, 0 < ε ∧ ε < ε₁ ∧ ∃ (k : ℕ) (T : Trio m n k), T.Good ∧
        (∀ i, T.A.b i = A'.b i ∧ T.A.e i = A'.e i + ε / (m * N)) ∧
        (∀ j, T.B.b j = B'.b j ∧ T.B.e j = B'.e j + ε / (n * N)) ∧
        T.C.mass = (N - 3 - ε * ρ) / N
  · obtain ⟨h₀, hh, hInA, hInB⟩ := limit_step' N ρ hN A' B' hA'm hB'm hm hn hgood
    have hback : ∀ (X : Set (AddCircle N)) {k : ℕ} (Y : WArcList k), Y.toSet = scale N '' X →
        Circle.InArc (Circle.dil h₀ Y.toSet) (2 / N) → CirclePlan.InArc N (CirclePlan.dil h₀ X) 2 := by
      intro X k Y hY hIn
      obtain ⟨q, hq⟩ := hIn
      refine ⟨q * N, ?_⟩
      have hd : CirclePlan.dil h₀ X = (scale N).symm '' Circle.dil h₀ Y.toSet := by
        rw [hY, ← scale_image_dil]; exact ((scale N).toEquiv.symm_image_image _).symm
      rw [hd]
      have := image_mono (f := (scale N).symm) hq
      rwa [scale_symm_image_arc, div_mul_cancel₀ (2 : ℝ) hN0.ne'] at this
    exact ⟨h₀, hh, hback A A' hA'set hInA, hback B B' hB'set hInB⟩
  · push Not at hgood
    obtain ⟨ε₁, hε₁, hbad⟩ := hgood
    set ε := min (min ε₀ ε₁) 1 / 2 with hεdef
    have hmin : 0 < min (min ε₀ ε₁) 1 := lt_min (lt_min hε₀ hε₁) one_pos
    have hε : 0 < ε := by positivity
    have hle1 : min (min ε₀ ε₁) 1 ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hle2 : min (min ε₀ ε₁) 1 ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hle3 : min (min ε₀ ε₁) 1 ≤ 1 := min_le_right _ _
    have hεε₀ : ε < ε₀ := by linarith
    have hεε₁ : ε < ε₁ := by linarith
    have hε1 : ε < 1 := by linarith
    obtain ⟨k, T, hT, hTA, hTB, -, hmTA, hmTB, hmTC⟩ := henl ε hε hεε₀
    have hnotgood : ¬ T.Good := fun hg => hbad ε hε hεε₁ k T hg hTA hTB hmTC
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exfalso
        subst h0
        have hc0 : T.C.mass = 0 := by simp [ArcList.mass]
        have hd := hT.2.2.2
        unfold Trio.deficit at hd
        rw [hc0, hmTA, hmTB] at hd
        have : 2 * (1 + ε) / N < 1 := by rw [div_lt_one hN0]; linarith
        have : (1 + ε) / N + (1 + ε) / N = 2 * (1 + ε) / N := by ring
        linarith
      · exact h0
    obtain ⟨n₁, n₂, n₃, -, ⟨MM⟩⟩ := hMM T hm hn hk hT hnotgood
    exact (h n₁ n₂ n₃).elim MM

end Reduction
