import P.Reduction.Basic

/-!
# B1.3: the limit step (PROOF.md l.33–39; trios.md l.38)

`Circle.limit_step` of `P/Circle/B1Statements.lean` is **false as stated**: its hypothesis does not fix the third list `T.C`, so the window lengths
`T.A.mass + T.deficit` are not controlled. `limit_step'` adds what the enlargement of B1.2 provides:
`B.mass = 1/N`, `0 < n`, and `T.C.mass = (N − 3 − ερ)/N` for a fixed real `ρ`. Then
`a + d = (2 + ε(ρ−1))/N → 2/N`, the multipliers are bounded by `1/w` for a positive arc width `w`
of `A`, one multiplier recurs along `ε → 0`, and compactness of arcs gives the windows.
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Reduction

open Circle

open Filter Topology

/-- an arc of length `L` inside a closed arc of length `ℓ < 1` has `L ≤ ℓ` -/
lemma len_le_of_arc_subset {p L c ℓ : ℝ} (_hL : 0 ≤ L) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ < 1)
    (hsub : ((↑) : ℝ → 𝕋) '' Icc p (p + L) ⊆ ((↑) : ℝ → 𝕋) '' Icc c (c + ℓ)) : L ≤ ℓ := by
  by_contra hlt
  push Not at hlt
  set L' := min L ((ℓ + 1) / 2)
  have hL'1 : ℓ < L' := lt_min hlt (by linarith)
  have hL'2 : L' < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsub' : ((↑) : ℝ → 𝕋) '' Icc p (p + L') ⊆ ((↑) : ℝ → 𝕋) '' Icc c (c + ℓ) :=
    (image_mono (Icc_subset_Icc le_rfl (by linarith [min_le_left L ((ℓ + 1) / 2)]))).trans hsub
  have h1 := measure_mono (μ := volume) hsub'
  have e1 := CirclePlan.volume_arc (N := 1) p L' (by linarith) hL'2
  have e2 := CirclePlan.volume_arc (N := 1) c ℓ hℓ0 hℓ
  simp only [CirclePlan.arc] at e1 e2
  rw [e1, e2, ENNReal.ofReal_le_ofReal_iff hℓ0] at h1
  linarith

lemma _root_.Circle.WArcList.mass_enlarge {m : ℕ} (X : WArcList m) (Y : ArcList m) (N ε : ℝ) (hm : 0 < m)
    (hN : 0 < N) (hY : ∀ i, Y.b i = X.b i ∧ Y.e i = X.e i + ε / (m * N)) :
    Y.mass = X.mass + ε / N := by
  unfold ArcList.mass WArcList.mass
  rw [show ∑ i, (Y.e i - Y.b i) = ∑ i, ((X.e i - X.b i) + ε / (m * N)) from
    Finset.sum_congr rfl fun i _ => by rw [(hY i).1, (hY i).2]; ring, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

lemma _root_.Circle.WArcList.toSet_subset {m : ℕ} (X : WArcList m) (Y : ArcList m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hY : ∀ i, Y.b i = X.b i ∧ Y.e i = X.e i + δ) : X.toSet ⊆ Y.toSet :=
  iUnion_mono fun i => image_mono (by rw [(hY i).1, (hY i).2]; exact Icc_subset_Icc le_rfl (by linarith))

/-- **B1.3**, corrected -/
theorem limit_step' {m n : ℕ} (N ρ : ℝ) (hN : 4 < N) (A : WArcList m) (B : WArcList n)
    (hA : A.mass = 1 / N) (hB : B.mass = 1 / N) (hm : 0 < m) (hn : 0 < n)
    (good : ∀ ε₀ > 0, ∃ ε, 0 < ε ∧ ε < ε₀ ∧ ∃ (k : ℕ) (T : Trio m n k), T.Good ∧
        (∀ i, T.A.b i = A.b i ∧ T.A.e i = A.e i + ε / (m * N)) ∧
        (∀ j, T.B.b j = B.b j ∧ T.B.e j = B.e j + ε / (n * N)) ∧
        T.C.mass = (N - 3 - ε * ρ) / N) :
    ∃ h : ℕ, 0 < h ∧ InArc (dil h A.toSet) (2 / N) ∧ InArc (dil h B.toSet) (2 / N) := by
  have hN0 : 0 < N := by linarith
  -- a positive arc of `A`
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < A.e i - A.b i := by
    by_contra hc
    push Not at hc
    have : A.mass ≤ 0 := Finset.sum_nonpos fun i _ => hc i
    rw [hA] at this
    have : 0 < 1 / N := by positivity
    linarith
  set w := A.e i₀ - A.b i₀
  set H := ⌈1 / w⌉₊
  set ℓ : ℝ → ℝ := fun ε => (2 + ε * (ρ - 1)) / N
  set ε₁ := 1 / (|ρ - 1| + 1)
  have hε₁ : 0 < ε₁ := by positivity
  -- one good trio gives a bounded multiplier with windows of length `ℓ ε`
  have step : ∀ ε, 0 < ε → ε < ε₁ → (∃ (k : ℕ) (T : Trio m n k), T.Good ∧
        (∀ i, T.A.b i = A.b i ∧ T.A.e i = A.e i + ε / (m * N)) ∧
        (∀ j, T.B.b j = B.b j ∧ T.B.e j = B.e j + ε / (n * N)) ∧
        T.C.mass = (N - 3 - ε * ρ) / N) →
      ∃ h : ℕ, 0 < h ∧ h ≤ H ∧ InArc (dil h A.toSet) (ℓ ε) ∧ InArc (dil h B.toSet) (ℓ ε) := by
    rintro ε hε hεε ⟨k, T, ⟨h, hh, hgA, hgB, -⟩, hTA, hTB, hTC⟩
    have hmA := A.mass_enlarge T.A N ε hm hN0 hTA
    have hmB := B.mass_enlarge T.B N ε hn hN0 hTB
    have hℓA : T.A.mass + T.deficit = ℓ ε := by
      unfold Trio.deficit; rw [hmA, hmB, hTC, hA, hB]; simp only [ℓ]; field_simp; ring
    have hℓB : T.B.mass + T.deficit = ℓ ε := by
      unfold Trio.deficit; rw [hmA, hmB, hTC, hA, hB]; simp only [ℓ]; field_simp; ring
    have habs : |ε * (ρ - 1)| < 1 := by
      rw [abs_mul, abs_of_pos hε]
      have : ε * (|ρ - 1| + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hεε
      nlinarith [abs_nonneg (ρ - 1)]
    have hℓ0 : 0 < ℓ ε := by
      simp only [ℓ]; apply div_pos _ hN0; linarith [neg_abs_le (ε * (ρ - 1))]
    have hℓ1 : ℓ ε < 1 := by
      simp only [ℓ]; rw [div_lt_one hN0]; linarith [le_abs_self (ε * (ρ - 1))]
    rw [hℓA] at hgA
    rw [hℓB] at hgB
    -- the multiplier bound from the arc `i₀`
    obtain ⟨c, hc⟩ := hgA
    have hhr : (0 : ℝ) < h := by exact_mod_cast hh
    have hsub : ((↑) : ℝ → 𝕋) '' Icc (h * A.b i₀) (h * A.b i₀ + h * w) ⊆
        ((↑) : ℝ → 𝕋) '' Icc c (c + ℓ ε) := by
      rintro _ ⟨s, hs, rfl⟩
      have ht : ((s / h : ℝ) : 𝕋) ∈ T.A.toSet := by
        refine mem_iUnion.2 ⟨i₀, s / h, ⟨?_, ?_⟩, rfl⟩
        · rw [(hTA i₀).1, le_div_iff₀ hhr]; linarith [hs.1]
        · rw [(hTA i₀).2, div_le_iff₀ hhr]
          have : 0 ≤ ε / (m * N) := by positivity
          simp only [w] at hs; nlinarith [hs.2]
      have := hc (dil_coe h ht)
      rwa [mul_div_cancel₀ s hhr.ne'] at this
    have hhw := len_le_of_arc_subset (by positivity) hℓ0.le hℓ1 hsub
    have hw0 : 0 < w := hi₀
    obtain ⟨c', hc'⟩ := hgB
    refine ⟨h, hh, ?_, ⟨c, (image_mono (A.toSet_subset T.A (by positivity) hTA)).trans hc⟩,
      ⟨c', (image_mono (B.toSet_subset T.B (by positivity) hTB)).trans hc'⟩⟩
    have : (h : ℝ) < 1 / w := by rw [lt_div_iff₀ hw0]; linarith
    exact_mod_cast (this.trans_le (Nat.le_ceil _)).le
  -- a sequence of good multipliers along `ε → 0`
  have hseq : ∀ n : ℕ, ∃ ε, 0 < ε ∧ ε < 1 / ((n : ℝ) + 1) ∧ ∃ h : ℕ, 0 < h ∧ h ≤ H ∧
      InArc (dil h A.toSet) (ℓ ε) ∧ InArc (dil h B.toSet) (ℓ ε) := by
    intro n
    obtain ⟨ε, hε, hεlt, hT⟩ := good (min ε₁ (1 / ((n : ℝ) + 1))) (lt_min hε₁ (by positivity))
    exact ⟨ε, hε, hεlt.trans_le (min_le_right _ _),
      step ε hε (hεlt.trans_le (min_le_left _ _)) hT⟩
  choose ε hε hεn hs hs0 hsH hsA hsB using hseq
  -- one multiplier occurs infinitely often
  obtain ⟨h, hhs, hfreq⟩ : ∃ h ∈ Finset.Icc 1 H, ∃ᶠ n in atTop, hs n = h := by
    by_contra hcon
    push Not at hcon
    have hev : ∀ᶠ n in atTop, ∀ h ∈ Finset.Icc 1 H, hs n ≠ h :=
      (Filter.eventually_all_finset _).2 fun h hh => by
        simpa only [Filter.not_frequently] using hcon h hh
    obtain ⟨n, hn⟩ := hev.exists
    exact hn (hs n) (Finset.mem_Icc.2 ⟨hs0 n, hsH n⟩) rfl
  have hh0 : 0 < h := (Finset.mem_Icc.1 hhs).1
  -- windows of length `2/N + η` for every `η > 0`
  have hwin : ∀ X : Set 𝕋, (∀ n, hs n = h → InArc (dil h X) (ℓ (ε n))) → InArc (dil h X) (2 / N) := by
    intro X hX
    refine inArc_of_forall_pos fun η hη => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((|ρ - 1| + 1) / η)
    obtain ⟨n, hnM, hn⟩ := (Filter.frequently_atTop.1 hfreq) M
    obtain ⟨q, hq⟩ := hX n hn
    refine ⟨q, hq.trans (image_mono (Icc_subset_Icc le_rfl ?_))⟩
    have h1 : ε n < 1 / ((n : ℝ) + 1) := hεn n
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (a := (M : ℝ) + 1) (by positivity)
        (by have : (M : ℝ) ≤ n := by exact_mod_cast hnM
            linarith)
    have h3 : (|ρ - 1| + 1) / ((M : ℝ) + 1) < η := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hη] at hM; nlinarith
    have h4 : ε n * (|ρ - 1| + 1) < η := by
      have : ε n * (|ρ - 1| + 1) ≤ 1 / ((M : ℝ) + 1) * (|ρ - 1| + 1) :=
        mul_le_mul_of_nonneg_right (h1.le.trans h2) (by positivity)
      rw [one_div_mul_eq_div] at this; linarith
    have h5 : ε n * (ρ - 1) / N ≤ ε n * (|ρ - 1| + 1) := by
      rw [div_le_iff₀ hN0]
      have := mul_le_mul_of_nonneg_left (le_abs_self (ρ - 1)) (hε n).le
      have h6 : 0 ≤ ε n * (|ρ - 1| + 1) := mul_nonneg (hε n).le (by positivity)
      have h7 : ε n * (|ρ - 1| + 1) ≤ ε n * (|ρ - 1| + 1) * N := le_mul_of_one_le_right h6 (by linarith)
      have h8 : ε n * |ρ - 1| ≤ ε n * (|ρ - 1| + 1) := by nlinarith [hε n]
      linarith
    simp only [ℓ, add_div]
    linarith
  exact ⟨h, hh0, hwin _ fun n hn => hn ▸ hsA n, hwin _ fun n hn => hn ▸ hsB n⟩

end Reduction
