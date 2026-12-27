import P.Kneser.StripInj

/-!
# The interval on all sheets (finite/strip.md l.103–154)

`CirclePlan.interval_all_sheets`: in the normalized position (`A ⊆ [0, M] × F` with points over
`0` and `M`, `B ⊆ [0, N] × F`, `N ≤ M`), if `|F|·M ≤ μ(A+B) − μB` and `μ(A+B) − μA − μB < μB` (raw
units), then `A + B ⊇ [x, x + (μA + μB)/|F|] × F` for some `x`.

`φ x = h_A[0,x] + h_B[0,x] − |F|x` and `ψ y = h_A[M−N+y, M] + h_B[y, N] − |F|(N − y)` are
continuous, nonnegative on the left and right missing abscissae (reflection inequality), and
`φ + ψ < 0` on `[0, N]`. A pair of a left point above a right point is impossible (closest pair
between the closed sets `{φ ≥ 0}`, `{ψ ≥ 0}` plus the injection of holes), so the last left
missing point `e*` is at most the first right missing point `c*`, and `[e*, M + c*]` is full.
-/

open MeasureTheory Set Pointwise

noncomputable section

namespace CirclePlan

open scoped Finset

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

omit [AddCommGroup F] [DecidableEq F] in
lemma holes_le_card_mul (X : Set (ℝ × F)) {J : Set ℝ} (hJ : volume J ≠ ⊤) :
    holes X J ≤ Fintype.card F * (volume J).toReal := by
  unfold holes
  calc ∑ e, (volume (J \ stripSlice X e)).toReal ≤ ∑ _e : F, (volume J).toReal :=
        Finset.sum_le_sum fun e _ => ENNReal.toReal_mono hJ (measure_mono sdiff_subset)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [AddCommGroup F] [DecidableEq F] in
/-- two intervals inside a third: the holes add up to at most those of the third plus the
overlap -/
lemma holes_pair_le {X : Set (ℝ × F)} (hX : ∀ e, MeasurableSet (stripSlice X e))
    {a₁ b₁ a₂ b₂ a b c d : ℝ} (hsub : Icc a₁ b₁ ∪ Icc a₂ b₂ ⊆ Icc a b)
    (hint : Icc a₁ b₁ ∩ Icc a₂ b₂ ⊆ Icc c d) :
    holes X (Icc a₁ b₁) + holes X (Icc a₂ b₂) ≤
      holes X (Icc a b) + Fintype.card F * max (d - c) 0 := by
  have fI : ∀ p q : ℝ, volume (Icc p q) ≠ ⊤ := fun p q => by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  rw [← holes_union_add_inter hX measurableSet_Icc (fI _ _) (fI _ _)]
  refine add_le_add (holes_mono X hsub (fI _ _)) ?_
  refine (holes_mono X hint (fI _ _)).trans ((holes_le_card_mul X (fI _ _)).trans ?_)
  rw [Real.volume_Icc, ENNReal.toReal_ofReal']

/-- **The interval on all sheets**, raw units. -/
theorem interval_all_sheets {A B : Set (ℝ × F)} (hA : IsStripArcUnion A) (hB : IsStripArcUnion B)
    {M N : ℝ} (hN : 0 ≤ N) (hNM : N ≤ M) {f₀ f₁ : F} (h0 : ((0 : ℝ), f₀) ∈ A) (h1 : (M, f₁) ∈ A)
    (hAI : ∀ e, stripSlice A e ⊆ Icc 0 M) (hBI : ∀ e, stripSlice B e ⊆ Icc 0 N)
    (hLS : (Fintype.card F : ℝ) * M ≤ rawMass (A + B) - rawMass B)
    (hdb : rawMass (A + B) - rawMass A - rawMass B < rawMass B) :
    ∃ x : ℝ, Icc x (x + (rawMass A + rawMass B) / Fintype.card F) ×ˢ (univ : Set F) ⊆ A + B := by
  set n : ℝ := (Fintype.card F : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos
  set T := A + B
  set L := leftMissing T N
  set R := rightMissing T M N
  have hM : n * M < rawMass A + rawMass B := by linarith
  have hAm : ∀ e, MeasurableSet (stripSlice A e) :=
    fun e => (isCompact_stripSlice_of hA e).isClosed.measurableSet
  have hBm : ∀ e, MeasurableSet (stripSlice B e) :=
    fun e => (isCompact_stripSlice_of hB e).isClosed.measurableSet
  have hAh : holes A (Icc 0 M) = n * (M - 0) - rawMass A := holes_Icc_eq hAm (by linarith) hAI
  have hBh : holes B (Icc 0 N) = n * (N - 0) - rawMass B := holes_Icc_eq hBm hN hBI
  have fI : ∀ p q : ℝ, volume (Icc p q) ≠ ⊤ := fun p q => by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  -- the two functions
  set φ : ℝ → ℝ := fun x => holes A (Icc 0 x) + holes B (Icc 0 x) - n * x
  set ψ : ℝ → ℝ := fun y => holes A (Icc (M - N + y) M) + holes B (Icc y N) - n * (N - y)
  have hφc : Continuous φ :=
    ((continuous_holes_right A 0).add (continuous_holes_right B 0)).sub (continuous_const.mul continuous_id)
  have hψc : Continuous ψ :=
    (((continuous_holes_left A M).comp (continuous_const.add continuous_id)).add
      (continuous_holes_left B N)).sub (continuous_const.mul (continuous_const.sub continuous_id))
  have hLφ : ∀ x ∈ L, 0 ≤ φ x := by
    rintro x ⟨hx, e, hxe⟩
    have := hole_reflection hAm hBm hxe 0 x hx.1
    simp only [sub_zero, sub_self, zero_add] at this
    simp only [φ]
    linarith
  have hRψ : ∀ y ∈ R, 0 ≤ ψ y := by
    rintro y ⟨hy, e, hye⟩
    have := hole_reflection hAm hBm hye y (N - y) (by linarith [hy.2])
    rw [show M + y - y - (N - y) = M - N + y by ring, show M + y - y = M by ring,
      show y + (N - y) = N by ring] at this
    simp only [ψ]
    linarith
  have hφψ : ∀ z ∈ Icc 0 N, φ z + ψ z < 0 := by
    intro z hz
    have hA2 := holes_pair_le (X := A) hAm (a₁ := 0) (b₁ := z) (a₂ := M - N + z) (b₂ := M)
      (a := 0) (b := M) (c := M - N + z) (d := z)
      (union_subset (Icc_subset_Icc le_rfl (by linarith [hz.2])) (Icc_subset_Icc (by linarith [hz.1]) le_rfl))
      (fun t ht => ⟨ht.2.1, ht.1.2⟩)
    have hB2 := holes_pair_le (X := B) hBm (a₁ := 0) (b₁ := z) (a₂ := z) (b₂ := N)
      (a := 0) (b := N) (c := z) (d := z)
      (union_subset (Icc_subset_Icc le_rfl hz.2) (Icc_subset_Icc hz.1 le_rfl))
      (fun t ht => ⟨ht.2.1, ht.1.2⟩)
    rw [show z - (M - N + z) = N - M by ring, max_eq_right (by linarith)] at hA2
    rw [sub_self, max_self] at hB2
    simp only [φ, ψ]
    nlinarith
  have hLR : Disjoint L R := by
    refine Set.disjoint_left.2 fun z hzL hzR => ?_
    have := hφψ z hzL.1
    linarith [hLφ z hzL, hRψ z hzR]
  have hinj := holes_off_LR_le hA hB hN hNM h0 h1 hAI hBI hM hLR
  -- the extreme missing points
  set eS := sSup (L ∪ {0})
  set cS := sInf (R ∪ {N})
  have hLbdd : BddAbove (L ∪ {0}) := ⟨N, by
    rintro x (hx | hx)
    · exact hx.1.2
    · rw [mem_singleton_iff.1 hx]; exact hN⟩
  have hRbdd : BddBelow (R ∪ {N}) := ⟨0, by
    rintro y (hy | hy)
    · exact hy.1.1
    · rw [mem_singleton_iff.1 hy]; exact hN⟩
  have hLne : (L ∪ {0}).Nonempty := ⟨0, Or.inr rfl⟩
  have hRne : (R ∪ {N}).Nonempty := ⟨N, Or.inr rfl⟩
  have he0 : 0 ≤ eS := le_csSup hLbdd (Or.inr rfl)
  have heN : eS ≤ N := csSup_le hLne (by
    rintro x (hx | hx)
    · exact hx.1.2
    · rw [mem_singleton_iff.1 hx]; exact hN)
  have hc0 : 0 ≤ cS := le_csInf hRne (by
    rintro y (hy | hy)
    · exact hy.1.1
    · rw [mem_singleton_iff.1 hy]; exact hN)
  have hcN : cS ≤ N := csInf_le hRbdd (Or.inr rfl)
  have hLe : ∀ x ∈ L, x ≤ eS := fun x hx => le_csSup hLbdd (Or.inl hx)
  have hRc : ∀ y ∈ R, cS ≤ y := fun y hy => csInf_le hRbdd (Or.inl hy)
  -- the hole inequalities at `eS` and `cS`
  have hleft : n * eS ≤ holes A (Icc 0 eS) + holes B (Icc 0 eS) := by
    have : eS ≤ (holes A (Icc 0 eS) + holes B (Icc 0 eS)) / n := by
      refine csSup_le hLne ?_
      rintro x (hx | hx)
      · rw [le_div_iff₀ hn]
        have h1 := hLφ x hx
        have h2 := holes_mono A (Icc_subset_Icc le_rfl (hLe x hx)) (fI 0 eS)
        have h3 := holes_mono B (Icc_subset_Icc le_rfl (hLe x hx)) (fI 0 eS)
        simp only [φ] at h1
        linarith
      · rw [mem_singleton_iff.1 hx]
        exact div_nonneg (add_nonneg (holes_nonneg _ _) (holes_nonneg _ _)) hn.le
    rw [le_div_iff₀ hn] at this
    linarith
  have hright : n * (N - cS) ≤ holes A (Icc (M - N + cS) M) + holes B (Icc cS N) := by
    have : N - (holes A (Icc (M - N + cS) M) + holes B (Icc cS N)) / n ≤ cS := by
      refine le_csInf hRne ?_
      rintro y (hy | hy)
      · have h1 := hRψ y hy
        have h2 := holes_mono A (Icc_subset_Icc (show M - N + cS ≤ M - N + y by linarith [hRc y hy])
          (le_refl M)) (fI (M - N + cS) M)
        have h3 := holes_mono B (Icc_subset_Icc (hRc y hy) le_rfl) (fI cS N)
        simp only [ψ] at h1
        have : n * (N - y) ≤ holes A (Icc (M - N + cS) M) + holes B (Icc cS N) := by linarith
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hn]
        linarith
      · rw [mem_singleton_iff.1 hy]
        have := div_nonneg (add_nonneg (holes_nonneg A (Icc (M - N + cS) M))
          (holes_nonneg B (Icc cS N))) hn.le
        linarith
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hn] at this
    linarith
  -- the closed sets `{φ ≥ 0}`, `{ψ ≥ 0}` in `[0, N]`
  set Φp := Icc 0 N ∩ {x | 0 ≤ φ x}
  set Ψp := Icc 0 N ∩ {y | 0 ≤ ψ y}
  have hΦc : IsCompact Φp := isCompact_Icc.inter_right (isClosed_le continuous_const hφc)
  have hΨc : IsCompact Ψp := isCompact_Icc.inter_right (isClosed_le continuous_const hψc)
  -- `eS ≤ cS`
  have hec : eS ≤ cS := by
    by_contra hlt
    have hlt := not_le.1 hlt
    obtain ⟨x, hx, hcx⟩ := exists_lt_of_lt_csSup hLne hlt
    have hxL : x ∈ L := by
      rcases hx with hx | hx
      · exact hx
      · exact absurd (mem_singleton_iff.1 hx ▸ hcx) (not_lt.2 hc0)
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hRne hcx
    have hyR : y ∈ R := by
      rcases hy with hy | hy
      · exact hy
      · exact absurd (mem_singleton_iff.1 hy ▸ hyx) (not_lt.2 hxL.1.2)
    -- closest pair
    set S₁ := Φp ∩ Icc y N
    have hS₁c : IsCompact S₁ := hΦc.inter_right isClosed_Icc
    have hS₁ne : S₁.Nonempty := ⟨x, ⟨hxL.1, hLφ x hxL⟩, hyx.le, hxL.1.2⟩
    set x' := sInf S₁
    have hx' : x' ∈ S₁ := hS₁c.sInf_mem hS₁ne
    set S₂ := Ψp ∩ Icc y x'
    have hS₂c : IsCompact S₂ := hΨc.inter_right isClosed_Icc
    have hS₂ne : S₂.Nonempty := ⟨y, ⟨hyR.1, hRψ y hyR⟩, le_rfl, hx'.2.1⟩
    set y' := sSup S₂
    have hy' : y' ∈ S₂ := hS₂c.sSup_mem hS₂ne
    have hyx' : y' < x' := by
      refine lt_of_le_of_ne hy'.2.2 fun h => ?_
      have := hφψ x' hx'.1.1
      have h1 : 0 ≤ φ x' := hx'.1.2
      have h2 : 0 ≤ ψ y' := hy'.1.2
      rw [h] at h2
      linarith
    have hgap : Ioo y' x' ⊆ Icc 0 N \ (L ∪ R) := by
      intro z hz
      have hz0 : 0 ≤ z := by linarith [hy'.1.1.1, hz.1]
      have hzN : z ≤ N := by linarith [hx'.1.1.2, hz.2]
      refine ⟨⟨hz0, hzN⟩, ?_⟩
      rintro (hzL | hzR)
      · have : x' ≤ z := csInf_le hS₁c.bddBelow ⟨⟨hzL.1, hLφ z hzL⟩, by linarith [hy'.2.1, hz.1], hzN⟩
        linarith [hz.2]
      · have : z ≤ y' := le_csSup hS₂c.bddAbove ⟨⟨hzR.1, hRψ z hzR⟩, by linarith [hy'.2.1, hz.1],
          hz.2.le⟩
        linarith [hz.1]
    -- the two hole inequalities and the overlaps
    have h1 : 0 ≤ φ x' := hx'.1.2
    have h2 : 0 ≤ ψ y' := hy'.1.2
    have hy'0 : 0 ≤ y' := hy'.1.1.1
    have hx'N : x' ≤ N := hx'.1.1.2
    have hA2 := holes_pair_le (X := A) hAm (a₁ := 0) (b₁ := x') (a₂ := M - N + y') (b₂ := M)
      (a := 0) (b := M) (c := M - N + y') (d := x')
      (union_subset (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl))
      (fun t ht => ⟨ht.2.1, ht.1.2⟩)
    have hmax : max (x' - (M - N + y')) 0 ≤ x' - y' := max_le (by linarith) (by linarith)
    have hB2 : holes B (Icc 0 x') + holes B (Icc y' N) =
        holes B (Icc 0 N) + holes B (Icc y' x') := by
      rw [← holes_union_add_inter hBm measurableSet_Icc (fI _ _) (fI _ _)]
      congr 2
      · ext t; simp only [mem_union, mem_Icc]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
        · rintro ⟨h1, h2⟩
          by_cases ht : t ≤ x'
          · exact Or.inl ⟨h1, ht⟩
          · exact Or.inr ⟨by linarith [not_le.1 ht], h2⟩
      · ext t; simp only [mem_inter_iff, mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1, by linarith⟩
    have hBgap : holes B (Icc y' x') ≤
        rawMass (A + B) - rawMass B - n * M := by
      refine le_trans ?_ hinj
      refine (holes_le_of_subset_union_null B (J' := Ioo y' x') (Z := {y', x'}) ?_
        ((Set.toFinite _).measure_zero _) measure_Ioo_lt_top.ne).trans ?_
      · intro t ht
        by_cases h : t = y' ∨ t = x'
        · exact Or.inr h
        · simp only [not_or] at h
          exact Or.inl ⟨lt_of_le_of_ne ht.1 (Ne.symm h.1), lt_of_le_of_ne ht.2 h.2⟩
      · refine Finset.sum_le_sum fun g _ => ENNReal.toReal_mono
          (ne_top_of_le_ne_top (fI 0 N) (measure_mono (sdiff_subset.trans sdiff_subset))) ?_
        refine measure_mono fun t ht => ⟨⟨(hgap ht.1).1, ht.2⟩, (hgap ht.1).2⟩
    simp only [φ, ψ] at h1 h2
    have := mul_le_mul_of_nonneg_left hmax hn.le
    linarith
  -- the length
  have hA3 := holes_pair_le (X := A) hAm (a₁ := 0) (b₁ := eS) (a₂ := M - N + cS) (b₂ := M)
    (a := 0) (b := M) (c := M - N + cS) (d := eS)
    (union_subset (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl))
    (fun t ht => ⟨ht.2.1, ht.1.2⟩)
  have hB3 := holes_pair_le (X := B) hBm (a₁ := 0) (b₁ := eS) (a₂ := cS) (b₂ := N)
    (a := 0) (b := N) (c := cS) (d := eS)
    (union_subset (Icc_subset_Icc le_rfl heN) (Icc_subset_Icc hc0 le_rfl))
    (fun t ht => ⟨ht.2.1, ht.1.2⟩)
  rw [max_eq_right (by linarith)] at hA3
  rw [max_eq_right (by linarith)] at hB3
  have hlen : rawMass A + rawMass B ≤ n * (M + cS - eS) := by nlinarith
  -- the full columns
  set G := {x : ℝ | ∀ e, (x, e) ∈ T}
  have hGc : IsClosed G := by
    have : G = ⋂ e, stripSlice T e := by ext x; simp [G, stripSlice]
    rw [this]
    exact isClosed_iInter fun e => (isCompact_stripSlice_add hA hB e).isClosed
  have hIoo : Ioo eS (M + cS) ⊆ G := by
    intro x hx e
    by_cases hxN : x ≤ N
    · by_contra hxe
      have : x ≤ eS := hLe x ⟨⟨by linarith [hx.1], hxN⟩, e, hxe⟩
      linarith [hx.1]
    · by_cases hxM : x ≤ M
      · exact middle_full hA hB hN hNM hAI hBI hM ⟨(not_le.1 hxN).le, hxM⟩ e
      · by_contra hxe
        have : cS ≤ x - M := hRc (x - M) ⟨⟨by linarith [not_le.1 hxM], by linarith [hx.2]⟩, e,
          by simpa using hxe⟩
        linarith [hx.2]
  have hIcc : Icc eS (M + cS) ⊆ G := by
    rcases lt_or_eq_of_le (show eS ≤ M + cS by linarith) with hlt | heq
    · rw [← closure_Ioo hlt.ne]
      exact closure_minimal hIoo hGc
    · intro x hx e
      have hx' : x = eS := le_antisymm (heq ▸ hx.2) hx.1
      exact middle_full hA hB hN hNM hAI hBI hM ⟨by linarith, by linarith⟩ e
  refine ⟨eS, ?_⟩
  rintro ⟨x, e⟩ ⟨hx, -⟩
  refine hIcc ⟨hx.1, ?_⟩ e
  have : (rawMass A + rawMass B) / n ≤ M + cS - eS := by rw [div_le_iff₀ hn]; linarith
  linarith [hx.2]

end CirclePlan
