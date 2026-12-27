import P.Kneser.StripClass
import P.Kneser.CompactKneser

/-!
# The larger span (finite/strip.md l.22–92)

`CirclePlan.larger_span`: if `A ⊆ [0, M] × F` has points over `0` and `M`, `B ⊆ [0, M] × F`, the
sheet differences generate `F` and `s − a − b < min(a, b)` (raw units: Lebesgue × counting), then
`|F|·M ≤ μ(A + B) − μ(B)`, i.e. `M ≤ s − b = a + d` in normalized units.

Assembly: quotient by `(M, f₁ − f₀)` (`stripQuot`), the multiplicity inequality, image masses,
Kneser on `ℝ/(rM)ℤ × F/⟨f⟩` (`compact_kneser_mass`), finite Kneser on the occupied sheets in `F`,
classes modulo the stabilizer, the class sumset inequality, and the counting core `strip_count`.
-/

open MeasureTheory Set Pointwise

noncomputable section

namespace CirclePlan

open scoped Classical Finset

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
lemma sum_classMass {G' : Type*} [AddCommGroup G'] [Fintype G'] (c : F →+ G') (X : Set (ℝ × F)) :
    ∑ i, classMass c X i = rawMass X :=
  Finset.sum_fiberwise Finset.univ c _

omit [DecidableEq F] in
lemma sum_classMass_sheets {G' : Type*} [AddCommGroup G'] [Fintype G'] (c : F →+ G')
    (X : Set (ℝ × F)) :
    ∑ i ∈ (Finset.univ.filter fun e => (stripSlice X e).Nonempty).image c, classMass c X i =
      rawMass X := by
  rw [← sum_classMass c X]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  unfold classMass
  refine Finset.sum_eq_zero fun e he => ?_
  have hce := (Finset.mem_filter.1 he).2
  have : stripSlice X e = ∅ := by
    by_contra hne
    exact hi (Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Set.ne_empty_iff_nonempty.1 hne⟩, hce⟩)
  simp [this]

omit [DecidableEq F] in
lemma classMass_nonneg {G' : Type*} [AddCommGroup G'] (c : F →+ G') (X : Set (ℝ × F)) (i : G') :
    0 ≤ classMass c X i :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- a class of the quotient by the subgroup `K = H` has at most `#H` sheets -/
lemma card_class_le {H : Finset F} {K : AddSubgroup F} (hH : (H : Set F) = K) (i : F ⧸ K) :
    #(Finset.univ.filter fun e => QuotientAddGroup.mk' K e = i) ≤ #H := by
  by_cases hi : ∃ e0, QuotientAddGroup.mk' K e0 = i
  · obtain ⟨e0, rfl⟩ := hi
    calc _ ≤ #(e0 +ᵥ H) := by
          refine Finset.card_le_card fun e he => ?_
          have he' := (Finset.mem_filter.1 he).2
          rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at he'
          refine Finset.mem_vadd_finset.2 ⟨-e0 + e, ?_, by rw [vadd_eq_add]; abel⟩
          rw [← Finset.mem_coe, hH]
          have := K.neg_mem he'
          rwa [neg_add_rev, neg_neg] at this
      _ = #H := Finset.card_vadd_finset _ _
  · simp only [not_exists] at hi
    rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e _ => hi e)]
    exact Nat.zero_le _

omit [AddCommGroup F] [Fintype F] [DecidableEq F] in
lemma volume_stripSlice_le {X : Set (ℝ × F)} {M : ℝ} (hM : 0 ≤ M) (hXI : ∀ e, stripSlice X e ⊆ Icc 0 M)
    (e : F) : (volume (stripSlice X e)).toReal ≤ M := by
  have := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono (hXI e))
  rwa [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), sub_zero] at this

omit [DecidableEq F] in
lemma rawMass_le_card_mul {X : Set (ℝ × F)} {M : ℝ} (hM : 0 ≤ M)
    (hXI : ∀ e, stripSlice X e ⊆ Icc 0 M) :
    rawMass X ≤ #(Finset.univ.filter fun e => (stripSlice X e).Nonempty) * M := by
  unfold rawMass
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => (stripSlice X e).Nonempty)]
  have h0 : ∑ e ∈ Finset.univ.filter (fun e => ¬ (stripSlice X e).Nonempty),
      (volume (stripSlice X e)).toReal = 0 :=
    Finset.sum_eq_zero fun e he => by
      rw [not_nonempty_iff_eq_empty.1 (Finset.mem_filter.1 he).2]; simp
  rw [h0, add_zero]
  calc _ ≤ ∑ e ∈ Finset.univ.filter (fun e => (stripSlice X e).Nonempty), M :=
        Finset.sum_le_sum fun e _ => volume_stripSlice_le hM hXI e
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **The larger span** (finite/strip.md l.22–92), raw units. -/
theorem larger_span {A B : Set (ℝ × F)} (hA : IsStripArcUnion A) (hB : IsStripArcUnion B)
    (hBne : B.Nonempty)
    (hgen : AddSubgroup.closure ((stripSheets A - stripSheets A) ∪ (stripSheets B - stripSheets B))
      = ⊤)
    {M : ℝ} (hM : 0 < M) {f₀ f₁ : F} (h0 : ((0 : ℝ), f₀) ∈ A) (h1 : (M, f₁) ∈ A)
    (hAI : ∀ e, stripSlice A e ⊆ Icc 0 M) (hBI : ∀ e, stripSlice B e ⊆ Icc 0 M)
    (hd : rawMass (A + B) - rawMass A - rawMass B < min (rawMass A) (rawMass B)) :
    (Fintype.card F : ℝ) * M ≤ rawMass (A + B) - rawMass B := by
  by_contra hcon
  have hcon := not_le.1 hcon
  set Sr := rawMass (A + B) with hSr
  set Ar := rawMass A with hAr'
  set Br := rawMass B with hBr'
  set f := f₁ - f₀
  set N := AddSubgroup.zmultiples f
  have hr : 0 < addOrderOf f := addOrderOf_pos f
  have hL : 0 < (addOrderOf f : ℝ) * M := mul_pos (by exact_mod_cast hr) hM
  have : Fact (0 < (addOrderOf f : ℝ) * M) := ⟨hL⟩
  obtain ⟨χ, hχ⟩ := exists_chi M f
  set Φ := stripQuot χ N
  have hlam : Φ (M, f) = 0 := by
    rw [stripQuot_apply, hχ, ← AddCircle.coe_add, add_neg_cancel, AddCircle.coe_zero]
    simp [N]
  -- the multiplicity inequality and the image masses
  have hmult := multiplicity_ineq (isCompact_stripSlice_add hA hB) hM h0 h1 χ N hlam
  have himg : Φ '' (A + B) = Φ '' A + Φ '' B := Set.image_add Φ
  rw [himg] at hmult
  have hAm : ∀ e, MeasurableSet (stripSlice A e) :=
    fun e => (isCompact_stripSlice_of hA e).isClosed.measurableSet
  have hBm : ∀ e, MeasurableSet (stripSlice B e) :=
    fun e => (isCompact_stripSlice_of hB e).isClosed.measurableSet
  have hXge : Ar ≤ mass (Φ '' A) := mass_image_ge hM f χ hχ A hAm hAI
  have hYge : Br ≤ mass (Φ '' B) := mass_image_ge hM f χ hχ B hBm hBI
  have hmin := min_le_right Ar Br
  have hdef : mass (Φ '' A + Φ '' B) < mass (Φ '' A) + mass (Φ '' B) := by linarith
  have hmXY := compact_kneser_mass (isSheetArcUnion_image hA χ N) (isSheetArcUnion_image hB χ N)
    hdef
  -- the occupied sheets in `F`
  set SA := Finset.univ.filter fun e => (stripSlice A e).Nonempty
  set SB := Finset.univ.filter fun e => (stripSlice B e).Nonempty
  set Z := (N : Set F).toFinset
  have hZ : (Z : Set F) = N := Set.coe_toFinset _
  have hZcard : #Z = addOrderOf f := by
    rw [← Nat.card_zmultiples f, ← Set.ncard_coe_finset, hZ]
    rfl
  have hSAne : SA.Nonempty := ⟨f₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨0, h0⟩⟩⟩
  have hSBne : SB.Nonempty := by
    obtain ⟨⟨x, e⟩, hx⟩ := hBne
    exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x, hx⟩⟩⟩
  set P := SA + SB + Z
  have hPne : P.Nonempty := (hSAne.add hSBne).add ⟨0, by rw [← Finset.mem_coe, hZ]; exact N.zero_mem⟩
  have hsheets : sheets (Φ '' A) + sheets (Φ '' B) =
      (SA + SB).image (QuotientAddGroup.mk' N) := by
    rw [sheets_image, sheets_image, Finset.image_add]
    rfl
  have hPcard : #P = addOrderOf f * #((SA + SB).image (QuotientAddGroup.mk' N)) := by
    rw [← hZcard]
    exact Finset.card_add_eq_mul_card_image N hZ (SA + SB)
  have hMP : M * #P = mass (Φ '' A + Φ '' B) := by
    rw [hmXY, hsheets, hPcard]
    push_cast
    ring
  -- Kneser in `F`
  set Kt := P.addStab
  have hkn := Finset.add_kneser (SA + Z) SB
  rw [show SA + Z + SB = P by rw [add_right_comm]] at hkn
  have hZK : Z ⊆ Kt := by
    intro z hz
    rw [Finset.mem_addStab' hPne]
    intro x hx
    obtain ⟨y, hy, z', hz', rfl⟩ := Finset.mem_add.1 hx
    rw [show z + (y + z') = y + (z + z') by abel]
    refine Finset.add_mem_add hy ?_
    rw [← Finset.mem_coe, hZ] at hz hz' ⊢
    exact N.add_mem hz hz'
  have hZKeq : Z + Kt = Kt := by
    refine subset_antisymm ?_ (fun k hk => Finset.mem_add.2
      ⟨0, by rw [← Finset.mem_coe, hZ]; exact N.zero_mem, k, hk, zero_add k⟩)
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hz
    exact Finset.add_mem_addStab hPne (hZK ha) hb
  have hsK : SA + Z + Kt = SA + Kt := by rw [add_assoc, hZKeq]
  rw [hsK] at hkn
  set KS := P.addStabSubgroup hPne
  set cls := QuotientAddGroup.mk' KS
  set U := SA.image cls
  set V := SB.image cls
  have hcU : #(SA + Kt) = #Kt * #U := Finset.card_add_eq_mul_card_image KS rfl SA
  have hcV : #(SB + Kt) = #Kt * #V := Finset.card_add_eq_mul_card_image KS rfl SB
  have hPK : SA + SB + Kt = P := by
    rw [show SA + SB + Kt = SA + SB + (Z + Kt) by rw [hZKeq], ← add_assoc, Finset.add_addStab]
  have hcW : #P = #Kt * #(U + V) := by
    rw [← hPK, Finset.card_add_eq_mul_card_image KS rfl (SA + SB), Finset.image_add]
  have hκ : 0 < #Kt := Finset.card_pos.2 (Finset.addStab_nonempty hPne)
  rw [hcU, hcV, hcW] at hkn
  have hle1 : #U + #V ≤ #(U + V) + 1 := by
    have : #Kt * (#U + #V) ≤ #Kt * (#(U + V) + 1) := by rw [mul_add, mul_add, mul_one]; exact hkn
    exact Nat.le_of_mul_le_mul_left this hκ
  -- masses against class counts
  have hAr : Ar ≤ #(SA + Kt) * M :=
    (rawMass_le_card_mul hM.le hAI).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.subset_add_addStab hPne)) hM.le)
  have hBr : Br ≤ #(SB + Kt) * M :=
    (rawMass_le_card_mul hM.le hBI).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.subset_add_addStab hPne)) hM.le)
  rw [hcU] at hAr
  rw [hcV] at hBr
  rw [hcW] at hMP
  have hκr : (0 : ℝ) < #Kt := by exact_mod_cast hκ
  have hunit : 0 < M * #Kt := mul_pos hM hκr
  have hlt2 : (#(U + V) : ℝ) * (M * #Kt) < Ar + Br := by push_cast at hMP; nlinarith
  have hlt1 : #(U + V) < #U + #V := by
    have : (#(U + V) : ℝ) * (M * #Kt) < (#U + #V) * (M * #Kt) := by push_cast at hAr hBr; nlinarith
    exact_mod_cast lt_of_mul_lt_mul_right this hunit.le
  have hW : #(U + V) + 1 = #U + #V := by omega
  -- generation
  have hgen' : ¬ (#U = 1 ∧ #V = 1) := by
    rintro ⟨hU1, hV1⟩
    have hsub : ∀ S : Finset F, #(S.image cls) = 1 →
        ((S : Set F) - (S : Set F)) ⊆ (KS : Set F) := by
      intro S hS
      rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨c0, hc0⟩ := Finset.card_eq_one.1 hS
      have hx' : cls x = c0 := Finset.mem_singleton.1 (hc0 ▸ Finset.mem_image_of_mem cls hx)
      have hy' : cls y = c0 := Finset.mem_singleton.1 (hc0 ▸ Finset.mem_image_of_mem cls hy)
      have : cls (x - y) = 0 := by rw [map_sub, hx', hy', sub_self]
      exact (QuotientAddGroup.eq_zero_iff _).1 this
    have hA' : stripSheets A = (SA : Set F) := by ext e; simp [SA, stripSheets]
    have hB' : stripSheets B = (SB : Set F) := by ext e; simp [SB, stripSheets]
    have htop : (⊤ : AddSubgroup F) ≤ KS := by
      rw [← hgen, AddSubgroup.closure_le, hA', hB']
      exact union_subset (hsub SA hU1) (hsub SB hV1)
    have hPu : P = Finset.univ := by
      refine Finset.eq_univ_of_forall fun e => ?_
      obtain ⟨p0, hp0⟩ := id hPne
      have hk : e - p0 ∈ Kt := htop (AddSubgroup.mem_top (e - p0))
      have := (Finset.mem_addStab' hPne).1 hk p0 hp0
      rwa [sub_add_cancel] at this
    have : (Fintype.card F : ℝ) * M ≤ Sr - Br := by
      rw [← Finset.card_univ, ← hPu]
      have := hMP
      push_cast at this hcW ⊢
      rw [hcW]
      nlinarith
    linarith
  -- the counting core
  have hsA : ∑ i ∈ SA.image cls, classMass cls A i = Ar := by convert sum_classMass_sheets cls A
  have hsB : ∑ i ∈ SB.image cls, classMass cls B i = Br := by convert sum_classMass_sheets cls B
  refine strip_count (G := F ⧸ KS) (Finset.Nonempty.image hSAne cls) (Finset.Nonempty.image hSBne cls)
    (fun i => classMass cls A i / (M * #Kt)) (fun j => classMass cls B j / (M * #Kt))
    (fun z => classMass cls (A + B) z / (M * #Kt)) (Sr / (M * #Kt)) ?_ ?_ ?_ ?_ hW hgen' ?_ ?_ ?_
  · intro i _
    refine ⟨div_nonneg (classMass_nonneg _ _ _) hunit.le, (div_le_one hunit).2 ?_⟩
    have hc : ((#(Finset.univ.filter fun e => cls e = i) : ℕ) : ℝ) ≤ #Kt := by
      exact_mod_cast card_class_le rfl i
    unfold classMass
    refine (Finset.sum_le_card_nsmul _ _ M fun e _ => volume_stripSlice_le hM.le hAI e).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hM.le
    convert hc using 3
    ext e
    simp
  · intro j _
    refine ⟨div_nonneg (classMass_nonneg _ _ _) hunit.le, (div_le_one hunit).2 ?_⟩
    have hc : ((#(Finset.univ.filter fun e => cls e = j) : ℕ) : ℝ) ≤ #Kt := by
      exact_mod_cast card_class_le rfl j
    unfold classMass
    refine (Finset.sum_le_card_nsmul _ _ M fun e _ => volume_stripSlice_le hM.le hBI e).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hM.le
    convert hc using 3
    ext e
    simp
  · intro i hi j hj
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hj
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hunit.le
    exact class_sum_ge cls hA hB ⟨e, rfl, (Finset.mem_filter.1 he).2⟩
      ⟨g, rfl, (Finset.mem_filter.1 hg).2⟩
  · rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hunit.le
    rw [hSr, ← sum_classMass cls (A + B)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun z _ _ => classMass_nonneg _ _ _
  · rw [← Finset.sum_div, ← Finset.sum_div, hsA, hsB,
      min_div_div_right hunit.le, ← add_div, ← add_div]
    exact div_lt_div_of_pos_right (by linarith) hunit
  · rw [← Finset.sum_div, ← Finset.sum_div, hsA, hsB, ← add_div,
      lt_div_iff₀ hunit]
    exact hlt2
  · rw [← Finset.sum_div, hsB, div_add' _ _ _ hunit.ne',
      div_le_div_iff_of_pos_right hunit]
    push_cast at hMP
    nlinarith

end CirclePlan
