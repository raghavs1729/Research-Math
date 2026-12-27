import P.Kneser.RectSI

/-!
# One shortening step of the rectification (PROOF.md l.80–87)

`rect_step`: for a shortening `δ > 0` small enough that the shortened trio is still strict, the
strip theorem applied to the lifted shortened lists gives
* every lifted arc of `A` lies within `1 − c − b + 2m₂δ + 2hδ` of every other (span bound),
* the same for `B`,
* `h·(C ∪ pts)` lies in a closed arc of length `1 − a − b + 2(m₁+m₂)δ` (the long interval of the
  sum, on all sheets, is avoided by `−(C ∪ pts)`).
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Circle

open CirclePlan

lemma mem_arc_of_not_mem_arc {w : 𝕋} {Q L : ℝ}
    (hw : w ∉ ((↑) : ℝ → 𝕋) '' Icc (Q - L) Q) : w ∈ ((↑) : ℝ → 𝕋) '' Icc Q (Q + (1 - L)) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective w
  set t' := toIcoMod one_pos Q t
  have ht' : t' ∈ Ico Q (Q + 1) := toIcoMod_mem_Ico one_pos Q t
  have hcoe : ((t' : ℝ) : 𝕋) = (t : 𝕋) := by
    rw [coe_eq_coe_iff_int]
    obtain ⟨n, hn⟩ : ∃ n : ℤ, t' = t - n • (1 : ℝ) := ⟨toIcoDiv one_pos Q t, rfl⟩
    exact ⟨-n, by rw [hn]; simp⟩
  by_cases hle : t' ≤ Q + (1 - L)
  · exact ⟨t', ⟨ht'.1, hle⟩, hcoe⟩
  · exfalso
    apply hw
    refine ⟨t' - 1, ⟨by linarith, by linarith [ht'.2]⟩, ?_⟩
    rw [← hcoe, AddCircle.coe_sub]
    simp

lemma psi_image_add {h : ℕ} (hh : 0 < h) (c c' : ℝ) (X Y : Set (ℝ × ZMod h)) :
    psi h (c + c') '' (X + Y) = psi h c '' X + psi h c' '' Y := by
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, (psi_add hh c c' p q).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨p + q, ⟨p, hp, q, hq, rfl⟩, psi_add hh c c' p q⟩

lemma ArcList.isCompact_toSet {m : ℕ} (X : ArcList m) : IsCompact X.toSet :=
  isCompact_iUnion fun _ => isCompact_Icc.image (AddCircle.continuous_mk' 1)

/-- **One shortening step.** -/
theorem rect_step {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (pts : Finset 𝕋) (havoid : (0 : 𝕋) ∉ T.A.interiorSet + T.B.interiorSet + (T.C.toSet ∪ pts))
    {h : ℕ} (hh : 0 < h) {cA cB u v : ℝ} (huv : u + v < 1) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (kA : Fin m₁ → ℤ) (hkA : ∀ i, 0 ≤ h * T.A.b i - h * cA - kA i ∧ h * T.A.e i - h * cA - kA i ≤ u)
    (kB : Fin m₂ → ℤ) (hkB : ∀ i, 0 ≤ h * T.B.b i - h * cB - kB i ∧ h * T.B.e i - h * cB - kB i ≤ v)
    (hgen : AddSubgroup.closure (((range fun i => (kA i : ZMod h)) - range fun i => (kA i : ZMod h)) ∪
      ((range fun i => (kB i : ZMod h)) - range fun i => (kB i : ZMod h))) = ⊤)
    {δ : ℝ} (hδ : 0 < δ) (hδA : ∀ i, 2 * δ < T.A.width i) (hδB : ∀ i, 2 * δ < T.B.width i)
    (hstr : T.deficit + 2 * (m₁ + m₂) * δ < min (T.A.mass - 2 * m₁ * δ) (T.B.mass - 2 * m₂ * δ)) :
    (∀ i₀ i₁, (h * T.A.e i₁ - h * cA - kA i₁) - (h * T.A.b i₀ - h * cA - kA i₀) ≤
      1 - T.C.mass - T.B.mass + 2 * m₂ * δ + 2 * h * δ) ∧
    (∀ i₀ i₁, (h * T.B.e i₁ - h * cB - kB i₁) - (h * T.B.b i₀ - h * cB - kB i₀) ≤
      1 - T.C.mass - T.A.mass + 2 * m₁ * δ + 2 * h * δ) ∧
    (∃ q : ℝ, dil h (T.C.toSet ∪ pts) ⊆
      ((↑) : ℝ → 𝕋) '' Icc q (q + (1 - T.A.mass - T.B.mass + 2 * (m₁ + m₂) * δ))) := by
  have : NeZero h := ⟨hh.ne'⟩
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  set A' := T.A.shorten δ hδ.le hδA
  set B' := T.B.shorten δ hδ.le hδB
  have hkA' : ∀ i, 0 ≤ h * A'.b i - h * cA - kA i ∧ h * A'.e i - h * cA - kA i ≤ u := by
    intro i
    simp only [A', ArcList.shorten]
    constructor <;> nlinarith [(hkA i).1, (hkA i).2]
  have hkB' : ∀ i, 0 ≤ h * B'.b i - h * cB - kB i ∧ h * B'.e i - h * cB - kB i ≤ v := by
    intro i
    simp only [B', ArcList.shorten]
    constructor <;> nlinarith [(hkB i).1, (hkB i).2]
  set SA := liftSI A' h hh cA kA
  set SB := liftSI B' h hh cB kB
  have hmA : stripMass SA.toSet = T.A.mass - 2 * m₁ * δ := by
    rw [stripMass_liftSI A' hh cA u (by linarith) kA hkA', ArcList.mass_shorten]; ring
  have hmB : stripMass SB.toSet = T.B.mass - 2 * m₂ * δ := by
    rw [stripMass_liftSI B' hh cB v (by linarith) kB hkB', ArcList.mass_shorten]; ring
  -- the sum
  have hZsub : ∀ j, stripSlice (SA.toSet + SB.toSet) j ⊆ Icc 0 (u + v) := by
    intro j
    rw [stripSlice_add]
    refine iUnion_subset fun e => ?_
    rintro _ ⟨s, hs, t, ht, rfl⟩
    have h1 := liftSI_subset A' hh cA u kA hkA' e hs
    have h2 := liftSI_subset B' hh cB v kB hkB' _ ht
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hvol := volume_psi_image (h := h) (cA + cB) (u + v) huv hZsub
    (fun j => (isCompact_stripSlice_add SA.isStripArcUnion SB.isStripArcUnion j).isClosed.measurableSet)
  rw [psi_image_add hh, psi_image_liftSI, psi_image_liftSI] at hvol
  -- avoidance bounds the sum
  have hint : A'.toSet + B'.toSet ⊆ T.A.interiorSet + T.B.interiorSet :=
    Set.add_subset_add (T.A.shorten_subset_interior hδ hδA) (T.B.shorten_subset_interior hδ hδB)
  have hnot : ∀ y ∈ T.C.toSet ∪ (pts : Set 𝕋), -y ∉ T.A.interiorSet + T.B.interiorSet := by
    intro y hy hy'
    apply havoid
    exact ⟨-y, hy', y, hy, neg_add_cancel y⟩
  have hdisj : Disjoint (A'.toSet + B'.toSet) (-(T.C.toSet ∪ (pts : Set 𝕋))) := by
    refine Set.disjoint_left.2 fun z hz hz' => hnot (-z) hz' ?_
    rw [neg_neg]; exact hint hz
  have hSm : MeasurableSet (A'.toSet + B'.toSet) :=
    (A'.isCompact_toSet.add B'.isCompact_toSet).isClosed.measurableSet
  have hle1 : volume (A'.toSet + B'.toSet) + ENNReal.ofReal T.C.mass ≤ 1 := by
    calc volume (A'.toSet + B'.toSet) + ENNReal.ofReal T.C.mass
        ≤ volume (A'.toSet + B'.toSet) + volume (-(T.C.toSet ∪ (pts : Set 𝕋))) := by
          refine add_le_add le_rfl ?_
          rw [Measure.measure_neg, ← T.C.volume_toSet]
          exact measure_mono subset_union_left
      _ = volume ((A'.toSet + B'.toSet) ∪ -(T.C.toSet ∪ (pts : Set 𝕋))) :=
          (measure_union' hdisj hSm).symm
      _ ≤ volume (univ : Set 𝕋) := measure_mono (subset_univ _)
      _ = 1 := by rw [AddCircle.measure_univ]; simp
  have hs : stripMass (SA.toSet + SB.toSet) + T.C.mass ≤ 1 := by
    have hc0 : 0 ≤ T.C.mass := Finset.sum_nonneg fun i _ => (T.C.width_pos i).le
    have hs0 : 0 ≤ stripMass (SA.toSet + SB.toSet) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Nat.cast_nonneg _)
    rw [hvol, ← ENNReal.ofReal_add hs0 hc0] at hle1
    have := (ENNReal.ofReal_le_one).1 hle1
    exact this
  -- the strip theorem
  have hgen' : AddSubgroup.closure ((stripSheets SA.toSet - stripSheets SA.toSet) ∪
      (stripSheets SB.toSet - stripSheets SB.toSet)) = ⊤ := by
    rw [← SA.sheets_eq, ← SB.sheets_eq, sheets_liftSI, sheets_liftSI]; exact hgen
  have hSAne : SA.pieces.Nonempty := Finset.Nonempty.image ⟨⟨0, hm₁⟩, Finset.mem_univ _⟩ _
  have hSBne : SB.pieces.Nonempty := Finset.Nonempty.image ⟨⟨0, hm₂⟩, Finset.mem_univ _⟩ _
  have hdd : stripMass (SA.toSet + SB.toSet) - stripMass SA.toSet - stripMass SB.toSet <
      min (stripMass SA.toSet) (stripMass SB.toSet) := by
    rw [hmA, hmB]
    unfold Trio.deficit at hstr
    have := min_le_left (T.A.mass - 2 * m₁ * δ) (T.B.mass - 2 * m₂ * δ)
    have := min_le_right (T.A.mass - 2 * m₁ * δ) (T.B.mass - 2 * m₂ * δ)
    rw [lt_min_iff] at hstr ⊢
    constructor <;> linarith [hstr.1, hstr.2]
  obtain ⟨hspA, hspB, x, hx⟩ := strip_theorem SA.isStripArcUnion SB.isStripArcUnion
    (SA.toSet_nonempty hSAne) (SB.toSet_nonempty hSBne) hgen' hdd
  rw [hmB] at hspA
  rw [hmA] at hspB
  rw [hmA, hmB] at hx
  refine ⟨?_, ?_, ?_⟩
  · -- span of `A`
    intro i₀ i₁
    have hc := isCompact_fst_image SA.isStripArcUnion
    have p₀ : h * A'.b i₀ - h * cA - kA i₀ ∈ Prod.fst '' SA.toSet :=
      ⟨(_, (kA i₀ : ZMod h)), mem_liftSI.2 ⟨i₀, ⟨le_rfl, by nlinarith [A'.pos i₀]⟩, rfl⟩, rfl⟩
    have p₁ : h * A'.e i₁ - h * cA - kA i₁ ∈ Prod.fst '' SA.toSet :=
      ⟨(_, (kA i₁ : ZMod h)), mem_liftSI.2 ⟨i₁, ⟨by nlinarith [A'.pos i₁], le_rfl⟩, rfl⟩, rfl⟩
    have e1 := csInf_le hc.bddBelow p₀
    have e2 := le_csSup hc.bddAbove p₁
    have : hspan SA.toSet = sSup (Prod.fst '' SA.toSet) - sInf (Prod.fst '' SA.toSet) := rfl
    simp only [A', ArcList.shorten] at e1 e2
    linarith
  · -- span of `B`
    intro i₀ i₁
    have hc := isCompact_fst_image SB.isStripArcUnion
    have p₀ : h * B'.b i₀ - h * cB - kB i₀ ∈ Prod.fst '' SB.toSet :=
      ⟨(_, (kB i₀ : ZMod h)), mem_liftSI.2 ⟨i₀, ⟨le_rfl, by nlinarith [B'.pos i₀]⟩, rfl⟩, rfl⟩
    have p₁ : h * B'.e i₁ - h * cB - kB i₁ ∈ Prod.fst '' SB.toSet :=
      ⟨(_, (kB i₁ : ZMod h)), mem_liftSI.2 ⟨i₁, ⟨by nlinarith [B'.pos i₁], le_rfl⟩, rfl⟩, rfl⟩
    have e1 := csInf_le hc.bddBelow p₀
    have e2 := le_csSup hc.bddAbove p₁
    have : hspan SB.toSet = sSup (Prod.fst '' SB.toSet) - sInf (Prod.fst '' SB.toSet) := rfl
    simp only [B', ArcList.shorten] at e1 e2
    linarith
  · -- the third list
    set L := T.A.mass - 2 * m₁ * δ + (T.B.mass - 2 * m₂ * δ)
    set P := h * (cA + cB) + x
    refine ⟨-P, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hw : -((h • y : 𝕋)) ∉ ((↑) : ℝ → 𝕋) '' Icc P (P + L) := by
      rintro ⟨r, hr, hre⟩
      obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (-y)
      have hzr : ((h * z : ℝ) : 𝕋) = (r : 𝕋) := by
        rw [hre, ← smul_neg, ← hz]
        show ((h * z : ℝ) : 𝕋) = h • (z : 𝕋)
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
      obtain ⟨n, hn⟩ := coe_eq_coe_iff_int.1 hzr
      have hmem : (r - h * (cA + cB), (n : ZMod h)) ∈ SA.toSet + SB.toSet :=
        hx ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, mem_univ _⟩
      have hps := mem_image_of_mem (psi h (cA + cB)) hmem
      rw [psi_image_add hh, psi_image_liftSI, psi_image_liftSI, psi_intCast hh] at hps
      have : ((cA + cB + (r - h * (cA + cB) + n) / h : ℝ) : 𝕋) = -y := by
        rw [← hz]
        congr 1
        field_simp
        linarith
      rw [this] at hps
      exact hnot y hy (hint hps)
    have hw' : (h • y : 𝕋) ∉ ((↑) : ℝ → 𝕋) '' Icc (-P - L) (-P) := by
      rintro ⟨r, hr, hre⟩
      apply hw
      refine ⟨-r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩
      rw [AddCircle.coe_neg, hre]
    have := mem_arc_of_not_mem_arc hw'
    convert this using 3
    simp only [L]
    ring

end Circle
