import P.QE2.AbsMono

/-!
# QE2/AbsChain — `Q37GenericA`, `Q37IncidenceLA`, `Q37Strong` over the cover's own `F` (see `QE2/AbsDefs.lean`)
-/

open MvPolynomial Module

noncomputable section

namespace Circle.QE2

open Circle Circle.QB Circle.QE
open scoped Classical

variable {m₁ m₂ m₃ : ℕ}

/-- **`Q37Generic2A` from the three inputs** (`q37Generic2_of`, same proof) -/
theorem q37Generic2A_of (h35 : Q35Generic) (hph : Q36Phases) (hmon : Q36MonodromyA) : Q37Generic2A := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD hAbs
  obtain ⟨q₁, Q₁, hq₁, h1⟩ := h35 hQU QM S3 l hW d F hCD
  obtain ⟨q₂, Q₂, hq₂, h2⟩ := hph hQU QM S3 l hW d F hCD
  obtain ⟨q₃, Q₃, hq₃, h3⟩ := hmon hQU QM S3 l hW d F hCD hAbs
  refine ⟨q₁ * q₂ * q₃, Q₁ + Q₂ + Q₃, by positivity, fun Q hQ h4d hQ0 => ?_⟩
  obtain ⟨hQ12, hQ3⟩ := admissible_mul hQ
  obtain ⟨hQ1, hQ2⟩ := admissible_mul hQ12
  exact (((h1 Q hQ1 h4d (by omega)).and (h2 Q hQ2 h4d (by omega))).and (h3 Q hQ3 h4d (by omega))).mono
    fun ξ ⟨⟨hi, hf, hc, hd⟩, hs⟩ => ⟨hf, hc, hd, hi, hs⟩

/-- **`Q37GenericA` from `Q37Generic2A`** (`q37Generic_of2`, same proof) -/
theorem q37GenericA_of2 (h : Q37Generic2A) : Q37GenericA := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD hAbs
  obtain ⟨q₀, Q₀, hq₀, hG⟩ := h hQU QM S3 l hW d F hCD hAbs
  have hm3 := three_le_mL QM l
  obtain ⟨v₀, hv₀⟩ : ∃ v, listOf v = l := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < mL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l by omega)
    exact ⟨v, (Finset.mem_filter.1 hv).2⟩
  have hlen : 0 < QM.T.endOf v₀ - QM.T.startOf v₀ := by
    rcases v₀ with i | i | i
    · exact sub_pos.2 (QM.T.A.pos i)
    · exact sub_pos.2 (QM.T.B.pos i)
    · exact sub_pos.2 (QM.T.C.pos i)
  set Q₄ := ⌈1 / (QM.T.endOf v₀ - QM.T.startOf v₀)⌉₊
  refine ⟨q₀, Q₀ + Q₄, hq₀, fun Q hQ h4d hQ0 => ?_⟩
  have hQ4 : (Q₄ : ℝ) ≤ Q := by exact_mod_cast (show Q₄ ≤ Q by omega)
  have hdig : ⌈(Q : ℝ) * QM.T.startOf v₀⌉ ∈ fullDigits QM.T Q v₀ := by
    refine exists_digit QM.T v₀ ?_
    have h1 := Nat.le_ceil (1 / (QM.T.endOf v₀ - QM.T.startOf v₀))
    have h2 : 1 / (QM.T.endOf v₀ - QM.T.startOf v₀) ≤ Q := le_trans h1 hQ4
    rw [div_le_iff₀ hlen] at h2
    linarith
  obtain ⟨n, hn⟩ := (S3.hf l).2.2.2
  have hdQ : d ∣ Q := dvd_trans (Dvd.intro_left 4 rfl) h4d
  exact (hG Q hQ h4d (by omega)).mono fun ξ hξ =>
    genericRows_of2 QM.T hCD.1 hdQ (S3.hf l).1.1 hn hCD.2.2.2.2.2.1 hv₀ hdig hξ

/-- **`Q37IncidenceLA` from the blocks** (phase irreducibility from the absolute irreducibility of the given `F`) -/
theorem q37IncidenceLA_of_blocks (hA : BlockStart) (hB : BlockRankDrop) (hC : BlockUnmarked)
    (hD : BlockCounts)
    (hfi : QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
      Fi1All S3)
    (hch : QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
      ChartsHypT QM.T S3)
    (htang : QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
      TangencyT QM.T S3)
    (hgenR : Q37GenericA) : Q37IncidenceLA := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD hAbs
  have h1 := (QA.quarter_claim1_proof hQU QM).1
  have hF1 := hfi hQU QM S3
  choose B hB1 hB2 using hF1
  obtain ⟨qB, hqB, QB₀, hQB⟩ := hB QM S3 h1 (hfi hQU QM S3) (hch hQU QM S3)
  obtain ⟨qD, hqD, QD₀, hQD⟩ := hD QM S3 l d F hCD (hfi hQU QM S3)
  obtain ⟨QA₀, hQA⟩ := hA QM S3 B (fun l => ⟨hB1 l, hB2 l⟩) (qB * qD) (hqB.mul hqD)
  obtain ⟨QC₀, hQC⟩ := hC QM S3 l hW d F hCD h1 (hfi hQU QM S3) (htang hQU QM S3)
  obtain ⟨qR, QR₀, hqR, hQR⟩ := hgenR hQU QM S3 l hW d F hCD hAbs
  obtain ⟨qg, hqg, hgrid⟩ := exists_grid QM.T QM.rational
  refine ⟨4 * qg * 1 * qR, QA₀ + QB₀ + QC₀ + QD₀ + QR₀, by positivity,
    fun Q hQ h4d hQ0 G hG hloc => ?_⟩
  obtain ⟨hQpos, hdvd⟩ := hQ
  have hd : 0 < d := hCD.1
  have hgr : QGrid QM.T Q := ⟨hQpos, dvd_trans (Dvd.intro (qg * 1 * qR) (by ring)) hdvd,
    fun v => hgrid Q (dvd_trans (Dvd.intro (4 * 1 * qR) (by ring)) hdvd) v⟩
  have hdQ0 : d ∣ Q := dvd_trans (Dvd.intro_left 4 rfl) h4d
  have hirrQ : ∀ j : Fin d, Irreducible (substTQ (Q / d) (rot (zetaD d j) F)) := fun j =>
    irreducible_substTQ_rot (Nat.div_pos (Nat.le_of_dvd hQpos hdQ0) hd) (Complex.exp_ne_zero _) F
      (hAbs _ (Nat.div_pos (Nat.le_of_dvd hQpos hdQ0) hd))
  have hdQ : d ∣ Q := dvd_trans (Dvd.intro_left 4 rfl) h4d
  have hroots := (hQR Q ⟨hQpos, dvd_trans (Dvd.intro (4 * qg * 1) (by ring)) hdvd⟩ h4d (by omega)).mono
    fun ξ hξ => roots_of_genericRows hdQ hd hCD.2.2.2.2.2.1 hW hQpos hξ
  obtain ⟨x0, hst, hq⟩ := hQA Q hgr (by omega)
  have hqB' : ∀ n, eval (evalArr QM.T Q x0 (gp Q n)) qB ≠ 0 := fun n h =>
    hq n (by rw [eval_mul, h, zero_mul])
  have hqD' : ∀ n, eval (evalArr QM.T Q x0 (gp Q n)) qD ≠ 0 := fun n h =>
    hq n (by rw [eval_mul, h, mul_zero])
  obtain ⟨εB, hεB, hrd⟩ := hQB Q hgr (by omega) B (fun l => hB1 l) x0 hst hqB'
  obtain ⟨εD, hεD, hcnt⟩ := hQD Q hgr h4d (by omega) B (fun l => hB1 l) x0 hst hqD'
  obtain ⟨x, tm, hnear, hsys, hoff, hGx, hgen, hunm⟩ :=
    hQC Q hgr h4d (by omega) hirrQ hroots B (fun l => hB1 l) x0 hst (min εB εD) (lt_min hεB hεD) G hG hloc
  obtain ⟨hinj, hne, hind, hph⟩ := hcnt x tm (hnear.mono (min_le_right _ _)) hsys
  exact ⟨x, tm, hGx,
    { inj := hinj
      ne_zero := hne
      eq2 := hsys
      off_grid := hoff
      rank_drop := fun n => hrd x tm (hnear.mono (min_le_left _ _)) hsys n (hoff n)
      generic_rank := hgen
      unmarked := hunm
      marked_indep := hind
      marked_phase := hph }⟩


/-- **`Q37IncidenceLA` from the named inputs** -/
theorem q37IncidenceLA_proof
    (hfi : QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
      Fi1All S3)
    (hch : QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
      ChartsHypT QM.T S3)
    (htang : QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
      TangencyT QM.T S3)
    (hgen : Q37GenericA) : Q37IncidenceLA :=
  q37IncidenceLA_of_blocks blockStart blockRankDrop blockUnmarked blockCounts hfi hch htang hgen

/-- **`Q37Strong` from the cover with absolutely irreducible factors** (q37Strong_of', same proof) -/
theorem q37StrongA_of' (hcov : CoverItemAbs) (hgen : Q37GenericA) (hinc : Q37IncidenceLA) : Q37Strong := by
  intro hQU m₁ m₂ m₃ QM S3 l hW
  obtain ⟨d, hd, hF⟩ := hcov hQU QM S3
  obtain ⟨F, hAbs, hF1, hF2, hF3, hF4, h7, hwid, -⟩ := hF l
  have hCD : CoverData1 QM S3 l d F := ⟨hd, hF1, hF2, hF3, hF4, h7, hwid⟩
  obtain ⟨q₁, Q₁, hq₁, hG⟩ := hgen hQU QM S3 l hW d F hCD hAbs
  obtain ⟨q₂, Q₂, hq₂, hI⟩ := hinc hQU QM S3 l hW d F hCD hAbs
  set W := width QM.T 1 (S3.f l) with hWdef
  have hm3 := three_le_mL QM l
  set m := mL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l with hmdef
  obtain ⟨v₀, hv₀⟩ : ∃ v, listOf v = l := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < m by omega)
    exact ⟨v, (Finset.mem_filter.1 hv).2⟩
  have hlen : 0 < QM.T.endOf v₀ - QM.T.startOf v₀ := by
    have := startOf_le_endOf QM.T v₀
    rcases v₀ with i | i | i
    · exact sub_pos.2 (QM.T.A.pos i)
    · exact sub_pos.2 (QM.T.B.pos i)
    · exact sub_pos.2 (QM.T.C.pos i)
  have hW2 : 0 < W - 1 / 2 := by linarith
  set Q₃ := ⌈((d : ℝ) * m) / (W - 1 / 2)⌉₊
  set Q₄ := ⌈1 / (QM.T.endOf v₀ - QM.T.startOf v₀)⌉₊
  refine ⟨4 * d * q₁ * q₂, Q₁ + Q₂ + Q₃ + Q₄, by positivity, fun Q hQ hQ0 => ?_⟩
  obtain ⟨hQpos, hdvd⟩ := hQ
  have h4d : 4 * d ∣ Q := dvd_trans (Dvd.intro (q₁ * q₂) (by ring)) hdvd
  have hA1 : Admissible q₁ Q := ⟨hQpos, dvd_trans (Dvd.intro (4 * d * q₂) (by ring)) hdvd⟩
  have hA2 : Admissible q₂ Q := ⟨hQpos, dvd_trans (Dvd.intro (4 * d * q₁) (by ring)) hdvd⟩
  have hdQ : d ∣ Q := dvd_trans (Dvd.intro_left 4 rfl) h4d
  have h4Q : 4 ∣ Q := dvd_trans (Dvd.intro d rfl) h4d
  have hQ3 : (Q₃ : ℝ) ≤ Q := by exact_mod_cast (show Q₃ ≤ Q by omega)
  have hQ4 : (Q₄ : ℝ) ≤ Q := by exact_mod_cast (show Q₄ ≤ Q by omega)
  have hdig : ⌈(Q : ℝ) * QM.T.startOf v₀⌉ ∈ fullDigits QM.T Q v₀ := by
    refine exists_digit QM.T v₀ ?_
    have h1 := Nat.le_ceil (1 / (QM.T.endOf v₀ - QM.T.startOf v₀))
    have h2 : 1 / (QM.T.endOf v₀ - QM.T.startOf v₀) ≤ Q := le_trans h1 hQ4
    rw [div_le_iff₀ hlen] at h2
    linarith
  have hf : OnlyList l (S3.f l) := (S3.hf l).1.1
  have hloc : ListLocal l fun ξ : Idx m₁ m₂ m₃ × ℤ → ℂ =>
      GenericRows QM.T Q d (S3.f l) F l (width QM.T 1 (S3.f l)) (fun a u => ξ (a, u)) ∧
        ∀ ζ : ℂ, ζ ^ Q = 1 → listSum l (evalArr QM.T Q (fun a u => ξ (a, u)) ζ) ≠ 0 := by
    intro ξ ξ' hξ ⟨h1, h2⟩
    refine ⟨genericRows_congr hf hF1 (fun v u hv => hξ v u hv) h1, fun ζ hζ => ?_⟩
    rw [← sumNe_congr (fun v u hv => hξ v u hv)]
    exact h2 ζ hζ
  obtain ⟨x, tm, ⟨hGx, hsum⟩, hP⟩ := hI Q hA2 h4d (by omega) _
    ((hG Q hA1 h4d (by omega)).and (generic_sumNe QM.T hQpos l hv₀ hdig)) hloc
  have hsum' : ∀ ζ : ℂ, ζ ^ Q = 1 → listSum l (evalArr QM.T Q x ζ) ≠ 0 := hsum
  refine ⟨x, tm, ⟨hP.inj, hP.ne_zero, hP.eq2, hP.off_grid, hP.rank_drop, hP.generic_rank,
    hP.unmarked, hsum', ?_⟩⟩
  -- (3)
  obtain ⟨n, hn⟩ := (S3.hf l).2.2.2
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  set j0 : Fin d := ⟨0, hd⟩
  set N := (phSet QM.T Q d F j0 x).ncard with hNdef
  have hNr : (N : ℝ) = Q * W / d := hGx.card j0
  have hN : ∀ j, (phSet QM.T Q d F j x).ncard = N := fun j => by
    have := hGx.card j
    exact_mod_cast this.trans hNr.symm
  have hxne : restr QM.T Q l x ≠ 0 := restr_ne_zero_of_sum (hsum' 1 (one_pow Q))
  have hQ4r : ((Q / 4 : ℕ) : ℝ) = Q / 4 := by
    rw [Nat.cast_div h4Q (by norm_num)]; norm_num
  have hQ4dr : ((Q / (4 * d) : ℕ) : ℝ) = Q / (4 * d) := by
    rw [Nat.cast_div h4d (by positivity)]; push_cast; ring
  have hdim : finrank ℂ (DV QM.T Q l) ≤ Q / 4 + m := by
    have h := finrank_DV_le QM.T Q l
    rw [listMass] at h
    have : (finrank ℂ (DV QM.T Q l) : ℝ) ≤ ((Q / 4 + m : ℕ) : ℝ) := by
      push_cast; rw [hQ4r]; linarith
    exact_mod_cast this
  have hcount : 2 * (Q / (4 * d)) + (m - 1) ≤ N := by
    have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hQd : (d : ℝ) * m ≤ Q * (W - 1 / 2) := by
      have h1 := Nat.le_ceil (((d : ℝ) * m) / (W - 1 / 2))
      have h2 : ((d : ℝ) * m) / (W - 1 / 2) ≤ Q := le_trans h1 hQ3
      rwa [div_le_iff₀ hW2] at h2
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have : ((2 * (Q / (4 * d)) + (m - 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      rw [hQ4dr, hm1, hNr]
      have : (Q : ℝ) / d * W - 2 * (Q / (4 * d)) = Q * (W - 1 / 2) / d := by field_simp; ring
      have h3 : (m : ℝ) ≤ Q * (W - 1 / 2) / d := by
        rw [le_div_iff₀ hdpos]; linarith
      have : (Q : ℝ) * W / d = Q / d * W := by ring
      linarith
    exact_mod_cast this
  exact eq3_of_genericRows QM.T hdQ hf hn h7 hGx tm hP.inj hP.ne_zero (fun ξ => hP.eq2 ξ l)
    hP.marked_indep hP.marked_phase hN hxne (by omega) hdim hcount

end Circle.QE2
