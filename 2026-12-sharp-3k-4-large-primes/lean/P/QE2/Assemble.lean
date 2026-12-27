import P.QE2.Blocks
import P.QE.Q38
import P.QE.PhaseTwo3
import P.QA.Claim1

/-!
# QE2/Assemble — `QE.Q37IncidenceL` from the four blocks and the named inputs

Named inputs (quarter forms, `QE2/Blocks.lean`): `Fi1All` for every list (`prop:w3-orbit`(iv)), `ChartsHypT`
(Theorem A's field `charts`), `TangencyT` (Theorem A's field `tangency`); `QE.Q36PhaseIrr` (its exact form).
`quarter_claim1` is proved (QA).
-/

open MvPolynomial Module

noncomputable section

namespace Circle.QE2

open Circle Circle.QB Circle.QE

variable {m₁ m₂ m₃ : ℕ}

/-- the univariate restriction of `p` to the line `vs + t w` -/
def lineRestr (vs w : Idx m₁ m₂ m₃ → ℂ) (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (vs i) + Polynomial.C (w i) * Polynomial.X) p

theorem eval_lineRestr (vs w : Idx m₁ m₂ m₃ → ℂ) (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (t : ℂ) :
    (lineRestr vs w p).eval t = eval (vs + t • w) p := by
  unfold lineRestr
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p p' hp hp' => simp only [map_add, Polynomial.eval_add, hp, hp']
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- a product of polynomials not vanishing identically on `E` does not vanish identically on `E` -/
theorem EGeneric.mul {p p' : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hp : EGeneric p) (hp' : EGeneric p') :
    EGeneric (p * p') := by
  obtain ⟨vs, hvs, hv⟩ := hp
  obtain ⟨vs', hvs', hv'⟩ := hp'
  set w := vs' - vs
  have h1 : lineRestr vs w p ≠ 0 := fun h => hv (by
    have := eval_lineRestr vs w p 0
    rw [h, Polynomial.eval_zero, zero_smul, add_zero] at this
    exact this.symm)
  have h2 : lineRestr vs w p' ≠ 0 := fun h => hv' (by
    have := eval_lineRestr vs w p' 1
    rw [h, Polynomial.eval_zero, one_smul] at this
    have hw : vs + w = vs' := by simp [w]
    rw [hw] at this
    exact this.symm)
  obtain ⟨t, ht⟩ : ∃ t, (lineRestr vs w p * lineRestr vs w p').eval t ≠ 0 := by
    by_contra hne
    push Not at hne
    exact mul_ne_zero h1 h2 (Polynomial.funext fun t => by simpa using hne t)
  refine ⟨vs + t • w, fun l => ?_, ?_⟩
  · rw [map_add, map_smul, hvs l]
    simp only [w, map_sub, hvs l, hvs' l, sub_zero, smul_zero, add_zero]
  · rw [Polynomial.eval_mul, eval_lineRestr, eval_lineRestr] at ht
    rw [eval_mul]; exact ht

theorem Near.mono {T : Trio m₁ m₂ m₃} {Q : ℕ} {x0 x : Idx m₁ m₂ m₃ → ℤ → ℂ} {tm : Fin (Q / 4) → ℂ}
    {ε ε' : ℝ} (h : Near T Q x0 ε x tm) (hε : ε ≤ ε') : Near T Q x0 ε' x tm :=
  ⟨fun n => lt_of_lt_of_le (h.1 n) hε, fun v u hu => lt_of_lt_of_le (h.2 v u hu) hε⟩

/-- generic rows give more than `Q/4` nonzero roots of `f_l(T^Q, X(T))` (each phase has `QW/d`, `W > 1/2`) -/
theorem roots_of_genericRows {T : Trio m₁ m₂ m₃} {Q d : ℕ} (hdQ : d ∣ Q) (hd : 0 < d)
    {f F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (h7 : CoverRel d f F) {l : Fin 3} {W : ℝ} (hW : 1 / 2 < W)
    (hQ : 0 < Q) {x : Idx m₁ m₂ m₃ → ℤ → ℂ} (h : GenericRows T Q d f F l W x) :
    ∃ S : Finset ℂ, Q / 4 < S.card ∧ ∀ t ∈ S, t ≠ 0 ∧ evalAt T Q x t f = 0 := by
  classical
  refine ⟨Finset.univ.biUnion fun j => (h.fin j).toFinset, ?_, fun t ht => ?_⟩
  · rw [Finset.card_biUnion (fun j _ j' _ hjj => Finset.disjoint_left.mpr fun t h1 h2 =>
      h.disj j j' t hjj ((h.fin j).mem_toFinset.mp h1) ((h.fin j').mem_toFinset.mp h2))]
    have hc : ∀ j, (((h.fin j).toFinset.card : ℕ) : ℝ) = Q * W / d := fun j => by
      rw [← Set.ncard_eq_toFinset_card _ (h.fin j)]; exact h.card j
    have hsum : ((∑ j : Fin d, (h.fin j).toFinset.card : ℕ) : ℝ) = Q * W := by
      push_cast; rw [Finset.sum_congr rfl fun j _ => hc j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp
    have h4 : ((Q / 4 : ℕ) : ℝ) ≤ Q / 4 := Nat.cast_div_le
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    have : ((Q / 4 : ℕ) : ℝ) < ((∑ j : Fin d, (h.fin j).toFinset.card : ℕ) : ℝ) := by
      rw [hsum]; nlinarith
    exact_mod_cast this
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨ht0, hph⟩ := (h.fin j).mem_toFinset.mp hj
    exact ⟨ht0, (cover_root_iff T hdQ h7 x ht0).mpr ⟨j, hph⟩⟩

/-- **`QE.Q37IncidenceL` from the blocks** -/
theorem q37IncidenceL_of_blocks (hA : BlockStart) (hB : BlockRankDrop) (hC : BlockUnmarked)
    (hD : BlockCounts)
    (hfi : QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
      Fi1All S3)
    (hch : QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
      ChartsHypT QM.T S3)
    (htang : QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
      TangencyT QM.T S3)
    (hirr : Q36PhaseIrr) (hgenR : Q37Generic) : Q37IncidenceL := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD
  have h1 := (QA.quarter_claim1_proof hQU QM).1
  have hF1 := hfi hQU QM S3
  choose B hB1 hB2 using hF1
  obtain ⟨qB, hqB, QB₀, hQB⟩ := hB QM S3 h1 (hfi hQU QM S3) (hch hQU QM S3)
  obtain ⟨qD, hqD, QD₀, hQD⟩ := hD QM S3 l d F hCD (hfi hQU QM S3)
  obtain ⟨QA₀, hQA⟩ := hA QM S3 B (fun l => ⟨hB1 l, hB2 l⟩) (qB * qD) (hqB.mul hqD)
  obtain ⟨QC₀, hQC⟩ := hC QM S3 l hW d F hCD h1 (hfi hQU QM S3) (htang hQU QM S3)
  obtain ⟨qI, QI₀, hqI, hQI⟩ := hirr hQU QM S3 l hW d F hCD
  obtain ⟨qR, QR₀, hqR, hQR⟩ := hgenR hQU QM S3 l hW d F hCD
  obtain ⟨qg, hqg, hgrid⟩ := exists_grid QM.T QM.rational
  refine ⟨4 * qg * qI * qR, QA₀ + QB₀ + QC₀ + QD₀ + QI₀ + QR₀, by positivity,
    fun Q hQ h4d hQ0 G hG hloc => ?_⟩
  obtain ⟨hQpos, hdvd⟩ := hQ
  have hd : 0 < d := hCD.1
  have hgr : QGrid QM.T Q := ⟨hQpos, dvd_trans (Dvd.intro (qg * qI * qR) (by ring)) hdvd,
    fun v => hgrid Q (dvd_trans (Dvd.intro (4 * qI * qR) (by ring)) hdvd) v⟩
  have hirrQ := hQI Q ⟨hQpos, dvd_trans (Dvd.intro (4 * qg * qR) (by ring)) hdvd⟩ h4d (by omega)
  have hdQ : d ∣ Q := dvd_trans (Dvd.intro_left 4 rfl) h4d
  have hroots := (hQR Q ⟨hQpos, dvd_trans (Dvd.intro (4 * qg * qI) (by ring)) hdvd⟩ h4d (by omega)).mono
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

end Circle.QE2
