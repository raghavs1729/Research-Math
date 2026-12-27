import P.QA.Rotate
import P.QA.MaxSet
import P.QA.ListsTwin

/-!
# QA/UnitaryBound — the unitary rank test at one quarter (`Circle.QuarterUnitaryRankBound`)

**Statement** (`quarterUnitaryRankBound : QuarterUnitaryRankBound`, proposition in
`Circle/QStatements.lean`; w3-rank.tex `thm:w3-rank`, `r ≤ k + 1`). For every quarter model the generic rank of
`ι_x τ_z` is at most the restricted rank plus two.

`rank_tauZ_le_quarter` is the pointwise bound: with `p = 2k + 4`, `Gcov p (F(z)) = 0` (`Fuchs.Gcov_eq_zero`, from
`QA.rotate`), so the rank is `< 2k + 4`; it is even.
Also here: `list_su` (`thm:w3-onelist` for an arc list, from M12) and `translate_of_twin` ((c) of `thm:w3-blocks`).
-/

open Matrix Circle CirclePlan.Poly Fuchs Pointwise

namespace QA

variable {m : ℕ}

theorem rank_tauZ_le_quarter (QM : QuarterModel m₁ m₂ m₃) (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (x : Idx m₁ m₂ m₃ → ℂ) : (contract (QM.T.tauZ z) x).rank ≤ twoK QM.T + 2 := by
  set T := QM.T
  obtain ⟨c₁, c₂, c₃⟩ := QM.counts
  obtain ⟨FA⟩ := exists_monoFrame (interlacing T.A) (by omega)
  obtain ⟨FB⟩ := exists_monoFrame (interlacing T.B) (by omega)
  obtain ⟨FC⟩ := exists_monoFrame (interlacing T.C) (by omega)
  set k₂ := twoK T
  have hSD : ∀ v, (ctr (SD T) v).rank ≤ k₂ := by
    intro v
    obtain ⟨w, hw, h⟩ := rank_ctr_SD_le T (by rw [QM.massA]; norm_num) (by rw [QM.massB]; norm_num)
      (by rw [QM.massC]; norm_num) v
    exact h.trans ((restrictRank_Sneg_eq_Sexp T w hw).le.trans (restrictRank_le_twoK T w hw))
  have hg := Gcov_eq_zero QM.massA QM.massB QM.massC QM.liftAvoid FA FB FC
    k₂ hSD (rotate (listsOK_of QM) (not_twins QM)) z hz0 hz1
  set Φ := blk3 (FA.at z) (FB.at z) (FC.at z)
  have hΦ : IsUnit Φ.det := isUnit_det_blk3 (FA.isUnit_at hz0 hz1) (FB.isUnit_at hz0 hz1)
    (FC.isUnit_at hz0 hz1)
  have hr := rank_lt_of_Gcov_eq_zero (by omega : 0 < k₂ + 4) hg (Φ⁻¹ *ᵥ x)
  simp only [Fz] at hr
  rw [rank_ctr_transform _ hΦ, mulVec_mulVec, mul_nonsing_inv _ hΦ, one_mulVec,
    rank_ctr_smul _ (inv_ne_zero (sub_ne_zero.mpr hz1))] at hr
  have hev : Even (ctr (T.tauZ z) x).rank := even_rank_ctr_tauZ T z x
  have hev2 : Even k₂ := even_twoK T
  show (ctr (T.tauZ z) x).rank ≤ k₂ + 2
  generalize (ctr (T.tauZ z) x).rank = ρ at hr hev ⊢
  obtain ⟨r, rfl⟩ := hev
  obtain ⟨r₂, hr₂⟩ := hev2
  omega

/-- **Q3–Q9**, the unitary rank test at one quarter -/
theorem quarterUnitaryRankBound : QuarterUnitaryRankBound := fun QM =>
  twoR_le_of_pointwise QM.T _ (rank_tauZ_le_quarter QM)

end QA
