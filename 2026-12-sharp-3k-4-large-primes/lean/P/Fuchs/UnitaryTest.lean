import P.Fuchs.FrameExists
import P.Fuchs.Assembly

/-!
# B2.3: the unitary test, `r ≤ k + 1` (unitarytest.md l.26–189)

`unitaryRankBound : Circle.UnitaryRankBound` (the original statement in
`Circle/B2Statements.lean`), proved from:
* `rank_tauZ_le` (the analytic heart, l.151–167): for `z ∉ {0,1}` and every `x`,
  `rank ι_x τ_z ≤ twoK + 2`;
* `twoR_le_of_pointwise` (`Specialize.lean`).

`rank_tauZ_le` is proved from a `UnitaryFrame` for each list (`Frame.lean`), the expansion (4)
(`Expansion.lean`), the covariant `Gcov` with `p = twoK + 4` (`Covariant.lean`), and
`eq_zero_of_punctures` (`MaxPrinciple.lean`).
-/

open Matrix Circle

namespace Fuchs

variable {m₁ m₂ m₃ : ℕ}

/-- The pointwise rank bound. -/
theorem rank_tauZ_le (MM : MatchedMinimum m₁ m₂ m₃) (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (x : Idx m₁ m₂ m₃ → ℂ) : (contract (MM.T.tauZ z) x).rank ≤ twoK MM.T + 2 := by
  set T := MM.T
  have hIA : Interlacing T.A.b T.A.e := ⟨T.A.pos, T.A.ordered, fun i j => T.A.wrap j i⟩
  have hIB : Interlacing T.B.b T.B.e := ⟨T.B.pos, T.B.ordered, fun i j => T.B.wrap j i⟩
  have hIC : Interlacing T.C.b T.C.e := ⟨T.C.pos, T.C.ordered, fun i j => T.C.wrap j i⟩
  obtain ⟨FA⟩ := exists_unitaryFrame hIA (by have := MM.counts.1; omega)
  obtain ⟨FB⟩ := exists_unitaryFrame hIB (by have := MM.counts.2.1; omega)
  obtain ⟨FC⟩ := exists_unitaryFrame hIC (by have := MM.counts.2.2; omega)
  set a := T.A.mass
  have hB : T.B.mass = a := MM.balanced.1.symm
  have hC : T.C.mass = a := (MM.balanced.2.symm.trans MM.balanced.1.symm)
  have ha0 : 0 < a := by have := MM.quarter_lt; linarith
  set k₂ := twoK T
  have hSD : ∀ v, (ctr (SD T) v).rank ≤ k₂ := by
    intro v
    obtain ⟨w, hw, h⟩ := rank_ctr_SD_le T ha0 (hB ▸ ha0) (hC ▸ ha0) v
    exact h.trans ((restrictRank_Sneg_eq_Sexp T w hw).le.trans (restrictRank_le_twoK T w hw))
  have hg := eq_zero_of_punctures (locallyNormHol_g (k₂ + 4) FA FB FC)
    (logBoundedAtZero_g (k₂ + 4) MM.liftAvoid FA FB FC)
    (logBoundedAtInfty_g (k₂ + 4) MM.liftAvoid FA FB FC)
    (tendsto_g_one rfl hB hC MM.quarter_lt MM.le_third FA FB FC k₂ hSD) z hz0 hz1
  set Φ := blk3 (FA.at z) (FB.at z) (FC.at z)
  have hΦ : IsUnit Φ.det := isUnit_det_blk3 (FA.isUnit_at hz0 hz1) (FB.isUnit_at hz0 hz1)
    (FC.isUnit_at hz0 hz1)
  have hr := rank_lt_of_Gcov_eq_zero (by omega : 0 < k₂ + 4) hg (Φ⁻¹ *ᵥ x)
  simp only [Fz] at hr
  rw [rank_ctr_transform _ hΦ, mulVec_mulVec, mul_nonsing_inv _ hΦ, one_mulVec,
    rank_ctr_smul _ (inv_ne_zero (sub_ne_zero.mpr hz1))] at hr
  obtain ⟨r, hr'⟩ := even_rank_ctr_tauZ T z x
  change (ctr (T.tauZ z) x).rank ≤ _
  change (contract (T.tauZ z) x).rank = r + r at hr'
  change (ctr (T.tauZ z) x).rank = r + r at hr'
  obtain ⟨r₂, hr₂⟩ := even_twoK T
  omega

/-- **B2.3** in form. -/
theorem unitaryRankBound : UnitaryRankBound := fun MM =>
  twoR_le_of_pointwise MM.T _ (rank_tauZ_le MM)

end Fuchs
