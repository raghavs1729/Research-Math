import P.S45.Cover
import P.Circle.QStatements

/-!
# QB/QCover — `quarter_cover` (Q32–Q34 assembly) from the data of the distinguished branch

**Strict versus non-strict (settled by the source).** `S45.CoverData` / `S45.Eq6` bound the reduced
width strictly, `𝒲(∏ D_j) < a`. At the quarter the source gives only `𝒲(∏ D_j) ≤ 1/4`: QUARTER.md
 l.186–198 ("`𝒲(∏_j D_j) ≤ 1/4`") and quarter/mixednorm.md l.517–520 ("(5) gives
`d w(D_extra) = w(L) ≤ a`", `a = 1/4`). `quarter_cover` already has `Eq6With … (· ≤ 1/4)`,
so it agrees with the source. In the proof the strict bound is used only (i) as `2𝒲 < 1` in the
separation of lists (`CoverData.M_eq_zero`, through `a ≤ 1/2`) and (ii) passed on by monotonicity in
`CoverData.eq6`. So the quarter data is an `S45.CoverData` at `a = 1/2` (for (i)) plus the bound `≤ 1/4`
(for (ii)): `QCoverData`. The copied the cover argument files are unchanged; only `eq6` is redone here with the
non-strict bound.

* `QCoverData` — what Q21–Q33 deliver at the quarter (B4.13–B4.15 with `≤ 1/4`); `QCoverData.of` builds
  it from an `S45.CoverData` at any `a` and the bound `≤ 1/4`.
* `QCoverData.eq6` — `Eq6With T d l F_l (· ≤ 1/4)`.
* `QuarterCoverInput` — the named input (Q21–Q33 at the quarter).
* `quarter_cover'` — `quarter_cover` (same conclusion, with `r₁ = r₂ = 0`) from it.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace QB

open S45

variable {m₁ m₂ m₃ : ℕ}

/-- **What Q21–Q33 deliver at the quarter**: the data of the distinguished branch (`CoverData`,
at `a = 1/2`) together with the source's non-strict bound `𝒲(∏ D_j) ≤ 1/4`. -/
structure QCoverData (T : Trio m₁ m₂ m₃) (f : Fin 3 → Pwx m₁ m₂ m₃) where
  cd : CoverData T (1 / 2) f
  D_width' : width T cd.d (∏ j, cd.D j) ≤ 1 / 4

/-- the quarter data from an `S45.CoverData` at any `a` and the bound `≤ 1/4` -/
def QCoverData.of {T : Trio m₁ m₂ m₃} {f : Fin 3 → Pwx m₁ m₂ m₃} {a : ℝ} (cd : CoverData T a f)
    (h : width T cd.d (∏ j, cd.D j) ≤ 1 / 4) : QCoverData T f :=
  ⟨{ cd with D_width := lt_of_le_of_lt h (by norm_num) }, h⟩

variable {T : Trio m₁ m₂ m₃} {f : Fin 3 → Pwx m₁ m₂ m₃} (q : QCoverData T f)

/-- **Q34, (6) at the quarter**, with the non-strict bound (copy of `S45.CoverData.eq6`, last step
changed) -/
theorem QCoverData.eq6 (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (l : Fin 3) :
    Eq6With T q.cd.d l (q.cd.F l) (· ≤ 1 / 4) := by
  classical
  set cd := q.cd
  choose lam hlam using cd.exists_list (le_refl _) h₁ h₂ h₃
  have hDb : ∀ j, atOne (cd.D j) ≠ 0 := fun j => atOne_ne_zero (cd.D_prim j)
  obtain ⟨c, hc, hspec⟩ := cd.spec
  let G : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun l => atOne (cd.F l) *
    ∏ j ∈ Finset.univ.filter (fun j => lam j = l), atOne (cd.D j) ^ (cd.e j).toNat
  let H : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun l => uPoly l *
    ∏ j ∈ Finset.univ.filter (fun j => lam j = l), atOne (cd.D j) ^ (-cd.e j).toNat
  have hDs : ∀ l, ∀ j ∈ Finset.univ.filter (fun j => lam j = l), SL l (atOne (cd.D j)) := by
    intro l j hj
    have := (Finset.mem_filter.1 hj).2
    subst this
    exact atOne_onlyList (hlam j)
  have hfib : ∀ g : Fin cd.n → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
      ∏ l, ∏ j ∈ Finset.univ.filter (fun j => lam j = l), g j = ∏ j, g j := fun g =>
    Finset.prod_fiberwise Finset.univ lam g
  obtain ⟨c', hc', h⟩ := separate (G := G) (H := H)
    (fun l => (show SL l (atOne (cd.F l)) from atOne_onlyList (cd.F_list l)).mul
      (SL.prod _ fun j hj => (hDs l j hj).pow _))
    (fun l => (show SL l (uPoly l) from uPoly_onlyList l).mul
      (SL.prod _ fun j hj => (hDs l j hj).pow _))
    (fun l => mul_ne_zero (atOne_ne_zero (cd.F_prim l))
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hDb j)))
    (fun l => mul_ne_zero (uPoly_ne_zero h₁ h₂ h₃ l)
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hDb j))) hc (by
      simp only [G, H, Finset.prod_mul_distrib, hfib]
      rw [hspec, mul_assoc]) l
  let S := {j : Fin cd.n // lam j = l}
  let en : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have hre : ∀ {M : Type} [CommMonoid M] (g : Fin cd.n → M),
      ∏ i, g (en i) = ∏ j ∈ Finset.univ.filter (fun j => lam j = l), g j := fun g => by
    rw [Equiv.prod_comp en fun s : S => g s]
    exact (Finset.prod_subtype _ (by simp) g).symm
  refine ⟨Fintype.card S, fun i => cd.D (en i), fun i => -cd.e (en i), c', hc', fun i => ?_,
    fun i i' hii' => cd.D_ne _ _ fun h' => hii' (en.injective (Subtype.ext h')), cd.F_graph l, ?_, ?_⟩
  · refine ⟨?_, cd.D_irr _, cd.D_prim _, cd.D_hom _⟩
    have := hlam (en i)
    rwa [(en i).2] at this
  · simp only [neg_neg]
    rw [hre fun j => atOne (cd.D j) ^ (cd.e j).toNat, hre fun j => atOne (cd.D j) ^ (-cd.e j).toNat]
    refine h.trans ?_
    simp only [H]; ring
  · refine le_trans (width_le_of_dvd T cd.d
      (Finset.prod_ne_zero_iff.2 fun j _ => cd.D_ne_zero j) ?_) q.D_width'
    rw [hre cd.D]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

/-- **Q21–Q33 at the quarter** (named input): the data of the distinguished branch with
`𝒲(∏ D_j) ≤ 1/4`, for every quarter model and its §3 data. -/
def QuarterCoverInput : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
    Nonempty (QCoverData QM.T S3.f)

/-- **Q32–Q34**: `quarter_cover`, word for word, from `QuarterCoverInput` -/
theorem quarter_cover' (hQC : QuarterCoverInput) (hQU : QuarterUnitaryRankBound)
    (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) :
    ∃ d : ℕ, 0 < d ∧ ∀ l : Fin 3, ∃ F : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      OnlyList l F ∧ Irreducible F ∧ LaurentPrimitive F ∧ HomogX F ∧
      (∃ (c : ℂ) (r₁ r₂ : ℕ), c ≠ 0 ∧
        X none ^ r₁ * coverSubst d (S3.f l) =
          C c * X none ^ r₂ *
            ∏ j : Fin d, rot (Complex.exp (2 * Real.pi * Complex.I * j / d)) F) ∧
      width QM.T d F = width QM.T 1 (S3.f l) ∧
      Eq6With QM.T d l F (· ≤ 1 / 4) := by
  obtain ⟨q⟩ := hQC hQU QM S3
  have h₁ : 0 < m₁ := lt_of_lt_of_le (by norm_num) QM.counts.1
  have h₂ : 0 < m₂ := lt_of_lt_of_le (by norm_num) QM.counts.2.1
  have h₃ : 0 < m₃ := lt_of_lt_of_le (by norm_num) QM.counts.2.2
  refine ⟨q.cd.d, q.cd.hd, fun l => ?_⟩
  obtain ⟨c, hc, h7⟩ := cover_norm q.cd.hd (S3.hf l).2.1 (q.cd.F_irr l) (q.cd.F_dvd l) (q.cd.F_conj l)
  refine ⟨q.cd.F l, q.cd.F_list l, q.cd.F_irr l, q.cd.F_prim l, q.cd.F_hom l, ⟨c, 0, 0, hc, ?_⟩,
    width_of_norm QM.T q.cd.hd (S3.hf l).2.1.ne_zero (q.cd.F_irr l).ne_zero hc h7, q.eq6 h₁ h₂ h₃ l⟩
  simp only [pow_zero, one_mul, mul_one]
  exact h7

end QB

end Circle
