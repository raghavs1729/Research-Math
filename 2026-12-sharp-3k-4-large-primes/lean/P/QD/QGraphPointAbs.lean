import P.QD.QGraphPoint
import P.QD.CPRational
import P.QD.CPList
import P.S45.SepFactorT
import P.S45.CoverSource

/-!
# QD/QGraphPointAbs — absolute irreducibility of the separation factors at the quarter (`qgap_abs`)

`w3-norm.tex` l.213–221 (`prop:w3-sep`, absolute irreducibility), assembled from the pieces and the quarter
graph point:
the graph point `QD.exists_qGraphPointAt` (B6, `QGraphPointAt`) → `CP.graphGeneric_of_point` (B5: it is a generic point
of `{F_i = 0}`) → `CP.listParam_of_pre` (a rational parametrization of one list, `L_i ∩ ker n_i` with a polynomial
spanning family) → `CP.irreducible_substTQ_of_listParam` (`F_i(T^n, x)` irreducible for every `n > 0`).

* `absF_of_pre`: `∀ n > 0, Irreducible (substTQ n (pre.F l))` — this is `QE2.AbsF (pre.F l)` unfolded
  (`QE2.AbsF F := ∀ n, 0 < n → Irreducible (substTQ n F)`, P/QE2/AbsDefs.lean), for the separation factor of `pre`,
  given its irreducibility and `OnlyList` (both from `QSepExtraIn`: `F_irr`, and `onlyList_of_dvd_cover` with `F_dvd`).
* `absF_of_sepFactor`: the same for EVERY separation factor `p` of list `i` (`TP.IsSepFactor S3 pre.AF pre.w pre.d i p`:
  irreducible, dividing `f_i(w^d, x)`, vanishing on `L_i ∩ ker n_i`): `pre` with its factor of list `i` replaced by `p`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45 S45.Sep CP

variable {m₁ m₂ m₃ : ℕ}

/-- **absolute irreducibility of the separation factor `pre.F l`** (`QE2.AbsF (pre.F l)`, unfolded) -/
theorem absF_of_pre (QM : QuarterModel m₁ m₂ m₃) (S3d : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3d ED Δ)
    (hpol : _root_.S3.PolarAt QM.T S3d.Rsp (quarterU ED Δ))
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    (pre : QSepCoverPre QM S3d ED Δ Dx) (N : DistNormal ED pre.s₀) (hC : DistConst ED Dx pre.s₀) (l : Fin 3)
    (hirr : Irreducible (pre.F l)) (hl : OnlyList l (pre.F l)) :
    ∀ n : ℕ, 0 < n → Irreducible (substTQ n (pre.F l)) := by
  obtain ⟨y, hy⟩ := exists_qGraphPointAt QM S3d ED hd hΔ hpol hDx pre N hC l
  exact irreducible_substTQ_of_listParam hirr.ne_zero hl
    (listParam_of_pre hΔ hDx pre l (graphGeneric_of_point hDx pre l hirr hl hy))

/-- **absolute irreducibility of every separation factor** (`QE2.AbsF p`, unfolded) -/
theorem absF_of_sepFactor (QM : QuarterModel m₁ m₂ m₃) (S3d : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3d ED Δ)
    (hpol : _root_.S3.PolarAt QM.T S3d.Rsp (quarterU ED Δ))
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    (pre : QSepCoverPre QM S3d ED Δ Dx) (N : DistNormal ED pre.s₀) (hC : DistConst ED Dx pre.s₀) (i : Fin 3)
    (p : Pwx m₁ m₂ m₃) (hp : TP.IsSepFactor S3d pre.AF pre.w pre.d i p) :
    ∀ n : ℕ, 0 < n → Irreducible (substTQ n p) := by
  classical
  let pre' : QSepCoverPre QM S3d ED Δ Dx :=
    { pre with
      F := Function.update pre.F i p
      hvan := fun j => by
        by_cases h : j = i
        · subst h; rw [Function.update_self]; exact hp.2.2
        · rw [Function.update_of_ne h]; exact pre.hvan j }
  have hFi : pre'.F i = p := Function.update_self i p pre.F
  have hl : OnlyList i p :=
    onlyList_of_dvd_cover pre.hd (S3d.hf i).2.1.ne_zero (S3d.hf i).1.1 hp.2.1
  have h := absF_of_pre QM S3d ED hd hΔ hpol hDx pre' N hC i (by rw [hFi]; exact hp.1) (by rw [hFi]; exact hl)
  rwa [hFi] at h

end Circle.QD
