import P.QD.CPTrack
import P.QD.CPPoint

/-!
# QD/CPTransfer — block B5c: the graph point is a generic point of `{F_i = 0}`; `CoverFieldAbs` from the graph point

* `Theta`, `Lam`: `T = (ℂ[w][x_a : a on list i, a ≠ e])[x_e] ⇄ ℂ[w, x]`, `Θ ∘ Λ = rhoL i`, `Λ ∘ Θ = id`.
* `dvd_of_point`: `F` irreducible in `(w, x_i)`, a point `pt` with `F(pt) = 0` whose coordinates `w`, `x_a` (`a` on list
  `i`, `a ≠ e`) are algebraically independent: every `G` in `(w, x_i)` with `G(pt) = 0` is a multiple of `F`.
* `graphGeneric_of_point`: the density clause of `QuarterSepParamInput` from `QGraphPointAt`.
* `QuarterSepPointInput` (named input), **`coverFieldAbs_of_point`**.
-/

noncomputable section

namespace Circle.CP

open S45 S45.Sep QD

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

section Transfer

variable (i : Fin 3) (e : Idx m₁ m₂ m₃)

/-- the variables of list `i` other than `e` -/
abbrev JIdx := {a : Idx m₁ m₂ m₃ // listOf a = i ∧ a ≠ e}

/-- `ℂ[w] → ℂ[w, x]` -/
def theta0 : Polynomial ℂ →+* MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
  Polynomial.eval₂RingHom (MvPolynomial.C : ℂ →+* MvPolynomial (ZX m₁ m₂ m₃) ℂ) (MvPolynomial.X none)

/-- `ℂ[w][x_a] → ℂ[w, x]` -/
def theta1 : MvPolynomial (JIdx i e) (Polynomial ℂ) →+* MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
  MvPolynomial.eval₂Hom theta0 fun a => MvPolynomial.X (some a.1)

/-- `ℂ[w][x_a][x_e] → ℂ[w, x]` -/
def Theta : Polynomial (MvPolynomial (JIdx i e) (Polynomial ℂ)) →+* MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
  Polynomial.eval₂RingHom (theta1 i e) (MvPolynomial.X (some e))

open Classical in
/-- `ℂ[w, x] → ℂ[w][x_a][x_e]` (the other lists to `0`) -/
def Lam : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* Polynomial (MvPolynomial (JIdx i e) (Polynomial ℂ)) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C.comp Polynomial.C)) fun o =>
    match o with
    | none => Polynomial.C (MvPolynomial.C Polynomial.X)
    | some a => if h : listOf a = i ∧ a ≠ e then Polynomial.C (MvPolynomial.X ⟨a, h⟩)
        else if a = e then Polynomial.X else 0

theorem lam_none : Lam i e (MvPolynomial.X none) = Polynomial.C (MvPolynomial.C Polynomial.X) := by
  simp [Lam]

theorem lam_some (a : Idx m₁ m₂ m₃) : Lam i e (MvPolynomial.X (some a)) =
    if h : listOf a = i ∧ a ≠ e then Polynomial.C (MvPolynomial.X ⟨a, h⟩)
      else if a = e then Polynomial.X else 0 := by
  simp [Lam]

theorem lam_theta0 (q : Polynomial ℂ) : Lam i e (theta0 q) = Polynomial.C (MvPolynomial.C q) := by
  have : (Lam i e).comp (theta0 (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) =
      Polynomial.C.comp (MvPolynomial.C : Polynomial ℂ →+* MvPolynomial (JIdx i e) (Polynomial ℂ)) := by
    apply Polynomial.ringHom_ext
    · intro z
      simp [theta0, Lam]
    · simp [theta0, lam_none]
  exact congrArg (fun f => f q) this

theorem lam_theta1 (b : MvPolynomial (JIdx i e) (Polynomial ℂ)) : Lam i e (theta1 i e b) = Polynomial.C b := by
  have : (Lam i e).comp (theta1 i e) =
      (Polynomial.C : MvPolynomial (JIdx i e) (Polynomial ℂ) →+* _) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp only [RingHom.comp_apply, theta1, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      exact lam_theta0 i e q
    · intro a
      simp only [RingHom.comp_apply, theta1, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      rw [lam_some, dif_pos a.2]
  exact congrArg (fun f => f b) this

theorem lam_theta (he : listOf e = i) (P : Polynomial (MvPolynomial (JIdx i e) (Polynomial ℂ))) :
    Lam i e (Theta i e P) = P := by
  have : (Lam i e).comp (Theta i e) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, Theta, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.id_apply]
      exact lam_theta1 i e b
    · simp only [RingHom.comp_apply, Theta, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingHom.id_apply]
      rw [lam_some, dif_neg (fun h => h.2 rfl), if_pos rfl]
  exact congrArg (fun f => f P) this

theorem theta_lam (he : listOf e = i) (G : 𝒜) : Theta i e (Lam i e G) = rhoL i G := by
  have : (Theta i e).comp (Lam i e) = (rhoL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) i : 𝒜 →+* 𝒜) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [show (MvPolynomial.C z : 𝒜) = algebraMap ℂ 𝒜 z from rfl, AlgHom.commutes]
      simp [Lam, Theta, theta1, theta0]
    · rintro (_ | a)
      · simp only [RingHom.comp_apply, RingHom.coe_coe]
        rw [lam_none, rhoL_none]
        simp [Theta, theta1, theta0]
      · simp only [RingHom.comp_apply, RingHom.coe_coe]
        rw [lam_some, rhoL_some]
        by_cases h : listOf a = i ∧ a ≠ e
        · rw [dif_pos h, if_pos h.1]
          simp [Theta, theta1]
        · rw [dif_neg h]
          by_cases hae : a = e
          · rw [if_pos hae, if_pos (hae ▸ he), hae]
            simp [Theta]
          · rw [if_neg hae, if_neg (fun hl => h ⟨hl, hae⟩), map_zero]
  exact congrArg (fun f => f G) this

/-- **the graph point as a generic point**: abstract form -/
theorem dvd_of_point (he : listOf e = i) {Ω : Type*} [Field Ω] [Algebra ℂ Ω] {F G : 𝒜} (hF : Irreducible F)
    (hFl : OnlyList i F) (hGl : OnlyList i G) (pt : ZX m₁ m₂ m₃ → Ω) (w : Ω) (c : JIdx i e → Ω)
    (hw : pt none = w) (hc : ∀ a : JIdx i e, pt (some a.1) = c a)
    (hinj : Function.Injective (MvPolynomial.eval₂Hom
      ((Polynomial.aeval w : Polynomial ℂ →ₐ[ℂ] Ω) : Polynomial ℂ →+* Ω) c))
    (hF0 : MvPolynomial.aeval pt F = 0) (hG0 : MvPolynomial.aeval pt G = 0) : F ∣ G := by
  let ev : Polynomial (MvPolynomial (JIdx i e) (Polynomial ℂ)) →+* Ω :=
    ((MvPolynomial.aeval pt : 𝒜 →ₐ[ℂ] Ω) : 𝒜 →+* Ω).comp (Theta i e)
  have hevC : ev.comp Polynomial.C = MvPolynomial.eval₂Hom
      ((Polynomial.aeval w : Polynomial ℂ →ₐ[ℂ] Ω) : Polynomial ℂ →+* Ω) c := by
    apply MvPolynomial.ringHom_ext
    · intro q
      have : (((MvPolynomial.aeval pt : 𝒜 →ₐ[ℂ] Ω) : 𝒜 →+* Ω).comp
          (theta0 (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))) =
          ((Polynomial.aeval w : Polynomial ℂ →ₐ[ℂ] Ω) : Polynomial ℂ →+* Ω) := by
        apply Polynomial.ringHom_ext
        · intro z
          simp [theta0]
        · simp [theta0, hw]
      have h2 := congrArg (fun f => f q) this
      simp only [RingHom.comp_apply] at h2
      simp only [ev, RingHom.comp_apply, Theta, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, theta1,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      exact h2
    · intro a
      simp [ev, Theta, theta1, hc]
  have hinj' : Function.Injective (ev.comp Polynomial.C) := by rw [hevC]; exact hinj
  have hTL : ∀ H : 𝒜, OnlyList i H → Theta i e (Lam i e H) = H := fun H hH => by
    rw [theta_lam i e he, rhoL_of_onlyList hH]
  have hF' : Irreducible (Lam i e F) := by
    rw [irreducible_iff]
    refine ⟨fun hu => hF.not_isUnit (by rw [← hTL F hFl]; exact hu.map (Theta i e)), fun a b hab => ?_⟩
    have h1 : F = Theta i e a * Theta i e b := by rw [← map_mul, ← hab, hTL F hFl]
    rcases hF.isUnit_or_isUnit h1 with h | h
    · left
      rw [← lam_theta i e he a]
      exact h.map (Lam i e)
    · right
      rw [← lam_theta i e he b]
      exact h.map (Lam i e)
  have hevF : ev (Lam i e F) = 0 := by
    show MvPolynomial.aeval pt (Theta i e (Lam i e F)) = 0
    rw [hTL F hFl]; exact hF0
  have hevG : ev (Lam i e G) = 0 := by
    show MvPolynomial.aeval pt (Theta i e (Lam i e G)) = 0
    rw [hTL G hGl]; exact hG0
  have hdvd := dvd_of_eval_eq_zero ev hinj' hF' hevF hevG
  have := map_dvd (Theta i e) hdvd
  rwa [hTL F hFl, hTL G hGl] at this

end Transfer

variable {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **B5: the density clause from the graph point** -/
theorem graphGeneric_of_point (hDx : PdExt Dx) (pre : QSepCoverPre QM S3 ED Δ Dx) (i : Fin 3)
    (hirr : Irreducible (pre.F i)) (hl : OnlyList i (pre.F i)) {y : Idx m₁ m₂ m₃ → 𝕂}
    (hy : QGraphPointAt pre.AF i y) :
    ∃ y₀ ∈ potKer pre.AF i, ∑ a, pre.AF.nv i a * y₀ a = 0 ∧
      ∀ G : Pwx m₁ m₂ m₃, OnlyList i G → MvPolynomial.aeval (ptY pre.w i y₀) G = 0 → pre.F i ∣ G := by
  obtain ⟨hmem, hn⟩ := point_mem pre i hy
  refine ⟨y, hmem, hn, fun G hG hG0 => ?_⟩
  exact dvd_of_point i (pre.AF.e i) (pre.AF.e_list i) hirr hl hG (ptY pre.w i y) pre.w (fun a => y a.1) rfl
    (fun a => if_pos a.2.1) (point_injective hDx pre.AF i pre.hd pre.hw hy) (pre.hvan i y hmem hn) hG0

/-- **named input**: the quarter separation data of `quarterScalarT_of_pre` together with, for each list, the graph
point at the generic point (`QGraphPointAt` = the chart input `GraphPointAt` without (Y1)) -/
def QuarterSepPointInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∃ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
      (pre : QSepCoverPre QM S3 ED Δ Dx), Nonempty (QSepExtraIn (pre.toIn hDx)) ∧
      ∀ i : Fin 3, ∃ y : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃, QGraphPointAt pre.AF i y

theorem sepParam_of_point (h : QuarterSepPointInput) : QuarterSepParamInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨Dx, hDx, pre, ⟨ex⟩, hpt⟩ := h QM S3 ED Δ hΔ
  refine ⟨Dx, hDx, pre, ⟨ex⟩, fun i => ?_⟩
  obtain ⟨y, hy⟩ := hpt i
  have hl : OnlyList i (pre.F i) :=
    onlyList_of_dvd_cover pre.hd (S3.hf i).2.1.ne_zero (S3.hf i).1.1 (ex.F_dvd i)
  exact graphGeneric_of_point hDx pre i (ex.F_irr i) hl hy

/-- **`CoverFieldAbs`** from the corrected Q30, the quarter tangency input and the separation data with the graph
point -/
theorem coverFieldAbs_of_point (hN : NormEstimateC) (hE : QuarterTangentEInput) (h : QuarterSepPointInput) :
    QD2.CoverFieldAbs :=
  coverFieldAbs_of_sep hN hE (sepParam_of_point h)

end Circle.CP
