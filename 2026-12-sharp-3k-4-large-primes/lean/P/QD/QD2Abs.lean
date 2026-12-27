import P.QB.Q37Strong
import P.QD.QD2Div
import P.QD.Cover

/-!
# QD/QD2Abs — absolute irreducibility of the cover polynomial: admission test (STATEMENT FINDING)

Requested form (argument, for `Q36GaloisAbs`): `∀ CoverData1 QM S3 l d F, ∀ n > 0, Irreducible (substTQ n F)`
(`CoverAbsIrrAll`). Source: `w3-norm.tex` l.202–203, l.213–221 (`prop:w3-sep`: *each `F_i` is irreducible over the
algebraic closure of `ℂ(w)`*) — for the `F_i` of the power cover `z = w^d`, `d = |Δ|` (`prop:w3-cover`).

**Finding (proved here, `coverAbsIrrAll_forces_degree_one`): the requested form forces `d = 1` for every
`CoverData1`.** `CoverData1` does not fix `(d, F)`: `(1, f_l)` always satisfies it (`coverData1_one`: `S3Data` gives
`f_l` irreducible, Laurent-primitive, homogeneous and single-list), and then the form asserts that `f_l(T^n, x)` is
irreducible for all `n`; but for the source's cover, `f_l(w^d, x) = c w^r ∏_{s<d} F_l(ζ^s w, x)`, so `f_l(T^d, x)` is
reducible as soon as `d ≥ 2` (more generally the form fails for `(d', G)` with `d' ∣ d`, `d' < d`, `G` the product of
`d/d'` conjugates). The source does not claim `d = 1` (`d = |Δ|`). So the requested form is stronger than the source.

**Corrected form** (`CoverAbsIrr`): absolute irreducibility for the cover polynomial **the quarter's `cover` field
produces** (its `d` is `|Δ|`), i.e. one more property of the field `cover`, exactly `prop:w3-sep`'s sentence. The
consumer (`Q36GaloisAbs`, which takes `CoverData1` plus absolute irreducibility of that `F`) is then applied to that
`F` only; `q36Galois_of_abs` (∀ `CoverData1`) should not be used.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD2

open QB

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- the requested form: absolute irreducibility for every `CoverData1` -/
def CoverAbsIrrAll : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3) (d : ℕ)
    (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ), CoverData1 QM S3 l d F →
    ∀ n : ℕ, 0 < n → Irreducible (substTQ n F)

theorem coverSubst_eq_substTQ (d : ℕ) (f : 𝒜) : coverSubst d f = substTQ d f := rfl

theorem rot_one' (f : 𝒜) : Circle.rot 1 f = f := by
  have hid : (fun o : ZX m₁ m₂ m₃ => Option.elim o (C 1 * (X none : 𝒜)) (fun a => X (some a))) = X := by
    funext o; rcases o with _ | a
    · simp only [Option.elim, map_one, one_mul]
    · rfl
  rw [Circle.rot, hid, MvPolynomial.aeval_X_left_apply]

/-- `(1, f_l)` is always cover data -/
theorem coverData1_one (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3) :
    CoverData1 QM S3 l 1 (S3.f l) := by
  obtain ⟨hpe, hirr, hprim, hhom⟩ := S3.hf l
  have hid : (fun o : ZX m₁ m₂ m₃ => Option.elim o ((X none : 𝒜) ^ 1) (fun a => X (some a))) = X := by
    funext o; rcases o with _ | a
    · simp only [Option.elim, pow_one]
    · rfl
  have h1 : coverSubst 1 (S3.f l) = S3.f l := by
    rw [coverSubst, hid, MvPolynomial.aeval_X_left_apply]
  have h2 : Complex.exp (2 * Real.pi * Complex.I * ((0 : Fin 1) : ℂ) / ((1 : ℕ) : ℂ)) = 1 := by
    simp
  refine ⟨Nat.one_pos, hpe.1, hirr, hprim, hhom, ⟨1, 0, 0, one_ne_zero, ?_⟩, rfl⟩
  rw [Fin.prod_univ_one]
  simp only [pow_zero, one_mul, map_one, h1, h2]
  exact (rot_one' _).symm

theorem rot_rot' (ζ ξ : ℂ) (f : 𝒜) : Circle.rot ζ (Circle.rot ξ f) = Circle.rot (ζ * ξ) f := by
  simp only [Circle.rot]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun g => MvPolynomial.aeval g f) (funext fun o => ?_)
  rcases o with _ | a
  · simp only [Option.elim, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.C_mul,
      MvPolynomial.algebraMap_eq]
    ring
  · simp

theorem irreducible_rot {ζ : ℂ} (hζ : ζ ≠ 0) {F : 𝒜} (hF : Irreducible F) : Irreducible (Circle.rot ζ F) := by
  let e : 𝒜 ≃* 𝒜 :=
    { toFun := Circle.rot ζ, invFun := Circle.rot ζ⁻¹
      left_inv := fun f => by rw [rot_rot', inv_mul_cancel₀ hζ, rot_one']
      right_inv := fun f => by rw [rot_rot', mul_inv_cancel₀ hζ, rot_one']
      map_mul' := fun f g => by simp [Circle.rot] }
  exact (MulEquiv.irreducible_iff e).2 hF

theorem X_dvd_rot {ζ : ℂ} (hζ : ζ ≠ 0) {F : 𝒜} (h : (X none : 𝒜) ∣ Circle.rot ζ F) : (X none : 𝒜) ∣ F := by
  obtain ⟨g, hg⟩ := h
  have := congrArg (Circle.rot ζ⁻¹) hg
  rw [rot_rot', inv_mul_cancel₀ hζ, rot_one'] at this
  rw [this]
  simp only [Circle.rot, map_mul, aeval_X, Option.elim]
  exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _

theorem X_dvd_of_X_dvd_substTQ {d : ℕ} (hd : 0 < d) {f : 𝒜} (h : (X none : 𝒜) ∣ substTQ d f) :
    (X none : 𝒜) ∣ f := by
  have h1 := map_dvd (optionEquivLeft ℂ (Idx m₁ m₂ m₃)) h
  rw [← psi_eq_substTQ, psi_optionEquivLeft, optionEquivLeft_X_none, Polynomial.X_dvd_iff,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.expand_eval, zero_pow (Nat.pos_iff_ne_zero.1 hd),
    ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.X_dvd_iff, ← optionEquivLeft_X_none] at h1
  have := map_dvd (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm h1
  simpa using this

/-- an element dividing a power of `z` and prime to `z` is a unit -/
theorem isUnit_of_dvd_X_pow {G : 𝒜} {r : ℕ} (h : G ∣ (X none : 𝒜) ^ r) (hX : ¬ (X none : 𝒜) ∣ G) :
    IsUnit G := by
  by_contra hu
  have hG0 : G ≠ 0 := by rintro rfl; exact hX (dvd_zero _)
  obtain ⟨p, hp, hpG⟩ := WfDvdMonoid.exists_irreducible_factor hu hG0
  have hpp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hp
  have h1 : p ∣ (X none : 𝒜) := hpp.dvd_of_dvd_pow (hpG.trans h)
  have h2 : Associated p (X none : 𝒜) :=
    hp.associated_of_dvd (MvPolynomial.prime_X.irreducible) h1
  exact hX (h2.symm.dvd.trans hpG)

/-- **statement finding**: the requested absolute irreducibility for all `CoverData1` forces the cover degree to
be one -/
theorem coverAbsIrrAll_forces_degree_one (h : CoverAbsIrrAll) (QM : QuarterModel m₁ m₂ m₃)
    (S3 : S3Data QM.T) (l : Fin 3) (d : ℕ) (F : 𝒜) (hC : CoverData1 QM S3 l d F) : d = 1 := by
  classical
  obtain ⟨hd, -, hFirr, hFprim, -, ⟨c, r₁, r₂, hc, hrel⟩, -⟩ := hC
  by_contra hd1
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  have hS := h QM S3 l 1 (S3.f l) (coverData1_one QM S3 l) (d' + 2) (by omega)
  have hSp : Prime (substTQ (d' + 2) (S3.f l)) := UniqueFactorizationMonoid.irreducible_iff_prime.1 hS
  set ζ : Fin (d' + 2) → ℂ := fun j => Complex.exp (2 * Real.pi * Complex.I * j / (d' + 2 : ℕ))
  have hζ0 : ∀ j, ζ j ≠ 0 := fun j => Complex.exp_ne_zero _
  set A := Circle.rot (ζ 0) F
  set B := ∏ j : Fin (d' + 1), Circle.rot (ζ j.succ) F
  have hprod : (∏ j : Fin (d' + 2), Circle.rot (ζ j) F) = A * B := Fin.prod_univ_succ _
  rw [coverSubst_eq_substTQ] at hrel
  rw [hprod] at hrel
  have hXF : ¬ (X none : 𝒜) ∣ F := hFprim.1
  have hXA : ¬ (X none : 𝒜) ∣ A := fun h' => hXF (X_dvd_rot (hζ0 0) h')
  have hXp : Prime (X none : 𝒜) := MvPolynomial.prime_X
  have hXB : ¬ (X none : 𝒜) ∣ B := by
    intro h'
    obtain ⟨j, -, hj⟩ := (hXp.dvd_finsetProd_iff _).1 h'
    exact hXF (X_dvd_rot (hζ0 _) hj)
  have hAirr : Irreducible A := irreducible_rot (hζ0 0) hFirr
  have hBnu : ¬ IsUnit B := by
    intro hu
    exact (irreducible_rot (hζ0 _) hFirr).not_isUnit (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem
      (fun j : Fin (d' + 1) => Circle.rot (ζ j.succ) F) (Finset.mem_univ 0)) hu)
  set S := substTQ (d' + 2) (S3.f l)
  have hXS : ¬ (X none : 𝒜) ∣ S := fun h' => (S3.hf l).2.2.1.1 (X_dvd_of_X_dvd_substTQ (by omega) h')
  have hSdvd : S ∣ C c * X none ^ r₂ * A * B := by
    rw [mul_assoc, ← hrel]; exact dvd_mul_left _ _
  rcases hSp.dvd_or_dvd hSdvd with h1 | h1
  · rcases hSp.dvd_or_dvd h1 with h2 | h2
    · rcases hSp.dvd_or_dvd h2 with h3 | h3
      · exact hSp.not_unit (isUnit_of_dvd_unit h3 ((isUnit_iff_ne_zero.2 hc).map MvPolynomial.C))
      · have h4 := hSp.dvd_of_dvd_pow h3
        exact hXS ((hS.associated_of_dvd hXp.irreducible h4).symm.dvd)
    · -- `A = S u`, so `B ∣ z^{r₁}`
      obtain ⟨u, hu⟩ := h2
      have e : X none ^ r₁ * S = S * (C c * X none ^ r₂ * u * B) := by
        rw [hrel, hu]; ring
      rw [mul_comm] at e
      have e' := mul_left_cancel₀ hSp.ne_zero e
      exact hBnu (isUnit_of_dvd_X_pow ⟨C c * X none ^ r₂ * u, by rw [e']; ring⟩ hXB)
  · obtain ⟨v, hv⟩ := h1
    have e : X none ^ r₁ * S = S * (C c * X none ^ r₂ * A * v) := by
      rw [hrel, hv]; ring
    rw [mul_comm] at e
    have e' := mul_left_cancel₀ hSp.ne_zero e
    exact hAirr.not_isUnit (isUnit_of_dvd_X_pow ⟨C c * X none ^ r₂ * v, by rw [e']; ring⟩ hXA)

/-- **corrected form** (named input, `prop:w3-sep`, `w3-norm.tex` l.202–203 with proof l.213–221): the field `cover`
with, in addition, the absolute irreducibility of the cover polynomial it produces (`∀ n > 0`, `F_l(T^n, x)`
irreducible; `n` is the order of the extension `ℂ(T) ⊃ ℂ(w)`, `T^n = w`) -/
def CoverFieldAbs : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∃ q : QB.QCoverData QM.T S3.f, ∀ l : Fin 3, ∀ n : ℕ, 0 < n → Irreducible (substTQ n (q.cd.F l))

/-- the corrected form gives the field `cover` -/
theorem coverField_of_abs (h : CoverFieldAbs) : QD.CoverField := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨q, -⟩ := h QM S3 ED Δ hΔ
  exact ⟨q⟩

end Circle.QD2
