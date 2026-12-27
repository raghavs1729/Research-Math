import P.QC.QBStep2
import P.QC.QSLaur

/-!
# QC/QSRho — the ring map `ρ : ℂ[s,v,t] → Lp[1/h]` at a point `ξ = ζ^r` of `𝒮`

`s ↦ T^Q − 1`, `v_a ↦ (G(T)ᵗP)_a`, `t_l ↦ u_l(G(T)ᵗP)/(T^Q − 1)` (`w3-orbit.tex` l.200–203: the change `P ↦ (v,t)`
at `ξ ∈ 𝒮`, with `s = T^Q − 1` a local parameter). `ρ ∘ polarSubE` is the substitution `σ`.
-/

open MvPolynomial Circle Circle.QC S3 QBun

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace QSums

/-! ## the constant Laurent polynomials inside `Lp` -/

section J

variable {R : Type*} [CommRing R]

theorem unitT_zpow (n : ℤ) :
    (((LaurentPolynomial.isUnit_T (R := R) 1).unit ^ n : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) =
      LaurentPolynomial.T n := by
  have hk : ∀ k : ℕ, (((LaurentPolynomial.isUnit_T (R := R) 1).unit ^ k : (LaurentPolynomial R)ˣ) :
      LaurentPolynomial R) = LaurentPolynomial.T k := fun k => by
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, LaurentPolynomial.T_pow, mul_one]
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, hk]
  · rw [zpow_neg, zpow_natCast]
    exact Units.inv_eq_of_mul_eq_one_right (by
      rw [hk, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])

end J

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "L0" => LaurentPolynomial ℂ
local notation "Fq" => Fp m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- `ℂ[T,T⁻¹] → Lp` -/
def jj : L0 →+* LaurentPolynomial (Fp m₁ m₂ m₃) :=
  LaurentPolynomial.eval₂ ((LaurentPolynomial.C).comp (algebraMap ℂ (Fp m₁ m₂ m₃)))
    (LaurentPolynomial.isUnit_T 1).unit

theorem jj_C (c : ℂ) : (jj (LaurentPolynomial.C c) : Lp) = LaurentPolynomial.C (algebraMap ℂ Fq c) := by
  rw [jj, LaurentPolynomial.eval₂_C]; rfl

theorem jj_T (n : ℤ) : (jj (LaurentPolynomial.T n) : Lp) = LaurentPolynomial.T n := by
  rw [jj, LaurentPolynomial.eval₂_T, unitT_zpow]

section Pt

variable (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (r : ℕ)

/-- `ζ^r` as a unit of `ℂ` -/
def zc : ℂˣ := Units.mk0 (zeta Q ^ (r : ℤ)) (zpow_ne_zero _ ((isPrimitiveRoot_zeta Q).ne_zero (NeZero.ne Q)))

theorem evS_jj (f : L0) :
    QC2.evS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r (jj f) = algebraMap ℂ Fq (evL (zc Q r) f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | C_mul_T n a =>
    rw [map_mul, map_mul, jj_C, jj_T, QC2.evS_C, QC2.evS_T, map_mul, evL_C, evL_T', ← map_mul]
    congr 2
    rw [Units.val_zpow_eq_zpow_val, zc, Units.val_mk0]

theorem zc_pow : ((zc Q r : ℂˣ) : ℂ) ^ Q = 1 := by
  rw [zc, Units.val_mk0, zpow_natCast, ← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_zeta Q).pow_eq_one,
    one_pow]

/-- the entries of the grid over `ℂ` -/
def g0 (a' a : Idx m₁ m₂ m₃) : L0 :=
  if listOf a' = listOf a then
    ∑ u ∈ QM.T.digitsOfArc Q (fun _ => true) a,
      LaurentPolynomial.C (zeta Q ^ ((jIndex a' : ℤ) * u) / QM.T.Dprime Q (fun _ => true) (listOf a) u) *
        LaurentPolynomial.T u
  else 0

theorem jj_g0 (a' a : Idx m₁ m₂ m₃) : (jj (g0 QM Q a' a) : Lp) = gLaurent QM.T Q a' a := by
  rw [g0, gLaurent]
  split_ifs with h
  · rw [map_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_mul, jj_C, jj_T]
  · rw [map_zero]

/-- the list sums of a row -/
def S0 (a' : Idx m₁ m₂ m₃) (l : Fin 3) : L0 :=
  ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), g0 QM Q a' a

theorem jj_S0 (a' : Idx m₁ m₂ m₃) (l : Fin 3) : (jj (S0 QM Q a' l) : Lp) =
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), gLaurent QM.T Q a' a := by
  rw [S0, map_sum]; exact Finset.sum_congr rfl fun a _ => jj_g0 QM Q a' a

/-- the rows of the grid have list sums vanishing on `𝒮` -/
theorem rows_vanish (hG : ∀ l, ListGrid QM Q l) {s : ℕ} (hs : s < Q / 4) (a' : Idx m₁ m₂ m₃) (l : Fin 3) :
    QC2.evS Q s (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), gLaurent QM.T Q a' a) = 0 := by
  classical
  by_cases h : listOf a' = l
  · have h1 := (lgrid QM Q l (hG l)).rows (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s)
      (Finset.mem_image.2 ⟨s, Finset.mem_range.2 hs, rfl⟩) ⟨a', h⟩
    rw [evL_ptS] at h1
    rw [Finset.sum_subtype (Finset.univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l)
      (p := fun a => listOf a = l) (fun a => by simp) (fun a => gLaurent QM.T Q a' a)]
    exact h1
  · rw [Finset.sum_eq_zero, map_zero]
    intro a ha
    rw [gLaurent, if_neg (fun h' => h (h'.trans (Finset.mem_filter.1 ha).2))]

theorem evL_S0 (hG : ∀ l, ListGrid QM Q l) (hr : r < Q / 4) (a' : Idx m₁ m₂ m₃) (l : Fin 3) :
    evL (zc Q r) (S0 QM Q a' l) = 0 := by
  apply (algebraMap ℂ Fq).injective
  rw [← evS_jj, jj_S0, rows_vanish QM Q hG hr, map_zero]

open Classical in
/-- the quotient of the list sums by `T − ξ` -/
def q0 (a' : Idx m₁ m₂ m₃) (l : Fin 3) : L0 :=
  if h : evL (zc Q r) (S0 QM Q a' l) = 0 then (dvd_X_sub_of_eval (zc Q r) h).choose else 0

theorem q0_spec (hG : ∀ l, ListGrid QM Q l) (hr : r < Q / 4) (a' : Idx m₁ m₂ m₃) (l : Fin 3) :
    S0 QM Q a' l = (LaurentPolynomial.T 1 - LaurentPolynomial.C ((zc Q r : ℂˣ) : ℂ)) * q0 QM Q r a' l := by
  have h := evL_S0 QM Q r hG hr a' l
  rw [q0, dif_pos h]
  exact (dvd_X_sub_of_eval (zc Q r) h).choose_spec

/-- `(T^Q − 1)/(T − ξ)` over `ℂ` -/
def h0 : L0 := hgeo ((zc Q r : ℂˣ) : ℂ) Q

theorem evL_h0_ne : evL (zc Q r) (h0 Q r) ≠ 0 := by
  rw [h0, evL_hgeo]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne Q)) (pow_ne_zero _ (Units.ne_zero _))

/-- `(T^Q − 1)/(T − ξ)` in `Lp` -/
def hL : LaurentPolynomial (Fp m₁ m₂ m₃) := jj (h0 Q r)

theorem ptS_val : ((ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r : Fqˣ) : Fq) =
    algebraMap ℂ Fq ((zc Q r : ℂˣ) : ℂ) := rfl

theorem lin_mul_hL : (LaurentPolynomial.T 1 - LaurentPolynomial.C ((ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r : Fqˣ) : Fq)) *
    hL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r = LaurentPolynomial.T (Q : ℤ) - 1 := by
  have h := congrArg (jj (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (lin_mul_hgeo ((zc Q r : ℂˣ) : ℂ) Q)
  rw [zc_pow, map_mul, map_sub, map_sub, jj_T, jj_T, jj_C, jj_C, map_one, map_one] at h
  rw [ptS_val, hL, h0]
  exact h

theorem evS_hL_ne : evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r) (hL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r) ≠ 0 := by
  rw [evL_ptS, hL, evS_jj]
  exact (map_ne_zero _).2 (evL_h0_ne Q r)

/-! ## the ring `𝒪 = Lp[1/h]` -/

/-- `Lp[1/h]` -/
abbrev OO (m₁ m₂ m₃ : ℕ) (Q : ℕ) [NeZero Q] (r : ℕ) :=
  Localization.Away (hL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r)

local notation "𝒪" => OO m₁ m₂ m₃ Q r

instance : IsDomain (OO m₁ m₂ m₃ Q r) := away_isDomain _ _ (evS_hL_ne Q r)

/-- `Lp → 𝒪` -/
def io : LaurentPolynomial (Fp m₁ m₂ m₃) →+* OO m₁ m₂ m₃ Q r := algebraMap _ _

/-- evaluation at `ξ` on `𝒪` -/
def ev : OO m₁ m₂ m₃ Q r →+* Fp m₁ m₂ m₃ := evO _ _ (evS_hL_ne Q r)

theorem ev_io (f : Lp) : ev Q r (io Q r f) = QC2.evS Q r f := evO_alg _ _ _ f

/-- `1/h` -/
def hinv : OO m₁ m₂ m₃ Q r := IsLocalization.Away.invSelf (hL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r)

theorem io_hL_mul_hinv : io Q r (hL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r) * hinv Q r = 1 :=
  IsLocalization.Away.mul_invSelf _

/-- `π = T^Q − 1` in `𝒪` -/
def piO : OO m₁ m₂ m₃ Q r := io Q r (LaurentPolynomial.T (Q : ℤ) - 1)

theorem piO_mul_hinv : piO (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r * hinv Q r =
    io Q r (LaurentPolynomial.T 1 - LaurentPolynomial.C ((ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r : Fqˣ) : Fq)) := by
  rw [piO, ← lin_mul_hL, map_mul, mul_assoc, io_hL_mul_hinv, mul_one]

theorem piO_dvd_iff (b : 𝒪) : piO Q r ∣ b ↔ ev Q r b = 0 := by
  rw [ev, evO_eq_zero_iff]
  have e : piO (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r =
      algebraMap Lp 𝒪 (LaurentPolynomial.T 1 - LaurentPolynomial.C ((ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r : Fqˣ) : Fq)) *
        io Q r (hL Q r) := by
    rw [piO, ← lin_mul_hL, map_mul]; rfl
  have hu : IsUnit (io Q r (hL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r)) :=
    IsUnit.of_mul_eq_one _ (io_hL_mul_hinv Q r)
  rw [e]
  exact hu.mul_right_dvd

theorem ev_piO : ev Q r (piO (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r) = 0 := (piO_dvd_iff Q r _).1 dvd_rfl

theorem piO_prime : Prime (piO (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r) := by
  refine ⟨?_, ?_, fun a b h => ?_⟩
  · rw [piO, ← lin_mul_hL]
    intro h
    have h2 := (away_injective _ _ (evS_hL_ne (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r)) (h.trans (map_zero _).symm)
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact lin_ne_zero _ h3
    · exact h_ne_zero _ _ (evS_hL_ne (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r) h3
  · intro hu
    have := (piO_dvd_iff Q r 1).1 hu.dvd
    rw [map_one] at this
    exact one_ne_zero this
  · rw [piO_dvd_iff, map_mul] at h
    rw [piO_dvd_iff, piO_dvd_iff]
    exact mul_eq_zero.1 h

theorem ev_hinv : ev Q r (hinv (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r) = (algebraMap ℂ Fq (evL (zc Q r) (h0 Q r)))⁻¹ := by
  have h := congrArg (ev Q r) (io_hL_mul_hinv (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r)
  have e : QC2.evS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r (hL Q r) = algebraMap ℂ Fq (evL (zc Q r) (h0 Q r)) :=
    evS_jj Q r (h0 Q r)
  rw [map_mul, ev_io, e, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

/-! ## `ρ` -/

/-- the images of `s`, `v`, `t` -/
def gen : SV m₁ m₂ m₃ → OO m₁ m₂ m₃ Q r
  | none => piO Q r
  | some (Sum.inl a) => io Q r (∑ a', LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃)
      (X a' : MvPolynomial (Idx m₁ m₂ m₃) ℂ)) * gLaurent QM.T Q a' a)
  | some (Sum.inr l) => io Q r (∑ a', LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃)
      (X a' : MvPolynomial (Idx m₁ m₂ m₃) ℂ)) * jj (q0 QM Q r a' l)) * hinv Q r

/-- `ρ : ℂ[s,v,t] → 𝒪` -/
def rho : MvPolynomial (SV m₁ m₂ m₃) ℂ →+* OO m₁ m₂ m₃ Q r :=
  eval₂Hom ((io Q r).comp (algebraMap ℂ (LaurentPolynomial (Fp m₁ m₂ m₃)))) (gen QM Q r)

theorem rho_X (o : SV m₁ m₂ m₃) : rho QM Q r (X o) = gen QM Q r o := by
  rw [rho, coe_eval₂Hom, eval₂_X]

theorem rho_C (c : ℂ) : rho QM Q r (C c) = io Q r (algebraMap ℂ Lp c) := by
  rw [rho, coe_eval₂Hom, eval₂_C]; rfl

/-- `π ρ(t_l) = Σ_{b ∈ l} ρ(v_b)` -/
theorem pi_gen (hG : ∀ l, ListGrid QM Q l) (hr : r < Q / 4) (l : Fin 3) :
    piO Q r * gen QM Q r (some (Sum.inr l)) =
      ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), gen QM Q r (some (Sum.inl b)) := by
  simp only [gen]
  rw [mul_comm, mul_assoc, mul_comm (hinv Q r), piO_mul_hinv, ← map_mul, ← map_sum]
  congr 1
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [← Finset.mul_sum, ← jj_S0, q0_spec QM Q r hG hr, map_mul, map_sub, jj_T, jj_C, ptS_val]
  ring

/-- **`ρ ∘ polarSubE = σ`** -/
theorem rho_polarSubE (hG : ∀ l, ListGrid QM Q l) (hr : r < Q / 4) (f : SZ) :
    rho QM Q r (polarSubE f) = io Q r (substLaurent QM.T Q f) := by
  have h : (rho QM Q r).comp (polarSubE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom =
      (io Q r).comp (sigmaH QM.T Q) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sigmaH_apply]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, rho_C, substLaurent,
        AlgHom.commutes]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sigmaH_apply]
      rcases o with _ | a
      · rw [polarSubE, aeval_X, substLaurent, aeval_X]
        simp only [Option.elim]
        rw [map_add, map_one, rho_X, gen, piO, map_sub, map_one]; ring
      · rw [polarSubE, aeval_X, substLaurent, aeval_X]
        simp only [Option.elim]
        rw [map_add, map_mul, map_sub, map_mul, map_sum, rho_X, rho_X, rho_X]
        simp only [rho_X]
        rw [show gen QM Q r none = piO Q r from rfl, pi_gen QM Q r hG hr, sub_self, zero_mul, add_zero]
        rfl
  exact congrFun (congrArg DFunLike.coe h) f

end Pt

end QSums
