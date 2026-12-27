import P.S5.S5eMain
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# S5/TwoVar — the two-point change of coefficients

Over `Big = ℂ[t₁, t₂, ξ]` localized at `s = t₁ t₂ (t₂ − t₁)` (`R2`), the substitution
`τ : ξ_{a,lo} ↦ X_a(t₁), ξ_{a,lo+1} ↦ X_a(t₂)` (list `i`, windows with at least two digits) is an
automorphism: its inverse `σ` solves the `2 × 2` Vandermonde system (`det = t₁^{lo} t₂^{lo} (t₂ − t₁)`, a unit).
-/

open Polynomial Finset

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- variables: `t₁ = none`, `t₂ = some none`, `ξ_p = some (some p)` -/
abbrev W2 (m₁ m₂ m₃ : ℕ) := Option (Option (Idx m₁ m₂ m₃ × ℤ))
abbrev Big (m₁ m₂ m₃ : ℕ) := MvPolynomial (W2 m₁ m₂ m₃) ℂ

def t₁B : Big m₁ m₂ m₃ := MvPolynomial.X none
def t₂B : Big m₁ m₂ m₃ := MvPolynomial.X (some none)
def ξB (p : Idx m₁ m₂ m₃ × ℤ) : Big m₁ m₂ m₃ := MvPolynomial.X (some (some p))
def sB : Big m₁ m₂ m₃ := t₁B * t₂B * (t₂B - t₁B)
abbrev R2 (m₁ m₂ m₃ : ℕ) := Localization.Away (sB : Big m₁ m₂ m₃)

variable (i : Fin 3) (lo hi : Idx m₁ m₂ m₃ → ℤ)

/-- `X_a(t)` -/
def XB (a : Idx m₁ m₂ m₃) (t : Big m₁ m₂ m₃) : Big m₁ m₂ m₃ :=
  ∑ u ∈ Icc (lo a) (hi a), ξB (a, u) * t ^ u.toNat

/-- the part of `X_a(t)` beyond the first two digits -/
def ρB (a : Idx m₁ m₂ m₃) (t : Big m₁ m₂ m₃) : Big m₁ m₂ m₃ :=
  ∑ u ∈ Icc (lo a + 2) (hi a), ξB (a, u) * t ^ u.toNat

theorem XB_split (a : Idx m₁ m₂ m₃) (h0 : 0 ≤ lo a) (h1 : lo a + 1 ≤ hi a) (t : Big m₁ m₂ m₃) :
    XB lo hi a t = ξB (a, lo a) * t ^ (lo a).toNat + ξB (a, lo a + 1) * t ^ ((lo a).toNat + 1) +
      ρB lo hi a t := by
  have hI : Icc (lo a) (hi a) = insert (lo a) (insert (lo a + 1) (Icc (lo a + 2) (hi a))) := by
    ext u; simp only [mem_Icc, mem_insert]; omega
  rw [XB, hI, sum_insert (by simp), sum_insert (by simp), ρB]
  have : (lo a + 1).toNat = (lo a).toNat + 1 := by omega
  rw [this]; ring

/-- `τ` on the variables -/
def tauV : W2 m₁ m₂ m₃ → Big m₁ m₂ m₃
  | none => t₁B
  | some none => t₂B
  | some (some p) => if listOf p.1 = i ∧ p.2 = lo p.1 then XB lo hi p.1 t₁B
      else if listOf p.1 = i ∧ p.2 = lo p.1 + 1 then XB lo hi p.1 t₂B else ξB p

def tauB : Big m₁ m₂ m₃ →ₐ[ℂ] Big m₁ m₂ m₃ := MvPolynomial.aeval (tauV i lo hi)

theorem tauB_t₁ : tauB i lo hi (t₁B : Big m₁ m₂ m₃) = t₁B := by simp [tauB, t₁B, tauV]
theorem tauB_t₂ : tauB i lo hi (t₂B : Big m₁ m₂ m₃) = t₂B := by simp [tauB, t₂B, tauV]
theorem tauB_s : tauB i lo hi (sB : Big m₁ m₂ m₃) = sB := by
  simp only [sB, map_mul, map_sub, tauB_t₁, tauB_t₂]

theorem tauB_ξ_of (p : Idx m₁ m₂ m₃ × ℤ) (h1 : ¬ (listOf p.1 = i ∧ p.2 = lo p.1))
    (h2 : ¬ (listOf p.1 = i ∧ p.2 = lo p.1 + 1)) : tauB i lo hi (ξB p) = ξB p := by
  simp [tauB, ξB, tauV, h1, h2]

theorem tauB_ρ (a : Idx m₁ m₂ m₃) (t : Big m₁ m₂ m₃) (ht : tauB i lo hi t = t) :
    tauB i lo hi (ρB lo hi a t) = ρB lo hi a t := by
  rw [ρB, map_sum]
  refine sum_congr rfl fun u hu => ?_
  have hu' := (mem_Icc.mp hu).1
  rw [map_mul, map_pow, ht, tauB_ξ_of i lo hi (a, u) (by simp only; omega) (by simp only; omega)]

/-- units of `R2` -/
theorem isUnit_sB : IsUnit (algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) sB) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem isUnit_t₁ : IsUnit (algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) t₁B) := by
  have h := isUnit_sB (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  simp only [sB, map_mul] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)

theorem isUnit_t₂ : IsUnit (algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) t₂B) := by
  have h := isUnit_sB (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  simp only [sB, map_mul] at h
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)

theorem isUnit_t₂₁ : IsUnit (algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) (t₂B - t₁B)) := by
  have h := isUnit_sB (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  simp only [sB, map_mul] at h
  exact isUnit_of_mul_isUnit_right h

/-- the Vandermonde determinant -/
def DB (n : ℕ) : Big m₁ m₂ m₃ := t₁B ^ n * t₂B ^ n * (t₂B - t₁B)

theorem isUnit_DB (n : ℕ) : IsUnit (algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) (DB n)) := by
  rw [DB, map_mul, map_mul, map_pow, map_pow]
  exact ((isUnit_t₁.pow n).mul (isUnit_t₂.pow n)).mul isUnit_t₂₁

def Dinv (n : ℕ) : R2 m₁ m₂ m₃ := ↑(isUnit_DB (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) n).unit⁻¹

theorem DB_mul_Dinv (n : ℕ) :
    algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) (DB n) * Dinv n = 1 :=
  (isUnit_DB n).mul_val_inv

/-- `Y = ξ_{a,lo} − ρ_a(t₁)`, `W = ξ_{a,lo+1} − ρ_a(t₂)` -/
def YB (a : Idx m₁ m₂ m₃) : Big m₁ m₂ m₃ := ξB (a, lo a) - ρB lo hi a t₁B
def WB (a : Idx m₁ m₂ m₃) : Big m₁ m₂ m₃ := ξB (a, lo a + 1) - ρB lo hi a t₂B

/-- `σ` on the variables -/
def sigV : W2 m₁ m₂ m₃ → R2 m₁ m₂ m₃
  | none => algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) t₁B
  | some none => algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) t₂B
  | some (some p) =>
    if listOf p.1 = i ∧ p.2 = lo p.1 then
      algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃)
        (YB lo hi p.1 * t₂B ^ ((lo p.1).toNat + 1) - WB lo hi p.1 * t₁B ^ ((lo p.1).toNat + 1)) *
        Dinv (lo p.1).toNat
    else if listOf p.1 = i ∧ p.2 = lo p.1 + 1 then
      algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃)
        (WB lo hi p.1 * t₁B ^ (lo p.1).toNat - YB lo hi p.1 * t₂B ^ (lo p.1).toNat) *
        Dinv (lo p.1).toNat
    else algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) (ξB p)

def sigB : Big m₁ m₂ m₃ →ₐ[ℂ] R2 m₁ m₂ m₃ := MvPolynomial.aeval (sigV i lo hi)

theorem sigB_t₁ : sigB i lo hi (t₁B : Big m₁ m₂ m₃) = algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) t₁B := by simp [sigB, t₁B, sigV]
theorem sigB_t₂ : sigB i lo hi (t₂B : Big m₁ m₂ m₃) = algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) t₂B := by simp [sigB, t₂B, sigV]
theorem tauB_C (r : ℂ) : tauB i lo hi (MvPolynomial.C r : Big m₁ m₂ m₃) = MvPolynomial.C r := by
  simp [tauB]

theorem sigB_C (r : ℂ) : sigB i lo hi (MvPolynomial.C r : Big m₁ m₂ m₃) = algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) (MvPolynomial.C r) := by
  rw [sigB, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply ℂ (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃)]
  rfl

theorem sigB_s : sigB i lo hi (sB : Big m₁ m₂ m₃) = algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) sB := by
  simp only [sB, map_mul, map_sub, sigB_t₁, sigB_t₂]

theorem sigB_ξ_of (p : Idx m₁ m₂ m₃ × ℤ) (h1 : ¬ (listOf p.1 = i ∧ p.2 = lo p.1))
    (h2 : ¬ (listOf p.1 = i ∧ p.2 = lo p.1 + 1)) : sigB i lo hi (ξB p) = algebraMap _ _ (ξB p) := by
  simp [sigB, ξB, sigV, h1, h2]

theorem sigB_ρ (a : Idx m₁ m₂ m₃) (t : Big m₁ m₂ m₃) (ht : sigB i lo hi t = algebraMap _ _ t) :
    sigB i lo hi (ρB lo hi a t) = algebraMap _ _ (ρB lo hi a t) := by
  rw [ρB, map_sum, map_sum]
  refine sum_congr rfl fun u hu => ?_
  have hu' := (mem_Icc.mp hu).1
  rw [map_mul, map_pow, ht, sigB_ξ_of i lo hi (a, u) (by simp only; omega) (by simp only; omega),
    map_mul, map_pow]

/-- `τ` and `σ` on `R2` -/
def tauR : R2 m₁ m₂ m₃ →+* R2 m₁ m₂ m₃ :=
  IsLocalization.Away.lift (sB : Big m₁ m₂ m₃)
    (g := (algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃)).comp (tauB i lo hi).toRingHom)
    (by simpa [tauB_s] using isUnit_sB)

def sigR : R2 m₁ m₂ m₃ →+* R2 m₁ m₂ m₃ :=
  IsLocalization.Away.lift (sB : Big m₁ m₂ m₃) (g := (sigB i lo hi).toRingHom)
    (by simpa [sigB_s] using isUnit_sB)

theorem tauR_alg (x : Big m₁ m₂ m₃) :
    tauR i lo hi (algebraMap _ _ x) = algebraMap _ _ (tauB i lo hi x) :=
  IsLocalization.Away.lift_eq _ _ x

theorem sigR_alg (x : Big m₁ m₂ m₃) : sigR i lo hi (algebraMap _ _ x) = sigB i lo hi x :=
  IsLocalization.Away.lift_eq _ _ x

variable {i lo hi}

/-- the windows of list `i` have at least two digits -/
def TwoDigits (i : Fin 3) (lo hi : Idx m₁ m₂ m₃ → ℤ) : Prop :=
  ∀ a, listOf a = i → 0 ≤ lo a ∧ lo a + 1 ≤ hi a

theorem sig_tau (h : TwoDigits i lo hi) : (sigR i lo hi).comp (tauR i lo hi) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (sB : Big m₁ m₂ m₃)) ?_
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun w => ?_)
  · simp only [RingHom.comp_apply, tauR_alg, sigR_alg, RingHom.id_apply]
    rw [tauB_C, sigB_C]
  · simp only [RingHom.comp_apply, tauR_alg, sigR_alg, RingHom.id_apply]
    rcases w with _ | _ | ⟨a, u⟩
    · change sigB i lo hi (tauB i lo hi t₁B) = algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) t₁B
      rw [tauB_t₁, sigB_t₁]
    · change sigB i lo hi (tauB i lo hi t₂B) = algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) t₂B
      rw [tauB_t₂, sigB_t₂]
    · change sigB i lo hi (tauB i lo hi (ξB (a, u))) = algebraMap _ _ (ξB (a, u))
      by_cases h1 : listOf a = i ∧ u = lo a
      · obtain ⟨ha, rfl⟩ := h1
        obtain ⟨h0, h01⟩ := h a ha
        have e : tauB i lo hi (ξB (a, lo a)) = XB lo hi a t₁B := by simp [tauB, ξB, tauV, ha]
        rw [e, XB_split lo hi a h0 h01, map_add, map_add, map_mul, map_mul, map_pow, map_pow,
          sigB_t₁, sigB_ρ i lo hi a _ (sigB_t₁ i lo hi)]
        have e1 : sigB i lo hi (ξB (a, lo a)) = algebraMap _ _ (YB lo hi a * t₂B ^ ((lo a).toNat + 1) -
            WB lo hi a * t₁B ^ ((lo a).toNat + 1)) * Dinv (lo a).toNat := by
          simp [sigB, ξB, sigV, ha]
        have e2 : sigB i lo hi (ξB (a, lo a + 1)) = algebraMap _ _ (WB lo hi a * t₁B ^ (lo a).toNat -
            YB lo hi a * t₂B ^ (lo a).toNat) * Dinv (lo a).toNat := by
          simp [sigB, ξB, sigV, ha]
        rw [e1, e2]
        have hD := DB_mul_Dinv (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (lo a).toNat
        simp only [DB, YB, WB, map_mul, map_sub, map_pow] at hD ⊢
        linear_combination (algebraMap _ _ (ξB (a, lo a)) - algebraMap _ _ (ρB lo hi a t₁B)) * hD
      by_cases h2 : listOf a = i ∧ u = lo a + 1
      · obtain ⟨ha, rfl⟩ := h2
        obtain ⟨h0, h01⟩ := h a ha
        have e : tauB i lo hi (ξB (a, lo a + 1)) = XB lo hi a t₂B := by simp [tauB, ξB, tauV, ha]
        rw [e, XB_split lo hi a h0 h01, map_add, map_add, map_mul, map_mul, map_pow, map_pow,
          sigB_t₂, sigB_ρ i lo hi a _ (sigB_t₂ i lo hi)]
        have e1 : sigB i lo hi (ξB (a, lo a)) = algebraMap _ _ (YB lo hi a * t₂B ^ ((lo a).toNat + 1) -
            WB lo hi a * t₁B ^ ((lo a).toNat + 1)) * Dinv (lo a).toNat := by
          simp [sigB, ξB, sigV, ha]
        have e2 : sigB i lo hi (ξB (a, lo a + 1)) = algebraMap _ _ (WB lo hi a * t₁B ^ (lo a).toNat -
            YB lo hi a * t₂B ^ (lo a).toNat) * Dinv (lo a).toNat := by
          simp [sigB, ξB, sigV, ha]
        rw [e1, e2]
        have hD := DB_mul_Dinv (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (lo a).toNat
        simp only [DB, YB, WB, map_mul, map_sub, map_pow] at hD ⊢
        linear_combination (algebraMap _ _ (ξB (a, lo a + 1)) - algebraMap _ _ (ρB lo hi a t₂B)) * hD
      · rw [tauB_ξ_of i lo hi (a, u) h1 h2, sigB_ξ_of i lo hi (a, u) h1 h2]

theorem tau_sig (h : TwoDigits i lo hi) : (tauR i lo hi).comp (sigR i lo hi) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (sB : Big m₁ m₂ m₃)) ?_
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun w => ?_)
  · simp only [RingHom.comp_apply, sigR_alg, RingHom.id_apply]
    rw [sigB_C, tauR_alg, tauB_C]
  · simp only [RingHom.comp_apply, sigR_alg, RingHom.id_apply]
    rcases w with _ | _ | ⟨a, u⟩
    · change tauR i lo hi (sigB i lo hi t₁B) = _
      rw [sigB_t₁, tauR_alg, tauB_t₁]; rfl
    · change tauR i lo hi (sigB i lo hi t₂B) = _
      rw [sigB_t₂, tauR_alg, tauB_t₂]; rfl
    · change tauR i lo hi (sigB i lo hi (ξB (a, u))) = algebraMap _ _ (ξB (a, u))
      have hD := congrArg (tauR i lo hi) (DB_mul_Dinv (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (lo a).toNat)
      rw [map_mul, map_one, tauR_alg] at hD
      have hDt : tauB i lo hi (DB (lo a).toNat) = DB (lo a).toNat := by
        simp only [DB, map_mul, map_pow, map_sub, tauB_t₁, tauB_t₂]
      rw [hDt] at hD
      by_cases h1 : listOf a = i ∧ u = lo a
      · obtain ⟨ha, rfl⟩ := h1
        obtain ⟨h0, h01⟩ := h a ha
        have e1 : sigB i lo hi (ξB (a, lo a)) = algebraMap _ _ (YB lo hi a * t₂B ^ ((lo a).toNat + 1) -
            WB lo hi a * t₁B ^ ((lo a).toNat + 1)) * Dinv (lo a).toNat := by
          simp [sigB, ξB, sigV, ha]
        rw [e1, map_mul, tauR_alg]
        have hY : tauB i lo hi (YB lo hi a) =
            ξB (a, lo a) * t₁B ^ (lo a).toNat + ξB (a, lo a + 1) * t₁B ^ ((lo a).toNat + 1) := by
          rw [YB, map_sub, tauB_ρ i lo hi a _ (tauB_t₁ i lo hi)]
          rw [show tauB i lo hi (ξB (a, lo a)) = XB lo hi a t₁B by simp [tauB, ξB, tauV, ha],
            XB_split lo hi a h0 h01]
          ring
        have hW : tauB i lo hi (WB lo hi a) =
            ξB (a, lo a) * t₂B ^ (lo a).toNat + ξB (a, lo a + 1) * t₂B ^ ((lo a).toNat + 1) := by
          rw [WB, map_sub, tauB_ρ i lo hi a _ (tauB_t₂ i lo hi)]
          rw [show tauB i lo hi (ξB (a, lo a + 1)) = XB lo hi a t₂B by simp [tauB, ξB, tauV, ha],
            XB_split lo hi a h0 h01]
          ring
        simp only [map_sub, map_mul, map_pow, hY, hW, tauB_t₁, tauB_t₂]
        simp only [DB, map_mul, map_sub, map_pow, map_add] at hD ⊢
        linear_combination algebraMap _ _ (ξB (a, lo a)) * hD
      by_cases h2 : listOf a = i ∧ u = lo a + 1
      · obtain ⟨ha, rfl⟩ := h2
        obtain ⟨h0, h01⟩ := h a ha
        have e2 : sigB i lo hi (ξB (a, lo a + 1)) = algebraMap _ _ (WB lo hi a * t₁B ^ (lo a).toNat -
            YB lo hi a * t₂B ^ (lo a).toNat) * Dinv (lo a).toNat := by
          simp [sigB, ξB, sigV, ha]
        rw [e2, map_mul, tauR_alg]
        have hY : tauB i lo hi (YB lo hi a) =
            ξB (a, lo a) * t₁B ^ (lo a).toNat + ξB (a, lo a + 1) * t₁B ^ ((lo a).toNat + 1) := by
          rw [YB, map_sub, tauB_ρ i lo hi a _ (tauB_t₁ i lo hi)]
          rw [show tauB i lo hi (ξB (a, lo a)) = XB lo hi a t₁B by simp [tauB, ξB, tauV, ha],
            XB_split lo hi a h0 h01]
          ring
        have hW : tauB i lo hi (WB lo hi a) =
            ξB (a, lo a) * t₂B ^ (lo a).toNat + ξB (a, lo a + 1) * t₂B ^ ((lo a).toNat + 1) := by
          rw [WB, map_sub, tauB_ρ i lo hi a _ (tauB_t₂ i lo hi)]
          rw [show tauB i lo hi (ξB (a, lo a + 1)) = XB lo hi a t₂B by simp [tauB, ξB, tauV, ha],
            XB_split lo hi a h0 h01]
          ring
        simp only [map_sub, map_mul, map_pow, hY, hW, tauB_t₁, tauB_t₂]
        simp only [DB, map_mul, map_sub, map_pow, map_add] at hD ⊢
        linear_combination algebraMap _ _ (ξB (a, lo a + 1)) * hD
      · rw [sigB_ξ_of i lo hi (a, u) h1 h2, tauR_alg, tauB_ξ_of i lo hi (a, u) h1 h2]

end Circle.S5c
