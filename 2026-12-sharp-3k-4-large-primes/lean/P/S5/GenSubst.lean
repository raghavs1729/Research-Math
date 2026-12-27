import P.S5.GenExtreme
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MvPolynomial.Division

/-!
# S5/GenSubst — the triangular change of coefficients `ξ_{a,lo} ↦ ξ_{a,lo} − Σ_{u>lo} ξ_{a,u} T^{u−lo}`

Over `ℂ[ξ][T]` the substitution `θ` sends the generic `X_a(T) = Σ_u ξ_{a,u} T^u` to `ξ_{a,lo} T^{lo}`, so
`θ(f(T^Q, X(T))) = f(T^Q, ξ_lo T^lo)`; then `φ : ξ_{a,lo} ↦ ξ_{a,lo} T^{K − lo}` turns this into
`T^{K d} f(T^Q, ξ_lo)` for `f` homogeneous of degree `d` in `x`. Both are injective (`θ` has an explicit
inverse, `φ` becomes the inclusion after composing with `ξ_{a,lo} ↦ ξ_{a,lo} T^{lo − K}` into Laurent
polynomials). `f(T^Q, ξ_lo)` is irreducible in `ℂ[ξ][T]` (renaming of the irreducible `f(z^Q, x)`),
and `T` does not divide it (`z ∤ f`).
-/

open Polynomial Finset

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the coefficient ring `ℂ[ξ]` -/
abbrev Rξ (m₁ m₂ m₃ : ℕ) := MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ

section subst

variable {S : Type*} [CommRing S]

/-- the ring hom `ℂ[ξ][T] → S` given by the images of the `ξ_p`, of `T`, and of the constants -/
def substH (v : Idx m₁ m₂ m₃ × ℤ → S) (t : S) (ι : ℂ →+* S) : (Rξ m₁ m₂ m₃)[X] →+* S :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom ι v) t

@[simp] theorem substH_X (v : Idx m₁ m₂ m₃ × ℤ → S) (t : S) (ι : ℂ →+* S) :
    substH v t ι X = t := by simp [substH]

@[simp] theorem substH_C_X (v : Idx m₁ m₂ m₃ × ℤ → S) (t : S) (ι : ℂ →+* S) (p : Idx m₁ m₂ m₃ × ℤ) :
    substH v t ι (C (MvPolynomial.X p)) = v p := by simp [substH]

@[simp] theorem substH_C_C (v : Idx m₁ m₂ m₃ × ℤ → S) (t : S) (ι : ℂ →+* S) (r : ℂ) :
    substH v t ι (C (MvPolynomial.C r)) = ι r := by simp [substH]

/-- two ring homs out of `ℂ[ξ][T]` agreeing on `T`, the `ξ_p` and the constants agree -/
theorem ringHom_ext_Rξ {f g : (Rξ m₁ m₂ m₃)[X] →+* S}
    (hX : f X = g X) (hξ : ∀ p, f (C (MvPolynomial.X p)) = g (C (MvPolynomial.X p)))
    (hc : ∀ r, f (C (MvPolynomial.C r)) = g (C (MvPolynomial.C r))) : f = g := by
  refine Polynomial.ringHom_ext (fun a => ?_) hX
  have : f.comp Polynomial.C = g.comp Polynomial.C :=
    MvPolynomial.ringHom_ext (fun r => hc r) (fun p => hξ p)
  exact congrArg (fun F : Rξ m₁ m₂ m₃ →+* S => F a) this

end subst

/-- `g(T^Q, h(T))` over `ℂ[ξ]` -/
def aevalQ (Q : ℕ) (h : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X]) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    (Rξ m₁ m₂ m₃)[X] :=
  MvPolynomial.aeval (fun o => Option.elim o (X ^ Q) h) g

theorem aevalQ_eq_sum (Q : ℕ) (h : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X])
    (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    aevalQ Q h g = ∑ c ∈ g.support, C (MvPolynomial.C (g.coeff c)) *
      (X ^ (Q * c none) * ∏ a : Idx m₁ m₂ m₃, h a ^ c (some a)) := by
  conv_lhs => rw [aevalQ, g.as_sum, map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
  simp only [Option.elim, ← pow_mul]

theorem aevalQ_congr (Q : ℕ) {h h' : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X]}
    (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hh : ∀ c ∈ g.support, ∀ a, c (some a) ≠ 0 → h a = h' a) : aevalQ Q h g = aevalQ Q h' g := by
  rw [aevalQ_eq_sum, aevalQ_eq_sum]
  refine sum_congr rfl fun c hc => ?_
  congr 2
  refine prod_congr rfl fun a _ => ?_
  by_cases h0 : c (some a) = 0
  · simp [h0]
  · rw [hh c hc a h0]

theorem map_aevalQ (φ : (Rξ m₁ m₂ m₃)[X] →+* (Rξ m₁ m₂ m₃)[X]) (hX : φ X = X)
    (hC : ∀ r, φ (C (MvPolynomial.C r)) = C (MvPolynomial.C r)) (Q : ℕ)
    (h : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X]) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    φ (aevalQ Q h g) = aevalQ Q (fun a => φ (h a)) g := by
  rw [aevalQ_eq_sum, aevalQ_eq_sum, map_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [map_mul, map_pow, map_prod, hX, hC]

theorem genRoot_eq_aevalQ (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    genRoot Q lo hi g = aevalQ Q (genX lo hi) g := rfl

variable (lo hi : Idx m₁ m₂ m₃ → ℤ)

/-! ### the triangular substitution `θ` -/

/-- images of the coefficients under `θ_s` (`s = −1`: `θ`, `s = 1`: its inverse) -/
def thetaV (s : ℂ) (p : Idx m₁ m₂ m₃ × ℤ) : (Rξ m₁ m₂ m₃)[X] :=
  if p.2 = lo p.1 ∧ 0 ≤ lo p.1 then
    C (MvPolynomial.X p) + C (MvPolynomial.C s) *
      ∑ u ∈ Ioc (lo p.1) (hi p.1), C (MvPolynomial.X (p.1, u)) * X ^ (u - lo p.1).toNat
  else C (MvPolynomial.X p)

/-- `θ_s` -/
def theta (s : ℂ) : (Rξ m₁ m₂ m₃)[X] →+* (Rξ m₁ m₂ m₃)[X] :=
  substH (thetaV lo hi s) X (Polynomial.C.comp MvPolynomial.C)

theorem thetaV_of_ne (s : ℂ) (a : Idx m₁ m₂ m₃) (u : ℤ) (hu : u ≠ lo a) :
    thetaV lo hi s (a, u) = C (MvPolynomial.X (a, u)) := by
  rw [thetaV, if_neg]
  rintro ⟨h, -⟩
  exact hu h

theorem theta_X (s : ℂ) : theta lo hi s X = X := substH_X _ _ _

theorem theta_C_C (s : ℂ) (r : ℂ) :
    theta lo hi s (C (MvPolynomial.C r)) = C (MvPolynomial.C r) := substH_C_C _ _ _ _

theorem theta_leftInverse (s : ℂ) :
    Function.LeftInverse (theta lo hi (-s)) (theta lo hi s) := by
  intro y
  have : (theta lo hi (-s)).comp (theta lo hi s) = RingHom.id _ := by
    refine ringHom_ext_Rξ ?_ (fun p => ?_) (fun r => ?_)
    · simp [theta_X]
    · simp only [RingHom.comp_apply, RingHom.id_apply, theta, substH_C_X]
      rw [thetaV]
      split_ifs with h
      · simp only [map_add, map_mul, map_sum, map_pow, substH_C_X, substH_C_C, substH_X,
          RingHom.comp_apply]
        rw [thetaV, if_pos h]
        have hs : ∀ u ∈ Ioc (lo p.1) (hi p.1),
            thetaV lo hi (-s) (p.1, u) = C (MvPolynomial.X (p.1, u)) :=
          fun u hu => thetaV_of_ne lo hi _ _ _ (ne_of_gt (mem_Ioc.mp hu).1)
        have e : ∑ x ∈ Ioc (lo p.1) (hi p.1), thetaV lo hi (-s) (p.1, x) * X ^ (x - lo p.1).toNat =
            ∑ u ∈ Ioc (lo p.1) (hi p.1), C (MvPolynomial.X (p.1, u)) * X ^ (u - lo p.1).toNat :=
          Finset.sum_congr rfl fun x hx => by rw [hs x hx]
        rw [e]
        simp only [map_neg]
        ring
      · simp only [substH_C_X]
        rw [thetaV, if_neg h]
    · simp [theta_C_C]
  exact congrArg (fun F : (Rξ m₁ m₂ m₃)[X] →+* (Rξ m₁ m₂ m₃)[X] => F y) this

theorem theta_injective (s : ℂ) : Function.Injective (theta lo hi s) :=
  (theta_leftInverse lo hi s).injective

/-- `θ X_a = ξ_{a,lo} T^{lo}` -/
theorem theta_gX (a : Idx m₁ m₂ m₃) (h0 : 0 ≤ lo a) (h1 : lo a ≤ hi a) :
    theta lo hi (-1) (genX lo hi a) = C (MvPolynomial.X (a, lo a)) * X ^ (lo a).toNat := by
  rw [genX, map_sum, Finset.Icc_eq_cons_Ioc h1, Finset.sum_cons]
  simp only [map_mul, map_pow, theta, substH_C_X, substH_X]
  rw [thetaV, if_pos ⟨rfl, h0⟩]
  have hrest : ∀ u ∈ Ioc (lo a) (hi a),
      thetaV lo hi (-1) (a, u) * X ^ u.toNat = C (MvPolynomial.X (a, u)) * X ^ u.toNat :=
    fun u hu => by rw [thetaV_of_ne lo hi _ _ _ (ne_of_gt (mem_Ioc.mp hu).1)]
  have hpow : ∀ u ∈ Ioc (lo a) (hi a),
      (C (MvPolynomial.X (a, u)) * X ^ (u - lo a).toNat * X ^ (lo a).toNat : (Rξ m₁ m₂ m₃)[X]) =
        C (MvPolynomial.X (a, u)) * X ^ u.toNat := by
    intro u hu
    have h2 := (mem_Ioc.mp hu).1
    rw [mul_assoc, ← pow_add]
    congr 2
    have e1 := Int.toNat_of_nonneg h0
    have e2 := Int.toNat_of_nonneg (le_of_lt (lt_of_le_of_lt h0 h2))
    have e3 := Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_lt h2))
    omega
  rw [Finset.sum_congr rfl hrest, add_mul, mul_assoc, Finset.sum_mul,
    Finset.sum_congr rfl hpow]
  simp only [map_neg, map_one]
  ring

/-- `f(T^Q, ξ_lo T^lo)` -/
def gB (Q : ℕ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : (Rξ m₁ m₂ m₃)[X] :=
  aevalQ Q (fun a => C (MvPolynomial.X (a, lo a)) * X ^ (lo a).toNat) g

/-- `f(T^Q, ξ_lo)` -/
def gF (Q : ℕ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : (Rξ m₁ m₂ m₃)[X] :=
  aevalQ Q (fun a => C (MvPolynomial.X (a, lo a))) g

theorem theta_genRoot (Q : ℕ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hw : ∀ c ∈ g.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a) :
    theta lo hi (-1) (genRoot Q lo hi g) = gB lo Q g := by
  rw [genRoot_eq_aevalQ, map_aevalQ _ (theta_X lo hi _) (theta_C_C lo hi _), gB]
  exact aevalQ_congr Q g fun c hc a ha => theta_gX lo hi a (hw c hc a ha).1 (hw c hc a ha).2

/-! ### the rescaling `φ` -/

/-- images under `φ_K : ξ_{a,lo} ↦ ξ_{a,lo} T^{K − lo}` -/
def phiV (K : ℕ) (p : Idx m₁ m₂ m₃ × ℤ) : (Rξ m₁ m₂ m₃)[X] :=
  if p.2 = lo p.1 ∧ 0 ≤ lo p.1 then C (MvPolynomial.X p) * X ^ (K - (lo p.1).toNat)
  else C (MvPolynomial.X p)

def phi (K : ℕ) : (Rξ m₁ m₂ m₃)[X] →+* (Rξ m₁ m₂ m₃)[X] :=
  substH (phiV lo K) X (Polynomial.C.comp MvPolynomial.C)

/-- the Laurent left inverse of `φ_K` -/
def psiV (K : ℕ) (p : Idx m₁ m₂ m₃ × ℤ) : LaurentPolynomial (Rξ m₁ m₂ m₃) :=
  if p.2 = lo p.1 ∧ 0 ≤ lo p.1 then
    LaurentPolynomial.C (MvPolynomial.X p) * LaurentPolynomial.T (-((K - (lo p.1).toNat : ℕ) : ℤ))
  else LaurentPolynomial.C (MvPolynomial.X p)

theorem phi_injective (K : ℕ) : Function.Injective (phi lo K) := by
  let Ψ : (Rξ m₁ m₂ m₃)[X] →+* LaurentPolynomial (Rξ m₁ m₂ m₃) :=
    substH (psiV lo K) (LaurentPolynomial.T 1) (LaurentPolynomial.C.comp MvPolynomial.C)
  have h : Ψ.comp (phi lo K) = (Polynomial.toLaurent : (Rξ m₁ m₂ m₃)[X] →+* _) := by
    refine ringHom_ext_Rξ ?_ (fun p => ?_) (fun r => ?_)
    · simp [phi, Ψ, Polynomial.toLaurent_X]
    · rw [RingHom.comp_apply, Polynomial.toLaurent_C]
      simp only [phi, substH_C_X]
      rw [phiV]
      split_ifs with hp
      · simp only [map_mul, map_pow, Ψ, substH_C_X, substH_X]
        rw [psiV, if_pos hp, LaurentPolynomial.T_pow, mul_assoc, ← LaurentPolynomial.T_add]
        simp
      · simp only [Ψ, substH_C_X]
        rw [psiV, if_neg hp]
    · simp [phi, Ψ, Polynomial.toLaurent_C]
  intro x y hxy
  apply Polynomial.toLaurent_injective
  have := congrArg Ψ hxy
  have hx := congrArg (fun F : (Rξ m₁ m₂ m₃)[X] →+* _ => F x) h
  have hy := congrArg (fun F : (Rξ m₁ m₂ m₃)[X] →+* _ => F y) h
  simp only [RingHom.comp_apply] at hx hy
  rw [← hx, ← hy, this]

theorem phi_X (K : ℕ) : phi lo K X = X := substH_X _ _ _

theorem phi_C_C (K : ℕ) (r : ℂ) : phi lo K (C (MvPolynomial.C r)) = C (MvPolynomial.C r) :=
  substH_C_C _ _ _ _

theorem phi_gB (Q K d : ℕ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hw : ∀ c ∈ g.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ (lo a).toNat ≤ K)
    (hd : ∀ c ∈ g.support, ∑ a : Idx m₁ m₂ m₃, c (some a) = d) :
    phi lo K (gB lo Q g) = X ^ (K * d) * gF lo Q g := by
  rw [gB, map_aevalQ _ (phi_X lo K) (phi_C_C lo K)]
  rw [aevalQ_congr Q g (h' := fun a => C (MvPolynomial.X (a, lo a)) * X ^ K) fun c hc a ha => by
    obtain ⟨h0, hK⟩ := hw c hc a ha
    simp only [map_mul, map_pow, phi, substH_C_X, substH_X]
    rw [phiV, if_pos ⟨rfl, h0⟩, mul_assoc, ← pow_add, Nat.sub_add_cancel hK]]
  rw [gF, aevalQ_eq_sum, aevalQ_eq_sum, Finset.mul_sum]
  refine sum_congr rfl fun c hc => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← pow_mul]
  rw [← Finset.mul_sum, hd c hc]
  ring

/-! ### `f(T^Q, ξ_lo)` is irreducible and prime to `T` -/

theorem X_none_dvd_of_exponents (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (h : ∀ c ∈ g.support, c none ≠ 0) :
    (MvPolynomial.X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ∣ g := by
  rw [g.as_sum]
  exact Finset.dvd_sum fun c hc => (MvPolynomial.X_dvd_monomial).mpr (Or.inr (h c hc))

/-- the renaming `z ↦ T`, `x_a ↦ ξ_{a,lo a}` -/
def loRen : ZX m₁ m₂ m₃ → Option (Idx m₁ m₂ m₃ × ℤ) := fun o => o.map fun a => (a, lo a)

theorem loRen_injective : Function.Injective (loRen lo (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := by
  intro o o' h
  cases o <;> cases o' <;> simp_all [loRen]

theorem gF_eq (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    gF lo Q f = MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.rename (loRen lo) (substTQ Q f)) := by
  have h : ((MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃ × ℤ)).toAlgHom.comp
      (MvPolynomial.rename (loRen lo))).comp
      (MvPolynomial.aeval fun o : ZX m₁ m₂ m₃ =>
        Option.elim o (MvPolynomial.X none ^ Q) (fun a => MvPolynomial.X (some a))) =
      MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ =>
        Option.elim o (X ^ Q) (fun a => C (MvPolynomial.X (a, lo a)))) := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none => simp [loRen, MvPolynomial.optionEquivLeft_X_none]
    | some a => simp [loRen, MvPolynomial.optionEquivLeft_X_some]
  have := congrArg (fun F => F f) h
  simp only [AlgHom.comp_apply] at this
  rw [gF, aevalQ, ← this, substTQ]
  rfl

theorem irreducible_gF (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hF : Irreducible (substTQ Q f)) : Irreducible (gF lo Q f) := by
  rw [gF_eq]
  have hp : Prime (substTQ Q f) := hF.prime
  let e := Equiv.ofInjective _ (loRen_injective lo (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))
  have hren : MvPolynomial.rename (loRen lo) (substTQ Q f) =
      MvPolynomial.rename ((↑) : Set.range (loRen lo) → Option (Idx m₁ m₂ m₃ × ℤ))
        (MvPolynomial.rename e (substTQ Q f)) := by
    rw [MvPolynomial.rename_rename]
    rfl
  have h1 : Prime (MvPolynomial.rename e (substTQ Q f)) :=
    (MulEquiv.prime_iff (MvPolynomial.renameEquiv ℂ e).toMulEquiv).mpr hp
  have h2 := (MvPolynomial.prime_rename_iff (Set.range (loRen lo))).mpr h1
  rw [← hren] at h2
  exact ((MulEquiv.prime_iff (MvPolynomial.optionEquivLeft ℂ _).toMulEquiv).mpr h2).irreducible

theorem coeff_zero_gF (Q : ℕ) (hQ : 0 < Q) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    (gF lo Q g).coeff 0 = ∑ c ∈ g.support.filter (fun c => c none = 0),
      MvPolynomial.C (g.coeff c) *
        ∏ a : Idx m₁ m₂ m₃, (MvPolynomial.X (a, lo a) : Rξ m₁ m₂ m₃) ^ c (some a) := by
  rw [gF, aevalQ_eq_sum, finsetSum_coeff, Finset.sum_filter]
  refine sum_congr rfl fun c _ => ?_
  have : ∏ a : Idx m₁ m₂ m₃, (C (MvPolynomial.X (a, lo a)) : (Rξ m₁ m₂ m₃)[X]) ^ c (some a) =
      C (∏ a : Idx m₁ m₂ m₃, (MvPolynomial.X (a, lo a) : Rξ m₁ m₂ m₃) ^ c (some a)) := by
    simp only [map_prod, map_pow]
  rw [this, coeff_C_mul, mul_comm (X ^ _), coeff_C_mul, coeff_X_pow]
  by_cases h : c none = 0
  · simp [h]
  · have h' : (0 : ℕ) ≠ Q * c none := (Nat.mul_ne_zero hQ.ne' h).symm
    simp [h, h']

end Circle.S5
