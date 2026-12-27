import P.Mono.QGalSP
import P.Mono.SimpleChain
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Mono/QGalDistinct — **`QPhasesDistinct`**: the conjugate factors of the cover are pairwise non-associate

Source: w3-roots.tex l.69–70 ("two of them are not associate"). Proof: `f = S3.f l` is irreducible and
Laurent-primitive (S3Data.hf), so `f(w^d, x)` has no square factor (`sq_not_dvd_substTQ`): if `P² ∣ f(w^d, x)`,
then `P ∣ f(w^d,x)` and `P ∣ (∂_a f)(w^d,x)`; the norm `N = ∏_{c^d = 1} P(c w, x)` is invariant under `w ↦ c w`,
so `N = n(w^d, x)`, and `n ∣ f^k`, `n ∣ (∂_a f)^k` with `n` not a unit force `f ∣ ∂_a f`, impossible. Two
associate conjugates `F(ζ_k w), F(ζ_{k'} w)` in `f(w^d) ~ w^r ∏_j F(ζ_j w)` would give such a square.
The statement is for the cover data `CoverData1` of any degree `d` (it uses only the irreducibility of `f`
and the relation (7)), so it is not the universal trap of `coverAbsIrrAll_forces_degree_one`.
-/

open Polynomial Finset

noncomputable section

namespace Circle.Mono.QGal

open Circle Circle.S5 Circle.QB Circle.QE

variable {m₁ m₂ m₃ : ℕ}

local notation "Rz" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- `substTQ` as an algebra hom -/
def sT (d : ℕ) : Rz →ₐ[ℂ] Rz :=
  MvPolynomial.aeval fun o => Option.elim o (MvPolynomial.X none ^ d) (fun a => MvPolynomial.X (some a))

theorem sT_apply (d : ℕ) (p : Rz) : sT d p = substTQ d p := rfl

/-- divisibility of `substTQ`-images comes from divisibility -/
theorem dvd_of_substTQ_dvd {d : ℕ} (hd : 0 < d) {a b : Rz} (h : substTQ d a ∣ substTQ d b) : a ∣ b := by
  obtain ⟨k, hk⟩ := h
  have hproj : substTQ d b = substTQ d a * projQ d k := by
    calc substTQ d b = projQ d (substTQ d b) := (projQ_substTQ d b).symm
      _ = projQ d (substTQ d a * k) := by rw [hk]
      _ = substTQ d a * projQ d k := projQ_substTQ_mul d a k
  obtain ⟨k₀, hk₀⟩ := exists_substTQ_eq hd (projQ d k) (fun n hn => by
    rw [MvPolynomial.mem_support_iff, coeff_projQ] at hn
    split_ifs at hn with h1
    · exact h1
    · exact absurd rfl hn)
  exact ⟨k₀, substTQ_injective hd (by rw [substTQ_mul, hk₀]; exact hproj)⟩

/-- `∂_{x_a}` commutes with `z ↦ z^d` -/
theorem pderiv_substTQ (d : ℕ) (a : Idx m₁ m₂ m₃) (p : Rz) :
    MvPolynomial.pderiv (some a) (substTQ d p) = substTQ d (MvPolynomial.pderiv (some a) p) := by
  classical
  rw [substTQ, derivation_aeval, Fintype.sum_option]
  simp only [Option.elim, MvPolynomial.pderiv_X, Pi.single_apply]
  have h0 : MvPolynomial.pderiv (some a) (MvPolynomial.X none ^ d : Rz) = 0 := by
    rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne (by simp), smul_zero, smul_zero]
  rw [h0, mul_zero, zero_add]
  simp only [Option.some.injEq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

/-- the norm over the `d`-th roots of unity -/
def normP (d : ℕ) (P : Rz) : Rz := ∏ c ∈ nthRootsFinset d (1 : ℂ), rot c P

theorem rot_normP {d : ℕ} (hd : 0 < d) (P : Rz) {c₀ : ℂ} (hc₀ : c₀ ^ d = 1) :
    rot c₀ (normP d P) = normP d P := by
  have hc0 : c₀ ≠ 0 := by rintro rfl; rw [zero_pow hd.ne'] at hc₀; exact zero_ne_one hc₀
  rw [normP, show rot c₀ (∏ c ∈ nthRootsFinset d (1 : ℂ), rot c P) =
      ∏ c ∈ nthRootsFinset d (1 : ℂ), rot c₀ (rot c P) from map_prod (rotEquiv c₀ hc0) _ _]
  simp only [Circle.S5.rot_rot]
  refine Finset.prod_nbij' (fun x => c₀ * x) (fun x => c₀⁻¹ * x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_nthRootsFinset hd] at hx ⊢
    rw [mul_pow, hc₀, hx, one_mul]
  · intro x hx
    rw [mem_nthRootsFinset hd] at hx ⊢
    rw [mul_pow, inv_pow, hc₀, hx, inv_one, one_mul]
  · intro x _; simp [hc0]
  · intro x _; simp [hc0]
  · intro x _; rfl

theorem normP_eq_substTQ {d : ℕ} (hd : 0 < d) (P : Rz) : ∃ n : Rz, substTQ d n = normP d P := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  refine exists_substTQ_eq hd _ fun m hm => ?_
  have h1 := congrArg (fun p : Rz => p.coeff m) (rot_normP hd P hζ.pow_eq_one)
  simp only [Circle.S5.coeff_rot] at h1
  have hne := MvPolynomial.mem_support_iff.mp hm
  have h2 : ζ ^ (m none) = 1 := by
    have : ζ ^ (m none) * (normP d P).coeff m = 1 * (normP d P).coeff m := by rw [h1, one_mul]
    exact mul_right_cancel₀ hne this
  exact (hζ.pow_eq_one_iff_dvd _).mp h2

/-- **`f(z^d, x)` has no square factor** for `f` irreducible and Laurent-primitive -/
theorem sq_not_dvd_substTQ {d : ℕ} (hd : 0 < d) (f : Rz) (hf : Irreducible f) (hLP : LaurentPrimitive f)
    (P : Rz) (hPu : ¬ IsUnit P) (hPP : P * P ∣ substTQ d f) : False := by
  classical
  -- an arc variable of positive degree
  obtain ⟨a, ha⟩ : ∃ a, 0 < MvPolynomial.degreeOf (some a) f := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := exists_linear_factor f (fun a => Nat.le_zero.mp (h a)) hf.ne_zero hf.not_isUnit
    by_cases hc0 : c = 0
    · subst hc0; rw [map_zero, sub_zero] at hc; exact hLP.1 hc
    · exact hLP.2 c hc0 hc
  set g := MvPolynomial.pderiv (some a) f
  have hgd := pderiv_ne_zero (some a) f ha
  have hfg : ¬ f ∣ g := by
    rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hgd hk
    have := MvPolynomial.degreeOf_mul_eq (n := some a) hf.ne_zero hk0
    rw [← hk] at this
    have h2 := degreeOf_pderiv_lt (some a) f ha
    change MvPolynomial.degreeOf (some a) g < _ at h2
    omega
  -- `P` divides `f(z^d)` and `g(z^d)`
  obtain ⟨h, hh⟩ := hPP
  have hPf : P ∣ substTQ d f := ⟨P * h, by rw [hh]; ring⟩
  have hPg : P ∣ substTQ d g := by
    rw [← pderiv_substTQ, hh, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
    exact ⟨MvPolynomial.pderiv (some a) P * h + MvPolynomial.pderiv (some a) P * h +
      P * MvPolynomial.pderiv (some a) h, by ring⟩
  -- the norm
  set μ := nthRootsFinset d (1 : ℂ)
  have hrot : ∀ c ∈ μ, ∀ q : Rz, P ∣ substTQ d q → rot c P ∣ substTQ d q := by
    intro c hc q hq
    have hcd : c ^ d = 1 := (mem_nthRootsFinset hd 1).mp hc
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_pow hd.ne'] at hcd; exact zero_ne_one hcd
    have := map_dvd (rotEquiv c hc0) hq
    change rot c P ∣ rot c (substTQ d q) at this
    rwa [rot_substTQ hcd] at this
  have hN : ∀ q : Rz, P ∣ substTQ d q → normP d P ∣ substTQ d (q ^ μ.card) := by
    intro q hq
    rw [← sT_apply, map_pow, sT_apply, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun c hc => hrot c hc q hq
  obtain ⟨n, hn⟩ := normP_eq_substTQ hd P
  have hnf : n ∣ f ^ μ.card := dvd_of_substTQ_dvd hd (by rw [hn]; exact hN f hPf)
  have hng : n ∣ g ^ μ.card := dvd_of_substTQ_dvd hd (by rw [hn]; exact hN g hPg)
  -- `n` is not a unit
  have hnu : ¬ IsUnit n := by
    intro hu
    have hNu : IsUnit (normP d P) := by rw [← hn, ← sT_apply]; exact hu.map (sT d)
    have h1 : (1 : ℂ) ∈ μ := (mem_nthRootsFinset hd 1).mpr (one_pow d)
    have hPN : P ∣ normP d P := by
      rw [normP, ← Finset.mul_prod_erase _ _ h1, Circle.S5.rot_one]
      exact dvd_mul_right _ _
    exact hPu (isUnit_of_dvd_unit hPN hNu)
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow hf.prime _).mp hnf
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · exact hnu (by rw [hi0, pow_zero] at hi; exact hi.isUnit_iff.mpr isUnit_one)
  · have hfn : f ∣ n := (dvd_pow_self f hi0.ne').trans hi.symm.dvd
    exact hfg (hf.prime.dvd_of_dvd_pow (hfn.trans hng))

/-- **`QPhasesDistinct`** -/
theorem qPhasesDistinct : QPhasesDistinct := by
  classical
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD k k' hkk hass
  obtain ⟨hd, hOL, hF, hLP, hhom, hrel, -⟩ := hCD
  obtain ⟨-, hfirr, hfLP, -⟩ := (S3.hf l)
  obtain ⟨c, r₁, r₂, hc, hrel⟩ := hrel
  have hζ : ∀ j : Fin d, zetaD d j ≠ 0 := fun j => Complex.exp_ne_zero _
  set P := rot (zetaD d k) F
  have hPirr : Irreducible P := (MulEquiv.irreducible_iff (rotEquiv _ (hζ k)).toMulEquiv).mpr hF
  have hPLP : LaurentPrimitive P := laurentPrimitive_rot (hζ k) hLP
  obtain ⟨u, hu⟩ := hass
  -- `P²` divides the product of the conjugates
  have hprod : P * P ∣ ∏ j : Fin d, rot (Complex.exp (2 * Real.pi * Complex.I * j / d)) F := by
    have e1 := (Finset.mul_prod_erase Finset.univ
      (fun j : Fin d => rot (Complex.exp (2 * Real.pi * Complex.I * j / d)) F) (Finset.mem_univ k)).symm
    have hk' : k' ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm hkk, Finset.mem_univ _⟩
    have e2 := (Finset.mul_prod_erase (Finset.univ.erase k)
      (fun j : Fin d => rot (Complex.exp (2 * Real.pi * Complex.I * j / d)) F) hk').symm
    rw [e1, e2]
    have hPk' : rot (Complex.exp (2 * Real.pi * Complex.I * k' / d)) F = P * u := by
      rw [hu]; rfl
    rw [hPk']
    exact ⟨u * ∏ j ∈ (Finset.univ.erase k).erase k', rot (Complex.exp (2 * Real.pi * Complex.I * j / d)) F,
      by simp only [P, zetaD]; ring⟩
  -- hence `P²` divides `f(w^d)`
  have hdiv : P * P ∣ MvPolynomial.X none ^ r₁ * substTQ d (S3.f l) := by
    have : MvPolynomial.X none ^ r₁ * substTQ d (S3.f l) = MvPolynomial.C c * MvPolynomial.X none ^ r₂ *
        ∏ j : Fin d, rot (Complex.exp (2 * Real.pi * Complex.I * j / d)) F := hrel
    rw [this]
    exact dvd_mul_of_dvd_right hprod _
  have hPX : ¬ P ∣ MvPolynomial.X none ^ r₁ := by
    intro h
    have := hPirr.prime.dvd_of_dvd_pow h
    exact hPLP.1 ((hPirr.dvd_symm (MvPolynomial.prime_X (R := ℂ)).irreducible this))
  have hP1 : P ∣ substTQ d (S3.f l) :=
    (hPirr.prime.dvd_or_dvd (dvd_trans (dvd_mul_right P P) hdiv)).resolve_left hPX
  obtain ⟨S1, hS1⟩ := hP1
  have hP2 : P ∣ S1 := by
    have h1 : P * P ∣ P * (MvPolynomial.X none ^ r₁ * S1) := by
      rw [show P * (MvPolynomial.X none ^ r₁ * S1) = MvPolynomial.X none ^ r₁ * (P * S1) by ring, ← hS1]
      exact hdiv
    have h2 := (mul_dvd_mul_iff_left hPirr.ne_zero).mp h1
    exact (hPirr.prime.dvd_or_dvd h2).resolve_left hPX
  obtain ⟨S2, hS2⟩ := hP2
  exact sq_not_dvd_substTQ hd (S3.f l) hfirr hfLP P hPirr.not_isUnit ⟨S2, by rw [hS1, hS2]; ring⟩

/-- **`QSimplePoint`**, no named input left -/
theorem qSimplePoint : QSimplePoint := qSimplePoint_of qPhasesDistinct

/-- **`Q36GaloisAbs` from (L.tensor) alone** -/
theorem q36GaloisAbs_of_lTensor (hL : Circle.S5c.LTensor) : Q36GaloisAbs :=
  q36GaloisAbs_of_distinct hL qPhasesDistinct

end Circle.Mono.QGal
