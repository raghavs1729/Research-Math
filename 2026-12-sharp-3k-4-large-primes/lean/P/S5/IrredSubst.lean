import P.S5.MonoMaps
import P.S5.FourierMinor
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# S5/IrredSubst — B5.4(a): `f(T^Q, x)` is irreducible (focalroots.md l.68–76)

For `f ∈ ℂ[z, x]` irreducible, Laurent-primitive (`z ∤ f`, `z − c ∤ f` for `c ≠ 0`), `Q` prime with
every `x`-degree of `f` below `Q`: `F = f(z^Q, x)` is irreducible. Proof: `σ = (z ↦ ζz)` fixes `F`. For an
irreducible factor `g` of `F`:
* if `σg ≁ g`, the `σ^k g` (`k < Q`) are pairwise non-associated (Q prime) irreducible factors of `F`, so
  `Q · deg_{x_a} g ≤ deg_{x_a} F < Q`: `g ∈ ℂ[z]`, so `z − c ∣ g ∣ F`, hence `z − c^Q ∣ f`: excluded;
* if `σg = u·g`, the `z`-exponents of `g` are all `≡ r (mod Q)`; `r ≠ 0` gives `z ∣ g ∣ F`, excluded; `r = 0`
  gives `g = g₀(z^Q, x)`, and projecting `F = g h` onto `z`-exponents `≡ 0` gives `f = g₀ h₀`, so `g ~ F`.
-/

open MvPolynomial

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- `z ↦ d` -/
def evZ (d : ℂ) : R →ₐ[ℂ] R := aeval fun o => Option.elim o (C d) (fun a => X (some a))

/-- the factor theorem in `z`: `z − d ∣ p − p(d, x)` -/
theorem dvd_sub_evZ (d : ℂ) (p : R) : (X none - C d : R) ∣ p - evZ d p := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have : (Ideal.Quotient.mkₐ ℂ (Ideal.span {(X none - C d : R)})).comp (evZ d) =
      Ideal.Quotient.mkₐ ℂ (Ideal.span {(X none - C d : R)}) := by
    rw [evZ, comp_aeval]
    refine MvPolynomial.algHom_ext fun o => ?_
    cases o with
    | none =>
      simp only [aeval_X, Option.elim]
      rw [eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    | some a => simp
  have h2 := congrArg (fun ψ => ψ p) this
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h2
  exact h2.symm

theorem dvd_of_evZ_eq_zero (d : ℂ) (p : R) (h : evZ d p = 0) : (X none - C d : R) ∣ p := by
  have := dvd_sub_evZ d p
  rwa [h, sub_zero] at this

theorem evZ_eq_zero_of_dvd (d : ℂ) (p : R) (h : (X none - C d : R) ∣ p) : evZ d p = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [evZ]

theorem evZ_substTQ (Q : ℕ) (d : ℂ) (f : R) : evZ d (substTQ Q f) = evZ (d ^ Q) f := by
  rw [substTQ, evZ, comp_aeval_apply, evZ]
  congr 2
  funext o
  cases o <;> simp

theorem rot_rot (c c' : ℂ) (g : R) : rot c (rot c' g) = rot (c * c') g := by
  ext m; rw [coeff_rot, coeff_rot, coeff_rot, mul_pow]; ring

theorem rot_one (g : R) : rot 1 g = g := by
  ext m; rw [coeff_rot, one_pow, one_mul]

theorem rot_substTQ {Q : ℕ} {c : ℂ} (hc : c ^ Q = 1) (f : R) : rot c (substTQ Q f) = substTQ Q f := by
  ext m
  rw [coeff_rot]
  by_cases h : Q ∣ m none
  · obtain ⟨k, hk⟩ := h; rw [hk, pow_mul, hc, one_pow, one_mul]
  · rw [coeff_substTQ_of_not_dvd Q f m h, mul_zero]

/-- `rot c` as a ring automorphism, `c ≠ 0` -/
def rotEquiv (c : ℂ) (hc : c ≠ 0) : R ≃+* R where
  toFun := rot c
  invFun := rot c⁻¹
  left_inv g := by rw [rot_rot, inv_mul_cancel₀ hc, rot_one]
  right_inv g := by rw [rot_rot, mul_inv_cancel₀ hc, rot_one]
  map_mul' := rot_mul c
  map_add' := rot_add c

end Circle.S5
