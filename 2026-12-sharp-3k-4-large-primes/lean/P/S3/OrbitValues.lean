import P.S3.OrbitCompanion
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# S3/OrbitValues — B3.12: the transport `T ↦ ζT` at the grid points (w2-a6.tex, Proposition `lem:w2-posfields`,
"Descent")

Source: "By Lemma `w2-inputs`(c), `x_i(qT, M_i(T)^{-ᵀ} p_i) = x_i(T, p_i)` … the quantities `z`, `v_i`, `t_i` are
unchanged … at a point `T_n` with `T_{n+1}` also constrained by the same kind of condition, and `M^{±1}` regular, it
carries the value condition at `T_{n+1}` to that at `T_n`."

`Θ s : ℂ[p] → ℂ[p]` is the substitution `p ↦ Ñ(ζ^s) p` (`Ñ = Nmat`, without the denominator `π(ζ^s)`). Here:
* `theta_xAt`: `Θ_s(x(T_{s+1}, p)) = π(ζ^s) x(T_s, p)` (companion identity at `τ = ζ^s`);
* `theta_xDer`: if the input sums of list `l` vanish at `T_s` and `T_{s+1}` (both in `𝒮`), then
  `ζ Θ_s(∂_T u_l(x)(T_{s+1}, p)) = π(ζ^s) ∂_T u_l(x)(T_s, p)`: the derivative of the companion identity in `τ`,
  the extra terms being multiples of the vanishing input sums. This is "`t_i` unchanged" (`t = ∂_T u / (Q T^{Q−1})`).
-/

open Finset Circle MvPolynomial

set_option linter.unusedSectionVars false

noncomputable section

namespace S3.Orb

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool)
  (hne : ∀ a, (T.digitsOfArc Q closed a).Nonempty)

local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

/-- `τ_s = ζ^s` -/
abbrev tauS (s : ℕ) : ℂ := zeta Q ^ (s : ℤ)

theorem tauS_succ (s : ℕ) : tauS Q (s + 1) = zeta Q * tauS Q s := by
  rw [tauS, tauS, Nat.cast_succ, zpow_add_one₀ zeta_ne_zero', mul_comm]

theorem tauS_ne_zero (s : ℕ) : tauS Q s ≠ 0 := zpow_ne_zero _ zeta_ne_zero'

/-- `Ñ(ζ^s)` -/
def Nev (s : ℕ) (b b' : Idx m₁ m₂ m₃) : ℂ := (Nmat T Q closed hne b b').eval (tauS Q s)

/-- `Θ_s : p ↦ Ñ(ζ^s) p` -/
def Θ (s : ℕ) : Rp →ₐ[ℂ] Rp := aeval fun b => ∑ b', MvPolynomial.C (Nev T Q closed hne s b b') * X b'

theorem gAt_eq_Gt (s : ℕ) (b a : Idx m₁ m₂ m₃) :
    T.gAt Q closed s b a = Gt T Q closed (RingHom.id ℂ) (tauS Q s) b a := by
  rw [Trio.gAt, Gt]
  split_ifs
  · refine sum_congr rfl fun u _ => ?_
    simp only [RingHom.id_apply]
    ring
  · rfl

theorem xAt_eq (s : ℕ) (a : Idx m₁ m₂ m₃) :
    T.xAt Q closed s a = ∑ b, MvPolynomial.C (T.gAt Q closed s b a) * X b := rfl

theorem theta_lin (s : ℕ) (g : Idx m₁ m₂ m₃ → ℂ) :
    Θ T Q closed hne s (∑ b, MvPolynomial.C (g b) * X b) =
      ∑ b', MvPolynomial.C (∑ b, g b * Nev T Q closed hne s b b') * X b' := by
  simp only [map_sum, map_mul, Θ, aeval_C, aeval_X, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b' _ => ?_
  simp only [map_sum, sum_mul, map_mul, algebraMap_eq]
  refine sum_congr rfl fun b _ => ?_
  ring

/-- the companion identity at `τ = ζ^s` -/
theorem companion_at (s : ℕ) (a b' : Idx m₁ m₂ m₃) :
    ∑ b, T.gAt Q closed (s + 1) b a * Nev T Q closed hne s b b' =
      (piP T Q closed hne).eval (tauS Q s) * T.gAt Q closed s b' a := by
  have hc := companion T Q closed hne (RingHom.id ℂ) (tauS_ne_zero Q s) a b'
  simp only [RingHom.id_apply] at hc
  rw [gAt_eq_Gt, show (piP T Q closed hne).eval (tauS Q s) =
    (piP T Q closed hne).eval₂ (RingHom.id ℂ) (tauS Q s) from rfl, ← hc]
  refine sum_congr rfl fun b _ => ?_
  rw [gAt_eq_Gt, tauS_succ]
  rfl

/-- **`Θ_s(x(T_{s+1}, p)) = π(ζ^s) x(T_s, p)`** -/
theorem theta_xAt (s : ℕ) (a : Idx m₁ m₂ m₃) :
    Θ T Q closed hne s (T.xAt Q closed (s + 1) a) =
      MvPolynomial.C ((piP T Q closed hne).eval (tauS Q s)) * T.xAt Q closed s a := by
  rw [xAt_eq, theta_lin, xAt_eq, mul_sum]
  refine sum_congr rfl fun b' _ => ?_
  rw [← mul_assoc, ← map_mul, companion_at]

/-! ## the derivative identity -/

/-- `∂_τ G(τ)` -/
def Gd (τ : ℂ) (b a : Idx m₁ m₂ m₃) : ℂ :=
  if listOf b = listOf a then
    ∑ u ∈ T.digitsOfArc Q closed a,
      (zeta Q ^ ((jIndex b : ℤ) * u) / T.Dprime Q closed (listOf a) u) * ((u : ℂ) * τ ^ (u - 1))
  else 0

theorem gDerAt_eq (s : ℕ) (b a : Idx m₁ m₂ m₃) : T.gDerAt Q closed s b a = Gd T Q closed (tauS Q s) b a := by
  rw [Trio.gDerAt, Gd]
  split_ifs
  · refine sum_congr rfl fun u _ => ?_
    ring
  · rfl

theorem hasDerivAt_Gt {τ₀ : ℂ} (h : τ₀ ≠ 0) (b a : Idx m₁ m₂ m₃) :
    HasDerivAt (fun τ => Gt T Q closed (RingHom.id ℂ) τ b a) (Gd T Q closed τ₀ b a) τ₀ := by
  unfold Gt Gd
  split_ifs
  · exact HasDerivAt.fun_sum fun u _ => (hasDerivAt_zpow u τ₀ (Or.inl h)).const_mul _
  · exact hasDerivAt_const _ _

theorem coeff_lin (g : Idx m₁ m₂ m₃ → ℂ) (b₀ : Idx m₁ m₂ m₃) :
    (∑ b, MvPolynomial.C (g b) * X b : Rp).coeff (Finsupp.single b₀ 1) = g b₀ := by
  classical
  simp only [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one,
    mul_zero, sum_ite_eq, mem_univ, if_true]

theorem lsum_lin (l : Fin 3) (g : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) :
    lsum l (fun a => ∑ b, MvPolynomial.C (g b a) * X b : Idx m₁ m₂ m₃ → Rp) =
      ∑ b, MvPolynomial.C (∑ a ∈ arcsOf l, g b a) * X b := by
  rw [lsum, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [map_sum, sum_mul]

theorem gsum_zero_of_lsum (l : Fin 3) (n : ℕ) (h : lsum l (T.xAt Q closed n) = 0) (b : Idx m₁ m₂ m₃) :
    ∑ a ∈ arcsOf l, T.gAt Q closed n b a = 0 := by
  have h1 : lsum l (T.xAt Q closed n) = ∑ b, MvPolynomial.C (∑ a ∈ arcsOf l, T.gAt Q closed n b a) * X b :=
    lsum_lin l _
  have := congrArg (fun f : Rp => f.coeff (Finsupp.single b 1)) (h1.symm.trans h)
  simp only [coeff_lin] at this
  rw [this]; rfl

/-- the companion identity summed over list `l`, as functions of `τ ≠ 0` -/
theorem companion_lsum {τ : ℂ} (hτ : τ ≠ 0) (l : Fin 3) (b' : Idx m₁ m₂ m₃) :
    ∑ a ∈ arcsOf l, ∑ b, Gt T Q closed (RingHom.id ℂ) (zeta Q * τ) b a * (Nmat T Q closed hne b b').eval τ =
      (piP T Q closed hne).eval τ * ∑ a ∈ arcsOf l, Gt T Q closed (RingHom.id ℂ) τ b' a := by
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have := companion T Q closed hne (RingHom.id ℂ) hτ a b'
  simp only [RingHom.id_apply] at this
  exact this

/-- **the derivative identity** (`t` unchanged): if the input sums of list `l` vanish at `T_s` and `T_{s+1}`,
`ζ Θ_s(∂_T u_l(x)(T_{s+1})) = π(ζ^s) ∂_T u_l(x)(T_s)` -/
theorem theta_xDer (s : ℕ) (l : Fin 3) (h0 : lsum l (T.xAt Q closed s) = 0)
    (h1 : lsum l (T.xAt Q closed (s + 1)) = 0) :
    MvPolynomial.C (zeta Q) * Θ T Q closed hne s (lsum l (T.xDerAt Q closed (s + 1))) =
      MvPolynomial.C ((piP T Q closed hne).eval (tauS Q s)) * lsum l (T.xDerAt Q closed s) := by
  set τ₀ := tauS Q s
  have hτ₀ : τ₀ ≠ 0 := tauS_ne_zero Q s
  have hA := gsum_zero_of_lsum T Q closed l (s + 1) h1
  have hB := gsum_zero_of_lsum T Q closed l s h0
  -- derivatives of both sides of `companion_lsum`
  have key : ∀ b', zeta Q * ∑ b, (∑ a ∈ arcsOf l, Gd T Q closed (zeta Q * τ₀) b a) * Nev T Q closed hne s b b' =
      (piP T Q closed hne).eval τ₀ * ∑ a ∈ arcsOf l, Gd T Q closed τ₀ b' a := by
    intro b'
    have hζτ : zeta Q * τ₀ ≠ 0 := mul_ne_zero zeta_ne_zero' hτ₀
    have dF : HasDerivAt (fun τ => ∑ a ∈ arcsOf l, ∑ b,
        Gt T Q closed (RingHom.id ℂ) (zeta Q * τ) b a * (Nmat T Q closed hne b b').eval τ)
        (∑ a ∈ arcsOf l, ∑ b, (Gd T Q closed (zeta Q * τ₀) b a * (zeta Q * 1) *
          (Nmat T Q closed hne b b').eval τ₀ +
          Gt T Q closed (RingHom.id ℂ) (zeta Q * τ₀) b a * (Nmat T Q closed hne b b').derivative.eval τ₀)) τ₀ := by
      refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
      exact ((hasDerivAt_Gt T Q closed hζτ b a).comp τ₀ ((hasDerivAt_id τ₀).const_mul (zeta Q))).mul
        (Polynomial.hasDerivAt _ τ₀)
    have dH : HasDerivAt (fun τ => (piP T Q closed hne).eval τ * ∑ a ∈ arcsOf l, Gt T Q closed (RingHom.id ℂ) τ b' a)
        ((piP T Q closed hne).derivative.eval τ₀ * ∑ a ∈ arcsOf l, Gt T Q closed (RingHom.id ℂ) τ₀ b' a +
          (piP T Q closed hne).eval τ₀ * ∑ a ∈ arcsOf l, Gd T Q closed τ₀ b' a) τ₀ :=
      (Polynomial.hasDerivAt _ τ₀).mul (HasDerivAt.fun_sum fun a _ => hasDerivAt_Gt T Q closed hτ₀ b' a)
    have hev : (fun τ => ∑ a ∈ arcsOf l, ∑ b,
        Gt T Q closed (RingHom.id ℂ) (zeta Q * τ) b a * (Nmat T Q closed hne b b').eval τ) =ᶠ[nhds τ₀]
        (fun τ => (piP T Q closed hne).eval τ * ∑ a ∈ arcsOf l, Gt T Q closed (RingHom.id ℂ) τ b' a) := by
      filter_upwards [isOpen_ne.mem_nhds hτ₀] with τ hτ
      exact companion_lsum T Q closed hne hτ l b'
    have he := (dF.congr_of_eventuallyEq hev.symm).unique dH
    -- the vanishing input sums kill the extra terms
    have e1 : ∑ a ∈ arcsOf l, ∑ b, Gt T Q closed (RingHom.id ℂ) (zeta Q * τ₀) b a *
        (Nmat T Q closed hne b b').derivative.eval τ₀ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun b _ => ?_
      rw [← sum_mul]
      have : ∑ a ∈ arcsOf l, Gt T Q closed (RingHom.id ℂ) (zeta Q * τ₀) b a = 0 := by
        rw [← hA b]; refine sum_congr rfl fun a _ => ?_; rw [gAt_eq_Gt, tauS_succ]
      rw [this, zero_mul]
    have e2 : ∑ a ∈ arcsOf l, Gt T Q closed (RingHom.id ℂ) τ₀ b' a = 0 := by
      rw [← hB b']; refine sum_congr rfl fun a _ => ?_; rw [gAt_eq_Gt]
    simp only [sum_add_distrib, e1, e2, add_zero, mul_zero, zero_add] at he
    rw [← he, mul_sum, sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Nev]; ring
  have key' : ∀ b', zeta Q * ∑ b, (∑ a ∈ arcsOf l, T.gDerAt Q closed (s + 1) b a) * Nev T Q closed hne s b b' =
      (piP T Q closed hne).eval τ₀ * ∑ a ∈ arcsOf l, T.gDerAt Q closed s b' a := by
    intro b'
    simp only [gDerAt_eq, tauS_succ]
    exact key b'
  have hlD : ∀ n, lsum l (T.xDerAt Q closed n) =
      ∑ b, MvPolynomial.C (∑ a ∈ arcsOf l, T.gDerAt Q closed n b a) * X b := fun n => lsum_lin l _
  rw [hlD, hlD, theta_lin, mul_sum, mul_sum]
  refine sum_congr rfl fun b' _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, key' b']

end S3.Orb
