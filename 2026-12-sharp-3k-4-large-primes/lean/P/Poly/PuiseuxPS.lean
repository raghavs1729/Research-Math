import P.Poly.PuiseuxRescale
import P.Poly.HenselLift

/-!
# Newton–Puiseux theorem (integral form)

`CirclePlan.Poly.Puiseux.exists_root_expand`: over an algebraically closed field `K` of characteristic
zero, every monic polynomial of positive degree over `K[[t]]` has a root in `K[[t^{1/e}]]` for some
`e ≥ 1`, i.e. `F(s^e, y(s)) = 0` with `y ∈ K[[s]]`.

Abhyankar's proof: Tschirnhaus shift (`X ↦ X − a_{n−1}/n`, characteristic zero) kills the coefficient
of `X^{n−1}`; if all lower coefficients vanish the root is `0`; otherwise rescale (`exists_rescale`)
to `G` whose reduction `G(0, Z)` is not a power of one linear factor, split it into coprime monic
factors (`exists_coprime_factor`), lift the factorization (`Hensel.exists_lift`) and apply induction
to the factor of smaller degree.
-/

open Polynomial

namespace CirclePlan.Poly.Puiseux

variable {K : Type*} [Field K]

theorem ex_ex (e e₁ : ℕ) (he : e ≠ 0) (he₁ : e₁ ≠ 0) (φ : PowerSeries K) :
    ex e₁ he₁ (ex e he φ) = ex (e₁ * e) (Nat.mul_ne_zero he₁ he) φ := by
  have := congrArg (fun A : PowerSeries K →ₐ[K] PowerSeries K => A φ)
    (PowerSeries.expand_mul_eq_comp e₁ he₁ e he (R := K))
  simp only [AlgHom.comp_apply] at this
  exact this.symm

theorem ex_one (φ : PowerSeries K) : ex 1 one_ne_zero φ = φ := by
  simp [ex]

/-- **Newton–Puiseux theorem** (integral form). -/
theorem exists_root_expand [IsAlgClosed K] [CharZero K] :
    ∀ (n : ℕ) (F : (PowerSeries K)[X]), F.Monic → F.natDegree = n → 1 ≤ n →
      ∃ (e : ℕ) (he : e ≠ 0) (y : PowerSeries K), (F.map (ex e he)).IsRoot y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hF hn hn1
  -- Tschirnhaus shift
  set r : PowerSeries K := -(PowerSeries.C (1 / (n : K))) * F.coeff (n - 1)
  set F' := taylor r F
  have hF'm : F'.Monic := by
    rw [Monic, leadingCoeff_taylor]; exact hF
  have hF'n : F'.natDegree = n := by rw [natDegree_taylor, hn]
  have hF'pred : F'.coeff (n - 1) = 0 := by
    rw [coeff_taylor_pred hF hn hn1]
    have hnK : (n : K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have : (n : PowerSeries K) * PowerSeries.C (1 / (n : K)) = 1 := by
      rw [← map_natCast (PowerSeries.C (R := K)), ← map_mul, mul_one_div_cancel hnK, map_one]
    simp only [r]
    linear_combination (-(F.coeff (n - 1))) * this
  suffices hF' : ∃ (e : ℕ) (he : e ≠ 0) (y : PowerSeries K), (F'.map (ex e he)).IsRoot y by
    obtain ⟨e, he, y, hy⟩ := hF'
    exact ⟨e, he, y + ex e he r, isRoot_map_of_taylor F r (ex e he) hy⟩
  by_cases hzero : ∀ i < n, F'.coeff i = 0
  · -- `F' = X^n`
    have hX : F' = X ^ n := by
      ext d
      rw [coeff_X_pow]
      rcases lt_trichotomy d n with h | h | h
      · rw [hzero d h, if_neg (by omega)]
      · rw [if_pos h, h, ← hF'n, hF'm.coeff_natDegree]
      · rw [if_neg (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
    refine ⟨1, one_ne_zero, 0, ?_⟩
    rw [hX, Polynomial.map_pow, Polynomial.map_X, IsRoot, eval_pow, eval_X,
      zero_pow (by omega)]
  push Not at hzero
  obtain ⟨e, he, μ, G, hGm, hGn, hid, hG0, i₀, hi₀n, hi₀⟩ := exists_rescale hF'm hF'n hzero
  -- the reduction of `G`
  set P := Hensel.slice G 0
  have hPcoeff : ∀ d, P.coeff d = PowerSeries.constantCoeff (G.coeff d) := by
    intro d; rw [Hensel.coeff_slice, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hPn : P.natDegree = n := by rw [Hensel.natDegree_slice_zero hGm, hGn]
  have hPm : P.Monic := by
    rw [Monic, leadingCoeff, hPn, hPcoeff, ← hGn, hGm.coeff_natDegree, map_one]
  have hPpred : P.coeff (n - 1) = 0 := by
    rw [hPcoeff, hG0 (n - 1) (by omega) hF'pred, map_zero]
  obtain ⟨g, h, hg, hh, hgh, hPgh, hg1, hgn⟩ :=
    exists_coprime_factor hPm hPn hPpred hi₀n (by rw [hPcoeff]; exact hi₀)
  obtain ⟨G₁, H₁, hG₁m, -, hGGH, hG₁0, -⟩ := Hensel.exists_lift G hGm hg hh hgh hPgh
  have hG₁n : G₁.natDegree = g.natDegree := by
    rw [← Hensel.natDegree_slice_zero hG₁m, hG₁0]
  obtain ⟨e₁, he₁, z, hz⟩ := ih g.natDegree hgn G₁ hG₁m hG₁n hg1
  have hzG : (G.map (ex e₁ he₁)).IsRoot z := by
    rw [hGGH, Polynomial.map_mul, IsRoot, eval_mul, hz.eq_zero, zero_mul]
  have h1 := isRoot_map_of_comp_eq hid (ex e₁ he₁) hzG
  rw [Polynomial.map_map] at h1
  have hcomp : (ex (K := K) e₁ he₁).comp (ex e he) = ex (e₁ * e) (Nat.mul_ne_zero he₁ he) :=
    RingHom.ext fun φ => by rw [RingHom.comp_apply]; exact ex_ex (K := K) e e₁ he he₁ φ
  rw [hcomp] at h1
  exact ⟨e₁ * e, Nat.mul_ne_zero he₁ he, _, h1⟩

end CirclePlan.Poly.Puiseux
