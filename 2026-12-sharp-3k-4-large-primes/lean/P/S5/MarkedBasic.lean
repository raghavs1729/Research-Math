import P.S5.FourierMinor
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# S5/MarkedBasic — tools for B5.7: interpolation at arbitrary marked roots, derivatives of
polynomial maps along curves

* `interp_roots`: for digits with exponents distinct modulo the prime `Q` and `m ≤ #digits` distinct
  residues `k_s`, every vector of values at the roots `ζ^{k_s}` is attained by a digit combination,
  through a linear map (graphroots.md l.65–69: "independent linear conditions … prime Fourier minors").
  Generalizes `fourier_surj` (rows `k < #digits`) to any set of rows.
* `hasDerivAt_mvEval`: the chain rule `d/dε f(γ(ε)) = Σ_a ∂_a f(γ) γ_a'` for a multivariate
  polynomial `f`.
-/

open Polynomial Finset Matrix

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

/-- **interpolation at arbitrary distinct `Q`-th roots** -/
theorem interp_roots (Q : ℕ) [Fact Q.Prime] {ι : Type*} [DecidableEq ι] (Dg : Finset ι)
    (e : ι → ℕ) (he : Set.InjOn (fun i => (e i : ZMod Q)) Dg) {m : ℕ} (k : Fin m → ℕ)
    (hk : Function.Injective fun s => (k s : ZMod Q)) (hm : m ≤ Dg.card) :
    ∃ Λ : (Fin m → ℂ) →ₗ[ℂ] (ι → ℂ), (∀ g i, i ∉ Dg → Λ g i = 0) ∧
      ∀ g s, ∑ i ∈ Dg, Λ g i * zeta Q ^ (k s * e i) = g s := by
  classical
  obtain ⟨S, hSD, hSc⟩ := Finset.exists_subset_card_eq hm
  let σ : Fin m ≃ S := (S.equivFin.trans (finCongr hSc)).symm
  let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun s j => zeta Q ^ (k s * e (σ j))
  have hinj : Function.Injective fun j => (e (σ j) : ZMod Q) := by
    intro j j' h
    have := he (hSD (σ j).2) (hSD (σ j').2) h
    exact σ.injective (Subtype.ext this)
  have hA : A.det ≠ 0 :=
    CirclePlan.Poly.det_pow_mul_ne_zero (zeta_isPrimitiveRoot Q) k (fun j => e (σ j)) hk hinj
  let ext : (Fin m → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    LinearMap.pi fun i => if h : i ∈ S then LinearMap.proj (σ.symm ⟨i, h⟩) else 0
  have hext : ∀ c i, ext c i = if h : i ∈ S then c (σ.symm ⟨i, h⟩) else 0 := by
    intro c i
    by_cases h : i ∈ S <;> simp [ext, h]
  refine ⟨ext ∘ₗ (A⁻¹).mulVecLin, fun g i hi => ?_, fun g s => ?_⟩
  · rw [LinearMap.comp_apply, hext, dif_neg (fun h => hi (hSD h))]
  · set c := A⁻¹ *ᵥ g
    have h1 : ∑ i ∈ Dg, ext c i * zeta Q ^ (k s * e i) =
        ∑ i ∈ S, ext c i * zeta Q ^ (k s * e i) := by
      refine (Finset.sum_subset hSD fun i _ hi => ?_).symm
      rw [hext, dif_neg hi, zero_mul]
    have h2 : ∑ i ∈ S, ext c i * zeta Q ^ (k s * e i) = (A *ᵥ c) s := by
      rw [← Finset.sum_coe_sort S]
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hext, dif_pos (σ j).2]
      simp [mul_comm]
    rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, h1, h2]
    simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mulVec]

/-- **chain rule for multivariate polynomials along a curve** -/
theorem hasDerivAt_mvEval {σ : Type*} [Fintype σ] [DecidableEq σ] (p : MvPolynomial σ ℂ)
    (γ : ℂ → σ → ℂ) (γ' : σ → ℂ) (t₀ : ℂ) (hγ : ∀ a, HasDerivAt (fun ε => γ ε a) (γ' a) t₀) :
    HasDerivAt (fun ε => MvPolynomial.eval (γ ε) p)
      (∑ a, MvPolynomial.eval (γ t₀) (MvPolynomial.pderiv a p) * γ' a) t₀ := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t₀ c
  | add p q hp hq =>
    convert hp.add hq using 1
    · funext ε; simp
    · simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h := hp.mul (hγ n)
    convert h using 1
    · funext ε; simp
    · have key : ∀ a, MvPolynomial.eval (γ t₀) (MvPolynomial.pderiv a (p * MvPolynomial.X n)) =
          MvPolynomial.eval (γ t₀) (MvPolynomial.pderiv a p) * γ t₀ n +
            MvPolynomial.eval (γ t₀) p * (if a = n then 1 else 0) := by
        intro a
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
          MvPolynomial.eval_X, Pi.single_apply]
        split_ifs with h1 h2 h2
        · simp only [map_one]; ring
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · simp only [map_zero]; ring
      simp only [key, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, ite_mul,
        one_mul, zero_mul, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring

end Circle.S5c
