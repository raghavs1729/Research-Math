import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Polynomial.Lifts

/-!
# S45/Transfer — from one embedding to every valuation (input of B4.10)

Two abstract facts, `K ⊆ L` algebraic of characteristic zero, `ι : L → M` a ring map:
* `intertwine`: derivations `D` of `L` and `θ` of `M` with `θ ∘ ι = ι ∘ D` on `K` agree on all of `L`
  (`θ ∘ ι = ι ∘ D`): differentiate the minimal polynomial, which is separable.
* `le_one_of_conj`: `L/K` normal, `S` a subring of `M`, `v` a valuation of `L` whose integers on `K`
  contain those `c` with `ι c ∈ S`. If `ι (σ y) ∈ S` for every `σ ∈ Aut(L/K)`, then `v y ≤ 1`: the
  minimal polynomial of `y` is `∏ (X − σ y)`, so its coefficients are `v`-integral, and a root of a
  monic polynomial with integral coefficients is integral.
-/

open Polynomial

noncomputable section

namespace Circle.S45.Transfer

/-- `d (p(a)) = Σ d(φ c_k) a^k + p'(a) d a` -/
theorem der_eval₂ {R K A : Type*} [CommRing R] [CommRing K] [CommRing A] [Algebra R A]
    (d : Derivation R A A) (φ : K →+* A) (p : K[X]) (a : A) :
    d (p.eval₂ φ a) = p.sum (fun k c => d (φ c) * a ^ k) + (derivative p).eval₂ φ a * d a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, map_add, hp, hq, Polynomial.sum_add_index _ _ _ (fun i => by simp)
      (fun i c₁ c₂ => by rw [map_add, map_add, add_mul]), derivative_add, eval₂_add]
    ring
  | monomial n c =>
    rw [eval₂_monomial, Polynomial.sum_monomial_index _ _ (by simp), derivative_monomial,
      eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul, smul_eq_mul, map_mul, map_natCast]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

variable {R K L M : Type*} [CommRing R] [Field K] [CharZero K] [Field L] [Field M] [Algebra K L]
  [Algebra.IsAlgebraic K L] [Algebra R L] [Algebra R M]

/-- two derivations agreeing on `K` through `ι` agree everywhere -/
theorem intertwine (ι : L →+* M) (D : Derivation R L L) (θ : Derivation R M M)
    (h : ∀ c : K, θ (ι (algebraMap K L c)) = ι (D (algebraMap K L c))) (y : L) :
    θ (ι y) = ι (D y) := by
  have hy : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  set p := minpoly K y
  have hp0 : p.eval₂ (algebraMap K L) y = 0 := minpoly.aeval K y
  have h1 := der_eval₂ D (algebraMap K L) p y
  have h2 := der_eval₂ θ (ι.comp (algebraMap K L)) p (ι y)
  rw [hp0, map_zero] at h1
  rw [← hom_eval₂, hp0, map_zero, map_zero] at h2
  have h3 := congrArg ι h1
  rw [map_zero, map_add, map_mul, hom_eval₂] at h3
  have hs : ι (p.sum fun k c => D (algebraMap K L c) * y ^ k) =
      p.sum fun k c => θ ((ι.comp (algebraMap K L)) c) * ι y ^ k := by
    rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, RingHom.comp_apply, h]
  rw [hs] at h3
  have hd : (derivative p).eval₂ (ι.comp (algebraMap K L)) (ι y) ≠ 0 := by
    rw [← hom_eval₂]
    refine (map_ne_zero ι).2 ?_
    exact (minpoly.irreducible hy).separable.aeval_derivative_ne_zero (minpoly.aeval K y)
  have h4 : (derivative p).eval₂ (ι.comp (algebraMap K L)) (ι y) * (θ (ι y) - ι (D y)) = 0 := by
    rw [mul_sub]; linear_combination h3 - h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hd)

/-- coefficients of `∏ (X − r)` lie in a subring containing every `r` -/
theorem coeff_prod_mem (S : Subring M) (s : Multiset M) (hs : ∀ r ∈ s, r ∈ S) (k : ℕ) :
    ((s.map fun r => X - C r).prod).coeff k ∈ S := by
  have hl : (s.map fun r => X - C r).prod ∈ lifts S.subtype := by
    refine Subsemiring.multiset_prod_mem _ _ fun q hq => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
    rw [sub_eq_add_neg, ← C_neg]
    exact add_mem (X_mem_lifts _) (C'_mem_lifts ⟨⟨-r, S.neg_mem (hs r hr)⟩, rfl⟩)
  obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).1 hl k
  rw [← hc]; exact c.2

/-- a root of a monic polynomial with integral coefficients is integral -/
theorem le_one_of_monic {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    {p : L[X]} (hp : p.Monic) {y : L} (hy : p.eval y = 0) (hc : ∀ k, v (p.coeff k) ≤ 1) :
    v y ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hy0 : y ≠ 0 := by rintro rfl; simp at hlt
  set n := p.natDegree
  have h1 := hy
  rw [hp.as_sum, eval_add, eval_pow, eval_X, eval_finsetSum] at h1
  have h2 : v (∑ i ∈ Finset.range n, (C (p.coeff i) * X ^ i).eval y) < v (y ^ n) := by
    refine Valuation.map_sum_lt _ (by rw [map_pow]; exact pow_ne_zero _ ((v.ne_zero_iff).2 hy0))
      fun i hi => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, map_pow]
    have hi' : i < n := Finset.mem_range.1 hi
    calc v (p.coeff i) * v y ^ i ≤ v y ^ i := mul_le_of_le_one_left' (hc i)
      _ < v y ^ n := pow_lt_pow_right₀ hlt hi'
  rw [eq_neg_of_add_eq_zero_left h1, Valuation.map_neg] at h2
  exact lt_irrefl _ h2

omit [CharZero K] [Algebra.IsAlgebraic K L] in
/-- the coefficients of the minimal polynomial lie in `S` once all conjugates do -/
theorem minpoly_coeff_mem [Normal K L] (ι : L →+* M) (S : Subring M) (y : L)
    (hy : ∀ σ : L ≃ₐ[K] L, ι (σ y) ∈ S) (k : ℕ) :
    ι (algebraMap K L ((minpoly K y).coeff k)) ∈ S := by
  have hyi : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  set p := minpoly K y
  have hsp : (p.map (algebraMap K L)).Splits := Normal.splits inferInstance y
  have hmon : (p.map (algebraMap K L)).Monic := (minpoly.monic hyi).map _
  have hprod := hsp.eq_prod_roots_of_monic hmon
  have hroots : ∀ r ∈ (p.map (algebraMap K L)).roots, ι r ∈ S := by
    intro r hr
    have hr' : aeval r p = 0 := by
      rw [aeval_def, ← eval_map]; exact (mem_roots'.1 hr).2
    have hmin : minpoly K r = minpoly K y :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hyi) hr' (minpoly.monic hyi)).symm
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).1 hmin
    rw [← hσ]; exact hy σ
  have h1 : ι ((p.map (algebraMap K L)).coeff k) =
      (((p.map (algebraMap K L)).roots.map ι).map fun r => X - C r).prod.coeff k := by
    conv_lhs => rw [hprod]
    rw [← coeff_map, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 3
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  rw [coeff_map] at h1
  rw [h1]
  refine coeff_prod_mem S _ (fun r hr => ?_) k
  obtain ⟨r', hr', rfl⟩ := Multiset.mem_map.1 hr
  exact hroots r' hr'

omit [CharZero K] [Algebra.IsAlgebraic K L] in
/-- integrality from one embedding, tested on all conjugates -/
theorem le_one_of_conj [Normal K L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (ι : L →+* M) (S : Subring M) (v : Valuation L Γ₀)
    (hcmp : ∀ c : K, ι (algebraMap K L c) ∈ S → v (algebraMap K L c) ≤ 1) (y : L)
    (hy : ∀ σ : L ≃ₐ[K] L, ι (σ y) ∈ S) : v y ≤ 1 := by
  have hyi : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  refine le_one_of_monic v ((minpoly.monic hyi).map (algebraMap K L))
    (by rw [eval_map, ← aeval_def]; exact minpoly.aeval K y) fun k => ?_
  rw [coeff_map]
  exact hcmp _ (minpoly_coeff_mem ι S y hy k)

end Circle.S45.Transfer
