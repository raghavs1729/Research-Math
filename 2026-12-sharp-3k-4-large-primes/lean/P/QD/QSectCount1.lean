import Mathlib
import P.QD.QSectSiegel

/-!
# QD/QSectCount1 — the count of `lem:w3-section` (a), abstract core (Mathlib + `siegel`)

`countCore`: a Laurent system `Σ_a A i a · y_a = 0` over `ℂ(p)[T,T⁻¹]` whose coefficients have `T`-coefficients in
`ℂ[p]` of degree `≤ c` (`PolyLp c`), with a nonzero solution `y₀` in the windows `[B_a, E_a]`, has a nonzero solution
in the windows `[B_a, E_a + k]` with `T`-coefficients in `ℂ[p]` of degree `≤ b`, provided
`(N − (k+1)) n_{b+c} < N n_b`, `N = Σ_a #[B_a, E_a + k]` (the solutions `T^j y₀`, `j ≤ k`, are independent).
-/

open LaurentPolynomial

noncomputable section

namespace Circle.QSect

variable {σ : Type} [Fintype σ]

local notation "P" => MvPolynomial σ ℂ
local notation "F" => FractionRing (MvPolynomial σ ℂ)

/-- the `T`-coefficients are polynomials of degree `≤ d` -/
def PolyLp (d : ℕ) (g : F[T;T⁻¹]) : Prop :=
  ∀ e : ℤ, ∃ q : P, q.totalDegree ≤ d ∧ g.coeff e = algebraMap P F q

theorem coeff_mul_CT (f : F[T;T⁻¹]) (b : F) (u e : ℤ) :
    (f * (LaurentPolynomial.C b * LaurentPolynomial.T u)).coeff e = f.coeff (e - u) * b := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_mul_single_apply, sub_eq_add_neg]

theorem coeff_mul_window (f : F[T;T⁻¹]) (s : Finset ℤ) (b : ℤ → F) (e : ℤ) :
    (f * ∑ u ∈ s, LaurentPolynomial.C (b u) * LaurentPolynomial.T u).coeff e = ∑ u ∈ s, f.coeff (e - u) * b u := by
  rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  exact Finset.sum_congr rfl fun u _ => coeff_mul_CT f (b u) u e

theorem coeff_window (s : Finset ℤ) (b : ℤ → F) (e : ℤ) :
    (∑ u ∈ s, LaurentPolynomial.C (b u) * LaurentPolynomial.T u : F[T;T⁻¹]).coeff e = if e ∈ s then b e else 0 := by
  classical
  have h := coeff_mul_window (1 : F[T;T⁻¹]) s b e
  rw [one_mul] at h
  rw [h]
  have h1 : ∀ n : ℤ, (1 : F[T;T⁻¹]).coeff n = if n = 0 then 1 else 0 := by
    intro n
    have : (1 : F[T;T⁻¹]) = LaurentPolynomial.C 1 * LaurentPolynomial.T 0 := by simp
    rw [this, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [h1, sub_eq_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]

theorem shift_window (y : F[T;T⁻¹]) (B E : ℤ) (k j : ℕ) (hj : j ≤ k)
    (hy : ∀ e ∈ y.coeff.support, B ≤ e ∧ e ≤ E) :
    y * LaurentPolynomial.T (j : ℤ) = ∑ u ∈ Finset.Icc B (E + k),
      LaurentPolynomial.C (y.coeff (u - j)) * LaurentPolynomial.T u := by
  ext e
  rw [coeff_window]
  have h0 : (y * LaurentPolynomial.T (j : ℤ)).coeff e = y.coeff (e - j) := by
    have := coeff_mul_CT y 1 (j : ℤ) e
    simpa using this
  rw [h0]
  split_ifs with h
  · rfl
  · by_contra hne
    have := hy (e - j) (Finsupp.mem_support_iff.2 hne)
    apply h
    rw [Finset.mem_Icc]
    have hjk : (j : ℤ) ≤ k := by exact_mod_cast hj
    constructor <;> omega

theorem countCore {ι : Type} [Fintype ι] [DecidableEq ι] (t : ℕ) (A : Fin t → ι → F[T;T⁻¹]) (c b k : ℕ)
    (hA : ∀ i a, PolyLp c (A i a)) (B E : ι → ℤ)
    (hnum : (∑ a, (Finset.Icc (B a) (E a + k)).card - (k + 1)) *
        Nat.choose (b + c + Fintype.card σ) (Fintype.card σ) <
      (∑ a, (Finset.Icc (B a) (E a + k)).card) * Nat.choose (b + Fintype.card σ) (Fintype.card σ))
    (y₀ : ι → F[T;T⁻¹]) (hy0 : y₀ ≠ 0) (hsol : ∀ i, ∑ a, A i a * y₀ a = 0)
    (hwin : ∀ a, ∀ e ∈ (y₀ a).coeff.support, B a ≤ e ∧ e ≤ E a) :
    ∃ cf : ι → ℤ → P, (∀ a u, (cf a u).totalDegree ≤ b) ∧
      (∀ a u, u ∉ Finset.Icc (B a) (E a + k) → cf a u = 0) ∧ (∃ a u, cf a u ≠ 0) ∧
      ∀ i, ∑ a, A i a * (∑ u ∈ Finset.Icc (B a) (E a + k),
        LaurentPolynomial.C (algebraMap P F (cf a u)) * LaurentPolynomial.T u) = 0 := by
  classical
  choose q hqd hq using hA
  let W : ι → Finset ℤ := fun a => Finset.Icc (B a) (E a + k)
  -- unknowns and rows
  let N := Σ a : ι, {u : ℤ // u ∈ W a}
  let S : Finset ℤ := Finset.univ.biUnion fun ia : Fin t × ι =>
    (A ia.1 ia.2).coeff.support.biUnion fun k' => (W ia.2).image fun u => k' + u
  let R := Fin t × {e : ℤ // e ∈ S}
  let M : Matrix R N P := fun r n => q r.1 n.1 (r.2.1 - n.2.1)
  have hcardN : Fintype.card N = ∑ a, (W a).card := by
    simp only [N, Fintype.card_sigma, Fintype.card_coe]
  -- the solutions `T^j y₀`
  let v : Fin (k + 1) → N → F := fun j n => (y₀ n.1).coeff (n.2.1 - (j : ℕ))
  have hsum : ∀ (i : Fin t) (e : ℤ) (g : ι → ℤ → F),
      ∑ n : N, algebraMap P F (q i n.1 (e - n.2.1)) * g n.1 n.2.1 =
        (∑ a, A i a * ∑ u ∈ W a, LaurentPolynomial.C (g a u) * LaurentPolynomial.T u).coeff e := by
    intro i e g
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coeff_mul_window, ← Finset.sum_coe_sort (W a)]
    exact Finset.sum_congr rfl fun u _ => by rw [hq]
  have hvsol : ∀ j r, ∑ n, algebraMap P F (M r n) * v j n = 0 := by
    intro j r
    have h1 := hsum r.1 r.2.1 (fun a u => (y₀ a).coeff (u - (j : ℕ)))
    simp only [M, v]
    rw [h1]
    have h2 : ∀ a, ∑ u ∈ W a, LaurentPolynomial.C ((y₀ a).coeff (u - (j : ℕ))) * LaurentPolynomial.T u =
        y₀ a * LaurentPolynomial.T ((j : ℕ) : ℤ) :=
      fun a => (shift_window (y₀ a) (B a) (E a) k j (Nat.lt_succ_iff.1 j.2) (hwin a)).symm
    simp only [h2, ← mul_assoc]
    rw [← Finset.sum_mul, hsol, zero_mul]
    rfl
  -- a nonzero coordinate and its lowest exponent
  obtain ⟨a₀, ha₀⟩ : ∃ a, y₀ a ≠ 0 := by
    by_contra h; push_neg at h; exact hy0 (funext h)
  have hsupp : (y₀ a₀).coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h; apply ha₀; ext n; rw [h]; rfl
  set e₀ := (y₀ a₀).coeff.support.min' hsupp with he₀
  have he₀mem := Finset.min'_mem _ hsupp
  have he₀ne : (y₀ a₀).coeff e₀ ≠ 0 := Finsupp.mem_support_iff.1 he₀mem
  have hlow : ∀ e, e < e₀ → (y₀ a₀).coeff e = 0 := by
    intro e he
    by_contra hne
    exact absurd (Finset.min'_le _ _ (Finsupp.mem_support_iff.2 hne)) (not_le.2 he)
  have he₀W := hwin a₀ e₀ he₀mem
  have hmemW : ∀ j : ℕ, j ≤ k → e₀ + j ∈ W a₀ := by
    intro j hj
    simp only [W, Finset.mem_Icc]
    have : (j : ℤ) ≤ k := by exact_mod_cast hj
    constructor <;> omega
  have hvind : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro lam hlam
    have key : ∀ j : ℕ, ∀ hj : j < k + 1, lam ⟨j, hj⟩ = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj
        have h := congrFun hlam ⟨a₀, ⟨e₀ + j, hmemW j (Nat.lt_succ_iff.1 hj)⟩⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at h
        rw [Finset.sum_eq_single ⟨j, hj⟩] at h
        · simp only [add_sub_cancel_right] at h
          rcases mul_eq_zero.1 h with h | h
          · exact h
          · exact absurd h he₀ne
        · intro j' _ hne
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : (j' : ℕ) ≠ j) with hlt | hgt
          · rw [ih j' hlt j'.2, zero_mul]
          · rw [hlow, mul_zero]
            have : (j : ℤ) < (j' : ℕ) := by exact_mod_cast hgt
            omega
        · intro h; exact absurd (Finset.mem_univ _) h
    intro j; exact key j j.2
  have hM : ∀ r n, (M r n).totalDegree ≤ c := fun r n => hqd _ _ _
  rw [← hcardN] at hnum
  obtain ⟨Y, hY0, hYd, hYsol⟩ := siegel σ R N c b (k + 1) M hM ⟨v, hvind, hvsol⟩ hnum
  let cf : ι → ℤ → P := fun a u => if h : u ∈ W a then Y ⟨a, ⟨u, h⟩⟩ else 0
  refine ⟨cf, fun a u => ?_, fun a u hu => dif_neg hu, ?_, fun i => ?_⟩
  · simp only [cf]; split_ifs
    · exact hYd _
    · simp
  · by_contra h
    push_neg at h
    apply hY0
    funext n
    have := h n.1 n.2.1
    simp only [cf, dif_pos n.2.2] at this
    exact this
  · ext e
    have h1 := hsum i e (fun a u => algebraMap P F (cf a u))
    rw [← h1]
    by_cases heS : e ∈ S
    · have h2 := hYsol (i, ⟨e, heS⟩)
      have h3 := congrArg (algebraMap P F) h2
      rw [map_sum, map_zero] at h3
      have h4 : (AddMonoidAlgebra.coeff (0 : F[T;T⁻¹])) e = 0 := rfl
      rw [h4, ← h3]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hc : cf n.1 n.2.1 = Y n := dif_pos n.2.2
      rw [hc, map_mul]
    · refine Finset.sum_eq_zero fun n _ => ?_
      have : (A i n.1).coeff (e - n.2.1) = 0 := by
        by_contra hne
        apply heS
        simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨(i, n.1), e - n.2.1, Finsupp.mem_support_iff.2 hne, n.2.1, n.2.2, by ring⟩
      rw [← hq, this, zero_mul]

end Circle.QSect
