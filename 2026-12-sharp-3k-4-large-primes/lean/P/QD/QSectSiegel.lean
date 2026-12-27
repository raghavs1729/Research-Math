import Mathlib
import P.QD.QSectAlg

/-!
# QD/QSectSiegel — proofs of `Circle.QSect.SiegelStmt` and `Circle.QSect.SiegelNumStmt` (S2, S2')

* `card_degree_le`, `finrank_restrictTotalDegree`: the space of polynomials of total degree `≤ d` in `s`
  variables has dimension `C(d + s, s)` (stars and bars via `Finset.card_finsuppAntidiag_nat_eq_multichoose`).
* `siegel`: the rank of `E` over the fraction field is `≤ |N| - m`; choose rows spanning the row space; the
  `ℂ`-linear map `Y ↦ (∑ j, E i j * Y j)_{i ∈ rows}` from `(deg ≤ b)^N` to `(deg ≤ b + c)^rows` has a kernel.
* `siegelNum`: `C(b+c+s, s) (b+1)^s ≤ C(b+s, s) (b+c+1)^s` and `(1 - ρ) (1 + c/(b+1))^s → 1 - ρ < 1`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QSect

/-- number of exponent vectors of total degree `≤ d` -/
theorem card_degree_le (σ : Type) [Fintype σ] (d : ℕ) :
    Nat.card {n : σ →₀ ℕ // (n.sum fun _ e => e) ≤ d} =
      (d + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  let Fs : Finset (σ →₀ ℕ) :=
    (Finset.range (d + 1)).biUnion fun i => (Finset.univ : Finset σ).finsuppAntidiag i
  have hmem : ∀ n : σ →₀ ℕ, n ∈ Fs ↔ (n.sum fun _ e => e) ≤ d := by
    intro n
    simp only [Fs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag,
      Finset.subset_univ, and_true]
    have hsum : (n.sum fun _ e => e) = Finset.univ.sum ⇑n := Finsupp.sum_fintype _ _ (fun _ => rfl)
    rw [hsum]
    constructor
    · rintro ⟨i, hi, h⟩; rw [h]; omega
    · intro h; exact ⟨_, Nat.lt_succ_of_le h, rfl⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun n => (hmem n).symm), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]
    exact Nat.sum_range_multichoose d (Fintype.card σ)
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro n hi hj
    rw [Finset.mem_finsuppAntidiag] at hi hj
    exact hij (hi.1.symm.trans hj.1)

/-- dimension of the space of polynomials of total degree `≤ d` -/
theorem finrank_restrictTotalDegree (σ : Type) [Fintype σ] (d : ℕ) :
    Module.finrank ℂ (restrictTotalDegree σ ℂ d) = (d + Fintype.card σ).choose (Fintype.card σ) := by
  rw [← card_degree_le σ d]
  exact Module.finrank_eq_nat_card_basis
    (basisRestrictSupport ℂ {n : σ →₀ ℕ | (n.sum fun _ e => e) ≤ d})

theorem siegel : SiegelStmt := by
  intro σ _ R N _ _ _ c b m E hE hv hnum
  obtain ⟨v, hv, hsol⟩ := hv
  classical
  let F := FractionRing (MvPolynomial σ ℂ)
  let EF : Matrix R N F := E.map (algebraMap (MvPolynomial σ ℂ) F)
  -- Step 1: rank bound
  have hrank : EF.rank ≤ Fintype.card N - m := by
    have h1 := LinearMap.finrank_range_add_finrank_ker EF.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have h2 : m ≤ Module.finrank F (LinearMap.ker EF.mulVecLin) := by
      have hmem : ∀ k, v k ∈ LinearMap.ker EF.mulVecLin := by
        intro k
        rw [LinearMap.mem_ker]
        ext i
        simpa [EF, Matrix.mulVec, dotProduct] using hsol k i
      let v' : Fin m → LinearMap.ker EF.mulVecLin := fun k => ⟨v k, hmem k⟩
      have hv' : LinearIndependent F v' :=
        LinearIndependent.of_comp (LinearMap.ker EF.mulVecLin).subtype hv
      simpa using hv'.fintype_card_le_finrank
    have h3 : EF.rank = Module.finrank F (LinearMap.range EF.mulVecLin) :=
      (Matrix.finrank_range_mulVecLin EF).symm
    omega
  -- Step 2: a spanning set of rows
  obtain ⟨t, ht, hspan, hli⟩ := exists_linearIndependent F (Set.range EF.row)
  have htfin : t.Finite := (Set.finite_range _).subset ht
  have : Fintype t := htfin.fintype
  have hcard : Fintype.card t ≤ Fintype.card N - m := by
    have h := linearIndependent_iff_card_eq_finrank_span.mp hli
    rw [Subtype.range_coe, Set.finrank, hspan, Matrix.finrank_span_range_row] at h
    have h' : Fintype.card t = EF.rank := h
    omega
  choose r hr using fun w : t => ht w.2
  -- Step 3: the linear map
  let Vb := restrictTotalDegree σ ℂ b
  let Vbc := restrictTotalDegree σ ℂ (b + c)
  have hdeg : ∀ (Y : N → Vb) (w : t), ∑ j, E (r w) j * (Y j : MvPolynomial σ ℂ) ∈ Vbc := by
    intro Y w
    rw [mem_restrictTotalDegree]
    refine totalDegree_finsetSum_le fun j _ => ?_
    have h1 := (mem_restrictTotalDegree σ b _).1 (Y j).2
    have h2 := hE (r w) j
    have h3 := totalDegree_mul (E (r w) j) (Y j : MvPolynomial σ ℂ)
    omega
  let L : (N → Vb) →ₗ[ℂ] (t → Vbc) :=
    { toFun := fun Y w => ⟨∑ j, E (r w) j * (Y j : MvPolynomial σ ℂ), hdeg Y w⟩
      map_add' := by
        intro Y Z
        funext w
        apply Subtype.ext
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a Y
        funext w
        apply Subtype.ext
        simp [Finset.smul_sum] }
  have hfr : Module.finrank ℂ (t → Vbc) < Module.finrank ℂ (N → Vb) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Vb, Vbc, finrank_restrictTotalDegree, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hcard) hnum
  obtain ⟨Y, hYker, hY0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hfr)
  rw [LinearMap.mem_ker] at hYker
  refine ⟨fun j => (Y j : MvPolynomial σ ℂ), ?_, fun j => (mem_restrictTotalDegree σ b _).1 (Y j).2, ?_⟩
  · intro h
    apply hY0
    funext j
    apply Subtype.ext
    exact congrFun h j
  · -- Step 5: all rows
    have hrows : ∀ w : t, ∑ j, E (r w) j * (Y j : MvPolynomial σ ℂ) = 0 := by
      intro w
      have := congrArg Subtype.val (congrFun hYker w)
      simpa [L] using this
    let yF : N → F := fun j => algebraMap (MvPolynomial σ ℂ) F (Y j : MvPolynomial σ ℂ)
    let φ : (N → F) →ₗ[F] F := ∑ j, yF j • LinearMap.proj j
    have hφ : ∀ u : N → F, φ u = ∑ j, yF j * u j := by
      intro u
      simp [φ]
    have hrow : ∀ i, φ (EF.row i) = algebraMap (MvPolynomial σ ℂ) F (∑ j, E i j * (Y j : MvPolynomial σ ℂ)) := by
      intro i
      rw [hφ, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [EF, yF, mul_comm]
    have ht_le : Submodule.span F t ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      intro w hw
      have h := hr ⟨w, hw⟩
      simp only at h
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← h, hrow, hrows, map_zero]
    intro i
    have hi : EF.row i ∈ Submodule.span F (Set.range EF.row) := Submodule.subset_span ⟨i, rfl⟩
    rw [← hspan] at hi
    have := ht_le hi
    rw [LinearMap.mem_ker, hrow] at this
    exact (IsFractionRing.injective (MvPolynomial σ ℂ) F) (by rw [this, map_zero])

/-- `C(b+c+s, s) / C(b+s, s) ≤ ((b+c+1)/(b+1))^s`, cleared of denominators -/
theorem choose_ratio (b c s : ℕ) :
    ((b + c + s).choose s : ℝ) * ((b : ℝ) + 1) ^ s ≤ ((b + s).choose s : ℝ) * ((b : ℝ) + c + 1) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    show ((b + c + s + 1).choose (s + 1) : ℝ) * ((b : ℝ) + 1) ^ (s + 1) ≤
      ((b + s + 1).choose (s + 1) : ℝ) * ((b : ℝ) + c + 1) ^ (s + 1)
    have hX : ((b : ℝ) + c + s + 1) * ((b + c + s).choose s : ℝ) =
        ((b + c + s + 1).choose (s + 1) : ℝ) * ((s : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (b + c + s) s
    have hY : ((b : ℝ) + s + 1) * ((b + s).choose s : ℝ) =
        ((b + s + 1).choose (s + 1) : ℝ) * ((s : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (b + s) s
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h0 : ((b : ℝ) + c + s + 1) * ((b : ℝ) + 1) ≤ ((b : ℝ) + s + 1) * ((b : ℝ) + c + 1) := by
      nlinarith [mul_nonneg hs0 hc]
    have hmul := mul_le_mul h0 ih (by positivity) (by positivity)
    have hs : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    refine le_of_mul_le_mul_left ?_ hs
    calc ((s : ℝ) + 1) * (((b + c + s + 1).choose (s + 1) : ℝ) * ((b : ℝ) + 1) ^ (s + 1))
        = (((b : ℝ) + c + s + 1) * ((b : ℝ) + 1)) *
            (((b + c + s).choose s : ℝ) * ((b : ℝ) + 1) ^ s) := by
          rw [pow_succ]; linear_combination (-(((b : ℝ) + 1) ^ s * ((b : ℝ) + 1))) * hX
      _ ≤ (((b : ℝ) + s + 1) * ((b : ℝ) + c + 1)) *
            (((b + s).choose s : ℝ) * ((b : ℝ) + c + 1) ^ s) := hmul
      _ = ((s : ℝ) + 1) * (((b + s + 1).choose (s + 1) : ℝ) * ((b : ℝ) + c + 1) ^ (s + 1)) := by
          rw [pow_succ]; linear_combination (((b : ℝ) + c + 1) ^ s * ((b : ℝ) + c + 1)) * hY

theorem siegelNum : SiegelNumStmt := by
  intro s c ρ hρ
  have htend : Filter.Tendsto (fun b : ℕ => (1 - ρ) * (1 + (c : ℝ) * (1 / ((b : ℝ) + 1))) ^ s)
      Filter.atTop (nhds ((1 - ρ) * (1 + (c : ℝ) * 0) ^ s)) :=
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (c : ℝ)).const_add 1).pow s
      |>.const_mul (1 - ρ)
  have hlim : (1 - ρ) * (1 + (c : ℝ) * 0) ^ s < 1 := by simp; linarith
  obtain ⟨b, hb⟩ := (htend.eventually_lt_const hlim).exists
  refine ⟨b, fun N m hN hm => ?_⟩
  have hC2 : 0 < (b + s).choose s := Nat.choose_pos (Nat.le_add_left s b)
  by_cases hmN : N ≤ m
  · rw [Nat.sub_eq_zero_of_le hmN, zero_mul]
    exact Nat.mul_pos hN hC2
  rw [not_le] at hmN
  have hx0 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hx : (0 : ℝ) < ((b : ℝ) + 1) ^ s := by positivity
  have e : 1 + (c : ℝ) * (1 / ((b : ℝ) + 1)) = ((b : ℝ) + c + 1) / ((b : ℝ) + 1) := by
    field_simp; ring
  rw [e, div_pow] at hb
  have h1 : (1 - ρ) * ((b : ℝ) + c + 1) ^ s < ((b : ℝ) + 1) ^ s := by
    calc (1 - ρ) * ((b : ℝ) + c + 1) ^ s
        = (1 - ρ) * (((b : ℝ) + c + 1) ^ s / ((b : ℝ) + 1) ^ s) * ((b : ℝ) + 1) ^ s := by
          field_simp
      _ < 1 * ((b : ℝ) + 1) ^ s := mul_lt_mul_of_pos_right hb hx
      _ = ((b : ℝ) + 1) ^ s := one_mul _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmNr : (m : ℝ) < N := by exact_mod_cast hmN
  have hd : (N : ℝ) - m ≤ (1 - ρ) * N := by linarith
  have hρ1 : 0 < 1 - ρ := by
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_nonpos_of_nonpos_of_nonneg hcon hNr.le
    linarith
  have hC2r : (0 : ℝ) < ((b + s).choose s : ℝ) := by exact_mod_cast hC2
  have key : ((N : ℝ) - m) * ((b + c + s).choose s : ℝ) < (N : ℝ) * ((b + s).choose s : ℝ) := by
    refine lt_of_mul_lt_mul_right ?_ hx.le
    calc ((N : ℝ) - m) * ((b + c + s).choose s : ℝ) * ((b : ℝ) + 1) ^ s
        ≤ ((1 - ρ) * N) * (((b + c + s).choose s : ℝ) * ((b : ℝ) + 1) ^ s) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ ((1 - ρ) * N) * (((b + s).choose s : ℝ) * ((b : ℝ) + c + 1) ^ s) :=
          mul_le_mul_of_nonneg_left (choose_ratio b c s) (by positivity)
      _ = ((N : ℝ) * ((b + s).choose s : ℝ)) * ((1 - ρ) * ((b : ℝ) + c + 1) ^ s) := by ring
      _ < (N : ℝ) * ((b + s).choose s : ℝ) * ((b : ℝ) + 1) ^ s :=
          mul_lt_mul_of_pos_left h1 (by positivity)
  have hcast : (((N - m : ℕ) : ℝ)) = (N : ℝ) - m := Nat.cast_sub hmN.le
  have : (((N - m) * (b + c + s).choose s : ℕ) : ℝ) < ((N * (b + s).choose s : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, hcast]; exact key
  exact_mod_cast this

end Circle.QSect
