import P.S3.OutputsGInj
import P.S3.OutputsGCoef
import P.S3.OutputsGDigits
import P.S3.OutputsGDiffOp

/-!
# Circle.OGrid — Grid/SimulCore — the linear-dependence step of B2.8 (gradientoverlap.md l.75–95)

A linear functional vanishing on the data `(x̂(s))_{s∈S}`, `(v_i(s), p(s))_{s∈T}` of every single
digit gives, on each arc `i` and each representative `U`, the relation `G_i(U) = 0` with
`G_i(V) = Σ_{k<R} c_k ℓ_k^V + Σ_{s∈T} (α_{s,i} − b_i e_s + (e_s/Q) V) ℓ_s^V`, `ℓ_s = ζ^s`.
`dual_core`: then `c_k = 0` off `T`, `e = 0` on `T`, and `α_{s,i} = −c_s` for every arc.
Proof: `Π_{t∈T}(E − ℓ_t)²` and the consecutive Vandermonde over all digits with `2|T|` following
digits; then `(E − ℓ_{s₀}) Π_{t≠s₀}(E − ℓ_t)²` and `Π_{t≠s₀}(E − ℓ_t)²` on one run of each arc.
-/

open Polynomial Finset

noncomputable section

namespace Circle.OGrid

variable (Q : ℕ) [NeZero Q]

/-- `Π_{t ∈ S} (X − ℓ_t)²` -/
def sqProd (S : Finset (ZMod Q)) : ℂ[X] := ∏ t ∈ S, (X - C (ell Q t)) ^ 2

theorem natDegree_sqProd (S : Finset (ZMod Q)) : (sqProd Q S).natDegree ≤ 2 * S.card := by
  unfold sqProd
  have h2 : ∀ t ∈ S, ((X - C (ell Q t)) ^ 2 : ℂ[X]).natDegree = 2 := fun t _ => by
    rw [natDegree_pow, natDegree_X_sub_C]
  calc (∏ t ∈ S, (X - C (ell Q t)) ^ 2 : ℂ[X]).natDegree
      ≤ ∑ t ∈ S, ((X - C (ell Q t)) ^ 2 : ℂ[X]).natDegree := natDegree_prod_le _ _
    _ = ∑ _t ∈ S, 2 := Finset.sum_congr rfl h2
    _ = 2 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem sq_dvd_sqProd {S : Finset (ZMod Q)} {t : ZMod Q} (ht : t ∈ S) :
    (X - C (ell Q t)) ^ 2 ∣ sqProd Q S := Finset.dvd_prod_of_mem _ ht

theorem eval_sqProd_ne_zero {S : Finset (ZMod Q)} {s : ZMod Q} (hs : s ∉ S) :
    (sqProd Q S).eval (ell Q s) ≠ 0 := by
  rw [sqProd, eval_prod, Finset.prod_ne_zero_iff]
  intro t ht
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.2 fun h => hs (ell_inj Q h ▸ ht))

variable {m : ℕ} (X : ArcList m) (closed : Bool)

/-- the relation on arc `i` -/
def Gfun (R : ℕ) (T : Finset (ZMod Q)) (c : Fin R → ℂ) (α : ZMod Q → Fin m → ℂ)
    (e : ZMod Q → ℂ) (i : Fin m) (V : ℤ) : ℂ :=
  (∑ k ∈ univ, (c k + 0 * V) * ell Q (sk Q k) ^ V) +
    ∑ s ∈ T, ((α s i - X.b i * e s) + e s / Q * V) * ell Q s ^ V

theorem op_Gfun (R : ℕ) (T : Finset (ZMod Q)) (c : Fin R → ℂ) (α : ZMod Q → Fin m → ℂ)
    (e : ZMod Q → ℂ) (i : Fin m) (p : ℂ[X]) (U : ℤ) :
    op p (Gfun Q X R T c α e i) U =
      (∑ k ∈ univ, c k * p.eval (ell Q (sk Q k)) * ell Q (sk Q k) ^ U) +
      ∑ s ∈ T, ((α s i - X.b i * e s + e s / Q * U) * p.eval (ell Q s) +
        e s / Q * ell Q s * p.derivative.eval (ell Q s)) * ell Q s ^ U := by
  have hadd : ∀ g h : ℤ → ℂ, op p (fun V => g V + h V) U = op p g U + op p h U := by
    intro g h; unfold op; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold Gfun
  rw [hadd, op_combo univ p (fun k => ell Q (sk Q k)) (fun k _ => ell_ne_zero Q _) c (fun _ => 0) U,
    op_combo T p (ell Q) (fun s _ => ell_ne_zero Q s) (fun s => α s i - X.b i * e s)
      (fun s => e s / Q) U]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `U, U + 2|T|` in one arc gives all intermediate shifts in it -/
theorem mem_arcReps_of_run {i : Fin m} {U : ℤ} {K : ℕ} (h0 : U ∈ arcReps Q X closed i)
    (hK : U + K ∈ arcReps Q X closed i) {j : ℕ} (hj : j ≤ K) : U + j ∈ arcReps Q X closed i := by
  rw [arcReps_eq, mem_Icc] at h0 hK ⊢; omega

theorem dual_core (R : ℕ) (hRQ : R < Q) (T : Finset (ZMod Q)) (hT : ∀ s ∈ T, s ∈ Srun Q R)
    (c : Fin R → ℂ) (α : ZMod Q → Fin m → ℂ) (e : ZMod Q → ℂ)
    (hG : ∀ i, ∀ U ∈ arcReps Q X closed i, Gfun Q X R T c α e i U = 0)
    (hrun : R ≤ (runDigits Q X closed (2 * T.card)).card)
    (harc : ∀ i, ∃ U ∈ arcReps Q X closed i, U + (2 * T.card : ℕ) ∈ arcReps Q X closed i) :
    (∀ k, sk Q k ∉ T → c k = 0) ∧ (∀ s ∈ T, e s = 0) ∧
      ∀ s ∈ T, ∀ i, ∀ k, sk Q k = s → α s i = - c k := by
  have hzero : ∀ (p : ℂ[X]), p.natDegree ≤ 2 * T.card → ∀ i, ∀ U ∈ arcReps Q X closed i,
      U + (2 * T.card : ℕ) ∈ arcReps Q X closed i → op p (Gfun Q X R T c α e i) U = 0 := by
    intro p hp i U hU hU'
    exact op_eq_zero _ _ _ fun j hj =>
      hG i _ (mem_arcReps_of_run Q X closed hU hU' (hj.trans hp))
  -- step 1: `c` vanishes off `T`
  have step1 : ∀ k, sk Q k ∉ T → c k = 0 := by
    set P := sqProd Q T
    have hP : ∀ s ∈ T, P.eval (ell Q s) = 0 ∧ P.derivative.eval (ell Q s) = 0 :=
      fun s hs => eval_derivative_eq_zero_of_sq_dvd (sq_dvd_sqProd Q hs)
    have hsum : ∀ d ∈ runDigits Q X closed (2 * T.card), ∑ n ∈ range R,
        (if h : n < R then c ⟨n, h⟩ * P.eval (ell Q (sk Q ⟨n, h⟩)) else 0) *
          zeta Q ^ (n * d.val) = 0 := by
      intro d hd
      rw [runDigits, digitsOf, mem_biUnion] at hd
      obtain ⟨i, -, hi⟩ := hd
      obtain ⟨U, hU, rfl⟩ := mem_image.1 hi
      rw [mem_filter] at hU
      have h := hzero P (natDegree_sqProd Q T) i U hU.1 (by exact_mod_cast hU.2)
      rw [op_Gfun] at h
      rw [Finset.sum_eq_zero (s := T) (fun s hs => by rw [(hP s hs).1, (hP s hs).2]; ring),
        add_zero] at h
      have hU' : zeta Q ^ (U : ZMod Q).val ≠ 0 := pow_ne_zero _ (zeta_ne_zero Q)
      apply (mul_eq_zero.1 (?_ : zeta Q ^ (U : ZMod Q).val * _ = 0)).resolve_left hU'
      rw [Finset.mul_sum, ← h, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [k.2, dite_true, Fin.eta]
      rw [← zeta_pow_val_intCast, sk_val Q hRQ, add_mul, one_mul, pow_add]; ring
    have hv := vandermonde_consec Q R _ _ hrun hsum
    intro k hk
    have := hv k.1 k.2
    simp only [k.2, dite_true, Fin.eta] at this
    exact (mul_eq_zero.1 this).resolve_right (eval_sqProd_ne_zero Q hk)
  have hcroot : ∀ P : ℂ[X], (∀ t ∈ T, P.eval (ell Q t) = 0) →
      ∀ k, c k * P.eval (ell Q (sk Q k)) = 0 := by
    intro P hP k
    by_cases hk : sk Q k ∈ T
    · rw [hP _ hk, mul_zero]
    · rw [step1 k hk, zero_mul]
  have hsk_inj : ∀ k k' : Fin R, sk Q k = sk Q k' → k = k' := by
    intro k k' h
    have := congrArg ZMod.val h
    rw [sk_val Q hRQ, sk_val Q hRQ] at this
    exact Fin.ext (by omega)
  -- the polynomials `P₃ = Π_{t ≠ s₀} (X − ℓ_t)²`, `P₂ = (X − ℓ_{s₀}) P₃`
  have hdeg3 : ∀ s₀ ∈ T, (sqProd Q (T.erase s₀)).natDegree ≤ 2 * T.card := fun s₀ hs₀ =>
    (natDegree_sqProd Q _).trans (by rw [card_erase_of_mem hs₀]; omega)
  have hdeg2 : ∀ s₀ ∈ T, ((Polynomial.X - C (ell Q s₀)) * sqProd Q (T.erase s₀)).natDegree ≤ 2 * T.card := by
    intro s₀ hs₀
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X_sub_C]
    have := natDegree_sqProd Q (T.erase s₀)
    rw [card_erase_of_mem hs₀] at this
    have : 0 < T.card := card_pos.2 ⟨s₀, hs₀⟩
    omega
  have hroot3 : ∀ s₀, ∀ s ∈ T, s ≠ s₀ → (sqProd Q (T.erase s₀)).eval (ell Q s) = 0 ∧
      (sqProd Q (T.erase s₀)).derivative.eval (ell Q s) = 0 := fun s₀ s hs hne =>
    eval_derivative_eq_zero_of_sq_dvd (sq_dvd_sqProd Q (mem_erase.2 ⟨hne, hs⟩))
  have hroot2 : ∀ s₀, ∀ s ∈ T, s ≠ s₀ →
      ((Polynomial.X - C (ell Q s₀)) * sqProd Q (T.erase s₀)).eval (ell Q s) = 0 ∧
      ((Polynomial.X - C (ell Q s₀)) * sqProd Q (T.erase s₀)).derivative.eval (ell Q s) = 0 :=
    fun s₀ s hs hne => eval_derivative_eq_zero_of_sq_dvd
      ((sq_dvd_sqProd Q (mem_erase.2 ⟨hne, hs⟩)).mul_left _)
  have hval2 : ∀ s₀, ((Polynomial.X - C (ell Q s₀)) * sqProd Q (T.erase s₀)).eval (ell Q s₀) = 0 := by
    intro s₀; simp
  have hder2 : ∀ s₀, ((Polynomial.X - C (ell Q s₀)) * sqProd Q (T.erase s₀)).derivative.eval (ell Q s₀) =
      (sqProd Q (T.erase s₀)).eval (ell Q s₀) := by
    intro s₀; simp [derivative_mul]
  have hne3 : ∀ s₀, (sqProd Q (T.erase s₀)).eval (ell Q s₀) ≠ 0 := fun s₀ =>
    eval_sqProd_ne_zero Q (by simp)
  -- an arc exists as soon as `T` is nonempty
  have harc' : ∀ s₀ ∈ T, ∃ i : Fin m, True := by
    intro s₀ hs₀
    have h1 := (hT s₀ hs₀).1
    have h2 := (hT s₀ hs₀).2
    have : 0 < (runDigits Q X closed (2 * T.card)).card := by omega
    obtain ⟨d, hd⟩ := card_pos.1 this
    rw [runDigits, digitsOf, mem_biUnion] at hd
    obtain ⟨i, -, -⟩ := hd
    exact ⟨i, trivial⟩
  -- step 2: `e` vanishes on `T`
  have step2 : ∀ s₀ ∈ T, e s₀ = 0 := by
    intro s₀ hs₀
    obtain ⟨i, -⟩ := harc' s₀ hs₀
    obtain ⟨U, hU, hU'⟩ := harc i
    have h := hzero _ (hdeg2 s₀ hs₀) i U hU hU'
    rw [op_Gfun, Finset.sum_eq_zero (fun k _ => by rw [hcroot _ (fun t ht => by
        by_cases hts : t = s₀
        · rw [hts]; exact hval2 s₀
        · exact (hroot2 s₀ t ht hts).1) k, zero_mul]), zero_add,
      Finset.sum_eq_single s₀ (fun s hs hne => by
        rw [(hroot2 s₀ s hs hne).1, (hroot2 s₀ s hs hne).2]; ring) (fun h => absurd hs₀ h),
      hval2, hder2] at h
    have hQ : (Q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
    have hz := zpow_ne_zero U (ell_ne_zero Q s₀)
    have : e s₀ / Q * ell Q s₀ * (sqProd Q (T.erase s₀)).eval (ell Q s₀) * ell Q s₀ ^ U = 0 := by
      rw [← h]; ring
    rcases mul_eq_zero.1 this with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · rcases mul_eq_zero.1 h2 with h3 | h3
        · exact (div_eq_zero_iff.1 h3).resolve_right hQ
        · exact absurd h3 (ell_ne_zero Q s₀)
      · exact absurd h2 (hne3 s₀)
    · exact absurd h1 hz
  -- step 3: `α_{s,i} = −c_s`
  refine ⟨step1, step2, ?_⟩
  intro s₀ hs₀ i k hk
  obtain ⟨U, hU, hU'⟩ := harc i
  have h := hzero _ (hdeg3 s₀ hs₀) i U hU hU'
  rw [op_Gfun, Finset.sum_eq_single k (fun k' _ hk' => by
      by_cases hT' : sk Q k' ∈ T
      · have hne : sk Q k' ≠ s₀ := fun h' => hk' (hsk_inj _ _ (h'.trans hk.symm))
        rw [(hroot3 s₀ _ hT' hne).1]; ring
      · rw [step1 k' hT']; ring) (fun h => absurd (mem_univ k) h),
    Finset.sum_eq_single s₀ (fun s hs hne => by
      rw [(hroot3 s₀ s hs hne).1, (hroot3 s₀ s hs hne).2]; ring) (fun h => absurd hs₀ h),
    step2 s₀ hs₀, hk] at h
  have hz := zpow_ne_zero U (ell_ne_zero Q s₀)
  have : (c k + α s₀ i) * ((sqProd Q (T.erase s₀)).eval (ell Q s₀) * ell Q s₀ ^ U) = 0 := by
    rw [← h]; ring
  have := (mul_eq_zero.1 this).resolve_right (mul_ne_zero (hne3 s₀) hz)
  linear_combination this

end Circle.OGrid
