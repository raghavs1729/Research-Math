import P.QC.GridDetCore
import P.Fuchs.GenRank

/-!
# QF/GridInj — the closed grid for `lem:w3-inj` (interpolation, kernel of `u`, rank `m − 1`)

Abstract grid of `QC/GridDetCore` (`m` runs `[B_a, E_a]`, `q` a primitive `Q`-th root of unity, all digits `U`,
`D'(u) = ∏_{u' ≠ u}(q^u − q^{u'})`, `R = Σ_a (E_a − B_a)`, `|U| = R + m`). For `c : ι → ℂ` let
`c(Z) = Σ_a c_a Z^{e a}` (degree `< m`) and `polVal c u = c(q^u)`; the tuple `G(T)ᵗc` has the coefficients
`polVal c u / D'(u)`.
* `sum_polVal_zero`: `Σ_{u ∈ U} c(q^u) q^{nu} / D'(u) = 0` for `n < R` (`u(G(q^n)ᵗ c) = 0`);
* **`interp_kernel`**: a coefficient vector `y` on `U` with `Σ_u y_u q^{nu} = 0` for all `n < R` is `c(q^u)/D'(u)`
  for some `c` (Lagrange interpolation; the `R` conditions kill the top `R` coefficients one by one);
* **`surj_ker_u`**: for `n < R` every `z` with `Σ_a z_a = 0` is `G(q^n)ᵗ c` for some `c` (`det G` has `R` simple
  zeros, so the adjugate of `G(q^n)` is nonzero and `G(q^n)` has rank `m − 1`).
-/

open Polynomial Finset Matrix Circle.QC

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QF

/-! ### linear algebra -/

lemma le_rank_of_adjugate_ne_zero {K : Type*} [Field K] {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (h : M.adjugate ≠ 0) : n ≤ M.rank := by
  obtain ⟨i, j, hij⟩ : ∃ i j, M.adjugate i j ≠ 0 := by
    by_contra hc; push Not at hc; exact h (Matrix.ext hc)
  rw [adjugate_fin_succ_eq_det_submatrix] at hij
  exact Fuchs.le_rank_of_det_submatrix_ne_zero M j.succAbove i.succAbove (right_ne_zero_of_mul hij)

lemma le_rank_of_adjugate_ne_zero' {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : ι ≃ Fin (n + 1)) (M : Matrix ι ι K) (h : M.adjugate ≠ 0) : n ≤ M.rank := by
  have h1 : (reindex e e M).adjugate ≠ 0 := by
    rw [adjugate_reindex]
    intro h0; apply h
    have := congrArg (reindex e.symm e.symm) h0
    simpa using this
  have := le_rank_of_adjugate_ne_zero _ h1
  rwa [rank_reindex] at this

/-- a simple root of `det A` makes the adjugate nonzero there -/
lemma adjugate_eval_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    (A : Matrix ι ι ℂ[X]) {t : ℂ} {g : ℂ[X]} (hA : A.det = (X - C t) * g) (hg : g.eval t ≠ 0) :
    (A.map (eval t)).adjugate ≠ 0 := by
  intro h0
  have hdiv : ∀ i j, (X - C t) ∣ A.adjugate i j := by
    intro i j
    rw [dvd_iff_isRoot, IsRoot]
    have h1 := RingHom.map_adjugate (evalRingHom t) A
    have h2 := congrFun (congrFun h1 i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, coe_evalRingHom] at h2
    rw [h2, h0]; rfl
  choose A' hA' using hdiv
  have h1 : A.adjugate = (X - C t) • Matrix.of A' := by
    ext i j; simp [hA' i j]
  have h2 := det_adjugate A
  rw [h1, det_smul, hA, mul_pow] at h2
  set n := Fintype.card ι
  have h3 : (X - C t) * (Matrix.of A').det = g ^ (n - 1) := by
    apply mul_left_cancel₀ (pow_ne_zero (n - 1) (X_sub_C_ne_zero t))
    rw [← mul_assoc, ← pow_succ, show n - 1 + 1 = n by omega, h2]
  have h4 := congrArg (eval t) h3
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, eval_pow] at h4
  have hn1 : n - 1 ≠ 0 := by omega
  exact hg ((pow_eq_zero_iff hn1).1 h4.symm)

/-! ### the grid -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m Q : ℕ} (e : ι ≃ Fin m) {q : ℂ}
  (hq : IsPrimitiveRoot q Q) (hQ : 0 < Q) (B E : ι → ℤ) (hBE : ∀ a, B a ≤ E a)
  (hord : ∀ a a', e a < e a' → E a < B a') (hwrap : ∀ a a', E a' < B a + Q)

/-- `c(q^u)` with `c(Z) = Σ_a c_a Z^{e a}` -/
def polVal (c : ι → ℂ) (u : ℤ) : ℂ := ∑ a', c a' * q ^ (((e a' : ℕ) : ℤ) * u)

lemma zpow_mul_nat (u : ℤ) (k : ℕ) : q ^ ((k : ℤ) * u) = (q ^ u) ^ k := by
  rw [mul_comm, zpow_mul, zpow_natCast]

include hq hQ hBE hord hwrap in
/-- the leading coefficient identity on the digit nodes -/
lemma coeff_top_eq_sum {P : ℂ[X]} (hP : P.degree < (digU B E).card) :
    P.coeff ((digU B E).card - 1) = ∑ u ∈ digU B E, P.eval (q ^ u) / dPr (q := q) B E u :=
  Lagrange.coeff_eq_sum (injOn_pow hq hQ B E hwrap) hP

include hq hQ hBE hord hwrap in
lemma sum_pow_zero {k : ℕ} (hk : k + 1 < (digU B E).card) :
    ∑ u ∈ digU B E, q ^ ((k : ℤ) * u) / dPr (q := q) B E u = 0 := by
  have hdeg : ((X : ℂ[X]) ^ k).degree < (digU B E).card := by
    rw [degree_X_pow]; exact_mod_cast (by omega : k < (digU B E).card)
  have := coeff_top_eq_sum e hq hQ B E hBE hord hwrap hdeg
  rw [coeff_X_pow, if_neg (by omega)] at this
  rw [this]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eval_pow, eval_X, zpow_mul_nat]

include hq hQ hBE hord hwrap in
/-- `u(G(q^n)ᵗ c) = 0` for `n < R` -/
theorem sum_polVal_zero (c : ι → ℂ) {n : ℕ} (hn : n < ∑ a, (E a - B a).toNat) :
    ∑ u ∈ digU B E, polVal (q := q) e c u * q ^ ((n : ℤ) * u) / dPr (q := q) B E u = 0 := by
  have hq0 : q ≠ 0 := hq.ne_zero hQ.ne'
  have h1 : ∀ u ∈ digU B E, polVal (q := q) e c u * q ^ ((n : ℤ) * u) / dPr (q := q) B E u =
      ∑ a', c a' * (q ^ ((((e a' : ℕ) + n : ℕ) : ℤ) * u) / dPr (q := q) B E u) := by
    intro u _
    rw [polVal, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    push_cast
    rw [add_mul, zpow_add₀ hq0]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun a' _ => ?_
  rw [← Finset.mul_sum, sum_pow_zero e hq hQ B E hBE hord hwrap, mul_zero]
  have := (e a').2
  have := card_digU e hQ B E hBE hord hwrap
  omega

include hq hQ hBE hord hwrap in
/-- **interpolation**: the solutions of the `R` conditions are the tuples `G(T)ᵗ c` -/
theorem interp_kernel (hm : 0 < m) (y : ℤ → ℂ)
    (hy : ∀ n < ∑ a, (E a - B a).toNat, ∑ u ∈ digU B E, y u * q ^ ((n : ℤ) * u) = 0) :
    ∃ c : ι → ℂ, ∀ u ∈ digU B E, y u = polVal (q := q) e c u / dPr (q := q) B E u := by
  classical
  set s := digU B E
  set R := ∑ a, (E a - B a).toNat
  have hcard : s.card = R + m := card_digU e hQ B E hBE hord hwrap
  have hcard' : (digU B E).card = R + m := hcard
  have hvs := injOn_pow hq hQ B E hwrap
  set Ct := Lagrange.interpolate s (fun u : ℤ => q ^ u) (fun u => y u * dPr (q := q) B E u)
  have hCdeg : Ct.degree < s.card := Lagrange.degree_interpolate_lt _ hvs
  have hnode : ∀ u ∈ s, Ct.eval (q ^ u) = y u * dPr (q := q) B E u := fun u hu =>
    Lagrange.eval_interpolate_at_node _ hvs hu
  have hD0 : ∀ u ∈ s, dPr (q := q) B E u ≠ 0 := fun u hu => dPr_ne_zero hq hQ B E hwrap hu
  -- the top `R` coefficients vanish
  have key : ∀ k ≤ R, ∀ j, s.card - k ≤ j → Ct.coeff j = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hCdeg (by exact_mod_cast (by omega : s.card ≤ j)))
    | succ k ih =>
      intro hk j hj
      by_cases hj' : s.card - k ≤ j
      · exact ih (by omega) j hj'
      have hjeq : j = s.card - 1 - k := by omega
      set F := (X : ℂ[X]) ^ k * Ct
      have hF : F.degree < s.card := by
        rw [degree_lt_iff_coeff_zero]
        intro i hi
        rw [coeff_X_pow_mul']
        split_ifs with hki
        · exact ih (by omega) _ (by omega)
        · rfl
      have h1 := coeff_top_eq_sum e hq hQ B E hBE hord hwrap hF
      rw [coeff_X_pow_mul', if_pos (by omega)] at h1
      rw [hjeq, show s.card - 1 - k = s.card - 1 - k from rfl, h1]
      rw [← hy k (by omega)]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [eval_mul, eval_pow, eval_X, hnode u hu, zpow_mul_nat]
      field_simp [hD0 u hu]
  refine ⟨fun a' => Ct.coeff (e a'), fun u hu => ?_⟩
  have hdeg : Ct.natDegree < m := by
    by_cases h0 : Ct = 0
    · rw [h0, natDegree_zero]; exact hm
    rw [natDegree_lt_iff_degree_lt h0, degree_lt_iff_coeff_zero]
    intro j hj
    exact key R le_rfl j (by omega)
  have hval : Ct.eval (q ^ u) = polVal (q := q) e (fun a' => Ct.coeff (e a')) u := by
    rw [eval_eq_sum_range' hdeg, polVal]
    rw [← Fin.sum_univ_eq_sum_range (fun j => Ct.coeff j * (q ^ u) ^ j)]
    rw [← Equiv.sum_comp e (fun j : Fin m => Ct.coeff j * (q ^ u) ^ (j : ℕ))]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [zpow_mul_nat]
  rw [← hval, hnode u hu]
  field_simp [hD0 u hu]

include hq hQ hBE hord hwrap in
/-- `det gPol` has a simple root at each `q^n`, `n < R` -/
lemma det_gPol_simple (hm : 0 < m) {n : ℕ} (hn : n < ∑ a, (E a - B a).toNat) :
    ∃ g : ℂ[X], (gPol (q := q) e B E).det = (X - C (q ^ (n : ℤ))) * g ∧ g.eval (q ^ (n : ℤ)) ≠ 0 := by
  classical
  set R := ∑ a, (E a - B a).toNat
  set P := (gPol (q := q) e B E).det
  have hq0 : q ≠ 0 := hq.ne_zero hQ.ne'
  have hP0 : P ≠ 0 := fun h => top_coeff_ne_zero e hq hQ B E hBE hord hwrap (by
    show P.coeff R = 0
    rw [h, coeff_zero])
  have hdeg : P.natDegree ≤ R := (coeff_det_of_natDegree_le _ _ (gPol_natDegree (q := q) e B E hBE)).2
  have hRQ : R < Q := by
    have := card_digU_le e hq hQ B E hBE hord hwrap
    have := card_digU e hQ B E hBE hord hwrap
    omega
  have hroot : ∀ n' < R, P.eval (q ^ (n' : ℤ)) = 0 := by
    intro n' hn'
    have h1 := (det_G_eq_zero_iff e hq hQ B E hBE hord hwrap (s := n') (by omega)).2 hn'
    rw [det_gMat e B E hBE _ (zpow_ne_zero _ hq0)] at h1
    exact (mul_eq_zero.1 h1).resolve_right
      (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (zpow_ne_zero _ hq0))
  set S : Multiset ℂ := (Multiset.range R).map fun n' : ℕ => q ^ (n' : ℤ)
  have hSnd : S.Nodup := by
    apply Multiset.Nodup.map_on _ (Multiset.nodup_range R)
    intro a ha b hb hab
    rw [Multiset.mem_range] at ha hb
    have : q ^ a = q ^ b := by simpa [zpow_natCast] using hab
    exact hq.pow_inj (by omega) (by omega) this
  have hSle : S ≤ P.roots := by
    rw [Multiset.le_iff_subset hSnd]
    intro x hx
    simp only [S, Multiset.mem_map, Multiset.mem_range] at hx
    obtain ⟨n', hn', rfl⟩ := hx
    exact (mem_roots hP0).2 (hroot n' hn')
  have hcardS : Multiset.card S = R := by simp [S]
  have hSeq : S = P.roots :=
    Multiset.eq_of_le_of_card_le hSle (by rw [hcardS]; exact (card_roots' P).trans hdeg)
  have hmult : P.rootMultiplicity (q ^ (n : ℤ)) = 1 := by
    rw [← count_roots, ← hSeq]
    apply Multiset.count_eq_one_of_mem hSnd
    simp only [S, Multiset.mem_map, Multiset.mem_range]
    exact ⟨n, hn, rfl⟩
  obtain ⟨g, hg, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 (q ^ (n : ℤ))
  rw [hmult, pow_one] at hg
  exact ⟨g, hg, fun h => hndvd (dvd_iff_isRoot.2 h)⟩

include hq hQ hBE hord hwrap in
/-- **`G(q^n)ᵗ` maps onto `ker u`** for `n < R` -/
theorem surj_ker_u (hm : 2 ≤ m) {n : ℕ} (hn : n < ∑ a, (E a - B a).toNat) (z : ι → ℂ)
    (hz : ∑ a, z a = 0) :
    ∃ c : ι → ℂ, ∀ a, ∑ u ∈ Finset.Icc (B a) (E a),
      polVal (q := q) e c u * (q ^ (n : ℤ)) ^ u / dPr (q := q) B E u = z a := by
  classical
  have hq0 : q ≠ 0 := hq.ne_zero hQ.ne'
  set t := q ^ (n : ℤ)
  have ht0 : t ≠ 0 := zpow_ne_zero _ hq0
  set A := gMat (q := q) e B E t
  have hAt : ∀ c a, (Aᵀ *ᵥ c) a =
      ∑ u ∈ Finset.Icc (B a) (E a), polVal (q := q) e c u * t ^ u / dPr (q := q) B E u := by
    intro c a
    simp only [mulVec, dotProduct, transpose_apply, A, gMat, of_apply, polVal]
    simp only [Finset.sum_mul, div_eq_mul_inv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a' _ => ?_
    ring
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hcardι : Fintype.card ι = k + 1 := by simpa using Fintype.card_congr e
  obtain ⟨g, hg, hgt⟩ := det_gPol_simple e hq hQ B E hBE hord hwrap (by omega) hn
  have hadj : ((gPol (q := q) e B E).map (eval t)).adjugate ≠ 0 :=
    adjugate_eval_ne_zero (by omega) _ hg hgt
  have hrk1 : k ≤ ((gPol (q := q) e B E).map (eval t)).rank := le_rank_of_adjugate_ne_zero' e _ hadj
  have hrkA : A.rank = ((gPol (q := q) e B E).map (eval t)).rank := by
    rw [show A = _ from gMat_eq e B E hBE t ht0]
    apply rank_mul_eq_left_of_isUnit_det
    rw [det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ ht0)
  have hRQ : ∑ a, (E a - B a).toNat < Q := by
    have := card_digU_le e hq hQ B E hBE hord hwrap
    have := card_digU e hQ B E hBE hord hwrap
    omega
  have hdet0 : A.det = 0 := (det_G_eq_zero_iff e hq hQ B E hBE hord hwrap (s := n) (by omega)).2 hn
  have hrk2 : A.rank ≤ k := by
    by_contra h
    push Not at h
    have hr : A.rank = Fintype.card ι := le_antisymm (rank_le_card_width A) (by omega)
    have hsurj := (mulVec_surjective_iff_rank_eq_card (M := A)).2 hr
    have hunit := (mulVec_surjective_iff_isUnit (A := A)).1 hsurj
    exact ((isUnit_iff_isUnit_det A).1 hunit).ne_zero hdet0
  set Ls : (ι → ℂ) →ₗ[ℂ] ℂ := ∑ a : ι, (LinearMap.proj a : (ι → ℂ) →ₗ[ℂ] ℂ)
  have hLs : ∀ w, Ls w = ∑ a, w a := fun w => by simp [Ls]
  have hle : LinearMap.range Aᵀ.mulVecLin ≤ LinearMap.ker Ls := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker, hLs]
    have h1 := gMat_mulVec_one e hq hQ B E hBE hord hwrap hn
    simp only [mulVecLin_apply, mulVec, dotProduct, transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a' _ => ?_
    have := congrFun h1 a'
    simp only [mulVec, dotProduct, mul_one, Pi.zero_apply] at this
    rw [← Finset.sum_mul, show (∑ a, gMat (q := q) e B E t a' a) = 0 from this, zero_mul]
  have hrange : Module.finrank ℂ (LinearMap.range Aᵀ.mulVecLin) = k := by
    rw [finrank_range_mulVecLin, rank_transpose]; omega
  have hker : Module.finrank ℂ (LinearMap.ker Ls) = k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Ls
    have h2 : LinearMap.range Ls = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro x
      obtain ⟨a₀⟩ : Nonempty ι := ⟨e.symm 0⟩
      exact ⟨Pi.single a₀ x, by rw [hLs]; simp⟩
    rw [h2, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card, hcardι] at h1
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [hrange, hker])
  have hzk : z ∈ LinearMap.ker Ls := by rw [LinearMap.mem_ker, hLs]; exact hz
  rw [← heq] at hzk
  obtain ⟨c, hc⟩ := hzk
  exact ⟨c, fun a => by rw [← hAt]; exact congrFun hc a⟩

end Circle.QF
