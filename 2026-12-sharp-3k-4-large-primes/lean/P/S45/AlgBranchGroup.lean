import P.S45.AlgBranchSym
import P.QF.GroupStep
import P.QA.ListsTwin
import P.QA.Companion
import P.QA.Transitive

/-!
# S45/AlgBranchGroup — the group step `Circle.QF.GroupStepSym`

`AlgBranch.groupStepSym : Circle.QF.GroupStepSym` (statement of `P/QF/GroupStep.lean`,
verbatim). Source: w3-roots.tex, proof of `lem:w3-inj`, last paragraph; w3-mono.tex, `lem:w3-companion` and
`thm:w3-onelist`.

* `companion_model`: one invertible `S` conjugates the companion matrices `C_B`, `C_E` of an arc list of mass `1/4` to
  the unitary pair `U = Dm`, `V = Dm Rm` (from `QA.companion_conj`);
* `full_of_list`: the matrices `A` with `subT (S A S⁻¹) L ⊆ L` form a closed monoid containing `U`, `V`, hence `SU(m)`
  (`QA.ListSU`, i.e. `QA.list_su`), and `Sym^b` is irreducible under `SU(m)` (`full_of_SU`);
* `groupStepSym`: the closed grid of list `l` is the arc list `l` of the quarter model (`q^{Q b_a} = e^{2πi b_a}`).
-/

open MvPolynomial Matrix Circle.QC Fuchs

noncomputable section

namespace Circle

namespace S45

namespace AlgBranch

variable {m : ℕ}

/-- a companion matrix is diagonalized by the transposed Vandermonde matrix of its roots -/
theorem compan_eigen (ω : Fin m → ℂ) (hω : Function.Injective ω) :
    IsUnit ((vandermonde ω)ᵀ).det ∧
      compan m (∏ i, (Polynomial.X - Polynomial.C (ω i))) * (vandermonde ω)ᵀ = (vandermonde ω)ᵀ * diagonal ω := by
  refine ⟨by rw [det_transpose]; exact (det_vandermonde_ne_zero_iff.2 hω).isUnit, ?_⟩
  set p := ∏ i, (Polynomial.X - Polynomial.C (ω i))
  have hpm : p.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _
  have hpd : p.natDegree = m := by
    rw [Polynomial.natDegree_prod _ _ fun a _ => Polynomial.X_sub_C_ne_zero _]
    simp
  have hroot : ∀ i, p.eval (ω i) = 0 := fun i => by
    simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  ext j i
  simp only [Matrix.mul_apply, compan, transpose_apply, vandermonde_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j + 1, hj⟩]
    · simp [pow_succ]
    · intro b _ hb; rw [ite_eq_right (fun h => hb (Fin.ext h)), zero_mul]
    · simp
  · have hjm : (j : ℕ) + 1 = m := by have := j.2; omega
    have h1 := hroot i
    rw [Polynomial.eval_eq_sum_range, hpd, Finset.sum_range_succ, show p.coeff m = 1 by
      rw [← hpd]; exact hpm.leadingCoeff] at h1
    rw [← pow_succ, hjm]
    have h2 := Fin.sum_univ_eq_sum_range (fun k => p.coeff k * ω i ^ k) m
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [h2]
    linear_combination -h1

/-- the values of the characteristic polynomial of a companion matrix -/
theorem det_smul_sub_compan (ω : Fin m → ℂ) (hω : Function.Injective ω) (c : ℂ) :
    (c • (1 : Matrix (Fin m) (Fin m) ℂ) - compan m (∏ i, (Polynomial.X - Polynomial.C (ω i)))).det =
      ∏ i, (c - ω i) := by
  obtain ⟨hV, h⟩ := compan_eigen ω hω
  have h1 : (c • (1 : Matrix (Fin m) (Fin m) ℂ) - compan m (∏ i, (Polynomial.X - Polynomial.C (ω i)))) *
      (vandermonde ω)ᵀ = (vandermonde ω)ᵀ * diagonal fun i => c - ω i := by
    rw [Matrix.sub_mul, h, show (diagonal fun i => c - ω i) = c • (1 : Matrix (Fin m) (Fin m) ℂ) - diagonal ω from ?_,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have h2 := congrArg Matrix.det h1
  rw [det_mul, det_mul, det_diagonal, mul_comm] at h2
  exact mul_left_cancel₀ hV.ne_zero h2

/-- two companion matrices differ by a rank-one factor -/
theorem compan_rank_one {p p' : Polynomial ℂ} (hu : IsUnit (compan m p).det) :
    ∃ u v : Fin m → ℂ, compan m p' = (1 + vecMulVec u v) * compan m p := by
  let r : Fin m → ℂ := fun k => p.coeff k - p'.coeff k
  let u : Fin m → ℂ := fun j => if (j : ℕ) + 1 < m then 0 else 1
  refine ⟨u, r ᵥ* (compan m p)⁻¹, ?_⟩
  rw [Matrix.add_mul, Matrix.one_mul, vecMulVec_mul, vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one]
  ext j k
  simp only [Matrix.add_apply, vecMulVec_apply, compan, u, r]
  split_ifs <;> ring

/-- no start of an arc is an end modulo one -/
theorem ee_b_ne_ee_e (X : ArcList m) (l i : Fin m) : ee (X.b l) ≠ ee (X.e i) := by
  intro h
  obtain ⟨n, hn⟩ := (ee_eq_ee_iff _ _).mp h
  have hl := X.pos l
  have hi := X.pos i
  have w1 := X.wrap l i
  have w2 := X.wrap i l
  rcases lt_trichotomy l i with h1 | h1 | h1
  · have h2 := X.ordered l i h1
    have a1 : (n : ℝ) < 0 := by linarith
    have a2 : (-1 : ℝ) < n := by linarith
    have : n < 0 := by exact_mod_cast a1
    have : -1 < n := by exact_mod_cast a2
    omega
  · subst h1
    have a1 : (n : ℝ) < 0 := by linarith
    have a2 : (-1 : ℝ) < n := by linarith
    have : n < 0 := by exact_mod_cast a1
    have : -1 < n := by exact_mod_cast a2
    omega
  · have h2 := X.ordered i l h1
    have a1 : (0 : ℝ) < n := by linarith
    have a2 : (n : ℝ) < 1 := by linarith
    have : 0 < n := by exact_mod_cast a1
    have : n < 1 := by exact_mod_cast a2
    omega

/-- **`lem:w3-companion`**: the companion pair of an arc list is conjugate to its unitary pair -/
theorem companion_model (X : ArcList m) :
    ∃ S : Matrix (Fin m) (Fin m) ℂ, IsUnit S.det ∧
      compan m (∏ i, (Polynomial.X - Polynomial.C (ee (X.b i)))) * S = S * Dm X.b ∧
      compan m (∏ i, (Polynomial.X - Polynomial.C (ee (X.e i)))) * S = S * (Dm X.b * Rm X.b X.e) := by
  have hI := QA.interlacing X
  have hb := hI.ee_injective
  have he : Function.Injective fun i => ee (X.e i) := QA.ee_e_injective X
  obtain ⟨hV, hA⟩ := compan_eigen _ hb
  have hu : IsUnit (compan m (∏ i, (Polynomial.X - Polynomial.C (ee (X.b i))))).det := by
    have h := congrArg Matrix.det hA
    rw [det_mul, det_mul, det_diagonal, mul_comm] at h
    rw [mul_left_cancel₀ hV.ne_zero h]
    exact (Finset.prod_ne_zero_iff.2 fun i _ => ee_ne_zero _).isUnit
  obtain ⟨u, v, huv⟩ := compan_rank_one (p' := ∏ i, (Polynomial.X - Polynomial.C (ee (X.e i)))) hu
  have hmodel : Dm X.b * Rm X.b X.e = (1 + vecMulVec (fun i => (ee (mass X.b X.e) - 1) * (ee (X.b i) * sv X.b X.e i))
      (fun i => sv X.b X.e i * (ee (X.b i))⁻¹)) * Dm X.b := by
    ext i j
    have h0 := ee_ne_zero (X.b j)
    simp only [Dm, Rm, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq]; field_simp
    · simp only [Matrix.one_apply_ne hij]; field_simp; ring
  have hchar : ∀ c : ℂ, (c • (1 : Matrix (Fin m) (Fin m) ℂ) - Dm X.b * Rm X.b X.e).det = ∏ i, (c - ee (X.e i)) :=
    fun c => by
      have h := Matrix.eval_charpoly (Dm X.b * Rm X.b X.e) c
      rw [← model_eq, charpoly_model hI, Polynomial.eval_prod] at h
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
      rw [h, model_eq, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  refine QA.companion_conj hb (fun _ => ee_ne_zero _) hV (P₂ := 1) (by simp) hA (by simp [Dm]) huv hmodel
    (fun l => ?_) (fun l => ?_)
  · rw [det_smul_sub_compan _ he, hchar]
  · rw [det_smul_sub_compan _ he]
    exact Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (ee_b_ne_ee_e X l i)

/-- **the group step for one arc list** -/
theorem full_of_list (hm : 2 ≤ m) (X : ArcList m) (hX : QA.ListSU X) {b : ℕ}
    {L : Submodule ℂ (MvPolynomial (Fin m) ℂ)} (hL : ∀ H ∈ L, H.IsHomogeneous b)
    (hB : ∀ H ∈ L, subT (compan m (∏ i, (Polynomial.X - Polynomial.C (ee (X.b i))))) H ∈ L)
    (hE : ∀ H ∈ L, subT (compan m (∏ i, (Polynomial.X - Polynomial.C (ee (X.e i))))) H ∈ L) (h0 : L ≠ ⊥)
    {H : MvPolynomial (Fin m) ℂ} (hH : H.IsHomogeneous b) : H ∈ L := by
  obtain ⟨S, hS, hU, hV⟩ := companion_model X
  have hSi : S * S⁻¹ = 1 := mul_nonsing_inv S hS
  have hiS : S⁻¹ * S = 1 := nonsing_inv_mul S hS
  -- `L' = {H | subT S H ∈ L}`
  let L' : Submodule ℂ (MvPolynomial (Fin m) ℂ) := L.comap (subT S).toLinearMap
  have hmem : ∀ G, G ∈ L' ↔ subT S G ∈ L := fun G => Iff.rfl
  have hinv : ∀ G, subT S (subT S⁻¹ G) = G := fun G => by rw [← subT_mul, hSi, subT_one]
  have hinv' : ∀ G, subT S⁻¹ (subT S G) = G := fun G => by rw [← subT_mul, hiS, subT_one]
  have hL' : ∀ G ∈ L', G.IsHomogeneous b := fun G hG => by
    rw [← hinv' G]; exact subT_hom _ (hL _ hG)
  have hconj : ∀ {A M : Matrix (Fin m) (Fin m) ℂ}, A * S = S * M → (∀ G ∈ L, subT A G ∈ L) →
      ∀ G ∈ L', subT M G ∈ L' := fun {A M} hAM hA G hG => by
    rw [hmem, ← subT_mul, ← hAM, subT_mul]
    exact hA _ hG
  have hSU : ∀ g ∈ specialUnitaryGroup (Fin m) ℂ, ∀ G ∈ L', subT g G ∈ L' := by
    let N : Submonoid (Matrix (Fin m) (Fin m) ℂ) :=
      { carrier := {A | ∀ G ∈ L', subT A G ∈ L'}
        one_mem' := fun G hG => by rw [subT_one]; exact hG
        mul_mem' := fun {A B} hA hB G hG => by rw [subT_mul]; exact hA _ (hB _ hG) }
    have h1 : Submonoid.closure {Dm X.b, Dm X.b * Rm X.b X.e} ≤ N := by
      rw [Submonoid.closure_le]
      rintro A (rfl | rfl)
      · exact hconj hU hB
      · exact hconj hV hE
    intro g hg
    exact closure_minimal h1 (isClosed_stab hL') (hX hg)
  have hne : L' ≠ ⊥ := by
    obtain ⟨G, hG, hG0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    refine Submodule.ne_bot_iff _ |>.2 ⟨subT S⁻¹ G, by rw [hmem, hinv]; exact hG, fun h => hG0 ?_⟩
    rw [← hinv G, h, map_zero]
  have h2 := full_of_SU hm (fun y w hy hw => QA.su_transitive_matrix hm hy hw) hL' hSU hne (subT_hom S⁻¹ hH)
  rw [hmem, hinv] at h2
  exact h2

/-- the same with the grid data of a list -/
theorem full_of_grid {n M : ℕ} (hn : 3 ≤ n) (X : ArcList n) (hX : QA.ListSU X) {ι : Type*} [Fintype ι]
    (σ : Fin n ≃ ι) (e : ι ≃ Fin M) {Q : ℕ} (hQ : 0 < Q) (B E : ι → ℤ) (hB : ∀ i, (B (σ i) : ℝ) = Q * X.b i)
    (hE : ∀ i, (E (σ i) : ℝ) = Q * X.e i) {b : ℕ} {L : Submodule ℂ (MvPolynomial (Fin M) ℂ)}
    (hL : ∀ H ∈ L, H.IsHomogeneous b)
    (h1 : ∀ H ∈ L, subT (compan M (polB (q := QF.zq Q) B)) H ∈ L)
    (h2 : ∀ H ∈ L, subT (compan M (polE (q := QF.zq Q) E)) H ∈ L) (h0 : L ≠ ⊥)
    {H : MvPolynomial (Fin M) ℂ} (hH : H.IsHomogeneous b) : H ∈ L := by
  obtain rfl : n = M := by simpa using Fintype.card_congr (σ.trans e)
  have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hz : ∀ (k : ℤ) (x : ℝ), (k : ℝ) = Q * x → QF.zq Q ^ k = ee x := fun k x hk => by
    have hk' : (k : ℂ) = Q * x := by exact_mod_cast hk
    rw [QF.zq, ee, ← Complex.exp_intCast_mul, hk']
    congr 1
    field_simp
  have pB : polB (q := QF.zq Q) B = ∏ i, (Polynomial.X - Polynomial.C (ee (X.b i))) := by
    rw [polB, ← Equiv.prod_comp σ]
    exact Finset.prod_congr rfl fun i _ => by rw [hz _ _ (hB i)]
  have pE : polE (q := QF.zq Q) E = ∏ i, (Polynomial.X - Polynomial.C (ee (X.e i))) := by
    rw [polE, ← Equiv.prod_comp σ]
    exact Finset.prod_congr rfl fun i _ => by rw [hz _ _ (hE i)]
  rw [pB] at h1
  rw [pE] at h2
  exact full_of_list (by omega) X hX hL h1 h2 h0 hH

/-- the coordinates of the three lists -/
def eq0 (m₁ m₂ m₃ : ℕ) : Fin m₁ ≃ ListIdx m₁ m₂ m₃ 0 where
  toFun i := ⟨Sum.inl i, rfl⟩
  invFun a := match a with
    | ⟨Sum.inl i, _⟩ => i
    | ⟨Sum.inr (Sum.inl _), h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inr _), h⟩ => absurd h (by simp [listOf])
  left_inv _ := rfl
  right_inv a := match a with
    | ⟨Sum.inl i, _⟩ => rfl
    | ⟨Sum.inr (Sum.inl _), h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inr _), h⟩ => absurd h (by simp [listOf])

/-- the coordinates of the second list -/
def eq1 (m₁ m₂ m₃ : ℕ) : Fin m₂ ≃ ListIdx m₁ m₂ m₃ 1 where
  toFun i := ⟨Sum.inr (Sum.inl i), rfl⟩
  invFun a := match a with
    | ⟨Sum.inl _, h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inl i), _⟩ => i
    | ⟨Sum.inr (Sum.inr _), h⟩ => absurd h (by simp [listOf])
  left_inv _ := rfl
  right_inv a := match a with
    | ⟨Sum.inl _, h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inl i), _⟩ => rfl
    | ⟨Sum.inr (Sum.inr _), h⟩ => absurd h (by simp [listOf])

/-- the coordinates of the third list -/
def eq2 (m₁ m₂ m₃ : ℕ) : Fin m₃ ≃ ListIdx m₁ m₂ m₃ 2 where
  toFun i := ⟨Sum.inr (Sum.inr i), rfl⟩
  invFun a := match a with
    | ⟨Sum.inl _, h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inl _), h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inr i), _⟩ => i
  left_inv _ := rfl
  right_inv a := match a with
    | ⟨Sum.inl _, h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inl _), h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inr i), _⟩ => rfl

/-- **`Circle.QF.GroupStepSym`**, verbatim -/
theorem groupStepSym : Circle.QF.GroupStepSym := by
  intro m₁ m₂ m₃ QM l Q hQ G b L hB hE hL h1 h2 h0 H hH
  have hok := QA.listsOK_of QM
  fin_cases l
  · exact full_of_grid QM.counts.1 QM.T.A hok.pA (eq0 m₁ m₂ m₃) G.e hQ G.B G.E (fun i => hB _) (fun i => hE _)
      hL h1 h2 h0 hH
  · exact full_of_grid QM.counts.2.1 QM.T.B hok.pB (eq1 m₁ m₂ m₃) G.e hQ G.B G.E (fun i => hB _) (fun i => hE _)
      hL h1 h2 h0 hH
  · exact full_of_grid QM.counts.2.2 QM.T.C hok.pC (eq2 m₁ m₂ m₃) G.e hQ G.B G.E (fun i => hB _) (fun i => hE _)
      hL h1 h2 h0 hH

end AlgBranch

end S45

end Circle
