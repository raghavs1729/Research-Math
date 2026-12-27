import P.Grid.LineAlg
import P.Circle.B2Statements
import P.Circle.Line
import P.Poly.GenericRank

/-!
# Grid/LineSpec — `j = 0` at the generic point of `E` gives `j = 0` at generic complex points

`JZero M` (`Grid/LineAlg.lean`) is a rank condition: with `P` the projection onto `E`,
`JZero M ↔ rank (M P) ≤ rank (Pᵀ M P)` (`jzero_of_rank`, `rank_le_of_jzero`). Both matrices are
polynomial in the input; at the generic point (`genE`) the inequality is `jOf T genE = 0`
(`jzero_of_jOf`, the second half of claim (1)). Since `rank (M_x P) ≤ genRank` always and
`rank (Pᵀ M_x P) = genRank` off a hypersurface, `JZero` holds at generic `v = projE' x`
(`jzero_generically`).
-/

open Matrix Module Finset MvPolynomial

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

theorem listSum_eq_filter' {R : Type*} [Field R] (l : Fin 3) (y : Idx m₁ m₂ m₃ → R) :
    listSum l y = ∑ v ∈ univ.filter (fun v => listOf v = l), y v := rfl

theorem mem_zeroSum_iff_field {R : Type*} [Field R] (x : Idx m₁ m₂ m₃ → R) :
    x ∈ (zeroSum : Submodule R _) ↔ ∀ l, listSum l x = 0 := by
  simp [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]

/-- the projection onto `E` as a matrix -/
def projMat (R : Type*) [CommRing R] [Algebra ℂ R] : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R :=
  fun v w => (if v = w then 1 else 0) -
    (if listOf w = listOf v then
      algebraMap ℂ R (1 / ((univ.filter fun u : Idx m₁ m₂ m₃ => listOf u = listOf v).card : ℂ))
    else 0)

theorem projMat_map {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (f : R →+* S) (hf : ∀ c, f (algebraMap ℂ R c) = algebraMap ℂ S c) :
    (projMat R : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R).map f = projMat S := by
  ext v w
  simp only [projMat, Matrix.map_apply, map_sub]
  split_ifs <;> simp [hf]

theorem projMat_mulVec (R : Type*) [Field R] [Algebra ℂ R] (x : Idx m₁ m₂ m₃ → R)
    (v : Idx m₁ m₂ m₃) :
    (projMat R *ᵥ x) v = x v - (∑ w ∈ univ.filter (fun w => listOf w = listOf v), x w) /
      ((univ.filter fun u : Idx m₁ m₂ m₃ => listOf u = listOf v).card : R) := by
  simp only [mulVec, dotProduct, projMat, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  rw [Finset.sum_div, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp [div_eq_inv_mul]

theorem projMat_mem (R : Type*) [Field R] [Algebra ℂ R] (x : Idx m₁ m₂ m₃ → R) :
    projMat R *ᵥ x ∈ (zeroSum : Submodule R (Idx m₁ m₂ m₃ → R)) := by
  rw [mem_zeroSum_iff_field]
  intro l
  rw [listSum_eq_filter']
  set L := univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l)
  have h1 : ∀ v ∈ L, (projMat R *ᵥ x) v = x v - (∑ w ∈ L, x w) / (L.card : R) := by
    intro v hv
    rw [projMat_mulVec]
    rw [(Finset.mem_filter.1 hv).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rcases L.eq_empty_or_nonempty with h | h
  · simp [h]
  · have : (L.card : R) ≠ 0 := by
      have := (algebraMap ℂ R).injective.ne (show ((L.card : ℂ)) ≠ 0 by
        exact_mod_cast (Finset.card_pos.2 h).ne')
      simpa using this
    field_simp
    ring

theorem projMat_of_mem (R : Type*) [Field R] [Algebra ℂ R] {e : Idx m₁ m₂ m₃ → R}
    (he : e ∈ (zeroSum : Submodule R (Idx m₁ m₂ m₃ → R))) : projMat R *ᵥ e = e := by
  funext v
  rw [projMat_mulVec, ← listSum_eq_filter', (mem_zeroSum_iff_field e).1 he, zero_div, sub_zero]

variable {F : Type*} [Field F] [Algebra ℂ F]

theorem dot_projT (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F) (z h : Idx m₁ m₂ m₃ → F) :
    z ⬝ᵥ ((projMat F)ᵀ *ᵥ (M *ᵥ h)) = (projMat F *ᵥ z) ⬝ᵥ (M *ᵥ h) := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]

theorem projT_eq_zero_of_InK0 {M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F}
    {h : Idx m₁ m₂ m₃ → F} (hK : InK0 M h) : (projMat F)ᵀ *ᵥ (M *ᵥ h) = 0 := by
  apply _root_.funext
  intro v
  have := dot_projT M (Pi.single v 1) h
  rw [hK _ (projMat_mem F _)] at this
  simpa [single_dotProduct] using this

omit [Algebra ℂ F] in
theorem rank_add_finrank_ker {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) :
    A.rank + finrank F (LinearMap.ker A.mulVecLin) = Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin] at h
  simpa using h

/-- `j = 0` gives the rank inequality -/
theorem rank_le_of_jzero {M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F} (hj : JZero M) :
    (M * projMat F).rank ≤ ((projMat F)ᵀ * M * projMat F).rank := by
  have hle : LinearMap.ker ((projMat F)ᵀ * M * projMat F).mulVecLin ≤
      LinearMap.ker (M * projMat F).mulVecLin := by
    intro c hc
    simp only [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec] at hc ⊢
    apply hj _ (projMat_mem F c)
    intro e he
    rw [← projMat_of_mem F he, ← dot_projT, hc, dotProduct_zero]
  have h1 := rank_add_finrank_ker (M * projMat F)
  have h2 := rank_add_finrank_ker ((projMat F)ᵀ * M * projMat F)
  have := Submodule.finrank_mono hle
  omega

/-- the rank inequality gives `j = 0` -/
theorem jzero_of_rank {M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F}
    (hr : (M * projMat F).rank ≤ ((projMat F)ᵀ * M * projMat F).rank) : JZero M := by
  have hle : LinearMap.ker (M * projMat F).mulVecLin ≤
      LinearMap.ker ((projMat F)ᵀ * M * projMat F).mulVecLin := by
    intro c hc
    simp only [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec] at hc ⊢
    rw [hc, mulVec_zero]
  have h1 := rank_add_finrank_ker (M * projMat F)
  have h2 := rank_add_finrank_ker ((projMat F)ᵀ * M * projMat F)
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  intro h hE hK
  have hmem : h ∈ LinearMap.ker ((projMat F)ᵀ * M * projMat F).mulVecLin := by
    simp only [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec, projMat_of_mem F hE]
    exact projT_eq_zero_of_InK0 hK
  rw [← heq] at hmem
  simpa only [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec, projMat_of_mem F hE] using hmem

omit [Algebra ℂ F] in
/-- `jOf = 0` is `JZero` -/
theorem jzero_of_jOf [Algebra ℝ F] (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → F)
    (hj : jOf T v = 0) : JZero (contract (T.Sexp (F := F)) v) := by
  intro h hE hK
  have hbot := Submodule.finrank_eq_zero.1 hj
  have hmem : h ∈ restrictRad (contract (T.Sexp (F := F)) v) zeroSum := ⟨hE, hK⟩
  have : (contract (T.Sexp (F := F)) v)ᵀ *ᵥ h = 0 := by
    have := Submodule.mem_map_of_mem (f := (contract (T.Sexp (F := F)) v)ᵀ.mulVecLin) hmem
    rw [hbot, Submodule.mem_bot] at this
    exact this
  rw [Trio.Sexp, contract_transpose, neg_mulVec, neg_eq_zero] at this
  exact this

/-- alternating extensions commute with ring maps -/
theorem altExtend_ringHom {R S : Type*} [Field R] [Field S] (f : R →+* S)
    (g : Fin m₁ → Fin m₂ → Fin m₃ → R) (a b c : Idx m₁ m₂ m₃) :
    f (altExtend g a b c) = altExtend (fun i j k => f (g i j k)) a b c := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    simp [altExtend]

/-- the entries of `ι_v S` over a `ℂ`-algebra are those over `ℂ` -/
theorem contract_Sexp_eq_sum (S : Type*) [Field S] [Algebra ℂ S] [Algebra ℝ S]
    [IsScalarTower ℝ ℂ S] (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → S) (a b : Idx m₁ m₂ m₃) :
    contract (T.Sexp (F := S)) v a b = ∑ u, v u * algebraMap ℂ S (T.Sexp (F := ℂ) u a b) := by
  simp only [contract]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  simp only [Trio.Sexp, altExtend_ringHom]
  congr 1
  funext i j k
  rw [← IsScalarTower.algebraMap_apply]

/-- `ι_v S` with `v = P X`, as a polynomial matrix -/
def vMpoly (T : Trio m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (MvPolynomial (Idx m₁ m₂ m₃) ℂ) :=
  fun a b => ∑ u, (projMat _ *ᵥ (fun w => X w)) u * C (T.Sexp (F := ℂ) u a b)

theorem vMpoly_map (S : Type*) [Field S] [Algebra ℂ S] [Algebra ℝ S] [IsScalarTower ℝ ℂ S]
    (T : Trio m₁ m₂ m₃) (f : MvPolynomial (Idx m₁ m₂ m₃) ℂ →+* S)
    (hf : ∀ c, f (C c) = algebraMap ℂ S c) :
    (vMpoly T).map f = contract (T.Sexp (F := S)) (projMat S *ᵥ (fun w => f (X w))) := by
  have hf' : ∀ c, f (algebraMap ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) c) = algebraMap ℂ S c :=
    fun c => by rw [MvPolynomial.algebraMap_eq]; exact hf c
  ext a b
  rw [contract_Sexp_eq_sum]
  simp only [Matrix.map_apply, vMpoly, map_sum, map_mul, hf]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  rw [RingHom.map_mulVec, projMat_map f hf']
  rfl

theorem genE_eq_projMat :
    projMat (Kx m₁ m₂ m₃) *ᵥ (fun w => algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃) (X w)) =
      genE := by
  funext v
  rw [projMat_mulVec]
  rfl

theorem projE'_eq (x : Idx m₁ m₂ m₃ → ℂ) : projMat ℂ *ᵥ (fun w => eval x (X w)) = projE' x := by
  funext v
  rw [projMat_mulVec]
  simp [projE']

/-- **`j = 0` at generic complex points of `E`**, from `j(genE) = 0` (second half of claim (1)) -/
theorem jzero_generically (T : Trio m₁ m₂ m₃)
    (hj : jOf T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0) :
    Generically (σ := Idx m₁ m₂ m₃) (K := ℂ) fun x =>
      JZero (contract (T.Sexp (F := ℂ)) (projE' x)) := by
  set A := vMpoly T * projMat (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
  set B := (projMat (MvPolynomial (Idx m₁ m₂ m₃) ℂ))ᵀ * vMpoly T *
    projMat (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
  set f := algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃)
  have hfC : ∀ c, f (C c) = algebraMap ℂ (Kx m₁ m₂ m₃) c := fun c => by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hf' : ∀ c, f (algebraMap ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) c) =
      algebraMap ℂ (Kx m₁ m₂ m₃) c := fun c => by rw [MvPolynomial.algebraMap_eq]; exact hfC c
  have hK : genRank A ≤ genRank B := by
    have := rank_le_of_jzero (jzero_of_jOf T genE hj)
    unfold genRank
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
      vMpoly_map _ T f hfC, projMat_map f hf', genE_eq_projMat]
    exact this
  refine (generically_rank_eval_eq_genRank B).mono fun x hx => ?_
  have hxC : ∀ c, (eval x) (C c) = algebraMap ℂ ℂ c := fun c => by simp
  have hx' : ∀ c, (eval x) (algebraMap ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) c) = algebraMap ℂ ℂ c :=
    fun c => by simp
  have eA : A.map (eval x) = contract (T.Sexp (F := ℂ)) (projE' x) * projMat ℂ := by
    rw [Matrix.map_mul, vMpoly_map _ T (eval x) hxC, projMat_map (eval x) hx', projE'_eq]
  have eB : B.map (eval x) =
      (projMat ℂ)ᵀ * contract (T.Sexp (F := ℂ)) (projE' x) * projMat ℂ := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, vMpoly_map _ T (eval x) hxC,
      projMat_map (eval x) hx', projE'_eq]
  apply jzero_of_rank
  rw [← eA, ← eB, hx]
  exact (rank_eval_le_genRank A x).trans hK

end Circle.Grid
