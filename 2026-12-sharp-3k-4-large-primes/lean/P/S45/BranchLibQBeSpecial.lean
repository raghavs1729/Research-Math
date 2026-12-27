import P.S45.BranchLibQBase
import P.S45.BranchLibQBdTransfer
import P.S3.GenericJ

/-!
# `b_E` is attained at generic points of `E` by one matrix (B3.3, the `b_E` side)

focalpole.md l.82–91 ("a nonzero minor for `b_E` at `v₀`"). In the coordinates of `E` given by the
non-representative indices (`gE`: columns `e_b − e_{rep(list b)}`), the combination of second forms of
`S|_E` attaining `b_E` over `ℂ(x)` is the matrix `Claim4.gMat`, a polynomial in the entries; clearing
denominators of the directions and coefficients and evaluating gives, for `x` off one hypersurface,
directions in one zero-sum list and coefficients over `ℂ` with a nonzero minor of order `b_E` at
`projE' x` (`exists_bE_minor`).
-/

open Matrix Circle Fuchs Module

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} (hn : Nonempty3 m₁ m₂ m₃)

/-- the non-representative indices -/
abbrev NRi := {a : Idx m₁ m₂ m₃ // ¬ IsRep hn a}

/-- the basis `e_b − e_{rep (list b)}` of `E`, as a matrix over any ring -/
def gE (R : Type*) [CommRing R] : Matrix (Idx m₁ m₂ m₃) (NRi hn) R := fun a b =>
  (if a = b.1 then 1 else 0) - (if a = rep hn (listOf b.1) then 1 else 0)

theorem gE_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : (gE hn R).map f = gE hn S := by
  ext a b; simp only [gE, Matrix.map_apply, map_sub, apply_ite f, map_one, map_zero]

theorem gE_eq_Bm : gE hn ℂ = (Bm hn).submatrix id Subtype.val := by
  ext a b
  simp [gE, Bm, Nmat, Matrix.one_apply, b.2]

section field

variable {K : Type*} [Field K]

theorem gE_mulVec_nr (u : NRi hn → K) (b : NRi hn) : (gE hn K *ᵥ u) b.1 = u b := by
  simp only [mulVec, dotProduct, gE, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  have h2 : ∑ c : NRi hn, (if b.1 = rep hn (listOf c.1) then u c else 0) = 0 :=
    Finset.sum_eq_zero fun c _ => ite_eq_right fun h => b.2 (by unfold IsRep; rw [h, listOf_rep])
  rw [h2, sub_zero]
  have h3 : ∀ c : NRi hn, (if b.1 = c.1 then u c else 0) = if b = c then u c else 0 := fun c => by
    simp only [Subtype.ext_iff]
  simp only [h3, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem gE_mulVec_mem (u : NRi hn → K) : gE hn K *ᵥ u ∈ (zeroSum : Submodule K (Idx m₁ m₂ m₃ → K)) := by
  rw [mem_zeroSum_iff']
  intro l
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), gE hn K a b = 0 := by
    simp only [gE, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
      true_and, listOf_rep]
    exact sub_self _
  rw [this, zero_mul]

/-- a zero-sum vector is determined by its non-representative coordinates -/
theorem gE_mulVec_restrict {y : Idx m₁ m₂ m₃ → K} (hy : y ∈ (zeroSum : Submodule K (Idx m₁ m₂ m₃ → K))) :
    gE hn K *ᵥ (fun b => y b.1) = y := by
  have hd : gE hn K *ᵥ (fun b => y b.1) - y ∈ (zeroSum : Submodule K (Idx m₁ m₂ m₃ → K)) :=
    Submodule.sub_mem _ (gE_mulVec_mem hn _) hy
  set d := gE hn K *ᵥ (fun b => y b.1) - y
  have hnr : ∀ a, ¬ IsRep hn a → d a = 0 := fun a ha => by
    show (gE hn K *ᵥ (fun b => y b.1)) a - y a = 0
    rw [gE_mulVec_nr hn _ ⟨a, ha⟩, sub_self]
  have h0 : d = 0 := by
    funext a
    by_cases ha : IsRep hn a
    · have := (mem_zeroSum_iff' d).1 hd (listOf a)
      rw [Finset.sum_eq_single a] at this
      · exact this
      · intro b hb hba
        refine hnr b fun hb' => hba ?_
        unfold IsRep at ha hb'
        rw [ha, hb', (Finset.mem_filter.1 hb).2]
      · intro h; simp at h
    · exact hnr a ha
  exact sub_eq_zero.1 h0

/-- the coordinates of `E` -/
def eqE : ESp K m₁ m₂ m₃ ≃ₗ[K] (NRi hn → K) where
  toFun y := fun b => (y : Idx m₁ m₂ m₃ → K) b.1
  invFun u := ⟨gE hn K *ᵥ u, gE_mulVec_mem hn u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := Subtype.ext (gE_mulVec_restrict hn y.2)
  right_inv u := funext fun b => gE_mulVec_nr hn u b

/-- a contraction in the coordinates of `E` -/
def ctE (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → K) (v : Idx m₁ m₂ m₃ → K) :
    Matrix (NRi hn) (NRi hn) K := (gE hn K)ᵀ * contract τ v * gE hn K

variable [CharZero K] [Algebra ℝ K] (T : Trio m₁ m₂ m₃)

/-- the family of `b_E` in coordinates -/
def famNR : ESp K m₁ m₂ m₃ →ₗ[K] (NRi hn → K) →ₗ[K] (NRi hn → K) →ₗ[K] K where
  toFun v := Claim4.tr (eqE hn) (T.famE v)
  map_add' v w := by rw [map_add]; rfl
  map_smul' c v := by rw [map_smul]; rfl

theorem famNR_eq (v : ESp K m₁ m₂ m₃) :
    famNR hn T v = Matrix.toLinearMap₂' K (ctE hn (T.Sexp (F := K)) (v : Idx m₁ m₂ m₃ → K)) := by
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  rw [Matrix.toLinearMap₂'_apply', ctE, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  show tri (T.Sexp (F := K)) (v : Idx m₁ m₂ m₃ → K) (gE hn K *ᵥ a) (gE hn K *ᵥ b) = _
  rw [tri_apply]

theorem famNR_alt (v : ESp K m₁ m₂ m₃) (u : NRi hn → K) : famNR hn T v u u = 0 :=
  T.famE_alt v _

theorem finrank_famNR (v : ESp K m₁ m₂ m₃) : finrank K (LinearMap.range (famNR hn T v)) =
    finrank K (LinearMap.range (T.famE v)) := by
  have hs : Function.Surjective (eqE (K := K) hn).symm.toLinearMap := (eqE (K := K) hn).symm.surjective
  have h := Claim4.finrank_range_compl₁₂_of_surjective (V := ESp K m₁ m₂ m₃) (W := NRi hn → K)
    (eqE (K := K) hn).symm.toLinearMap hs (T.famE v)
  exact h

theorem ctE_transpose (v : Idx m₁ m₂ m₃ → K) :
    (ctE hn (T.Sexp (F := K)) v)ᵀ = -ctE hn (T.Sexp (F := K)) v := by
  have h : (contract (T.Sexp (F := K)) v)ᵀ = -contract (T.Sexp (F := K)) v := contr_altE_transpose _ _
  rw [ctE, transpose_mul, transpose_mul, transpose_transpose, h]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

theorem rank_ctE_le (v : Idx m₁ m₂ m₃ → K) :
    (ctE hn (T.Sexp (F := K)) v).rank ≤ restrictRank (contract (T.Sexp (F := K)) v) zeroSum := by
  have hP : projZ K * gE hn K = gE hn K := by
    ext a b
    have := congrFun (projZ_mulVec_of_mem _ (gE_mulVec_mem hn (Pi.single b (1 : K)))) a
    rwa [mulVec_mulVec, mulVec_single_one, mulVec_single_one] at this
  have e : ctE hn (T.Sexp (F := K)) v =
      (gE hn K)ᵀ * ((projZ K)ᵀ * contract (T.Sexp (F := K)) v * projZ K) * gE hn K := by
    conv_lhs => rw [ctE, ← hP, transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [restrictRank_zeroSum_eq_rank, e]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end field

/-! ### polynomial models -/

variable (T : Trio m₁ m₂ m₃)

/-- polynomial version of `ctE` for `S` -/
def ctP (v : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    Matrix (NRi hn) (NRi hn) (MvPolynomial (Idx m₁ m₂ m₃) ℂ) :=
  (gE hn _)ᵀ * contr (fun a b c => MvPolynomial.C (T.Sexp (F := ℂ) a b c)) v * gE hn _

theorem ctP_eval (x : Idx m₁ m₂ m₃ → ℂ) (v : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    (ctP hn T v).map (MvPolynomial.eval x) =
      ctE hn (T.Sexp (F := ℂ)) (fun a => MvPolynomial.eval x (v a)) := by
  rw [ctP, Matrix.map_mul, Matrix.map_mul, contr_map, Matrix.transpose_map, gE_map, ctE, ← contr_eq]
  simp only [MvPolynomial.eval_C]

theorem ctP_frac (v : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    (ctP hn T v).map (algebraMap _ (KE m₁ m₂ m₃)) =
      ctE hn (T.Sexp (F := KE m₁ m₂ m₃)) (fun a => algebraMap _ (KE m₁ m₂ m₃) (v a)) := by
  rw [ctP, Matrix.map_mul, Matrix.map_mul, contr_map, Matrix.transpose_map, gE_map, ctE, ← contr_eq]
  congr 3
  funext a b c
  rw [← T.Sexp_map (K := KE m₁ m₂ m₃)]
  exact (IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (KE m₁ m₂ m₃) _).symm

/-- polynomial generic point of `E` -/
def ePt : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun u =>
  ∑ w, MvPolynomial.C (projZ ℂ u w) * MvPolynomial.X w

theorem ePt_eval (x : Idx m₁ m₂ m₃ → ℂ) :
    (fun a => MvPolynomial.eval x (ePt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) a)) = projE' x := by
  rw [projE'_eq_projZ]
  funext a
  simp [ePt, mulVec, dotProduct]

theorem ePt_frac : (fun a => algebraMap _ (KE m₁ m₂ m₃) (ePt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) a)) =
    genE4 := by
  have h : (genE4 : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) = projZ (KE m₁ m₂ m₃) *ᵥ genPt := by
    funext a; rw [projZ_mulVec_apply, genE4, div_eq_inv_mul]; rfl
  rw [h]
  funext a
  simp only [ePt, map_sum, map_mul, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ)]
  simp only [projZ, map_sub, apply_ite (algebraMap ℂ (KE m₁ m₂ m₃)), map_one, map_zero, map_inv₀,
    map_natCast]

/-- the inclusion of `J` in the non-representatives -/
def jNR {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) : J → NRi hn := fun a => ⟨a.1, hJ a.1 a.2⟩

theorem gMat_scale {K n k m : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype m] (d : K) (M : Matrix n n K) (r c : k → n) (coef : m → K) (Φ Ψ : m → Matrix n n K) :
    Claim4.gMat M r c (fun a => d * coef a) (fun a => d • Φ a) (fun a => d • Ψ a) =
      (d * d * d) • Claim4.gMat M r c coef Φ Ψ := by
  simp only [Claim4.gMat, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have : ∑ x, (d * coef x * (d * d)) • (Φ x * Claim4.blkA M r c * (Ψ x)ᵀ) =
      (d * d * d) • ∑ a, coef a • (Φ a * Claim4.blkA M r c * (Ψ a)ᵀ) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_smul]; congr 1; ring
  rw [this, Matrix.mul_smul, Matrix.smul_mul, smul_neg]

theorem ctE_smul {K : Type*} [Field K] (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → K) (d : K)
    (v : Idx m₁ m₂ m₃ → K) : ctE hn τ (fun a => d * v a) = d • ctE hn τ v := by
  have h : contract τ (fun a => d * v a) = d • contract τ v := contr_smul_right d τ v
  rw [ctE, ctE, h, Matrix.mul_smul, Matrix.smul_mul]

/-- **`b_E` over `ℂ(x)` is attained by `gMat` in the coordinates of `E`** -/
theorem exists_bE_generic {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (hcard : J.card = twoK T)
    (hδ : ((ctE hn (T.Sexp (F := KE m₁ m₂ m₃)) genE4).submatrix (jNR hn hJ) (jNR hn hJ)).det ≠ 0) :
    ∃ (N : ℕ) (l : Fin N → Fin 3) (p q : Fin N → ESp (KE m₁ m₂ m₃) m₁ m₂ m₃) (coef : Fin N → KE m₁ m₂ m₃),
      (∀ a, (p a : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) ∈ onList (l a) ∧
        (q a : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) ∈ onList (l a)) ∧
      (Claim4.gMat (ctE hn (T.Sexp (F := KE m₁ m₂ m₃)) genE4) (jNR hn hJ) (jNR hn hJ) coef
        (fun a => ctE hn (T.Sexp (F := KE m₁ m₂ m₃)) (p a : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃))
        (fun a => ctE hn (T.Sexp (F := KE m₁ m₂ m₃)) (q a : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃))).rank = bEs T := by
  set K := KE m₁ m₂ m₃
  have hmax : Claim4.IsMaxPoint (famNR (K := K) hn T) xE := by
    intro ξ
    rw [finrank_famNR, finrank_famNR]; exact T.isMax_famE ξ
  have hrk : (ctE hn (T.Sexp (F := K)) genE4).rank = Fintype.card J := by
    refine le_antisymm ((rank_ctE_le hn T _).trans (by rw [Fintype.card_coe, hcard]; exact le_rfl)) ?_
    have := rank_submatrix_le (ctE hn (T.Sexp (F := K)) genE4) (jNR hn hJ) (jNR hn hJ)
    rwa [rank_of_det_ne_zero hδ] at this
  set Lm : ESp K m₁ m₂ m₃ → Matrix (NRi hn) (NRi hn) K :=
    fun v => ctE hn (T.Sexp (F := K)) (v : Idx m₁ m₂ m₃ → K) with hLm
  have hx : Lm xE = ctE hn (T.Sexp (F := K)) genE4 := rfl
  have hδ' : ((Lm xE).submatrix (jNR hn hJ) (jNR hn hJ)).det ≠ 0 := hδ
  have hrk' : (Lm xE).rank = Fintype.card J := hrk
  have halt' : (Lm xE)ᵀ = -Lm xE := ctE_transpose hn T _
  have hex := Claim4.exists_rank_gMat_eq_bMax (K := K) (n := NRi hn) (k := J)
    (X := ESp K m₁ m₂ m₃) (famNR (K := K) hn T) Lm (famNR_eq hn T) (ξ₀ := xE) (famNR_alt hn T) hmax pairsE
    (jNR hn hJ) (jNR hn hJ) hδ' hrk' halt'
  obtain ⟨N, p, q, coef, hpq, hG⟩ := hex
  choose l hl using hpq
  refine ⟨N, l, p, q, coef, fun a => hl a, hG.trans ?_⟩
  rw [← T.bEGen_eq_bEs]
  show _ = Claim4.bMax (T.famE (F := K)) xE pairsE
  have hE := Claim4.GG_equiv (K := K) (eqE (K := K) hn) (T.famE (F := K) xE)
    ((fun p => (T.famE (F := K) p.1, T.famE (F := K) p.2)) '' pairsE)
  rw [Claim4.bMax_eq_GG, Claim4.bMax_eq_GG, ← hE]
  refine Claim4.GG_congr rfl ?_
  rw [Set.image_image]
  rfl

/-- **specialization**: off one hypersurface, a combination of second forms of `S|_E` at `projE' x`, with
directions in one zero-sum list each, has a nonzero minor of order `b_E` -/
theorem exists_bE_minor {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (hcard : J.card = twoK T)
    {c₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hc₁ : c₁ ≠ 0)
    (hc₁A : ∀ x, MvPolynomial.eval x c₁ ≠ 0 → (blkA J (Nm T hn 0 (projE' x) 0)).det ≠ 0) :
    ∃ f : MvPolynomial (Idx m₁ m₂ m₃) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      ∃ (N : ℕ) (l : Fin N → Fin 3) (p q : Fin N → Idx m₁ m₂ m₃ → ℂ) (coef : Fin N → ℂ)
        (r c : Fin (bEs T) → NRi hn),
        (∀ a, p a ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧ p a ∈ onList (l a)) ∧
        (∀ a, q a ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧ q a ∈ onList (l a)) ∧
        ((Claim4.gMat (ctE hn (T.Sexp (F := ℂ)) (projE' x)) (jNR hn hJ) (jNR hn hJ) coef
          (fun a => ctE hn (T.Sexp (F := ℂ)) (p a))
          (fun a => ctE hn (T.Sexp (F := ℂ)) (q a))).submatrix r c).det ≠ 0 := by
  classical
  set R := MvPolynomial (Idx m₁ m₂ m₃) ℂ
  set K := KE m₁ m₂ m₃
  set α := algebraMap R K
  have hα : Function.Injective α := IsFractionRing.injective R K
  -- the block over `K`
  have hblkℂ : ∀ v, (ctE hn (T.Sexp (F := ℂ)) v).submatrix (jNR hn hJ) (jNR hn hJ) =
      blkA J (Nm T hn 0 v 0) := by
    intro v; rw [Nm_zero, ctE, gE_eq_Bm]
    ext a b; simp [blkA, jNR, Matrix.mul_apply, transpose_apply]
  have hδ : ((ctE hn (T.Sexp (F := K)) genE4).submatrix (jNR hn hJ) (jNR hn hJ)).det ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_eval_ne_zero hc₁
    have h1 := hc₁A x hx
    rw [← hblkℂ, ← ePt_eval, ← ctP_eval] at h1
    have h2 : ((ctP hn T ePt).submatrix (jNR hn hJ) (jNR hn hJ)).det ≠ 0 := by
      intro h0; apply h1
      rw [show ((ctP hn T ePt).map (MvPolynomial.eval x)).submatrix (jNR hn hJ) (jNR hn hJ) =
        ((ctP hn T ePt).submatrix (jNR hn hJ) (jNR hn hJ)).map (MvPolynomial.eval x) from rfl,
        det_map_ringHom, h0, map_zero]
    rw [← ePt_frac, ← ctP_frac, show ((ctP hn T ePt).map (algebraMap R K)).submatrix (jNR hn hJ) (jNR hn hJ) =
        ((ctP hn T ePt).submatrix (jNR hn hJ) (jNR hn hJ)).map (algebraMap R K) from rfl, det_map_ringHom]
    exact (map_ne_zero_iff _ hα).2 h2
  obtain ⟨N, l, p, q, coef, hpq, hrank⟩ := exists_bE_generic hn T hJ hcard hδ
  set GK := Claim4.gMat (ctE hn (T.Sexp (F := K)) genE4) (jNR hn hJ) (jNR hn hJ) coef
        (fun a => ctE hn (T.Sexp (F := K)) (p a : Idx m₁ m₂ m₃ → K))
        (fun a => ctE hn (T.Sexp (F := K)) (q a : Idx m₁ m₂ m₃ → K))
  obtain ⟨r, c, hrc⟩ := exists_det_submatrix_ne_zero GK (bEs T) hrank.ge
  -- clear denominators
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (Sum.elim (fun z : Fin N × Bool × Idx m₁ m₂ m₃ =>
      if z.2.1 then (q z.1 : Idx m₁ m₂ m₃ → K) z.2.2 else (p z.1 : Idx m₁ m₂ m₃ → K) z.2.2) coef)
  choose w hw using hd
  have hd0 : α d ≠ 0 := (map_ne_zero_iff _ hα).2 (nonZeroDivisors.ne_zero d.2)
  set pR : Fin N → Idx m₁ m₂ m₃ → R := fun a u => w (Sum.inl (a, false, u))
  set qR : Fin N → Idx m₁ m₂ m₃ → R := fun a u => w (Sum.inl (a, true, u))
  set cR : Fin N → R := fun a => w (Sum.inr a)
  have hpR : ∀ a u, α (pR a u) = α d * (p a : Idx m₁ m₂ m₃ → K) u := fun a u => by
    have := hw (Sum.inl (a, false, u)); simpa [Submonoid.smul_def, Algebra.smul_def] using this
  have hqR : ∀ a u, α (qR a u) = α d * (q a : Idx m₁ m₂ m₃ → K) u := fun a u => by
    have := hw (Sum.inl (a, true, u)); simpa [Submonoid.smul_def, Algebra.smul_def] using this
  have hcR : ∀ a, α (cR a) = α d * coef a := fun a => by
    have := hw (Sum.inr a); simpa [Submonoid.smul_def, Algebra.smul_def] using this
  set GR := Claim4.gMat (ctP hn T ePt) (jNR hn hJ) (jNR hn hJ) cR (fun a => ctP hn T (pR a))
    (fun a => ctP hn T (qR a))
  have hGR : GR.map α = (α d * α d * α d) • GK := by
    have e1 : α ∘ cR = fun a => α d * coef a := funext hcR
    have e2 : ∀ (s : Fin N → Idx m₁ m₂ m₃ → R) (y : Fin N → ESp K m₁ m₂ m₃),
        (∀ a u, α (s a u) = α d * (y a : Idx m₁ m₂ m₃ → K) u) → (fun a => (ctP hn T (s a)).map α) =
        fun a => α d • ctE hn (T.Sexp (F := K)) (y a : Idx m₁ m₂ m₃ → K) := fun s y h => funext fun a => by
      rw [ctP_frac, ← ctE_smul, show (fun u => α (s a u)) = _ from funext (h a)]
    have e3 : (ctP hn T ePt).map α = ctE hn (T.Sexp (F := K)) genE4 := by rw [ctP_frac, ePt_frac]
    rw [Claim4.gMat_map, ← gMat_scale, e1, e2 pR p hpR, e2 qR q hqR, e3]
  have hf : (GR.submatrix r c).det ≠ 0 := by
    intro h0
    have h1 : ((GR.map α).submatrix r c).det = 0 := by
      rw [show (GR.map α).submatrix r c = (GR.submatrix r c).map α from rfl, det_map_ringHom, h0, map_zero]
    rw [hGR, show ((α d * α d * α d) • GK).submatrix r c = (α d * α d * α d) • GK.submatrix r c from rfl,
      det_smul] at h1
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hd0 hd0) hd0)) hrc h1
  -- properties of the directions pass to `R`, then to `ℂ`
  have hzs : ∀ (s : Idx m₁ m₂ m₃ → R) (y : ESp K m₁ m₂ m₃), (∀ u, α (s u) = α d * (y : Idx m₁ m₂ m₃ → K) u) →
      ∀ x, (fun u => MvPolynomial.eval x (s u)) ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
    intro s y hs x
    rw [mem_zeroSum_iff']
    intro k
    have h1 := (mem_zeroSum_iff' (y : Idx m₁ m₂ m₃ → K)).1 y.2 k
    have h2 : ∑ u ∈ Finset.univ.filter (fun u : Idx m₁ m₂ m₃ => listOf u = k), s u = 0 := by
      apply hα
      rw [map_sum, map_zero]
      simp only [hs, ← Finset.mul_sum, h1, mul_zero]
    rw [← map_sum, h2, map_zero]
  have hol : ∀ (s : Idx m₁ m₂ m₃ → R) (y : ESp K m₁ m₂ m₃) (k : Fin 3), (y : Idx m₁ m₂ m₃ → K) ∈ onList k →
      (∀ u, α (s u) = α d * (y : Idx m₁ m₂ m₃ → K) u) →
      ∀ x, (fun u => MvPolynomial.eval x (s u)) ∈ (onList k : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
    intro s y k hy hs x u hu
    have : s u = 0 := by apply hα; rw [hs, hy u hu, mul_zero, map_zero]
    simp only [this, map_zero]
  refine ⟨(GR.submatrix r c).det, hf, fun x hx => ⟨N, l, fun a u => MvPolynomial.eval x (pR a u),
    fun a u => MvPolynomial.eval x (qR a u), fun a => MvPolynomial.eval x (cR a), r, c,
    fun a => ⟨hzs _ (p a) (hpR a) x, hol _ (p a) _ (hpq a).1 (hpR a) x⟩,
    fun a => ⟨hzs _ (q a) (hqR a) x, hol _ (q a) _ (hpq a).2 (hqR a) x⟩, ?_⟩⟩
  have hev : GR.map (MvPolynomial.eval x) = Claim4.gMat (ctE hn (T.Sexp (F := ℂ)) (projE' x)) (jNR hn hJ)
      (jNR hn hJ) (fun a => MvPolynomial.eval x (cR a))
      (fun a => ctE hn (T.Sexp (F := ℂ)) (fun u => MvPolynomial.eval x (pR a u)))
      (fun a => ctE hn (T.Sexp (F := ℂ)) (fun u => MvPolynomial.eval x (qR a u))) := by
    rw [Claim4.gMat_map]
    simp only [ctP_eval, ePt_eval]
    rfl
  rw [← hev, show (GR.map (MvPolynomial.eval x)).submatrix r c = (GR.submatrix r c).map (MvPolynomial.eval x)
    from rfl, det_map_ringHom]
  exact hx

end S3Q
