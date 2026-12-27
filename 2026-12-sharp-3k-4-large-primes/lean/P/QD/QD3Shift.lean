import P.QD.QD3Comp

/-!
# QD/QD3Shift — `σ(p)` explicitly (stage 2 of `QuarterTranslatesForm`)

With the rows `R_k` of one list and the companion relation `R_m = Σ_{k<m} μ_k R_k` (`row_relation`), the coordinates
`p` of `x = Σ_k R_k p_k` transform under `T ↦ ζT` (rows shift `R_k ↦ R_{k+1}`) as
`σ(p)_k = p_{k+1} − (μ_{k+1}/μ_0) p_0` (`k + 1 < m`), `σ(p)_{m−1} = p_0/μ_0` (`shift_solve`), so `σ(p) = δ⁻¹ A p` with
`δ`, `A` polynomial in `T` of degree `≤ 1` per list.
-/

noncomputable section

namespace Circle.QD3

/-- **solving the shifted system** -/
theorem shift_solve {K : Type*} [Field K] {n : ℕ} (R μ : ℕ → K)
    (hrel : R (n + 1) = ∑ k ∈ Finset.range (n + 1), μ k * R k) (hμ0 : μ 0 ≠ 0) (p : Fin (n + 1) → K) :
    ∑ k : Fin (n + 1), R (k + 1) *
        (if h : k.val + 1 < n + 1 then p ⟨k + 1, h⟩ - μ (k + 1) / μ 0 * p 0 else p 0 / μ 0) =
      ∑ k : Fin (n + 1), R k * p k := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.coe_castSucc, Fin.val_last, Fin.val_succ, Fin.val_zero, lt_self_iff_false, dite_false]
  have h1 : ∀ i : Fin n, (i : ℕ) + 1 < n + 1 := fun i => by omega
  simp only [h1, dite_true]
  have hsum : ∑ i : Fin n, R (i + 1) * (p ⟨i + 1, h1 i⟩ - μ (i + 1) / μ 0 * p 0) =
      ∑ i : Fin n, R (i + 1) * p i.succ - p 0 / μ 0 * ∑ i : Fin n, μ (i + 1) * R (i + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (⟨i + 1, h1 i⟩ : Fin (n + 1)) = i.succ := Fin.ext (by simp)
    rw [this]; field_simp
  rw [hsum, hrel, Finset.sum_range_succ', Fin.sum_univ_eq_sum_range (fun k => μ (k + 1) * R (k + 1)) n]
  field_simp
  ring

end Circle.QD3

namespace Circle.QD3

open QC QD QD2 MvPolynomial
open scoped Matrix

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "Kf" => Kzx m₁ m₂ m₃

theorem aeval_varT_ne_zero' {π : Polynomial ℂ} (hπ : π ≠ 0) : Polynomial.aeval (Trio.varT : Kf) π ≠ 0 :=
  aeval_varT_ne_zero hπ

theorem det_gmat_ne_zero (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hgrid : ∀ l, ListGrid QM Q l) :
    (QM.T.Gmat Q (fun _ => true)).transpose.det ≠ 0 := by
  obtain ⟨K, P, hP0, -, hP⟩ := exists_detPoly QM Q hgrid
  intro h0
  rw [h0, mul_zero] at hP
  exact aeval_varT_ne_zero hP0 hP.symm

/-- `Gᵗ p = x` -/
theorem gmat_pOfX (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hgrid : ∀ l, ListGrid QM Q l)
    (a : Idx m₁ m₂ m₃) :
    ∑ a', QM.T.Gmat Q (fun _ => true) a' a * QM.T.pOfX Q (fun _ => true) a' = (Trio.varX a : Kf) := by
  have hdet := det_gmat_ne_zero QM Q hgrid
  have h : (QM.T.Gmat Q (fun _ => true)).transpose *ᵥ QM.T.pOfX Q (fun _ => true) = Trio.varX := by
    rw [Trio.pOfX, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  have := congrFun h a
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using this

theorem sigmaK_varX {ζ : ℂ} (hζ : ζ ≠ 0) (a : Idx m₁ m₂ m₃) : sigmaK ζ hζ (Trio.varX a : Kf) = Trio.varX a := by
  rw [Trio.varX, genPt, sigmaK_algebraMap]
  simp [rotA]

/-- **uniqueness**: a solution of `σ(G)ᵗ w = x` is `σ(p)` -/
theorem sigma_pOfX_unique (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hgrid : ∀ l, ListGrid QM Q l)
    {ζ : ℂ} (hζ : ζ ≠ 0) (w : Idx m₁ m₂ m₃ → Kf)
    (hw : ∀ a, ∑ a', sigmaK ζ hζ (QM.T.Gmat Q (fun _ => true) a' a) * w a' = Trio.varX a) :
    w = fun a => sigmaK ζ hζ (QM.T.pOfX Q (fun _ => true) a) := by
  set G := QM.T.Gmat Q (fun _ => true)
  set Gσ := (G.map (sigmaK ζ hζ)).transpose
  have hdet : Gσ.det ≠ 0 := by
    have : Gσ.det = sigmaK ζ hζ G.transpose.det := by
      rw [RingHom.map_det]; rfl
    rw [this]
    exact (map_ne_zero_iff _ (sigmaK ζ hζ).injective).2 (det_gmat_ne_zero QM Q hgrid)
  have h1 : Gσ *ᵥ w = Trio.varX := funext fun a => by
    simpa [Gσ, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hw a
  have h2 : Gσ *ᵥ (fun a => sigmaK ζ hζ (QM.T.pOfX Q (fun _ => true) a)) = Trio.varX := funext fun a => by
    have := RingHom.map_mulVec (sigmaK ζ hζ) G.transpose (QM.T.pOfX Q (fun _ => true)) a
    rw [show (G.transpose *ᵥ QM.T.pOfX Q (fun _ => true)) a = Trio.varX a by
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using gmat_pOfX QM Q hgrid a,
      sigmaK_varX] at this
    rw [this]; rfl
  have hu : IsUnit Gσ.det := isUnit_iff_ne_zero.2 hdet
  calc w = Gσ⁻¹ *ᵥ (Gσ *ᵥ w) := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    _ = _ := by rw [h1, ← h2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

theorem nodalP_monic {l : Fin 3} (q : ℂ) (v : ListIdx m₁ m₂ m₃ l → ℤ) : (nodalP q v).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _

theorem natDegree_nodalP {l : Fin 3} (q : ℂ) (v : ListIdx m₁ m₂ m₃ l → ℤ) {m : ℕ}
    (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) : (nodalP q v).natDegree = m := by
  rw [nodalP, Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _]
  simp [Fintype.card_congr e]

theorem nodalP_coeff_zero_ne {l : Fin 3} {q : ℂ} (hq : q ≠ 0) (v : ListIdx m₁ m₂ m₃ l → ℤ) :
    (nodalP q v).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, nodalP, Polynomial.eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun a _ => by simp [zpow_ne_zero _ hq]

/-- the sum of a list-supported family over `Idx` as a sum over the positions -/
theorem sum_idx_list {l : Fin 3} {m : ℕ} (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (f : Idx m₁ m₂ m₃ → Kf)
    (hf : ∀ a', listOf a' ≠ l → f a' = 0) : ∑ a', f a' = ∑ k : Fin m, f (e.symm k).1 := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a' => listOf a' = l))
    (fun a' _ ha => hf a' (by simpa using ha))]
  rw [Finset.sum_subtype (Finset.univ.filter fun a' => listOf a' = l) (p := fun a' => listOf a' = l)
    (fun a' => by simp) f]
  exact (Fintype.sum_equiv e _ _ (fun a' => by simp)).trans rfl

/-- **the candidate for `σ(p)` on one list** -/
theorem list_cand (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hgrid : ∀ l, ListGrid QM Q l) (l : Fin 3)
    {m : ℕ} (hm : 0 < m) (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (B E : ListIdx m₁ m₂ m₃ l → ℤ) (hBE : ∀ a, B a ≤ E a)
    (hord : ∀ a a', e a < e a' → E a < B a') (hwrap : ∀ a a', E a' < B a + Q)
    (hdig : ∀ a : ListIdx m₁ m₂ m₃ l, QM.T.digitsOfArc Q (fun _ => true) a.1 = Finset.Icc (B a) (E a))
    (hU : QM.T.digitsOfList Q (fun _ => true) l = digU B E)
    (hj : ∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ)) (a : ListIdx m₁ m₂ m₃ l) :
    let q := zeta Q
    let c : Kf := algebraMap ℂ Kf (q ^ ((m : ℤ) + 1 - (digU B E).card)) * Trio.varT
    let μ : ℕ → Kf := fun k => (c * algebraMap ℂ Kf ((nodalP q E).coeff k) -
      algebraMap ℂ Kf ((nodalP q B).coeff k)) / (1 - c)
    let P : Fin m → Kf := fun k => QM.T.pOfX Q (fun _ => true) (e.symm k).1
    ∑ k : Fin m, rowK B E q (k + 1) a *
        (if h : k.val + 1 < m then P ⟨k + 1, h⟩ - μ (k + 1) / μ 0 * P ⟨0, hm⟩ else P ⟨0, hm⟩ / μ 0) =
      Trio.varX a.1 := by
  intro q c μ P
  have hq := isPrimitiveRoot_zeta Q
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  -- `1 − c ≠ 0` and `μ 0 ≠ 0`
  have h1c : (1 : Kf) - c ≠ 0 := by
    have : (1 : Kf) - c = Polynomial.aeval (Trio.varT : Kf)
        (1 - Polynomial.C (q ^ ((m : ℤ) + 1 - (digU B E).card)) * Polynomial.X) := by
      simp [c, Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Algebra.smul_def]
    rw [this]
    refine aeval_varT_ne_zero fun h0 => ?_
    have := congrArg (fun p : Polynomial ℂ => p.coeff 0) h0
    simp at this
  have hμ0 : μ 0 ≠ 0 := by
    refine div_ne_zero ?_ h1c
    have : c * algebraMap ℂ Kf ((nodalP q E).coeff 0) - algebraMap ℂ Kf ((nodalP q B).coeff 0) =
        Polynomial.aeval (Trio.varT : Kf)
          (Polynomial.C (q ^ ((m : ℤ) + 1 - (digU B E).card) * (nodalP q E).coeff 0) * Polynomial.X -
            Polynomial.C ((nodalP q B).coeff 0)) := by
      simp [c, map_mul]; ring
    rw [this]
    refine aeval_varT_ne_zero fun h0 => ?_
    have := congrArg (fun p : Polynomial ℂ => p.coeff 0) h0
    simp at this
    exact nodalP_coeff_zero_ne hq0 B this
  -- the companion relation `R_m = Σ_{k<m} μ_k R_k`
  set R : ℕ → Kf := fun k => rowK B E q k a with hR
  have hrel0 := row_relation e hq hQ B E hBE hord hwrap a
  have hbm : (nodalP q B).coeff m = 1 := by
    rw [← natDegree_nodalP q B e]; exact nodalP_monic q B
  have hem : (nodalP q E).coeff m = 1 := by
    rw [← natDegree_nodalP q E e]; exact nodalP_monic q E
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hbm, hem, map_one, one_mul] at hrel0
  have hrel : R m = ∑ k ∈ Finset.range m, μ k * R k := by
    simp only [μ, div_mul_eq_mul_div, ← Finset.sum_div, eq_div_iff h1c, sub_mul, Finset.sum_sub_distrib]
    simp only [R]
    have e1 : ∑ k ∈ Finset.range m, c * algebraMap ℂ Kf ((nodalP q E).coeff k) * rowK B E q k a =
        c * ∑ k ∈ Finset.range m, algebraMap ℂ Kf ((nodalP q E).coeff k) * rowK B E q k a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1]
    linear_combination hrel0
  -- `Σ_k R_k P_k = x_a`
  have hx : ∑ k : Fin m, R k * P k = Trio.varX a.1 := by
    rw [← gmat_pOfX QM Q hgrid a.1, sum_idx_list e]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [R, P]
      rw [gmat_eq_row QM Q l e B E hdig hU (e.symm k) a, hj, Equiv.apply_symm_apply]
    · intro a' ha'
      simp only [Trio.Gmat]
      rw [if_neg (fun h => ha' (h.trans a.2)), zero_mul]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [← hx]
  have h0 : (⟨0, hm⟩ : Fin n.succ) = 0 := rfl
  rw [h0]
  exact shift_solve R μ hrel hμ0 P

/-- `w_i = δ_i(T)⁻¹ Σ_j A_ij(T) v_j` with `δ_i ≠ 0`, `δ_i`, `A_ij` polynomial of degree `≤ D` -/
def PolyLinRep (D : ℕ) (w v : Idx m₁ m₂ m₃ → Kf) : Prop :=
  ∀ i, ∃ (δ : Polynomial ℂ) (A : Idx m₁ m₂ m₃ → Polynomial ℂ), δ ≠ 0 ∧ δ.natDegree ≤ D ∧
    (∀ j, (A j).natDegree ≤ D) ∧
    w i = (Polynomial.aeval (Trio.varT : Kf) δ)⁻¹ * ∑ j, Polynomial.aeval (Trio.varT : Kf) (A j) * v j

theorem exists_arc_list (QM : QuarterModel m₁ m₂ m₃) (l : Fin 3) : ∃ a : Idx m₁ m₂ m₃, listOf a = l := by
  obtain ⟨h1, h2, h3⟩ := QM.counts
  fin_cases l
  · exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
  · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), rfl⟩
  · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩

theorem zeta_ne_zero' (Q : ℕ) : zeta Q ≠ 0 := by simpa using zeta_pow_ne_zero Q 1

/-- **`σ(p) = δ⁻¹ A p`** with `δ`, `A` of degree `≤ 1` (`T ↦ ζT`) -/
theorem sigma_pOfX_rep (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hgrid : ∀ l, ListGrid QM Q l) :
    PolyLinRep 1 (fun a => sigmaK (zeta Q) (zeta_ne_zero' Q) (QM.T.pOfX Q (fun _ => true) a))
      (QM.T.pOfX Q (fun _ => true)) := by
  classical
  have hgrid' := hgrid
  choose m e B E hBE hord hwrap hdig hU hj hR using hgrid'
  have hm : ∀ l, 0 < m l := fun l => by
    obtain ⟨a, ha⟩ := exists_arc_list QM l
    exact Fin.pos (e l ⟨a, ha⟩)
  set q := zeta Q with hqdef
  have hq0 : q ≠ 0 := zeta_ne_zero' Q
  set κ : Fin 3 → ℂ := fun l => q ^ ((m l : ℤ) + 1 - (digU (B l) (E l)).card)
  set c : Fin 3 → Kf := fun l => algebraMap ℂ Kf (κ l) * Trio.varT
  set μ : Fin 3 → ℕ → Kf := fun l k => (c l * algebraMap ℂ Kf ((nodalP q (E l)).coeff k) -
    algebraMap ℂ Kf ((nodalP q (B l)).coeff k)) / (1 - c l)
  set P : ∀ l, Fin (m l) → Kf := fun l k => QM.T.pOfX Q (fun _ => true) (e l |>.symm k).1
  set cand : ∀ l, Fin (m l) → Kf := fun l k =>
    if h : k.val + 1 < m l then P l ⟨k + 1, h⟩ - μ l (k + 1) / μ l 0 * P l ⟨0, hm l⟩ else P l ⟨0, hm l⟩ / μ l 0
  set W : Idx m₁ m₂ m₃ → Kf := fun a' => cand (listOf a') (e (listOf a') ⟨a', rfl⟩)
  have hW : ∀ a' l (h : listOf a' = l), W a' = cand l (e l ⟨a', h⟩) := by
    intro a' l h; subst h; rfl
  -- `W` solves the shifted system, hence is `σ(p)`
  have hsol : W = fun a => sigmaK q hq0 (QM.T.pOfX Q (fun _ => true) a) := by
    refine sigma_pOfX_unique QM Q hgrid hq0 W fun a => ?_
    set l := listOf a
    rw [sum_idx_list (e l)]
    · have key := list_cand QM Q hgrid l (hm l) (e l) (B l) (E l) (hBE l) (hord l) (hwrap l) (hdig l) (hU l) (hj l)
        ⟨a, rfl⟩
      rw [← key]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [gmat_eq_row QM Q l (e l) (B l) (E l) (hdig l) (hU l) ((e l).symm k) ⟨a, rfl⟩, sigma_rowK,
        hj l, Equiv.apply_symm_apply, hW _ l ((e l).symm k).2]
      simp only [Subtype.coe_eta, Equiv.apply_symm_apply, cand]
      rfl
    · intro a' ha'
      simp only [Trio.Gmat]
      rw [if_neg (fun h => ha' h), map_zero, zero_mul]
  intro i
  set l := listOf i with hl
  set k := e l ⟨i, hl.symm⟩
  have hwi : sigmaK q hq0 (QM.T.pOfX Q (fun _ => true) i) = cand l k := by
    rw [← congrFun hsol i, hW i l hl.symm]
  -- the polynomial data
  set b : ℕ → ℂ := fun k => (nodalP q (B l)).coeff k
  set ee : ℕ → ℂ := fun k => (nodalP q (E l)).coeff k
  set δ : Polynomial ℂ := Polynomial.C (κ l * ee 0) * Polynomial.X - Polynomial.C (b 0)
  have hb0 : b 0 ≠ 0 := nodalP_coeff_zero_ne hq0 (B l)
  have hδ0 : δ ≠ 0 := fun h0 => hb0 (by
    have := congrArg (fun p : Polynomial ℂ => p.coeff 0) h0; simpa [δ] using this)
  have hδdeg : δ.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have haδ : Polynomial.aeval (Trio.varT : Kf) δ = c l * algebraMap ℂ Kf (ee 0) - algebraMap ℂ Kf (b 0) := by
    simp [δ, c, map_mul]; ring
  have h1c : (1 : Kf) - c l ≠ 0 := by
    have : (1 : Kf) - c l = Polynomial.aeval (Trio.varT : Kf) (1 - Polynomial.C (κ l) * Polynomial.X) := by
      simp [c]
    rw [this]
    refine aeval_varT_ne_zero fun h0 => ?_
    have := congrArg (fun p : Polynomial ℂ => p.coeff 0) h0
    simp at this
  have hnum0 : c l * algebraMap ℂ Kf (ee 0) - algebraMap ℂ Kf (b 0) ≠ 0 := by
    rw [← haδ]; exact aeval_varT_ne_zero hδ0
  have hμ0 : μ l 0 = (c l * algebraMap ℂ Kf (ee 0) - algebraMap ℂ Kf (b 0)) / (1 - c l) := rfl
  by_cases hk : k.val + 1 < m l
  · -- `σ(p_k) = p_{k+1} − (μ_{k+1}/μ_0) p_0`
    set j1 : Idx m₁ m₂ m₃ := ((e l).symm ⟨k + 1, hk⟩).1
    set j0 : Idx m₁ m₂ m₃ := ((e l).symm ⟨0, hm l⟩).1
    have hj10 : j1 ≠ j0 := by
      intro h
      have := congrArg (e l) (Subtype.ext h : (e l).symm ⟨k + 1, hk⟩ = (e l).symm ⟨0, hm l⟩)
      simp at this
    set Lk : Polynomial ℂ := Polynomial.C (κ l * ee (k + 1)) * Polynomial.X - Polynomial.C (b (k + 1))
    refine ⟨δ, fun j => (if j = j1 then δ else 0) - (if j = j0 then Lk else 0), hδ0, hδdeg, fun j => ?_, ?_⟩
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · split_ifs; exacts [hδdeg, by simp]
      · split_ifs
        · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · simp
    · beta_reduce
      rw [hwi]
      simp only [cand, dif_pos hk]
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, apply_ite (Polynomial.aeval (Trio.varT : Kf)),
        map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have haL : Polynomial.aeval (Trio.varT : Kf) Lk =
          c l * algebraMap ℂ Kf (ee (k + 1)) - algebraMap ℂ Kf (b (k + 1)) := by
        simp [Lk, c, map_mul]; ring
      rw [haL, haδ]
      simp only [μ, P]
      simp only [show ∀ t, (nodalP q (B l)).coeff t = b t from fun t => rfl,
        show ∀ t, (nodalP q (E l)).coeff t = ee t from fun t => rfl]
      field_simp
      ring
  · -- `σ(p_{m−1}) = p_0 / μ_0`
    set j0 : Idx m₁ m₂ m₃ := ((e l).symm ⟨0, hm l⟩).1
    set L1 : Polynomial ℂ := 1 - Polynomial.C (κ l) * Polynomial.X
    refine ⟨δ, fun j => if j = j0 then L1 else 0, hδ0, hδdeg, fun j => ?_, ?_⟩
    · beta_reduce
      split_ifs
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · simp
    · beta_reduce
      rw [hwi]
      simp only [cand, dif_neg hk]
      simp only [apply_ite (Polynomial.aeval (Trio.varT : Kf)), map_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have haL : Polynomial.aeval (Trio.varT : Kf) L1 = 1 - c l := by simp [L1, c]
      rw [haL, haδ]
      simp only [μ, P]
      simp only [show ∀ t, (nodalP q (B l)).coeff t = b t from fun t => rfl,
        show ∀ t, (nodalP q (E l)).coeff t = ee t from fun t => rfl]
      field_simp
      rfl

end Circle.QD3
