import P.S3.Graph16Dense
import P.S3.Graph16Main

/-!
# S3/Graph16Sec — a polar section with `g = 1` (first part: the reduced kernel vector)

`schur_kernel`: for a square matrix `M` with `rank M = |J|` and `det M_J ≠ 0`, the vectors
`yK M J b = (−adj(M_J) M_{J,b}, det M_J · e_b)` (`b ∉ J`) lie in `ker M`; every `k ∈ ker M` has
`Σ_{b ∉ J} k_b yK b = det M_J · k` (`schur_span`).

`reduced_kernel`: over `ℂ(v,t)`, some `ȳ ∈ ker M̄` has list sums `r = t + α(πv)`.
-/

open Matrix MvPolynomial Circle

noncomputable section

namespace S3.G16

open PV PI

/-- the Schur kernel vectors -/
def yK {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (J : Finset ι)
    (b : {a // a ∉ J}) : ι → K := fun a =>
  if h : a ∈ J then -((M.submatrix (Subtype.val : J → ι) Subtype.val).adjugate *
      (M.submatrix (Subtype.val : J → ι) (Subtype.val : {a // a ∉ J} → ι))) ⟨a, h⟩ b
  else if a = b.1 then (M.submatrix (Subtype.val : J → ι) Subtype.val).det else 0

theorem yK_map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (J : Finset ι) (b : {a // a ∉ J}) (a : ι) : f (yK M J b a) = yK (M.map f) J b a := by
  simp only [yK]
  split_ifs
  · rw [map_neg]; congr 1
    set A := M.submatrix (Subtype.val : J → ι) Subtype.val
    set C := M.submatrix (Subtype.val : J → ι) (Subtype.val : {a // a ∉ J} → ι)
    have hA : A.adjugate.map f = (A.map f).adjugate := RingHom.map_adjugate f A
    rw [show f ((A.adjugate * C) ⟨a, by assumption⟩ b) = ((A.adjugate * C).map f) ⟨a, by assumption⟩ b from rfl,
      Matrix.map_mul, hA]
    rfl
  · rw [RingHom.map_det]; rfl
  · exact map_zero f

section Schur

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (J : Finset ι)

theorem sum_split (f : ι → K) : ∑ a, f a = ∑ a : J, f a + ∑ a : {a // a ∉ J}, f a := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ J) f]
  congr 1 <;> (refine Finset.sum_congr ?_ fun _ _ => rfl; ext; simp)

theorem yK_out (b c : {a // a ∉ J}) : yK M J b c = if c = b then (M.submatrix (Subtype.val : J → ι) Subtype.val).det
    else 0 := by
  simp only [yK, dif_neg c.2]
  by_cases h : c = b
  · subst h; simp
  · rw [if_neg (fun h' => h (Subtype.ext h')), if_neg h]

theorem mulVec_yK_J (b : {a // a ∉ J}) (a : J) : (M *ᵥ yK M J b) a = 0 := by
  set A := M.submatrix (Subtype.val : J → ι) Subtype.val
  set C := M.submatrix (Subtype.val : J → ι) (Subtype.val : {a // a ∉ J} → ι)
  simp only [mulVec, dotProduct]
  rw [sum_split J]
  have h1 : ∑ c : J, M a c * yK M J b c = -(A * (A.adjugate * C)) a b := by
    simp only [yK, dif_pos (Subtype.prop _), Matrix.mul_apply, Finset.sum_neg_distrib, mul_neg]
    rfl
  have h2 : ∑ c : {a // a ∉ J}, M a c * yK M J b c = A.det * C a b := by
    simp only [yK_out, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [mul_comm]; rfl
  rw [h1, h2, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- **the Schur kernel vectors lie in the kernel** -/
theorem schur_kernel (hrank : M.rank = J.card) (hdet : (M.submatrix (Subtype.val : J → ι) Subtype.val).det ≠ 0)
    (b : {a // a ∉ J}) : M *ᵥ yK M J b = 0 :=
  rows_lemma M J hrank hdet _ (mulVec_yK_J M J b)

/-- **every kernel vector is a combination of the Schur vectors** -/
theorem schur_span (hdet : (M.submatrix (Subtype.val : J → ι) Subtype.val).det ≠ 0) (hrank : M.rank = J.card)
    (k : ι → K) (hk : M *ᵥ k = 0) :
    ∑ b : {a // a ∉ J}, k b • yK M J b = (M.submatrix (Subtype.val : J → ι) Subtype.val).det • k := by
  set A := M.submatrix (Subtype.val : J → ι) Subtype.val
  set d := ∑ b : {a // a ∉ J}, k b • yK M J b - A.det • k
  have hd : M *ᵥ d = 0 := by
    simp only [d, mulVec_sub, mulVec_sum, mulVec_smul, schur_kernel M J hrank hdet, smul_zero,
      Finset.sum_const_zero, hk, zero_sub, neg_zero]
  have hout : ∀ c : {a // a ∉ J}, d c = 0 := by
    intro c
    simp only [d, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, yK_out, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  -- `A d_J = 0`
  have hJ : A *ᵥ (fun a : J => d a) = 0 := by
    funext a
    have := congrFun hd a
    simp only [mulVec, dotProduct] at this ⊢
    rw [sum_split J] at this
    simp only [hout, mul_zero, Finset.sum_const_zero, add_zero] at this
    exact this
  have hJ0 : (fun a : J => d a) = 0 := by
    have := congrArg (fun v => A⁻¹ *ᵥ v) hJ
    simp only [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), one_mulVec, mulVec_zero] at this
    exact this
  have : d = 0 := by
    funext a
    by_cases ha : a ∈ J
    · exact congrFun hJ0 ⟨a, ha⟩
    · exact hout ⟨a, ha⟩
  exact sub_eq_zero.1 this

end Schur

/-! ## good points -/

variable {m₁ m₂ m₃ : ℕ}

/-- list sums over a commutative ring -/
def lsR {R : Type*} [CommRing R] (v : Idx m₁ m₂ m₃ → R) (l : Fin 3) : R :=
  ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), v a

theorem lsR_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : Idx m₁ m₂ m₃ → R) (l : Fin 3) :
    f (lsR v l) = lsR (fun a => f (v a)) l := by
  simp [lsR, map_sum]

theorem lsR_eq {F : Type*} [Field F] (v : Idx m₁ m₂ m₃ → F) (l : Fin 3) : lsR v l = listSum l v := rfl

/-- the generic points of `E` where the residual structure holds -/
theorem good_package (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse T Rsp) :
    ∃ (c₂ : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (J₀ : Finset (Idx m₁ m₂ m₃)) (hJ₀ : AvoidsRep hn J₀),
      J₀.card = twoK T ∧ c₂ ≠ 0 ∧
      ∀ (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (x : Idx m₁ m₂ m₃ → ℂ), wOf pt = projE' x → eval x c₂ ≠ 0 →
        (∀ l, eval (wOf pt) (Rsp.den l) ≠ 0) ∧
        (∀ p c : Fin 3 → ℂ, c ∈ Submodule.map (LinearMap.pi fun l : Fin 3 =>
            (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)) (LinearMap.ker (Mmat T 0 (wOf pt) p).mulVecLin) ↔
          Xc (p + fun l => Rsp.F l (wOf pt)) *ᵥ c = 0) ∧
        ∀ p : Fin 3 → ℂ, (p + fun l => Rsp.F l (wOf pt)) ≠ 0 → twoK T + 2 ≤ (Mmat T 0 (wOf pt) p).rank := by
  classical
  obtain ⟨c, hc, hcx⟩ := lineResponse_slice T Rsp hR hn
  obtain ⟨J₀, c₁, hJ₀, hcard, hc₁, hc₁A⟩ := generic_block T hn
  refine ⟨c * c₁, J₀, hJ₀, hcard, mul_ne_zero hc hc₁, fun pt x hpx hx => ?_⟩
  rw [map_mul] at hx
  obtain ⟨q₃, hq₃, h⟩ := hcx x (left_ne_zero_of_mul hx)
  obtain ⟨p₀, hp₀⟩ := exists_ne_zero' hq₃
  have hA : (blkA J₀ (Nm T hn 0 (wOf pt) 0)).det ≠ 0 := by rw [hpx]; exact hc₁A x (right_ne_zero_of_mul hx)
  have hline : ∀ p₃, eval p₃ q₃ ≠ 0 →
      Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
        (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) (wOf pt) +
          contract (Jform (F := ℂ)) (eOf p₃)))) =
      Submodule.span ℂ {fun l => p₃ l + Rsp.F l (wOf pt)} := fun p₃ hp => by rw [hpx]; exact (h p₃ hp).2
  refine ⟨fun l => by rw [hpx]; exact (h p₀ hp₀).1 l, kerU_iff hJ₀ hcard (wOf_mem pt) hA _ hq₃ hline,
    fun p hr => ?_⟩
  rw [← hcard]
  exact rank_ge hJ₀ hcard (wOf_mem pt) hA _ hq₃ hline p hr

/-- **a reduced kernel vector with sums `r`** -/
theorem reduced_kernel (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp) :
    ∃ yb : Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃, (MbM T).map algK *ᵥ yb = 0 ∧
      ∀ l, listSum l yb = rRespE T Rsp l := by
  classical
  obtain ⟨c₂, J₀, hJ₀, hcard, hc₂, good⟩ := good_package T hn Rsp hR
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero' hc₂
  set w₀ := projE' x₀
  have hw₀ : ∀ l, listSum l w₀ = 0 := listSum_projE' x₀
  set t₀ : Fin 3 → ℂ := fun l => (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
    ((T.startOf a : ℝ) : ℂ) * w₀ a) - Rsp.F l w₀ + 1
  set pt₀ : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ := Sum.elim w₀ t₀
  have hpt₀ : wOf pt₀ = w₀ := wOf_of_mem hw₀ t₀
  have hr₀ : (pOf T pt₀ + fun l => Rsp.F l (wOf pt₀)) = fun _ => 1 := by
    funext l
    have e : pOf T pt₀ l = t₀ l - ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        ((T.startOf a : ℝ) : ℂ) * w₀ a := by
      simp only [pOf, pP, map_sub, map_sum, map_mul, eval_X, eval_C]
      rw [← hpt₀]; rfl
    rw [Pi.add_apply, e, hpt₀]
    simp only [t₀]; ring
  have hr₀' : (pOf T pt₀ + fun l => Rsp.F l (wOf pt₀)) ≠ 0 := by
    rw [hr₀]; intro h; have := congrFun h 0; simp at this
  obtain ⟨hden₀, hker₀, hrk₀⟩ := good pt₀ x₀ hpt₀ hx₀
  have hle₀ := rank_le_twoR_pt T hn pt₀
  have hge₀ := hrk₀ (pOf T pt₀) hr₀'
  obtain ⟨J, hJcard, hJdet⟩ := exists_principal_det_ne_zero (Mmat T 0 (wOf pt₀) (pOf T pt₀))
    (fun a b => Mmat_skew T (wOf pt₀) (pOf T pt₀) a b)
  have hJ2r : J.card = twoR T := by omega
  -- a kernel vector with sums `1`
  obtain ⟨k, hk, hku⟩ := (hker₀ (pOf T pt₀) (pOf T pt₀ + fun l => Rsp.F l (wOf pt₀))).2 (Xc_mulVec_self _)
  have hk0 : Mmat T 0 (wOf pt₀) (pOf T pt₀) *ᵥ k = 0 := by simpa using hk
  set Vp : Idx m₁ m₂ m₃ → Rvt m₁ m₂ m₃ := fun a => ∑ b : {a // a ∉ J}, C (k b) * yK (MbM T) J b a
  have eval_V : ∀ pt, (fun a => eval pt (Vp a)) =
      ∑ b : {a // a ∉ J}, k b • yK (Mmat T 0 (wOf pt) (pOf T pt)) J b := by
    intro pt; funext a
    simp only [Vp, map_sum, map_mul, eval_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [yK_map, eval_Mbar T hn pt]
  set dJ := ((MbM T).submatrix (Subtype.val : J → _) Subtype.val).det
  have eval_dJ : ∀ pt, eval pt dJ = ((Mmat T 0 (wOf pt) (pOf T pt)).submatrix (Subtype.val : J → _)
      Subtype.val).det := by
    intro pt
    have e : (eval pt).mapMatrix ((MbM T).submatrix (Subtype.val : J → _) Subtype.val) =
        (Mmat T 0 (wOf pt) (pOf T pt)).submatrix (Subtype.val : J → _) Subtype.val := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
      exact congrFun (congrFun (eval_Mbar T hn pt) a.1) b.1
    rw [RingHom.map_det, e]
  -- at good points
  have hkerpt : ∀ pt x, wOf pt = projE' x → eval x c₂ ≠ 0 → eval pt (dJ * rnumP T Rsp 0) ≠ 0 →
      Mmat T 0 (wOf pt) (pOf T pt) *ᵥ (fun a => eval pt (Vp a)) = 0 ∧
      (pOf T pt + fun l => Rsp.F l (wOf pt)) ≠ 0 ∧ (∀ l, eval (wOf pt) (Rsp.den l) ≠ 0) := by
    intro pt x hpx hx hq
    rw [map_mul] at hq
    obtain ⟨hden, -, hrk⟩ := good pt x hpx hx
    have hr : (pOf T pt + fun l => Rsp.F l (wOf pt)) ≠ 0 := by
      intro h0; apply right_ne_zero_of_mul hq
      rw [eval_rnum T Rsp pt hden 0]
      have := congrFun h0 0
      simp only [Pi.add_apply, Pi.zero_apply] at this
      rw [this, mul_zero]
    have hdet : ((Mmat T 0 (wOf pt) (pOf T pt)).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0 := by
      rw [← eval_dJ]; exact left_ne_zero_of_mul hq
    have hrank : (Mmat T 0 (wOf pt) (pOf T pt)).rank = J.card := by
      have := hrk (pOf T pt) hr
      have := rank_le_twoR_pt T hn pt
      omega
    refine ⟨?_, hr, hden⟩
    rw [eval_V, mulVec_sum]
    simp only [mulVec_smul, schur_kernel _ J hrank hdet, smul_zero, Finset.sum_const_zero]
  have hq0 : ∃ (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (x : Idx m₁ m₂ m₃ → ℂ), wOf pt = projE' x ∧ eval x c₂ ≠ 0 ∧
      eval pt (dJ * rnumP T Rsp 0) ≠ 0 := by
    refine ⟨pt₀, x₀, hpt₀, hx₀, ?_⟩
    rw [map_mul, eval_dJ, eval_rnum T Rsp pt₀ hden₀ 0, show pOf T pt₀ 0 + Rsp.F 0 (wOf pt₀) = 1 from congrFun hr₀ 0,
      mul_one]
    refine mul_ne_zero hJdet ?_
    simp only [D0, map_prod, eval_denP]
    exact Finset.prod_ne_zero_iff.2 fun l _ => hden₀ l
  -- the two identities
  have I1 : ∀ a, (MbM T *ᵥ Vp) a = 0 := by
    intro a
    refine vanish_of_dense c₂ _ _ hq0 fun pt x hpx hx hq => ?_
    have h := congrFun (hkerpt pt x hpx hx hq).1 a
    rw [← eval_Mbar T hn pt] at h
    simpa [mulVec, dotProduct, map_sum, map_mul] using h
  have I2 : ∀ i, (XcR (rnumP T Rsp) *ᵥ fun l => lsR Vp l) i = 0 := by
    intro i
    refine vanish_of_dense c₂ _ _ hq0 fun pt x hpx hx hq => ?_
    obtain ⟨hV, hr, hden⟩ := hkerpt pt x hpx hx hq
    obtain ⟨-, hker, -⟩ := good pt x hpx hx
    have hmem : (fun l => listSum l (fun a => eval pt (Vp a))) ∈ Submodule.map (LinearMap.pi fun l : Fin 3 =>
        (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)) (LinearMap.ker (Mmat T 0 (wOf pt) (pOf T pt)).mulVecLin) :=
      ⟨_, by simpa using hV, rfl⟩
    have h0 := (hker _ _).1 hmem
    have hrn : (fun l => eval pt (rnumP T Rsp l)) = eval pt (D0 Rsp) • (pOf T pt + fun l => Rsp.F l (wOf pt)) := by
      funext l; rw [eval_rnum T Rsp pt hden l]; rfl
    have e : eval pt ((XcR (rnumP T Rsp) *ᵥ fun l => lsR Vp l) i) =
        (Xc (fun l => eval pt (rnumP T Rsp l)) *ᵥ fun l => listSum l (fun a => eval pt (Vp a))) i := by
      rw [← XcR_map (eval pt)]
      simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, lsR_map, lsR_eq]
    rw [e, hrn, Xc_smul, smul_mulVec, h0, smul_zero]; rfl
  -- over `ℂ(v,t)`
  set V : Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃ := fun a => algK (Vp a)
  have hV : (MbM T).map algK *ᵥ V = 0 := by
    funext a
    have := congrArg algK (I1 a)
    simpa [mulVec, dotProduct, map_sum, map_mul, V] using this
  have hD := denP_ne T hn Rsp hR
  have hD0 : algK (D0 Rsp) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff, D0]
    exact Finset.prod_ne_zero_iff.2 fun l _ => hD l
  set rK : Fin 3 → Kvt m₁ m₂ m₃ := fun l => rRespE T Rsp l
  have hrK : rK ≠ 0 := fun h => rRespE_ne_zero T Rsp 0 (congrFun h 0)
  have hXr : Xc rK *ᵥ (fun l => listSum l V) = 0 := by
    have h2 : ∀ i, algK ((XcR (rnumP T Rsp) *ᵥ fun l => lsR Vp l) i) = 0 := fun i => by rw [I2 i, map_zero]
    have hrn : (fun l => algK (rnumP T Rsp l)) = algK (D0 Rsp) • rK := by
      funext l; rw [algK_rnumP T Rsp hD l]; rfl
    have e : (fun i => algK ((XcR (rnumP T Rsp) *ᵥ fun l => lsR Vp l) i)) =
        Xc (fun l => algK (rnumP T Rsp l)) *ᵥ fun l => listSum l V := by
      rw [← XcR_map algK]
      funext i
      simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, V, lsR_map, lsR_eq]
    have h3 : Xc (fun l => algK (rnumP T Rsp l)) *ᵥ (fun l => listSum l V) = 0 := by
      rw [← e]; funext i; exact h2 i
    rw [hrn, Xc_smul, smul_mulVec] at h3
    exact (smul_eq_zero.1 h3).resolve_left hD0
  obtain ⟨γ, hγ⟩ := ker_Xc hrK hXr
  have hu0 : (fun l => listSum l V) ≠ 0 := by
    intro h0
    have hv : (fun l => listSum l (fun a => eval pt₀ (Vp a))) =
        ((Mmat T 0 (wOf pt₀) (pOf T pt₀)).submatrix (Subtype.val : J → _) Subtype.val).det •
          (pOf T pt₀ + fun l => Rsp.F l (wOf pt₀)) := by
      rw [eval_V, schur_span _ J hJdet (by omega) k hk0]
      funext l; simp only [map_smul, Pi.smul_apply]
      rw [show listSum l k = (pOf T pt₀ + fun l => Rsp.F l (wOf pt₀)) l from congrFun hku l]
    have hl : lsR Vp 0 = 0 := by
      have := congrFun h0 0
      simp only [V, Pi.zero_apply] at this
      rw [← lsR_eq, ← lsR_map] at this
      exact (IsFractionRing.to_map_eq_zero_iff).1 this
    have := congrFun hv 0
    rw [← lsR_eq, ← lsR_map, hl, map_zero, Pi.smul_apply, smul_eq_mul,
      show (pOf T pt₀ + fun l => Rsp.F l (wOf pt₀)) 0 = 1 from congrFun hr₀ 0, mul_one] at this
    exact hJdet this.symm
  have hγ0 : γ ≠ 0 := by rintro rfl; exact hu0 (by rw [hγ, zero_smul])
  refine ⟨γ⁻¹ • V, ?_, fun l => ?_⟩
  · rw [mulVec_smul, hV, smul_zero]
  · rw [map_smul, show listSum l V = γ * rK l from congrFun hγ l, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hγ0, one_mul]

end S3.G16
