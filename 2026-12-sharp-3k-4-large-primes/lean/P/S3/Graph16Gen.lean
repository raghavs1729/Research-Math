import P.S3.Graph16Val
import P.S3.ChartKernel

/-!
# S3/Graph16Gen — the reduced pencil identity holds in `ℂ[v, t]`

`pencil_poly`: with `UnitaryRankBound` and the line property (`S3.hR`): `2r = 2k + 2`, and there is a principal
index set `J` with `|J| = 2r`, `det M̄_J ≠ 0` in `ℂ[v,t]`, and `Dpoly J = 0`, i.e.
`det(μ M̄_J − γ (J_{rnum})_J) = det M̄_J · μ^{2r−2} (μ − γ D₀)²` identically.

Proof: at points `(v, t)` with `πv = projE' x` for generic `x` (`x = πv + λ`, `λ` constant on each list) the
hypotheses of `Dpoly_map_zero` hold: `rank M(0, πv, p) ≥ 2k + 2` (`rank_ge`) and `≤ 2r` (`rank_le_twoR_pt`, through
`card_le_twoR`), so all equal `2r = 2k + 2`; the coefficients of `Dpoly`, polynomials in `(v, t)`, vanish on a
dense set.
-/

open Matrix MvPolynomial Circle

noncomputable section

namespace S3.G16

open PV PI

variable {m₁ m₂ m₃ : ℕ}

theorem exists_ne_zero' {τ : Type*} {p : MvPolynomial τ ℂ} (hp : p ≠ 0) : ∃ ξ, eval ξ p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun ξ => by rw [h ξ, map_zero])

/-- `rank M(0, πv, p) ≤ 2r` at every point -/
theorem rank_le_twoR_pt (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) :
    (Mmat T 0 (wOf pt) (pOf T pt)).rank ≤ twoR T := by
  obtain ⟨J, hJ, hdet⟩ := exists_principal_det_ne_zero (Mmat T 0 (wOf pt) (pOf T pt))
    (fun a b => Mmat_skew T (wOf pt) (pOf T pt) a b)
  rw [← hJ]
  refine card_le_twoR T fun h0 => hdet ?_
  have e : (eval pt).mapMatrix ((MbM T).submatrix (Subtype.val : J → _) Subtype.val) =
      blkA J (Mmat T 0 (wOf pt) (pOf T pt)) := by
    ext a b
    simp only [blkA, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun (eval_Mbar T hn pt) a.1) b.1
  have := congrArg (eval pt) h0
  rw [map_zero, RingHom.map_det, e] at this
  exact this

/-- the projection of `w + λ` is `w` for `w ∈ E` and `λ` constant on lists -/
theorem projE'_add_const {w : Idx m₁ m₂ m₃ → ℂ} (hw : ∀ l, listSum l w = 0) (lam : Fin 3 → ℂ) :
    projE' (fun a => w a + lam (listOf a)) = w := by
  funext a
  simp only [projE']
  have hs : ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), (w b + lam (listOf b)) =
      (Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a)).card * lam (listOf a) := by
    rw [Finset.sum_add_distrib, show ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), w b =
      listSum (listOf a) w from rfl, hw, zero_add,
      Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2], Finset.sum_const, nsmul_eq_mul]
  have hc : ((Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a)).card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨a, by simp⟩).ne'
  rw [hs]; field_simp; ring

/-- every vector is its projection plus list means -/
theorem eq_projE'_add (x : Idx m₁ m₂ m₃ → ℂ) :
    x = fun a => projE' x a + (fun l => (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), x b) /
      ((Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l)).card : ℂ)) (listOf a) := by
  funext a; simp only [projE']; ring

theorem listSum_projE' (x : Idx m₁ m₂ m₃ → ℂ) (l : Fin 3) : listSum l (projE' x) = 0 := by
  have := projE'_mem x
  simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker] at this
  exact this l

/-- `πv = v` on `E` -/
theorem wOf_of_mem {w : Idx m₁ m₂ m₃ → ℂ} (hw : ∀ l, listSum l w = 0) (t : Fin 3 → ℂ) :
    wOf (Sum.elim w t) = w := by
  funext a
  simp only [wOf, piV, red0_polarSubE, map_sub, map_mul, map_sum, eval_X, eval_C, Sum.elim_inl]
  rw [show ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), w b = listSum (listOf a) w from rfl,
    hw, zero_mul, sub_zero]

/-- **the reduced pencil identity in `ℂ[v, t]`** -/
theorem pencil_poly (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp) :
    twoR T = twoK T + 2 ∧ ∃ J : Finset (Idx m₁ m₂ m₃), J.card = twoR T ∧
      ((MbM T).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0 ∧ Dpoly T Rsp J = 0 := by
  classical
  obtain ⟨c, hc, hcx⟩ := lineResponse_slice T Rsp hR hn
  obtain ⟨J₀, c₁, hJ₀, hcard, hc₁, hc₁A⟩ := generic_block T hn
  -- the good-point package
  have good : ∀ (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (x : Idx m₁ m₂ m₃ → ℂ), wOf pt = projE' x →
      eval x c ≠ 0 → eval x c₁ ≠ 0 →
      (blkA J₀ (Nm T hn 0 (wOf pt) 0)).det ≠ 0 ∧ (∀ l, eval (wOf pt) (Rsp.den l) ≠ 0) ∧
      ∃ q₃ : MvPolynomial (Fin 3) ℂ, q₃ ≠ 0 ∧ ∀ p₃, eval p₃ q₃ ≠ 0 →
        Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
          (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) (wOf pt) +
            contract (Jform (F := ℂ)) (eOf p₃)))) =
        Submodule.span ℂ {fun l => p₃ l + Rsp.F l (wOf pt)} := by
    intro pt x hpx hcx' hc₁x
    obtain ⟨q₃, hq₃, h⟩ := hcx x hcx'
    obtain ⟨p₀, hp₀⟩ := exists_ne_zero' hq₃
    rw [hpx]
    exact ⟨hc₁A x hc₁x, (h p₀ hp₀).1, q₃, hq₃, fun p₃ hp => (h p₃ hp).2⟩
  -- rank at good points with `r ≠ 0`
  have rk : ∀ (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (x : Idx m₁ m₂ m₃ → ℂ), wOf pt = projE' x →
      eval x c ≠ 0 → eval x c₁ ≠ 0 → (pOf T pt + fun l => Rsp.F l (wOf pt)) ≠ 0 →
      twoK T + 2 ≤ (Mmat T 0 (wOf pt) (pOf T pt)).rank := by
    intro pt x hpx h1 h2 hr
    obtain ⟨hA, -, q₃, hq₃, hline⟩ := good pt x hpx h1 h2
    rw [← hcard]
    exact rank_ge hJ₀ hcard (wOf_mem pt) hA _ hq₃ hline _ hr
  -- a good point
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero' (mul_ne_zero hc hc₁)
  rw [map_mul] at hx₀
  have hx₀c := left_ne_zero_of_mul hx₀
  have hx₀c₁ := right_ne_zero_of_mul hx₀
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
  have hrk₀ := rk pt₀ x₀ hpt₀ hx₀c hx₀c₁ hr₀'
  have hle₀ := rank_le_twoR_pt T hn pt₀
  have h2r : twoR T = twoK T + 2 := by omega
  obtain ⟨J, hJcard, hJdet⟩ := exists_principal_det_ne_zero (Mmat T 0 (wOf pt₀) (pOf T pt₀))
    (fun a b => Mmat_skew T (wOf pt₀) (pOf T pt₀) a b)
  have hJ2r : J.card = twoR T := by omega
  -- the polynomial `det M̄_J` and its values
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
  have hdJ : dJ ≠ 0 := by
    intro h0; apply hJdet
    have := eval_dJ pt₀; rw [h0, map_zero] at this
    exact this.symm
  refine ⟨h2r, J, hJ2r, hdJ, ?_⟩
  -- density in `(v, t, λ)`
  set xP : Idx m₁ m₂ m₃ → MvPolynomial ((Idx m₁ m₂ m₃ ⊕ Fin 3) ⊕ Fin 3) ℂ :=
    fun a => rename Sum.inl (piV a) + X (Sum.inr (listOf a))
  set q : MvPolynomial ((Idx m₁ m₂ m₃ ⊕ Fin 3) ⊕ Fin 3) ℂ :=
    aeval xP (c * c₁) * rename Sum.inl (rnumP T Rsp 0) * rename Sum.inl dJ
  have eval_xP : ∀ z, (fun a => eval z (xP a)) = fun a => wOf (z ∘ Sum.inl) a + z (Sum.inr (listOf a)) := by
    intro z; funext a
    simp only [xP, map_add, eval_rename, eval_X, wOf]
  have hproj : ∀ z, projE' (fun a => eval z (xP a)) = wOf (z ∘ Sum.inl) := by
    intro z; rw [eval_xP]; exact projE'_add_const (listSum_wOf (z ∘ Sum.inl)) (fun l => z (Sum.inr l))
  have hq : q ≠ 0 := by
    intro h0
    set lam₀ : Fin 3 → ℂ := fun l => (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), x₀ b) /
      ((Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l)).card : ℂ)
    set z₀ : (Idx m₁ m₂ m₃ ⊕ Fin 3) ⊕ Fin 3 → ℂ := Sum.elim pt₀ lam₀
    have hz : (fun a => eval z₀ (xP a)) = x₀ := by
      rw [eval_xP]
      have : z₀ ∘ Sum.inl = pt₀ := rfl
      rw [this, hpt₀]
      exact (eq_projE'_add x₀).symm
    have e1 : eval z₀ (aeval xP (c * c₁)) = eval x₀ (c * c₁) := by rw [eval_aeval', hz]
    have e2 : eval z₀ (rename Sum.inl (rnumP T Rsp 0)) = eval pt₀ (rnumP T Rsp 0) := by rw [eval_rename]; rfl
    have e3 : eval z₀ (rename Sum.inl dJ) = eval pt₀ dJ := by rw [eval_rename]; rfl
    have := congrArg (eval z₀) h0
    rw [map_zero, show q = aeval xP (c * c₁) * rename Sum.inl (rnumP T Rsp 0) * rename Sum.inl dJ from rfl,
      map_mul, map_mul, e1, e2, e3, eval_dJ, eval_rnum T Rsp pt₀ ((good pt₀ x₀ hpt₀ hx₀c hx₀c₁).2.1) 0,
      show pOf T pt₀ 0 + Rsp.F 0 (wOf pt₀) = 1 from congrFun hr₀ 0, map_mul] at this
    have hD : eval pt₀ (D0 Rsp) ≠ 0 := by
      simp only [D0, map_prod, eval_denP]
      exact Finset.prod_ne_zero_iff.2 fun l _ => (good pt₀ x₀ hpt₀ hx₀c hx₀c₁).2.1 l
    simp only [mul_one] at this
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact hx₀c h''
        · exact hx₀c₁ h''
      · exact hD h'
    · exact hJdet h
  -- at generic points the coefficients vanish
  have hgen : ∀ z, eval z q ≠ 0 → MvPolynomial.map (eval (z ∘ Sum.inl)) (Dpoly T Rsp J) = 0 := by
    intro z hz
    set pt := z ∘ Sum.inl
    set x := fun a => eval z (xP a)
    have e1 : eval z (aeval xP (c * c₁)) = eval x c * eval x c₁ := by rw [eval_aeval', map_mul]
    have e2 : eval z (rename Sum.inl (rnumP T Rsp 0)) = eval pt (rnumP T Rsp 0) := by rw [eval_rename]
    have e3 : eval z (rename Sum.inl dJ) = eval pt dJ := by rw [eval_rename]
    rw [show q = aeval xP (c * c₁) * rename Sum.inl (rnumP T Rsp 0) * rename Sum.inl dJ from rfl,
      map_mul, map_mul, e1, e2, e3] at hz
    have hxc : eval x c ≠ 0 := fun h => hz (by rw [h]; ring)
    have hxc₁ : eval x c₁ ≠ 0 := fun h => hz (by rw [h]; ring)
    have hrn : eval pt (rnumP T Rsp 0) ≠ 0 := fun h => hz (by rw [h]; ring)
    have hdet : eval pt dJ ≠ 0 := fun h => hz (by rw [h]; ring)
    have hpx : wOf pt = projE' x := (hproj z).symm
    obtain ⟨hA, hden, q₃, hq₃, hline⟩ := good pt x hpx hxc hxc₁
    have hr : (pOf T pt + fun l => Rsp.F l (wOf pt)) ≠ 0 := by
      intro h0
      apply hrn
      rw [eval_rnum T Rsp pt hden 0]
      have := congrFun h0 0
      simp only [Pi.add_apply, Pi.zero_apply] at this
      rw [this, mul_zero]
    have hrank : (Mmat T 0 (wOf pt) (pOf T pt)).rank = J.card := by
      have := rk pt x hpx hxc hxc₁ hr
      have := rank_le_twoR_pt T hn pt
      omega
    rw [eval_dJ] at hdet
    exact Dpoly_map_zero T Rsp hn hJ₀ hcard pt hA hq₃ hline hden J hrank (by omega) hdet hr
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [MvPolynomial.coeff_zero]
  have hg : (rename (Sum.inl : Idx m₁ m₂ m₃ ⊕ Fin 3 → (Idx m₁ m₂ m₃ ⊕ Fin 3) ⊕ Fin 3)
      ((Dpoly T Rsp J).coeff m)) = 0 := by
    refine MvPolynomial.funext fun z => ?_
    rw [map_zero]
    refine eval_eq_zero_of_generic hq (fun z hz => ?_) z
    rw [eval_rename]
    have := congrArg (fun P : MvPolynomial (Fin 2) ℂ => P.coeff m) (hgen z hz)
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
    exact this
  exact (rename_injective _ Sum.inl_injective) (hg.trans (map_zero _).symm)

/-- the same for a matched minimum -/
theorem pencil_poly_MM (hU : UnitaryRankBound) (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse MM.T Rsp) :
    twoR MM.T = twoK MM.T + 2 ∧ ∃ J : Finset (Idx m₁ m₂ m₃), J.card = twoR MM.T ∧
      ((MbM MM.T).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0 ∧ Dpoly MM.T Rsp J = 0 :=
  pencil_poly MM.T (nonempty3_of_MM MM) (hU MM) Rsp hR

end S3.G16
