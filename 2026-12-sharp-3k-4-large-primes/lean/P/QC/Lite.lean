import P.Grid.LineSep
import P.Grid.SepLine

/-!
# QC/Lite — the grid block's line structure (B2.10) over a trio, given the separation

The grid block proves B2.10 for a `MatchedMinimum`. Its proofs of the steps
below use of the matched minimum only the trio and `0 < m_i`. They are copied here unchanged except that
`MatchedMinimum` is replaced by `Lite` (a trio with nonempty lists) and the names get the suffix `_t`.
The separation step itself (`kappaIndep_holds`) is NOT copied: its proof uses an active frequency of a
large grid, which needs `1/4 < a` (`active_large`, `MM.quarter_lt`), false at a quarter model. At the
quarter the separation is proved from the product structure instead (`QC/Separation.lean`).

* `kappa_rational_t`, `exists_kappaRep_t` — an invariant rational representative of the residual vector,
  from `j = 0` (the grid `LineRational`, `SepLine`);
* `kresp_line_t` — the line property of the unseparated response `N/D` (the grid `SepLine`);
* `local_rep_t`, `homog_rep_t`, `exists_residualResponse_t`, `isLineResponse_of_residual_t`,
  `lineStructure_of_separation_t` — B2.10 from `j = 0` and `KappaIndep` (the grid `LineLocal`, `LineSep`,
  `LineResp`).
-/

open Finset Matrix Module MvPolynomial

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- a trio with nonempty lists: what the copied proofs use of a matched minimum -/
structure Lite (m₁ m₂ m₃ : ℕ) where
  T : Trio m₁ m₂ m₃
  counts : 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ m₃

/-- **rationality of the residual vector** at generic points of `E` -/
theorem kappa_rational_t (MM : Lite m₁ m₂ m₃)
    (hj : jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0) :
    ∃ (Wn : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Dd : MvPolynomial (Idx m₁ m₂ m₃) ℂ), Dd ≠ 0 ∧
      Generically (σ := Idx m₁ m₂ m₃) (K := ℂ) fun x => eval x Dd ≠ 0 ∧
        JZero (contract (MM.T.Sexp (F := ℂ)) (projE' x)) ∧
        KappaProp (contract (MM.T.Sexp (F := ℂ)) (projE' x)) (fun l => eval x (Wn l) / eval x Dd) := by
  have h₁ : 0 < m₁ := by have := MM.counts.1; omega
  have h₂ : 0 < m₂ := by have := MM.counts.2.1; omega
  have h₃ : 0 < m₃ := by have := MM.counts.2.2; omega
  set φ := algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃)
  have hφ : Function.Injective φ := IsFractionRing.injective (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃)
  set Mg := contract (MM.T.Sexp (F := (Kx m₁ m₂ m₃))) genE
  have hjg : JZero Mg := jzero_of_jOf MM.T genE hj
  have haltg : ∀ x, x ⬝ᵥ (Mg *ᵥ x) = 0 := dot_contract_self_char MM.T genE
  choose ys hysK hys using fun l : Fin 3 => exists_K0 h₁ h₂ h₃ haltg hjg (Pi.single l (1 : (Kx m₁ m₂ m₃)))
  choose n d hd hnd using fun p : Fin 3 × Idx m₁ m₂ m₃ => IsFractionRing.div_surjective (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (ys p.1 p.2)
  set Dc : (MvPolynomial (Idx m₁ m₂ m₃) ℂ) := ∏ p, d p
  have hdne : ∀ p, φ (d p) ≠ 0 := fun p => by
    rw [Ne, ← map_zero φ]
    exact hφ.ne (nonZeroDivisors.ne_zero (hd p))
  have hDc : Dc ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun p _ => nonZeroDivisors.ne_zero (hd p)
  set Nl : Fin 3 → Idx m₁ m₂ m₃ → (MvPolynomial (Idx m₁ m₂ m₃) ℂ) := fun l a => n (l, a) * ∏ p ∈ univ.erase (l, a), d p
  have hNl : ∀ l a, φ (Nl l a) = φ Dc * ys l a := by
    intro l a
    have e1 : φ (n (l, a)) = ys l a * φ (d (l, a)) := (div_eq_iff (hdne _)).1 (hnd (l, a))
    simp only [Nl, Dc, map_mul, map_prod]
    rw [e1, ← Finset.mul_prod_erase univ (fun p => φ (d p)) (Finset.mem_univ (l, a))]
    ring
  -- the two polynomial identities
  have hNlv : ∀ l, φ ∘ Nl l = φ Dc • ys l := fun l => by
    funext a; simp only [Function.comp_apply]; rw [hNl]; rfl
  have hQ : ∀ l, (projMat (MvPolynomial (Idx m₁ m₂ m₃) ℂ))ᵀ *ᵥ (vMpoly MM.T *ᵥ Nl l) = 0 := by
    intro l
    funext a
    apply hφ
    rw [Pi.zero_apply, map_zero, RingHom.map_mulVec, comp_mulVec', Matrix.transpose_map,
      projMat_alg, vMpoly_alg, hNlv, mulVec_smul, mulVec_smul, projT_eq_zero_of_InK0 (hysK l),
      smul_zero, Pi.zero_apply]
  have hU : ∀ l l', ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l'), Nl l a =
      if l = l' then Dc else 0 := by
    intro l l'
    apply hφ
    rw [map_sum]
    have := congrFun (hys l) l'
    rw [uvec_apply] at this
    simp_rw [hNl, ← Finset.mul_sum, this, Pi.single_apply]
    by_cases h : l = l'
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero, map_zero]
  -- the generic set
  obtain ⟨g1, hg1, H1⟩ := jzero_generically MM.T hj
  set Wn : Fin 3 → (MvPolynomial (Idx m₁ m₂ m₃) ℂ) := ![Nl 2 ⬝ᵥ (vMpoly MM.T *ᵥ Nl 1), Nl 0 ⬝ᵥ (vMpoly MM.T *ᵥ Nl 2),
    Nl 1 ⬝ᵥ (vMpoly MM.T *ᵥ Nl 0)]
  refine ⟨Wn, Dc ^ 2, pow_ne_zero _ hDc, Dc * g1, mul_ne_zero hDc hg1, fun x hx => ?_⟩
  rw [map_mul] at hx
  have hDx : eval x Dc ≠ 0 := left_ne_zero_of_mul hx
  have hJ := H1 x (right_ne_zero_of_mul hx)
  set Mx := contract (MM.T.Sexp (F := ℂ)) (projE' x)
  set c := (eval x Dc)⁻¹
  set Yt : Fin 3 → Idx m₁ m₂ m₃ → ℂ := fun l => c • fun a => eval x (Nl l a)
  have hev : ∀ l, Mx *ᵥ (fun a => eval x (Nl l a)) = fun a => eval x ((vMpoly MM.T *ᵥ Nl l) a) := by
    intro l
    rw [comp_mulVec, vMpoly_eval]
  have hYK : ∀ l, InK0 Mx (Yt l) := by
    intro l
    apply InK0_of_projT
    show (projMat ℂ)ᵀ *ᵥ (Mx *ᵥ (c • fun a => eval x (Nl l a))) = 0
    have := congrArg (fun w => fun a => eval x (w a)) (hQ l)
    simp only [Pi.zero_apply, map_zero] at this
    rw [comp_mulVec, Matrix.transpose_map, projMat_eval] at this
    rw [mulVec_smul, mulVec_smul, hev, this]
    funext a
    simp
  have hYs : ∀ l, uvec (Yt l) = Pi.single l 1 := by
    intro l
    funext l'
    have := congrArg (eval x) (hU l l')
    rw [map_sum] at this
    rw [uvec_apply]
    simp only [Yt, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, this, Pi.single_apply]
    by_cases h : l = l'
    · subst h; simp [c, hDx]
    · rw [if_neg h, if_neg (Ne.symm h), map_zero, mul_zero]
  have hk := kappaProp_of_lifts (dot_contract_self_char MM.T (projE' x)) hJ Yt hYK hYs
  refine ⟨by rw [map_pow]; exact pow_ne_zero _ hDx, hJ, ?_⟩
  convert hk using 1
  funext l
  have key : ∀ i j : Fin 3, Yt i ⬝ᵥ (Mx *ᵥ Yt j) =
      eval x (Nl i ⬝ᵥ (vMpoly MM.T *ᵥ Nl j)) / eval x (Dc ^ 2) := by
    intro i j
    rw [RingHom.map_dotProduct, map_pow]
    have h2 : (fun a => eval x ((vMpoly MM.T *ᵥ Nl j) a)) = Mx *ᵥ (fun a => eval x (Nl j a)) :=
      (hev j).symm
    change _ = ((fun a => eval x (Nl i a)) ⬝ᵥ (fun a => eval x ((vMpoly MM.T *ᵥ Nl j) a))) / _
    rw [h2]
    simp only [Yt, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, c]
    field_simp
  fin_cases l
  · exact (key 2 1).symm
  · exact (key 0 2).symm
  · exact (key 1 0).symm

/-- **an invariant representative of the residual vector** -/
theorem exists_kappaRep_t (MM : Lite m₁ m₂ m₃)
    (hj : jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0) : Nonempty (KappaRep MM.T) := by
  obtain ⟨Wn, Dd, -, g0, hg0, H0⟩ := kappa_rational_t MM hj
  -- the shifted witness in the variables `(x, c)`
  let R := MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ
  let sh : Idx m₁ m₂ m₃ → R := fun a =>
    (projMat R *ᵥ fun w => X (Sum.inl w)) a + X (Sum.inr (listOf a))
  have esh : ∀ z : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, (fun a => eval z (sh a)) =
      fun a => projE' (fun b => z (Sum.inl b)) a + z (Sum.inr (listOf a)) := by
    intro z; funext a
    simp only [sh, map_add, eval_X]
    rw [← congrFun (eval_projVec Sum.inl z) a]
  set G1 := aeval sh g0
  have hG1 : G1 ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero'' g0 hg0
    intro h0
    have := congrArg (eval (Sum.elim x₀ (lmean x₀))) h0
    rw [map_zero, eval_aeval_sub, esh] at this
    apply hx₀
    rw [← this]
    have e : (fun a => projE' (fun b => (Sum.elim x₀ (lmean x₀)) (Sum.inl b)) a +
        (Sum.elim x₀ (lmean x₀)) (Sum.inr (listOf a))) = x₀ := by
      funext a
      simp only [Sum.elim_inl, Sum.elim_inr]
      exact projE'_add_lmean x₀ a
    rw [e]
  obtain ⟨c₀, hc₀⟩ := exists_specialize G1 hG1
  have hspec : ∀ x, eval x (specialize c₀ G1) = eval x (aeval (shiftSub c₀) g0) := by
    intro x
    rw [eval_specialize, eval_aeval_sub, esh, eval_shiftSub]
    rfl
  have hg : aeval (shiftSub c₀) g0 ≠ 0 := by
    intro h0
    apply hc₀
    exact MvPolynomial.funext fun x => by rw [hspec, h0]
  have hN : ∀ (l : Fin 3) (x : Idx m₁ m₂ m₃ → ℂ),
      eval (projE' x) (-aeval (shiftSub c₀) (Wn l)) = eval x (-aeval (shiftSub c₀) (Wn l)) := by
    intro l x
    rw [map_neg, map_neg, eval_shiftSub_proj]
  have hS : ∀ x, eval x (aeval (shiftSub c₀) g0) ≠ 0 → eval x (aeval (shiftSub c₀) Dd) ≠ 0 ∧
      JZero (contract (MM.T.Sexp (F := ℂ)) (projE' x)) ∧
      KappaProp (contract (MM.T.Sexp (F := ℂ)) (projE' x))
        (fun l => -(eval x (-aeval (shiftSub c₀) (Wn l)) / eval x (aeval (shiftSub c₀) Dd))) := by
    intro x hx
    rw [eval_shiftSub] at hx
    obtain ⟨h1, h2, h3⟩ := H0 _ hx
    rw [projE'_shift] at h2 h3
    refine ⟨by rw [eval_shiftSub]; exact h1, h2, ?_⟩
    convert h3 using 2 with l
    rw [map_neg, eval_shiftSub, eval_shiftSub, neg_div, neg_neg]
  exact ⟨⟨fun l => -aeval (shiftSub c₀) (Wn l), aeval (shiftSub c₀) Dd, aeval (shiftSub c₀) g0, hg,
    hN, fun x => eval_shiftSub_proj c₀ x Dd, fun x => eval_shiftSub_proj c₀ x g0, hS⟩⟩

/-- **the line property of the unseparated response** -/
theorem kresp_line_t (MM : Lite m₁ m₂ m₃) (K : KappaRep MM.T) : gIsLine MM.T K.resp := by
  have h₁ : 0 < m₁ := by have := MM.counts.1; omega
  have h₂ : 0 < m₂ := by have := MM.counts.2.1; omega
  have h₃ : 0 < m₃ := by have := MM.counts.2.2; omega
  set Ls : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ :=
    ∑ v ∈ univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = 0), X (Sum.inr v)
  set g3 := Ls * rename Sum.inl K.D + rename Sum.inl (K.N 0)
  have hLs : ∀ xp, eval xp Ls = listSum 0 (fun a => xp (Sum.inr a)) := fun xp => by
    simp [Ls, listSum_eq_filter']
  have hg3 : g3 ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero'' K.g K.g_ne
    have hd := (K.spec x₀ hx₀).1
    set d := eval x₀ K.D
    set n := eval x₀ (K.N 0)
    set t := (1 - n) / d
    set xp₀ : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ :=
      Sum.elim x₀ (fun a => if a = rep h₁ h₂ h₃ 0 then t else 0)
    intro h0
    have h3 := congrArg (eval xp₀) h0
    rw [map_zero, map_add, map_mul, hLs, eval_rename, eval_rename] at h3
    have hl : listSum 0 (fun a => xp₀ (Sum.inr a)) = t := by
      rw [listSum_eq_filter']
      simp only [xp₀, Sum.elim_inr]
      rw [Finset.sum_ite_eq']
      simp [listOf_rep h₁ h₂ h₃ 0]
    have hx : xp₀ ∘ Sum.inl = x₀ := rfl
    rw [hl, hx] at h3
    have h4 : t * d + n = 1 := by simp only [t]; field_simp; ring
    exact one_ne_zero (h4.symm.trans h3)
  refine ⟨rename Sum.inl K.g * g3,
    mul_ne_zero ((rename_injective _ Sum.inl_injective).ne_iff' (map_zero _) |>.2 K.g_ne) hg3, ?_⟩
  intro xp hxp
  simp only [map_mul, mul_ne_zero_iff, eval_rename] at hxp
  obtain ⟨e1, e3⟩ := hxp
  set x := fun a => xp (Sum.inl a)
  set p := fun a => xp (Sum.inr a)
  have hx : xp ∘ Sum.inl = x := rfl
  rw [hx] at e1
  obtain ⟨hden, hJ, hκ⟩ := K.spec x e1
  refine ⟨fun l => by simp only [KappaRep.resp]; rw [K.D_inv]; exact hden, ?_⟩
  set κ : Fin 3 → ℂ := fun l => -(eval x (K.N l) / eval x K.D)
  have hne : uvec p - κ ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp only [κ, Pi.sub_apply, sub_neg_eq_add, Pi.zero_apply] at h00
    change listSum 0 p + eval x (K.N 0) / eval x K.D = 0 at h00
    rw [map_add, map_mul, hLs, eval_rename, eval_rename, hx] at e3
    apply e3
    rw [add_div' _ _ _ hden, div_eq_zero_iff] at h00
    exact h00.resolve_right hden
  have := map_ker_eq_span h₁ h₂ h₃ (dot_contract_self MM.T (projE' x)) hJ κ hκ p hne
  have hv : uvec p - κ = fun l => listSum l p + K.resp.F l (projE' x) := by
    funext l
    simp only [κ, Pi.sub_apply, sub_neg_eq_add, K.resp_F]
    rfl
  rw [hv] at this
  exact this

/-- **B2.10**: the line property from `j(genE) = 0` and the separation of the residual vector -/
theorem isLineResponse_of_residual_t (MM : Lite m₁ m₂ m₃)
    (hj : jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hres : ResidualResponse MM.T Rsp) :
    IsLineResponse MM.T Rsp := by
  have h₁ : 0 < m₁ := by have := MM.counts.1; omega
  have h₂ : 0 < m₂ := by have := MM.counts.2.1; omega
  have h₃ : 0 < m₃ := by have := MM.counts.2.2; omega
  obtain ⟨g1, hg1, H1⟩ := jzero_generically MM.T hj
  obtain ⟨g2, hg2, H2⟩ := hres
  set Ls : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ :=
    ∑ v ∈ univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = 0), X (Sum.inr v)
  set g3 := Ls * aeval projX (Rsp.den 0) + aeval projX (Rsp.num 0)
  have hLs : ∀ xp, eval xp Ls = listSum 0 (fun a => xp (Sum.inr a)) := fun xp => by
    simp [Ls, listSum_eq_filter']
  have hg3 : g3 ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero' g2 hg2
    have hd := (H2 x₀ hx₀).1 0
    set d := eval (projE' x₀) (Rsp.den 0)
    set n := eval (projE' x₀) (Rsp.num 0)
    set t := (1 - n) / d
    set xp₀ : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ :=
      Sum.elim x₀ (fun a => if a = rep h₁ h₂ h₃ 0 then t else 0)
    intro h0
    have h3 := congrArg (eval xp₀) h0
    rw [map_zero, map_add, map_mul, hLs, eval_bind_projX, eval_bind_projX] at h3
    have hl : listSum 0 (fun a => xp₀ (Sum.inr a)) = t := by
      rw [listSum_eq_filter']
      simp only [xp₀, Sum.elim_inr]
      rw [Finset.sum_ite_eq']
      simp [listOf_rep h₁ h₂ h₃ 0]
    have hx : (fun a => xp₀ (Sum.inl a)) = x₀ := rfl
    rw [hl, hx] at h3
    have h4 : t * d + n = 1 := by simp only [t]; field_simp; ring
    exact one_ne_zero (h4.symm.trans h3)
  refine ⟨rename Sum.inl g1 * rename Sum.inl g2 * g3,
    mul_ne_zero (mul_ne_zero ((rename_injective _ Sum.inl_injective).ne_iff' (map_zero _) |>.2 hg1)
      ((rename_injective _ Sum.inl_injective).ne_iff' (map_zero _) |>.2 hg2)) hg3, ?_⟩
  intro xp hxp
  simp only [map_mul, mul_ne_zero_iff, eval_rename] at hxp
  obtain ⟨⟨e1, e2⟩, e3⟩ := hxp
  set x := fun a => xp (Sum.inl a)
  set p := fun a => xp (Sum.inr a)
  have hJ := H1 x e1
  obtain ⟨hden, hκ⟩ := H2 x e2
  refine ⟨hden, ?_⟩
  set κ : Fin 3 → ℂ := -fun l => Rsp.F l (projE' x)
  have hne : uvec p - κ ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp only [κ, Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add, Pi.zero_apply] at h00
    change listSum 0 p + Rsp.F 0 (projE' x) = 0 at h00
    rw [map_add, map_mul, hLs, eval_bind_projX, eval_bind_projX] at e3
    apply e3
    have hd := hden 0
    simp only [SeparatedResponse.F] at h00
    rw [add_div' _ _ _ hd, div_eq_zero_iff] at h00
    exact h00.resolve_right hd
  have := map_ker_eq_span h₁ h₂ h₃ (dot_contract_self MM.T (projE' x)) hJ κ hκ p hne
  have hv : uvec p - κ = fun l => listSum l p + Rsp.F l (projE' x) := by
    funext l
    simp only [κ, Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add]
    rfl
  rw [hv] at this
  exact this

/-- **local representatives** of `κ_l` -/
theorem local_rep_t (MM : Lite m₁ m₂ m₃) (hsep : KappaIndep MM.T)
    (Wn : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Dd g0 : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hg0 : g0 ≠ 0)
    (H0 : ∀ x, eval x g0 ≠ 0 → eval x Dd ≠ 0 ∧ JZero (contract (MM.T.Sexp (F := ℂ)) (projE' x)) ∧
      KappaProp (contract (MM.T.Sexp (F := ℂ)) (projE' x)) (fun l => eval x (Wn l) / eval x Dd))
    (l : Fin 3) :
    ∃ N D q : MvPolynomial (Idx m₁ m₂ m₃) ℂ, IsLocal l N ∧ IsLocal l D ∧ q ≠ 0 ∧
      ∀ x, eval x q ≠ 0 → eval x g0 ≠ 0 ∧ eval (projE' x) D ≠ 0 ∧
        eval x (Wn l) / eval x Dd = eval (projE' x) N / eval (projE' x) D := by
  obtain ⟨gl, hgl, Hl⟩ := hsep l
  -- the polynomial ring of `x` and of the constants `(y, c, c')`
  let τ := Idx m₁ m₂ m₃ ⊕ (Unit ⊕ Fin 3)
  let R := MvPolynomial (Idx m₁ m₂ m₃ ⊕ τ) ℂ
  let pxv : Idx m₁ m₂ m₃ → R := projMat R *ᵥ fun w => X (Sum.inl w)
  let yv : Idx m₁ m₂ m₃ → R := fun a => X (Sum.inr (Sum.inl a))
  let cv : R := X (Sum.inr (Sum.inr (Sum.inl ())))
  let c3 : Fin 3 → R := fun k => X (Sum.inr (Sum.inr (Sum.inr k)))
  let pt1 : Idx m₁ m₂ m₃ → R := fun a => if listOf a = l then pxv a + cv else yv a
  let pt2 : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → R := Sum.elim (fun a => pxv a + c3 (listOf a)) yv
  have epx : ∀ z, (fun a => eval z (pxv a)) = projE' (fun a => z (Sum.inl a)) :=
    fun z => eval_projVec Sum.inl z
  have ept1 : ∀ z : Idx m₁ m₂ m₃ ⊕ τ → ℂ, (fun a => eval z (pt1 a)) = fun a =>
      if listOf a = l then projE' (fun b => z (Sum.inl b)) a + z (Sum.inr (Sum.inr (Sum.inl ())))
      else z (Sum.inr (Sum.inl a)) := by
    intro z; funext a
    simp only [pt1]
    split_ifs
    · rw [map_add, ← congrFun (epx z) a]; simp [cv]
    · simp [yv]
  have ept2 : ∀ z : Idx m₁ m₂ m₃ ⊕ τ → ℂ, (fun a => eval z (pt2 a)) = Sum.elim
      (fun a => projE' (fun b => z (Sum.inl b)) a + z (Sum.inr (Sum.inr (Sum.inr (listOf a)))))
      (fun a => z (Sum.inr (Sum.inl a))) := by
    intro z; funext a
    rcases a with a | a
    · simp only [pt2, Sum.elim_inl, map_add]; rw [← congrFun (epx z) a]; simp [c3]
    · simp [pt2, yv]
  set P1 := aeval pt1 g0
  set P2 := aeval pt2 gl
  have hP1 : P1 ≠ 0 := by
    obtain ⟨z₀, hz₀⟩ := exists_eval_ne_zero'' g0 hg0
    intro h0
    have := congrArg (eval (Sum.elim z₀ (Sum.elim z₀ (Sum.elim (fun _ => lmean z₀ l) fun _ => 0)))) h0
    rw [map_zero, eval_aeval_sub, ept1] at this
    apply hz₀
    convert this using 3
    funext a
    simp only [Sum.elim_inl, Sum.elim_inr]
    split_ifs with ha
    · rw [← ha, projE'_add_lmean]
    · rfl
  have hP2 : P2 ≠ 0 := by
    obtain ⟨z₁, hz₁⟩ := exists_eval_ne_zero'' gl hgl
    intro h0
    have := congrArg (eval (Sum.elim (fun a => z₁ (Sum.inl a)) (Sum.elim (fun a => z₁ (Sum.inr a))
      (Sum.elim (fun _ => 0) fun k => lmean (fun a => z₁ (Sum.inl a)) k)))) h0
    rw [map_zero, eval_aeval_sub, ept2] at this
    apply hz₁
    convert this using 3
    funext a
    rcases a with a | a
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [projE'_add_lmean]
    · rfl
  obtain ⟨w₀, hw₀⟩ := exists_specialize (P1 * P2) (mul_ne_zero hP1 hP2)
  set y₀ : Idx m₁ m₂ m₃ → ℂ := fun a => w₀ (Sum.inl a)
  set c₀ : ℂ := w₀ (Sum.inr (Sum.inl ()))
  set c₁ : Fin 3 → ℂ := fun k => w₀ (Sum.inr (Sum.inr k))
  set φ : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
    fun a => if listOf a = l then X a + C c₀ else C (y₀ a)
  refine ⟨aeval φ (Wn l), aeval φ Dd, specialize w₀ (P1 * P2) * g0, IsLocal.of_subst _ _ _,
    IsLocal.of_subst _ _ _, mul_ne_zero hw₀ hg0, fun x hx => ?_⟩
  rw [map_mul, mul_ne_zero_iff, eval_specialize, map_mul, mul_ne_zero_iff] at hx
  obtain ⟨⟨h1, h2⟩, hgx⟩ := hx
  set v := projE' x
  rw [eval_aeval_sub, ept1] at h1
  rw [eval_aeval_sub, ept2] at h2
  simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
  -- the substituted point
  set pt : Idx m₁ m₂ m₃ → ℂ := fun a => if listOf a = l then v a + c₀ else y₀ a
  have hφ : (fun a => eval v (φ a)) = pt := by
    funext a; simp only [φ, pt]; split_ifs <;> simp
  obtain ⟨hD1, -, hK1⟩ := H0 pt h1
  obtain ⟨-, hJx, hKx⟩ := H0 x hgx
  have hpt : projE' pt = mixV l v (projE' y₀) := by
    have : pt = fun a => mixV l v y₀ a + (Pi.single l c₀ : Fin 3 → ℂ) (listOf a) := by
      funext a; simp only [pt, mixV, Pi.single_apply]; split_ifs <;> simp
    rw [this, projE'_add_const, projE'_mixV, projE'_idem]
  have hz := Hl (Sum.elim (fun a => v a + c₁ (listOf a)) y₀) h2
  simp only [Sum.elim_inl, Sum.elim_inr] at hz
  have hm : projE' (mixV l (fun a => v a + c₁ (listOf a)) y₀) = projE' pt := by
    rw [hpt, projE'_mixV, projE'_add_const, projE'_idem]
  have hv : projE' (fun a => v a + c₁ (listOf a)) = projE' x := by
    rw [projE'_add_const, projE'_idem]
  rw [hm, hv] at hz
  have key := hz _ _ hK1 hKx
  refine ⟨hgx, ?_, ?_⟩
  · rw [eval_aeval_sub, hφ]; exact hD1
  · rw [eval_aeval_sub, eval_aeval_sub, hφ]
    exact key.symm

/-- **homogeneous local representatives** of `κ_l` -/
theorem homog_rep_t (MM : Lite m₁ m₂ m₃) (hsep : KappaIndep MM.T)
    (Wn : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Dd g0 : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hg0 : g0 ≠ 0)
    (H0 : ∀ x, eval x g0 ≠ 0 → eval x Dd ≠ 0 ∧ JZero (contract (MM.T.Sexp (F := ℂ)) (projE' x)) ∧
      KappaProp (contract (MM.T.Sexp (F := ℂ)) (projE' x)) (fun l => eval x (Wn l) / eval x Dd))
    (l : Fin 3) :
    ∃ num den G : MvPolynomial (Idx m₁ m₂ m₃) ℂ, IsLocal l num ∧ IsLocal l den ∧ den ≠ 0 ∧
      (∃ d, num.IsHomogeneous (d + 1) ∧ den.IsHomogeneous d) ∧ G ≠ 0 ∧
      ∀ x, eval x G ≠ 0 → eval x g0 ≠ 0 ∧ eval (projE' x) den ≠ 0 ∧
        eval x (Wn l) / eval x Dd = eval (projE' x) num / eval (projE' x) den := by
  have h₁ : 0 < m₁ := by have := MM.counts.1; omega
  have h₂ : 0 < m₂ := by have := MM.counts.2.1; omega
  have h₃ : 0 < m₃ := by have := MM.counts.2.2; omega
  obtain ⟨N, D, q, hN, hD, hq, Hq⟩ := local_rep_t MM hsep Wn Dd g0 hg0 H0 l
  set N' := aeval (projLp l) N
  set D' := aeval (projLp l) D
  have eN : ∀ x, eval x N' = eval (projE' x) N := eval_aeval_projLp hN
  have eD : ∀ x, eval x D' = eval (projE' x) D := eval_aeval_projLp hD
  -- (a) the scaling identity on a dense set
  have hscale_pt : ∀ (c : ℂ) (x : Idx m₁ m₂ m₃ → ℂ), c ≠ 0 → eval x q ≠ 0 →
      eval (lscale (Function.update 1 l c) x) q ≠ 0 →
      eval (c • x) N' * eval x D' = c * eval x N' * eval (c • x) D' := by
    intro c x hc hqx hqy
    set ls : Fin 3 → ℂ := Function.update 1 l c
    have hls : ∀ k, ls k ≠ 0 := by
      intro k; simp only [ls, Function.update_apply, Pi.one_apply]; split_ifs <;> simp [hc]
    set y := lscale ls x
    obtain ⟨hg0x, hDx, hWx⟩ := Hq x hqx
    obtain ⟨hg0y, hDy, hWy⟩ := Hq y hqy
    obtain ⟨-, hJx, hKx⟩ := H0 x hg0x
    obtain ⟨-, hJy, hKy⟩ := H0 y hg0y
    have hKs := kappa_scale _ ls hls (projE' x) _ hKx
    rw [← projE'_lscale] at hKs
    have hu := kappa_unique h₁ h₂ h₃ (dot_contract_self_char MM.T _) hJy hKy hKs
    have hul := congrFun hu l
    simp only [Pi.mul_apply, ls, Function.update_self] at hul
    -- local data
    have hyl : ∀ a, listOf a = l → projE' y a = projE' (c • x) a := by
      intro a ha
      rw [projE'_lscale, projE'_smul]
      simp [lscale, ls, ha]
    have eNy : eval (projE' y) N = eval (projE' (c • x)) N := hN.eval_congr hyl
    have eDy : eval (projE' y) D = eval (projE' (c • x)) D := hD.eval_congr hyl
    rw [hWy, hWx, eNy, eDy] at hul
    rw [eDy] at hDy
    rw [eN, eN, eD, eD]
    field_simp at hul
    linear_combination hul
  -- (b) all `c`, for `x` in the dense set
  have hscale_x : ∀ x, eval x q ≠ 0 → ∀ c : ℂ,
      eval (c • x) N' * eval x D' = c * eval x N' * eval (c • x) D' := by
    intro x hqx
    set V : Idx m₁ m₂ m₃ → ℂ := fun a => if listOf a = l then 0 else x a
    set W : Idx m₁ m₂ m₃ → ℂ := fun a => if listOf a = l then x a else 0
    set hp := lineAeval V W q
    have hp1 : hp.eval 1 ≠ 0 := by
      rw [lineAeval_eval, one_smul]
      convert hqx using 3
      funext a; simp only [V, W, Pi.add_apply]; split_ifs <;> simp
    have hpne : hp ≠ 0 := fun h => hp1 (by rw [h, Polynomial.eval_zero])
    set Φ : _root_.Polynomial ℂ := lineAeval 0 x N' * _root_.Polynomial.C (eval x D') -
      _root_.Polynomial.X * _root_.Polynomial.C (eval x N') * lineAeval 0 x D'
    have hΦ : ∀ c : ℂ, Φ.eval c = eval (c • x) N' * eval x D' - c * eval x N' * eval (c • x) D' := by
      intro c
      simp only [Φ, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_mul,
        _root_.Polynomial.eval_C, _root_.Polynomial.eval_X, lineAeval_eval, zero_add]
    have hall : Φ * _root_.Polynomial.X * hp = 0 := by
      apply _root_.Polynomial.funext
      intro c
      simp only [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_X, _root_.Polynomial.eval_zero]
      by_cases hc : c = 0
      · rw [hc]; ring
      by_cases hpc : hp.eval c = 0
      · rw [hpc, mul_zero]
      rw [hΦ, hscale_pt c x hc hqx (by rwa [lscale_update_eq, ← lineAeval_eval]), sub_self,
        zero_mul, zero_mul]
    have hΦ0 : Φ = 0 := by
      rcases mul_eq_zero.1 hall with h | h
      · rcases mul_eq_zero.1 h with h' | h'
        · exact h'
        · exact absurd h' _root_.Polynomial.X_ne_zero
      · exact absurd h hpne
    intro c
    have := hΦ c
    rw [hΦ0, _root_.Polynomial.eval_zero] at this
    exact sub_eq_zero.1 this.symm
  -- (c) all `x`
  have hscale : ∀ (c : ℂ) (x : Idx m₁ m₂ m₃ → ℂ),
      eval (c • x) N' * eval x D' = c * eval x N' * eval (c • x) D' := by
    intro c
    set Ψ := aeval (fun a => C c * X a) N' * D' - C c * N' * aeval (fun a => C c * X a) D'
    have hΨ : ∀ x, eval x Ψ = eval (c • x) N' * eval x D' - c * eval x N' * eval (c • x) D' := by
      intro x
      have hcx : (fun a => c * x a) = c • x := by funext a; simp
      simp only [Ψ, map_sub, map_mul, eval_C, eval_aeval_sub, eval_X, hcx]
    have h0 : Ψ * q = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, map_zero, hΨ]
      by_cases hqx : eval x q = 0
      · rw [hqx, mul_zero]
      · rw [hscale_x x hqx c, sub_self, zero_mul]
    have hΨ0 : Ψ = 0 := (mul_eq_zero.1 h0).resolve_right hq
    intro x
    have := hΨ x
    rw [hΨ0, map_zero] at this
    exact sub_eq_zero.1 this.symm
  -- (d) homogeneous components
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero'' q hq
  have hD'ne : D' ≠ 0 := by
    intro h; have := (Hq x₀ hx₀).2.1; rw [← eD, h, map_zero] at this; exact this rfl
  obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d D' ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hD'ne
    rw [← sum_homogeneousComponent D']
    exact Finset.sum_eq_zero fun i _ => hc i
  have hmul := component_mul_of_scaling N' D' hscale d
  set num := homogeneousComponent (d + 1) N'
  set den := homogeneousComponent d D'
  have hinv : ∀ x, eval (projE' x) den = eval x den :=
    component_comp D' projE' projE'_smul (fun x => by rw [eD, eD, projE'_idem]) d
  refine ⟨num, den, q * den, hN.projLp.component _, hD.projLp.component _, hd,
    ⟨d, homogeneousComponent_isHomogeneous _ _, homogeneousComponent_isHomogeneous _ _⟩,
    mul_ne_zero hq hd, fun x hx => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hqx, hdx⟩ := hx
  obtain ⟨hg0x, hDx, hWx⟩ := Hq x hqx
  have hdv : eval (projE' x) den ≠ 0 := by rw [hinv]; exact hdx
  refine ⟨hg0x, hdv, ?_⟩
  have hm := congrArg (eval (projE' x)) hmul
  simp only [map_mul] at hm
  rw [eN, eD, projE'_idem] at hm
  rw [hWx, div_eq_div_iff hDx hdv]
  linear_combination -hm

/-- **the separated response**: from claim (1) and the separation of the residual vector, a
`SeparatedResponse` with the residual property -/
theorem exists_residualResponse_t (MM : Lite m₁ m₂ m₃)
    (hj : jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0) (hsep : KappaIndep MM.T) :
    ∃ Rsp : SeparatedResponse m₁ m₂ m₃, ResidualResponse MM.T Rsp := by
  obtain ⟨Wn, Dd, -, g0, hg0, H0⟩ := kappa_rational_t MM hj
  choose num den G hnum hden hdenne hhom hG HG using homog_rep_t MM hsep Wn Dd g0 hg0 H0
  refine ⟨⟨fun l => -num l, den, hdenne, ?_, ?_⟩, ?_⟩
  · intro l c hc a ha
    rw [Finset.mem_union, support_neg] at hc
    rcases hc with hc | hc
    · exact (hnum l).support c hc a ha
    · exact (hden l).support c hc a ha
  · intro l
    obtain ⟨d, h1, h2⟩ := hhom l
    exact ⟨d, h1.neg, h2⟩
  · refine ⟨G 0 * G 1 * G 2, mul_ne_zero (mul_ne_zero (hG 0) (hG 1)) (hG 2), fun x hx => ?_⟩
    simp only [map_mul, mul_ne_zero_iff] at hx
    obtain ⟨⟨h0, h1⟩, h2⟩ := hx
    have hl : ∀ l, eval x (G l) ≠ 0 := by
      intro l; fin_cases l
      · exact h0
      · exact h1
      · exact h2
    obtain ⟨hg0x, -, -⟩ := HG 0 x h0
    obtain ⟨-, -, hK⟩ := H0 x hg0x
    refine ⟨fun l => (HG l x (hl l)).2.1, ?_⟩
    intro y hy z
    rw [hK y hy z]
    congr 3
    funext l
    simp only [SeparatedResponse.F, Pi.neg_apply, map_neg, neg_div, neg_neg]
    exact (HG l x (hl l)).2.2

/-- **B2.10** (`lineStructure_resp`) from the conclusion of claim (1) and the separation of the
residual vector -/
theorem lineStructure_of_separation_t (MM : Lite m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (hsep : KappaIndep MM.T) : ∃ Rsp : SeparatedResponse m₁ m₂ m₃, IsLineResponse MM.T Rsp := by
  obtain ⟨Rsp, hres⟩ := exists_residualResponse_t MM hc1.2 hsep
  exact ⟨Rsp, isLineResponse_of_residual_t MM hc1.2 Rsp hres⟩


end Circle.Grid
