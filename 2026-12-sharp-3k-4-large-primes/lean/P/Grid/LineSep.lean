import P.Grid.LineLocal

/-!
# Grid/LineSep — the separated response from the separation of the residual vector

gradientoverlap.md l.141–172. From claim (1) (`jOf T genE = 0`), the separation hypothesis
`KappaIndep` (`Grid/LineLocal.lean`), the rationality of `κ` (`kappa_rational`) and its homogeneity
(`kappa_scale`), this file builds a `SeparatedResponse` `F = −κ` with `ResidualResponse`
(`exists_residualResponse`), hence the line structure (`lineStructure_of_separation`, the
conclusion of `lineStructure_resp`):

1. local representatives `N_l, D_l` (`local_rep`);
2. `N'(c x) D'(x) = c N'(x) D'(c x)` for `N' = N_l ∘ projE`, from `kappa_scale` on a dense set,
   then everywhere (a polynomial in `c` with infinitely many roots, then in `x`);
3. homogeneous components `N'_{d+1}, D'_d` (`component_mul_of_scaling`).
-/

open Matrix Module Finset MvPolynomial

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- the projection onto `E_l`, as polynomials in the variables of list `l` -/
def projLp (l : Fin 3) (a : Idx m₁ m₂ m₃) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  if listOf a = l then
    X a - C (1 / ((univ.filter fun w : Idx m₁ m₂ m₃ => listOf w = l).card : ℂ)) *
      ∑ w ∈ univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l), X w
  else 0

theorem eval_projLp (l : Fin 3) (x : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) (ha : listOf a = l) :
    eval x (projLp l a) = projE' x a := by
  unfold projLp
  rw [if_pos ha]
  simp only [map_sub, map_mul, eval_C, eval_X, map_sum]
  rw [projE'_apply', ha]
  ring

theorem vars_projLp (l : Fin 3) (a : Idx m₁ m₂ m₃) : ∀ b ∈ (projLp l a).vars, listOf b = l := by
  intro b hb
  unfold projLp at hb
  split_ifs at hb with ha
  · have h1 := (vars_sub_subset (p := X a) (q := _)) hb
    rcases Finset.mem_union.1 h1 with h | h
    · rw [vars_X, Finset.mem_singleton] at h; rw [h]; exact ha
    · have h2 := (vars_mul _ _) h
      rcases Finset.mem_union.1 h2 with h | h
      · rw [vars_C] at h; exact absurd h (Finset.notMem_empty b)
      · obtain ⟨w, hw, hbw⟩ := Finset.mem_biUnion.1 ((vars_sum_subset (t := _) (φ := fun w => (X w : MvPolynomial (Idx m₁ m₂ m₃) ℂ))) h)
        rw [vars_X, Finset.mem_singleton] at hbw
        rw [hbw]; exact (Finset.mem_filter.1 hw).2
  · rw [vars_0] at hb; exact absurd hb (Finset.notMem_empty b)

/-- `N(projE' x)` as a polynomial, for a polynomial local to list `l` -/
theorem eval_aeval_projLp {l : Fin 3} {N : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hN : IsLocal l N)
    (x : Idx m₁ m₂ m₃ → ℂ) : eval x (aeval (projLp l) N) = eval (projE' x) N := by
  rw [eval_aeval_sub]
  exact hN.eval_congr fun a ha => eval_projLp l x a ha

theorem IsLocal.projLp {l : Fin 3} {N : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hN : IsLocal l N) :
    IsLocal l (aeval (projLp l) N) :=
  hN.of_aeval _ fun a _ b hb => vars_projLp l a b hb

/-- scaling list `l` by `c` is `V + cW` -/
theorem lscale_update_eq (l : Fin 3) (c : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    lscale (Function.update 1 l c) x =
      (fun a => if listOf a = l then 0 else x a) + c • (fun a => if listOf a = l then x a else 0) := by
  funext a
  simp only [lscale, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_apply, Pi.one_apply]
  split_ifs <;> ring

/-- **homogeneous local representatives** of `κ_l` -/
theorem homog_rep (MM : MatchedMinimum m₁ m₂ m₃) (hsep : KappaIndep MM.T)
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
  obtain ⟨N, D, q, hN, hD, hq, Hq⟩ := local_rep MM hsep Wn Dd g0 hg0 H0 l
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
theorem exists_residualResponse (MM : MatchedMinimum m₁ m₂ m₃)
    (hj : jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0) (hsep : KappaIndep MM.T) :
    ∃ Rsp : SeparatedResponse m₁ m₂ m₃, ResidualResponse MM.T Rsp := by
  obtain ⟨Wn, Dd, -, g0, hg0, H0⟩ := kappa_rational MM hj
  choose num den G hnum hden hdenne hhom hG HG using homog_rep MM hsep Wn Dd g0 hg0 H0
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
theorem lineStructure_of_separation (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (hsep : KappaIndep MM.T) : ∃ Rsp : SeparatedResponse m₁ m₂ m₃, IsLineResponse MM.T Rsp := by
  obtain ⟨Rsp, hres⟩ := exists_residualResponse MM hc1.2 hsep
  exact ⟨Rsp, isLineResponse_of_residual MM hc1.2 Rsp hres⟩

end Circle.Grid
