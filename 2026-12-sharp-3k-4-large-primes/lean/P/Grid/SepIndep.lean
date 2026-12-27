import P.Grid.SepGeneric

/-!
# Grid/SepIndep — the separation of the residual vector (step S6 and `KappaIndep`)

`quot_const`: for one-variable polynomials with `n' d = n d'` and `d(0) ≠ 0`, `n · d(0) = n(0) · d`
(otherwise `h = n d(0) − n(0) d = X^m h₁` with `m ≥ 1`, `h₁(0) ≠ 0`, and `h' d − h d' = 0` gives
`m h₁(0) d(0) = 0`). `const_line`: by `sep_deriv`, along a line `e + t w` in `E` with `w` supported on
list `k ≠ l`, the polynomial `n' d − n d'` (`n = N_l(e + tw)`, `d = D(e + tw)`) vanishes wherever
`d ≠ 0`, hence identically, so `N_l/D` takes the same value at `e` and `e + w`.

`kappaIndep_holds`: **the separation step** `KappaIndep MM.T` (the hypothesis of
`claim3Large_of_separation` and `lineStructure_of_separation`), from `j(genE) = 0` (claim (1)): pass from
`projE' x` to `projE'(mixV l x y)` in two moves, one list at a time.
-/

open Finset Matrix Module MvPolynomial

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

section Univariate

open Polynomial in
theorem quot_const (n d : ℂ[X]) (hd : d.eval 0 ≠ 0)
    (h : derivative n * d = n * derivative d) :
    n * Polynomial.C (d.eval 0) = Polynomial.C (n.eval 0) * d := by
  set h₀ := n * Polynomial.C (d.eval 0) - Polynomial.C (n.eval 0) * d
  have hder : derivative h₀ * d = h₀ * derivative d := by
    simp only [h₀, derivative_sub, derivative_mul, Polynomial.derivative_C, mul_zero, add_zero,
      zero_mul, zero_add]
    linear_combination Polynomial.C (d.eval 0) * h
  have h0 : h₀.eval 0 = 0 := by
    simp only [h₀, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring
  by_contra hne
  have hne' : h₀ ≠ 0 := fun h' => hne (sub_eq_zero.1 h')
  obtain ⟨q, hq, hqd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h₀ hne' 0
  have hm : 0 < h₀.rootMultiplicity 0 := (rootMultiplicity_pos hne').2 h0
  obtain ⟨m, hm'⟩ : ∃ m, h₀.rootMultiplicity 0 = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  rw [hm', map_zero, sub_zero] at hq
  rw [map_zero, sub_zero, X_dvd_iff, coeff_zero_eq_eval_zero] at hqd
  rw [hq] at hder
  simp only [derivative_mul, derivative_X_pow] at hder
  have hfac : (Polynomial.X : ℂ[X]) ^ m * (Polynomial.C ((m : ℂ) + 1) * q * d +
      Polynomial.X * (derivative q * d - q * derivative d)) = 0 := by
    rw [← sub_eq_zero] at hder
    rw [← hder]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hfac2 := (mul_eq_zero.1 hfac).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
  have := congrArg (Polynomial.eval 0) hfac2
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    zero_mul, add_zero, Polynomial.eval_zero] at this
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  exact hqd (by simpa [hm1, hd] using this)

end Univariate

theorem lineAeval_comp (V W : Idx m₁ m₂ m₃ → ℂ) (t₀ : ℂ) (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    (lineAeval V W p).comp (Polynomial.X + Polynomial.C t₀) = lineAeval (V + t₀ • W) W p := by
  rw [Polynomial.comp_eq_aeval, lineAeval, lineAeval]
  change ((Polynomial.aeval (Polynomial.X + Polynomial.C t₀)).comp
    (aeval fun a => Polynomial.C (V a) + Polynomial.X * Polynomial.C (W a))) p = _
  rw [comp_aeval]
  refine congrArg (fun φ => aeval φ p) (funext fun a => ?_)
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Polynomial.algebraMap_eq, map_add, map_mul]
  ring

theorem lineAeval_deriv_at (V W : Idx m₁ m₂ m₃ → ℂ) (t₀ : ℂ) (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    (lineAeval V W p).derivative.eval t₀ =
      ∑ a, eval (V + t₀ • W) (pderiv a p) * W a := by
  rw [← lineAeval_deriv, ← lineAeval_comp, Polynomial.derivative_comp]
  simp

/-- **`N_l/D` is constant along lines of `E` in the directions of another list** (step S6) -/
theorem const_line (MM : MatchedMinimum m₁ m₂ m₃) (K : KappaRep MM.T) {l k : Fin 3} (hlk : l ≠ k)
    (e w : Idx m₁ m₂ m₃ → ℂ) (he : e ∈ zeroSum) (hw : w ∈ zeroSum)
    (hwk : ∀ a, listOf a ≠ k → w a = 0) (hD0 : eval e K.D ≠ 0) (hD1 : eval (e + w) K.D ≠ 0) :
    eval (e + w) (K.N l) / eval (e + w) K.D = eval e (K.N l) / eval e K.D := by
  set n := lineAeval e w (K.N l)
  set d := lineAeval e w K.D
  have hd0 : d.eval 0 = eval e K.D := by rw [lineAeval_eval]; simp
  have hn0 : n.eval 0 = eval e (K.N l) := by rw [lineAeval_eval]; simp
  have hd1 : d.eval 1 = eval (e + w) K.D := by rw [lineAeval_eval]; simp
  have hn1 : n.eval 1 = eval (e + w) (K.N l) := by rw [lineAeval_eval]; simp
  have hdne : d ≠ 0 := fun h => hD0 (by rw [← hd0, h, Polynomial.eval_zero])
  have hzero : (Polynomial.derivative n * d - n * Polynomial.derivative d) * d = 0 := by
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_zero]
    by_cases ht : d.eval t = 0
    · rw [ht, mul_zero]
    have het : e + t • w ∈ zeroSum := add_mem he (Submodule.smul_mem _ t hw)
    have hDt : eval (e + t • w) K.D ≠ 0 := by rw [← lineAeval_eval]; exact ht
    have hZ := sep_deriv MM K hlk (e + t • w) het hDt w hw hwk
    rw [lineAeval_deriv_at, lineAeval_deriv_at, lineAeval_eval, lineAeval_eval]
    simp only [Zv] at hZ
    have : (∑ a, eval (e + t • w) (pderiv a (K.N l)) * w a) * eval (e + t • w) K.D -
        eval (e + t • w) (K.N l) * ∑ a, eval (e + t • w) (pderiv a K.D) * w a =
        ∑ a, w a * (eval (e + t • w) (pderiv a (K.N l)) * eval (e + t • w) K.D -
          eval (e + t • w) (K.N l) * eval (e + t • w) (pderiv a K.D)) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, hZ, zero_mul]
  have hrel := (mul_eq_zero.1 hzero).resolve_right hdne
  have hq := quot_const n d (by rw [hd0]; exact hD0) (sub_eq_zero.1 hrel)
  have h1 := congrArg (Polynomial.eval 1) hq
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at h1
  rw [hn1, hd0, hn0, hd1] at h1
  field_simp
  linear_combination h1

/-- list `l` from `x`, the other lists from `y`, as polynomials in `z = (x, y)` -/
def mixSub (l : Fin 3) : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ :=
  fun a => if listOf a = l then X (Sum.inl a) else X (Sum.inr a)

theorem eval_mixSub (l : Fin 3) (z : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ)
    (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    eval z (aeval (mixSub l) p) = eval (mixV l (fun a => z (Sum.inl a)) (fun a => z (Sum.inr a))) p := by
  rw [eval_aeval_sub]
  refine congrArg (fun v => eval v p) (funext fun a => ?_)
  simp only [mixSub, mixV]
  split_ifs <;> simp

theorem mixSub_ne {l : Fin 3} {p : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hp : p ≠ 0) :
    aeval (mixSub l) p ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero'' p hp
  intro h
  apply hx₀
  have := congrArg (eval (Sum.elim x₀ x₀)) h
  rw [eval_mixSub, map_zero] at this
  rw [← this]
  refine congrArg (fun v => eval v p) (funext fun a => ?_)
  simp [mixV]

theorem mixV_mem {l : Fin 3} {x y : Idx m₁ m₂ m₃ → ℂ} (hx : x ∈ zeroSum) (hy : y ∈ zeroSum) :
    mixV l x y ∈ zeroSum := by
  rw [mem_zeroSum_iff] at hx hy ⊢
  intro k
  rw [listSum_eq_filter']
  by_cases hk : k = l
  · rw [Finset.sum_congr rfl fun a ha => by
      rw [mixV, if_pos ((Finset.mem_filter.1 ha).2.trans hk)], ← listSum_eq_filter']
    exact hx k
  · rw [Finset.sum_congr rfl fun a ha => by
      rw [mixV, if_neg (fun h => hk ((Finset.mem_filter.1 ha).2.symm.trans h))],
      ← listSum_eq_filter']
    exact hy k

/-- **the separation of the residual vector** (gradientoverlap.md l.141–166; w1-rank.tex,
Lemma `lem:separation`), from claim (1) -/
theorem kappaIndep_holds (MM : MatchedMinimum m₁ m₂ m₃)
    (hj : jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0) : KappaIndep MM.T := by
  have h₁ : 0 < m₁ := by have := MM.counts.1; omega
  have h₂ : 0 < m₂ := by have := MM.counts.2.1; omega
  have h₃ : 0 < m₃ := by have := MM.counts.2.2; omega
  obtain ⟨K⟩ := exists_kappaRep MM hj
  intro l
  obtain ⟨k₁, hk₁l, k₂, hk₂l, hk₁₂, hall⟩ : ∃ k₁, k₁ ≠ l ∧ ∃ k₂, k₂ ≠ l ∧ k₁ ≠ k₂ ∧
      ∀ a : Fin 3, a = l ∨ a = k₁ ∨ a = k₂ := by
    revert l; decide
  refine ⟨rename Sum.inl K.g * aeval (mixSub l) K.g * rename Sum.swap (aeval (mixSub k₂) K.D),
    mul_ne_zero (mul_ne_zero
      ((rename_injective _ Sum.inl_injective).ne_iff' (map_zero _) |>.2 K.g_ne)
      (mixSub_ne K.g_ne))
      ((rename_injective _ Sum.swap_injective).ne_iff' (map_zero _) |>.2 (mixSub_ne K.D_ne)), ?_⟩
  intro z hz κ κ' hκ hκ'
  simp only [map_mul, mul_ne_zero_iff, eval_rename, eval_mixSub, Function.comp_apply,
    Sum.swap_inl, Sum.swap_inr] at hz
  obtain ⟨⟨hgx, hgm⟩, hD1⟩ := hz
  set x := fun a => z (Sum.inl a)
  set y := fun a => z (Sum.inr a)
  have hx : z ∘ Sum.inl = x := rfl
  rw [hx] at hgx
  obtain ⟨hDx, hJx, hKx⟩ := K.spec x hgx
  obtain ⟨hDm, hJm, hKm⟩ := K.spec _ hgm
  -- the residual vectors are `−N/D`
  have e' := kappa_unique h₁ h₂ h₃ (dot_contract_self MM.T _) hJx hκ' hKx
  have e := kappa_unique h₁ h₂ h₃ (dot_contract_self MM.T _) hJm hκ hKm
  rw [e, e']
  simp only [neg_inj]
  -- the three points of `E`
  set e₀ := projE' x
  set e₁ := mixV k₂ (projE' y) (projE' x)
  set e₂ := mixV l (projE' x) (projE' y)
  have he₀ : e₀ ∈ zeroSum := projE'_mem x
  have he₁ : e₁ ∈ zeroSum := mixV_mem (projE'_mem y) (projE'_mem x)
  have he₂ : e₂ ∈ zeroSum := mixV_mem (projE'_mem x) (projE'_mem y)
  have hp₁ : projE' (mixV k₂ y x) = e₁ := projE'_mixV k₂ y x
  have hp₂ : projE' (mixV l x y) = e₂ := projE'_mixV l x y
  have hD₀ : eval e₀ K.D ≠ 0 := by rw [K.D_inv]; exact hDx
  have hD₁ : eval e₁ K.D ≠ 0 := by rw [← hp₁, K.D_inv]; exact hD1
  have hD₂ : eval e₂ K.D ≠ 0 := by rw [← hp₂, K.D_inv]; exact hDm
  -- first move: list `k₂`
  have hw₁ : e₁ - e₀ ∈ zeroSum := sub_mem he₁ he₀
  have hw₁k : ∀ a, listOf a ≠ k₂ → (e₁ - e₀) a = 0 := by
    intro a ha; simp [e₁, e₀, mixV, ha]
  have c1 := const_line MM K (Ne.symm hk₂l) e₀ (e₁ - e₀) he₀ hw₁ hw₁k hD₀
    (by rw [add_sub_cancel]; exact hD₁)
  rw [add_sub_cancel] at c1
  -- second move: list `k₁`
  have hw₂ : e₂ - e₁ ∈ zeroSum := sub_mem he₂ he₁
  have hw₂k : ∀ a, listOf a ≠ k₁ → (e₂ - e₁) a = 0 := by
    intro a ha
    rcases hall (listOf a) with h | h | h
    · simp [e₂, e₁, mixV, h, hk₂l.symm]
    · exact absurd h ha
    · simp [e₂, e₁, mixV, h, hk₂l]
  have c2 := const_line MM K (Ne.symm hk₁l) e₁ (e₂ - e₁) he₁ hw₂ hw₂k hD₁
    (by rw [add_sub_cancel]; exact hD₂)
  rw [add_sub_cancel] at c2
  rw [← K.N_inv, ← K.D_inv, hp₂, c2, c1, K.N_inv, K.D_inv]

end Circle.Grid
