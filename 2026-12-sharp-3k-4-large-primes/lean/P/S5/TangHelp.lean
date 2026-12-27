import P.S5.MovedB
import P.S5.RootAvoid
import P.S5.RankBridge
import P.S5.Dense

/-!
# S5/TangHelp — tools for the core of B5.8

* congruences: `rootPoly`, `jacPoly`, `evalZX` of a single-list polynomial only see that list;
* `rank_omegaAt_le`: the contraction has rank `≤ 2r` at every point (specialization of the generic
  rank), so rank `2r` at a point is equivalent to a nonzero minor of order `2r`;
* `minorPoly`: such a minor as a polynomial in `x` (for fixed `z`);
* `open_eval`: `q(X_ξ(t₀)) ≠ 0` persists under small changes of the coefficients;
* `move_step`: from a local onto statement for the values of one list at `t₀` (`moved_b`) and a
  witness, a nearby solution with `q(X(t₀)) ≠ 0` (density of the nonvanishing set);
* `fold_conditions`: finitely many achievable open conditions hold at once.
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

theorem onlyList_pderiv {l : Fin 3} {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList l f)
    (a : Idx m₁ m₂ m₃) : OnlyList l (MvPolynomial.pderiv (some a) f) := by
  intro c hc b hb
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hc
  have hc' : f.coeff (c + Finsupp.single (some a) 1) ≠ 0 := left_ne_zero_of_mul hc
  refine hf _ (MvPolynomial.mem_support_iff.mpr hc') b ?_
  simp only [Finsupp.add_apply]
  omega

theorem rootPoly_congr {l : Fin 3} {g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hg : OnlyList l g) (Q : ℕ)
    {Xf Xf' : Idx m₁ m₂ m₃ → ℂ[X]} (h : ∀ a, listOf a = l → Xf a = Xf' a) :
    rootPoly Q g Xf = rootPoly Q g Xf' := by
  unfold rootPoly
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  apply MvPolynomial.eval₂_congr
  intro i c hi hc
  cases i with
  | none => rfl
  | some a =>
    show Xf a = Xf' a
    exact h a (hg c (MvPolynomial.mem_support_iff.mpr hc) a (Finsupp.mem_support_iff.mp hi))

theorem jacPoly_congr {l : Fin 3} {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList l f) (Q : ℕ)
    {Xf Xf' : Idx m₁ m₂ m₃ → ℂ[X]} (h : ∀ a, listOf a = l → Xf a = Xf' a)
    (Y : Idx m₁ m₂ m₃ → ℂ[X]) : jacPoly Q f l Xf Y = jacPoly Q f l Xf' Y := by
  unfold jacPoly
  exact Finset.sum_congr rfl fun a _ => by rw [rootPoly_congr (onlyList_pderiv hf a) Q h]

theorem evalZX_congr_list' {l : Fin 3} {g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hg : OnlyList l g)
    (z : ℂ) {x x' : Idx m₁ m₂ m₃ → ℂ} (h : ∀ a, listOf a = l → x a = x' a) :
    evalZX (z, x) g = evalZX (z, x') g := evalZX_congr_list hg z h

/-- **the rank at a point is at most the generic rank** -/
theorem rank_omegaAt_le (T : Trio m₁ m₂ m₃) (z : ℂ) (hz : z ≠ 0) (x : Idx m₁ m₂ m₃ → ℂ) :
    (omegaAt T z x).rank ≤ twoR T := by
  classical
  by_contra hlt
  push Not at hlt
  have hs := (contract_altExtend_alt (fun i j k => z ^ (-(T.K i j k))) x).2
  obtain ⟨e, -, he⟩ := exists_principal_minor_ne_zero (omegaAt T z x) (fun v w => hs v w)
  set Xf : Idx m₁ m₂ m₃ → ℂ[X] := fun a => C (x a)
  have hx : evalFamily Xf z = x := by funext a; simp [Xf, evalFamily]
  have hev : (omegaT T 1 Xf).map (Polynomial.evalRingHom z) =
      (z ^ (kMax T).toNat) • omegaAt T z x := by
    have h := omegaT_eval T 1 Xf z hz
    rw [hx] at h
    simpa only [pow_one] using h
  have h1 : ((omegaT T 1 Xf).submatrix e e).det ≠ 0 := by
    intro h0
    have h := det_sub_map (Polynomial.evalRingHom z) (omegaT T 1 Xf) e
    rw [hev, det_sub_smul, h0, map_zero] at h
    exact he ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (pow_ne_zero _ hz)))
  have h2 : ((omegaPoly T).submatrix e e).det ≠ 0 := by
    intro h0
    apply h1
    have h := det_sub_map (MvPolynomial.aeval (R := ℂ) (fun o => Option.elim o (X ^ 1) Xf)).toRingHom
      (omegaPoly T) e
    rw [h0, map_zero] at h
    exact h
  have h3 : ((omegaGen T).submatrix e e).det ≠ 0 := by
    intro h0
    apply h2
    have h := det_sub_map (algebraMap (SZ m₁ m₂ m₃) (Kzx m₁ m₂ m₃)) (omegaPoly T) e
    rw [omegaPoly_map, det_sub_smul, h0, mul_zero] at h
    exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h.symm
  have h4 := le_rank_of_minor (omegaGen T) e h3
  have h5 : (omegaGen T).rank = twoR T := rfl
  omega

/-- `ω(z, x)` as a matrix of linear polynomials in `x` -/
def omegaPolyAt (T : Trio m₁ m₂ m₃) (z : ℂ) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (MvPolynomial (Idx m₁ m₂ m₃) ℂ) :=
  fun v w => ∑ u, MvPolynomial.C (T.tauZ z u v w) * MvPolynomial.X u

theorem omegaPolyAt_map (T : Trio m₁ m₂ m₃) (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    (omegaPolyAt T z).map (MvPolynomial.eval x) = omegaAt T z x := by
  ext v w
  simp [omegaPolyAt, omegaAt, contract, mul_comm]

/-- a minor of `ω(z, x)` as a polynomial in `x` -/
def minorPoly (T : Trio m₁ m₂ m₃) (z : ℂ) {k : ℕ} (e : Fin k → Idx m₁ m₂ m₃) :
    MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  ((omegaPolyAt T z).submatrix e e).det

theorem eval_minorPoly (T : Trio m₁ m₂ m₃) (z : ℂ) {k : ℕ} (e : Fin k → Idx m₁ m₂ m₃)
    (x : Idx m₁ m₂ m₃ → ℂ) :
    MvPolynomial.eval x (minorPoly T z e) = ((omegaAt T z x).submatrix e e).det := by
  rw [minorPoly, ← omegaPolyAt_map T z x]
  exact (det_sub_map (MvPolynomial.eval x) _ e).symm

theorem rank_eq_of_minor (T : Trio m₁ m₂ m₃) (z : ℂ) (hz : z ≠ 0) (x : Idx m₁ m₂ m₃ → ℂ)
    (e : Fin (twoR T) → Idx m₁ m₂ m₃) (h : ((omegaAt T z x).submatrix e e).det ≠ 0) :
    (omegaAt T z x).rank = twoR T :=
  le_antisymm (rank_omegaAt_le T z hz x) (le_rank_of_minor _ e h)

theorem exists_minor_of_rank (T : Trio m₁ m₂ m₃) (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ)
    (h : (omegaAt T z x).rank = twoR T) :
    ∃ e : Fin (twoR T) → Idx m₁ m₂ m₃, ((omegaAt T z x).submatrix e e).det ≠ 0 := by
  classical
  have hs := (contract_altExtend_alt (fun i j k => z ^ (-(T.K i j k))) x).2
  obtain ⟨e, -, he⟩ := exists_principal_minor_ne_zero (omegaAt T z x) (fun v w => hs v w)
  refine ⟨fun k => e (finCongr h.symm k), ?_⟩
  have : (omegaAt T z x).submatrix (fun k => e (finCongr h.symm k)) (fun k => e (finCongr h.symm k)) =
      ((omegaAt T z x).submatrix e e).submatrix (finCongr h.symm) (finCongr h.symm) := rfl
  rw [this, det_submatrix_equiv_self]
  exact he

theorem exists_pos_le_fintype {ι : Type*} [Fintype ι] (δs : ι → ℝ) (h : ∀ i, 0 < δs i) :
    ∃ δ > 0, ∀ i, δ ≤ δs i := by
  classical
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · exact ⟨Finset.univ.inf' hne δs, (Finset.lt_inf'_iff hne).mpr fun i _ => h i,
      fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  · exact ⟨1, one_pos, fun i => absurd ⟨i, Finset.mem_univ i⟩ hne⟩

/-- **openness** of `q(X_ξ(t₀)) ≠ 0` in the coefficients -/
theorem open_eval (lo hi : Idx m₁ m₂ m₃ → ℤ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ) (t₀ : ℂ)
    (q : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (h : MvPolynomial.eval (evalFamily (digitFamily lo hi ξ) t₀) q ≠ 0) :
    ∃ ρ > 0, ∀ ξ' : Idx m₁ m₂ m₃ → ℤ → ℂ, (∀ a u, ‖ξ' a u - ξ a u‖ < ρ) →
      MvPolynomial.eval (evalFamily (digitFamily lo hi ξ') t₀) q ≠ 0 := by
  let F : (digs lo hi → ℂ) → ℂ := fun c =>
    MvPolynomial.eval (evalFamily (digitFamily lo hi (coefAdd ξ c)) t₀) q
  have hF : Continuous F := by
    have h1 := (continuous_snd.comp (continuous_markedPt lo hi 1 ξ t₀)).comp
      (continuous_id.prodMk (continuous_const (y := (0 : ℂ))))
    refine (MvPolynomial.continuous_eval q).comp (h1.congr fun c => ?_)
    simp
  have hF0 : F 0 ≠ 0 := by simp only [F, coefAdd_zero]; exact h
  obtain ⟨ρ, hρ, hc⟩ := Metric.continuousAt_iff.mp hF.continuousAt ‖F 0‖ (norm_pos_iff.mpr hF0)
  refine ⟨ρ, hρ, fun ξ' hξ' => ?_⟩
  have hd : dist (diffOf (lo := lo) (hi := hi) ξ' ξ) 0 < ρ := by
    rw [dist_zero_right, pi_norm_lt_iff hρ]
    exact fun d => hξ' _ _
  have h2 := hc hd
  have hF' : F (diffOf (lo := lo) (hi := hi) ξ' ξ) =
      MvPolynomial.eval (evalFamily (digitFamily lo hi ξ') t₀) q := by
    simp only [F, digitFamily_diffOf]
  rw [hF', dist_eq_norm] at h2
  intro hz
  rw [hz, zero_sub, norm_neg] at h2
  exact lt_irrefl _ h2

theorem eval_aeval_subst {σ : Type*} (g : σ → MvPolynomial σ ℂ) (x : σ → ℂ)
    (q : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (MvPolynomial.aeval g q) = MvPolynomial.eval (fun a => MvPolynomial.eval x (g a)) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

/-- **one move**: from local surjectivity of the values of list `j` at `t₀` and a witness that agrees
with the current values off list `j`, a nearby solution where `q(X(t₀)) ≠ 0` -/
theorem move_step (lo hi : Idx m₁ m₂ m₃ → ℤ) (Q : ℕ) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    {m : ℕ} (t : Fin m → ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ) (j : Fin 3) (t₀ : ℂ)
    (hm : ∀ ε'' > 0, ∃ δ > 0, ∀ w : Idx m₁ m₂ m₃ → ℂ,
      (∀ a, listOf a = j → ‖w a - (digitFamily lo hi ξ a).eval t₀‖ < δ) →
      ∃ ξ' : Idx m₁ m₂ m₃ → ℤ → ℂ, MarkedSystem f Q m lo hi t ξ' ∧
        (∀ a u, listOf a ≠ j → ξ' a u = ξ a u) ∧
        (∀ a, listOf a = j → (digitFamily lo hi ξ' a).eval t₀ = w a) ∧
        (∀ a u, u ∉ Finset.Icc (lo a) (hi a) → ξ' a u = ξ a u) ∧
        ∀ a u, ‖ξ' a u - ξ a u‖ < ε'')
    (q : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (w0 : Idx m₁ m₂ m₃ → ℂ)
    (hw0 : ∀ a, listOf a ≠ j → w0 a = (digitFamily lo hi ξ a).eval t₀)
    (hq : MvPolynomial.eval w0 q ≠ 0) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ ξ' : Idx m₁ m₂ m₃ → ℤ → ℂ, MarkedSystem f Q m lo hi t ξ' ∧
      (∀ a u, listOf a ≠ j → ξ' a u = ξ a u) ∧
      (∀ a u, u ∉ Finset.Icc (lo a) (hi a) → ξ' a u = ξ a u) ∧
      (∀ a u, ‖ξ' a u - ξ a u‖ < ρ) ∧
      MvPolynomial.eval (evalFamily (digitFamily lo hi ξ') t₀) q ≠ 0 := by
  classical
  obtain ⟨δ, hδ, hw⟩ := hm ρ hρ
  set cur := evalFamily (digitFamily lo hi ξ) t₀ with hcur
  let qj := MvPolynomial.aeval
    (fun a => if listOf a = j then MvPolynomial.X a else MvPolynomial.C (cur a)) q
  have hqj : ∀ x, MvPolynomial.eval x qj =
      MvPolynomial.eval (fun a => if listOf a = j then x a else cur a) q := by
    intro x
    rw [eval_aeval_subst]
    refine congrArg (fun y => MvPolynomial.eval y q) (funext fun a => ?_)
    split_ifs <;> simp
  have hqj0 : qj ≠ 0 := by
    intro h0
    have h1 := hqj w0
    rw [h0, map_zero] at h1
    apply hq
    rw [h1]
    refine congrArg (fun y => MvPolynomial.eval y q) (funext fun a => ?_)
    split_ifs with ha
    · rfl
    · exact hw0 a ha
  obtain ⟨x, hx, hxq⟩ := exists_near_eval_ne_zero qj hqj0 cur hδ
  let w : Idx m₁ m₂ m₃ → ℂ := fun a => if listOf a = j then x a else cur a
  obtain ⟨ξ', hsys, hoff, hval, hdig, hcl⟩ := hw w (fun a ha => by
    simp only [w, if_pos ha]; exact hx a)
  refine ⟨ξ', hsys, hoff, hdig, hcl, ?_⟩
  have hX : evalFamily (digitFamily lo hi ξ') t₀ = w := by
    funext a
    by_cases ha : listOf a = j
    · exact hval a ha
    · have : digitFamily lo hi ξ' a = digitFamily lo hi ξ a := by
        simp only [digitFamily, hoff a _ ha]
      simp only [evalFamily, this, w, if_neg ha, hcur]
  rw [hX]
  rw [hqj] at hxq
  exact hxq

/-- **finitely many achievable open conditions hold at once** -/
theorem fold_conditions {S X : Type*} (Inv : S → Prop) (close : S → S → ℝ → Prop)
    (Cond : X → S → Prop)
    (hmono : ∀ s' s ρ ρ', close s' s ρ → ρ ≤ ρ' → close s' s ρ')
    (hopen : ∀ x s, Inv s → Cond x s → ∃ ρ > 0, ∀ s', close s' s ρ → Cond x s')
    (hach : ∀ x s, Inv s → ∀ ρ > 0, ∃ s', Inv s' ∧ close s' s ρ ∧ Cond x s')
    (F : Finset X) (s : S) (hs : Inv s) : ∃ s', Inv s' ∧ ∀ x ∈ F, Cond x s' := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨s, hs, by simp⟩
  | insert x F hx ih =>
    obtain ⟨s1, hs1, hc1⟩ := ih
    have hρ : ∀ y : F, ∃ ρ > 0, ∀ s', close s' s1 ρ → Cond y s' := fun y =>
      hopen y s1 hs1 (hc1 y y.2)
    choose ρ hρpos hρ using hρ
    obtain ⟨ρ0, hρ0, hle⟩ := exists_pos_le_fintype ρ hρpos
    obtain ⟨s2, hs2, hcl, hx2⟩ := hach x s1 hs1 ρ0 hρ0
    refine ⟨s2, hs2, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx2
    · exact hρ ⟨y, hy⟩ s2 (hmono _ _ _ _ hcl (hle ⟨y, hy⟩))

end Circle.S5c
