import P.S45.PTransTan
import P.S45.PTransAlg
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# S45/PTransGen — `ProjTransversal` for an irreducible projected equation of a focal chart

`projTransversal : IsFocalChart T Rsp G → IsProjEq (G.graphPoints T) l f → Irreducible f → ProjTransversal G T f l`
(the named input of `BranchLibTrans`; w2-a6.tex `prop:w2-planes` (b), l.1017–1019), in the polynomial-generic shape
of `exists_chartOpen`.

Route (no order of vanishing in `t`, no identity theorem):
* `PTransTan.transAt_of_ne`: `TransAt` holds at chart points where some `∂_a f` is nonzero;
* some `∂_a f ≠ 0` (else `f(z, x) = f(z, 0)` has infinitely many roots `z = e^s`), `a` in list `l`, `f ∤ ∂_a f`;
* `PTransAlg.exists_bezout`: `A f + B ∂_a f = r ≠ 0` with `r` free of `x_a`; `r = (z − 1)^e r₁`, `(z − 1) ∤ r₁`, so
  `r₁(1, w₀) ≠ 0` for some `w₀`, which may be moved in the coordinate `a` to have zero sum on list `l`;
* `c(x) = r₁(1, [projE' x on list l, w₀ elsewhere])` is a nonzero polynomial; where `c(x) ≠ 0`, continuity gives
  `r₁ ≠ 0` at `(e^t, [e^{tb} y(t, v) on list l, w₀ elsewhere])` near `(0, projE' x)`; there, for `t ≠ 0`, `r ≠ 0`,
  and `f = 0`, so `∂_a f ≠ 0` at the graph point (`f`, `∂_a f` involve list `l` only).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace PTrans

/-! ### polynomial lemmas -/

section Poly

variable {σ τ : Type*}

theorem eval_bind (g : σ → MvPolynomial τ ℂ) (x : τ → ℂ) (p : MvPolynomial σ ℂ) :
    eval x (aeval g p) = eval (fun i => eval x (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

/-- a polynomial with `∂_u q = 0` does not depend on `x_u` -/
theorem eval_update_of_pderiv [Fintype σ] [DecidableEq σ] {u : σ} {q : MvPolynomial σ ℂ} (hq : pderiv u q = 0)
    (x : σ → ℂ) (s : ℂ) : eval (Function.update x u s) q = eval x q := by
  have hd : ∀ s : ℂ, HasDerivAt (fun s => eval (Function.update x u s) q) 0 s := by
    intro s
    have h := BranchLib.hasDerivAt_eval q (y := fun s => Function.update x u s)
      (y' := fun j => if j = u then 1 else 0) (s := s) (fun j => by
        by_cases hj : j = u
        · subst hj; simpa using hasDerivAt_id' s
        · simpa [hj] using hasDerivAt_const s (x j))
    have h0 : ∑ j, eval (Function.update x u s) (pderiv j q) * (if j = u then (1 : ℂ) else 0) = 0 := by
      rw [Finset.sum_eq_single u]
      · rw [hq]; simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [h0] at h
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s (x u)
  simpa using h

/-- the substitution `z ↦ 1` -/
def sub1 (p : MvPolynomial (Option σ) ℂ) : MvPolynomial (Option σ) ℂ :=
  aeval (fun o => Option.elim o 1 (fun b => X (some b))) p

theorem dvd_sub_sub1 (p : MvPolynomial (Option σ) ℂ) : (X none - C 1 : MvPolynomial (Option σ) ℂ) ∣ p - sub1 p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sub1]
  | add p q hp hq =>
    have : p + q - sub1 (p + q) = (p - sub1 p) + (q - sub1 q) := by simp [sub1]; ring
    rw [this]; exact dvd_add hp hq
  | mul_X p o hp =>
    have h1 : p * X o - sub1 (p * X o) = (p - sub1 p) * X o + sub1 p * (X o - sub1 (X o)) := by
      simp [sub1]; ring
    rw [h1]
    refine dvd_add (Dvd.dvd.mul_right hp _) (Dvd.dvd.mul_left ?_ _)
    cases o with
    | none => simp [sub1]
    | some b => simp [sub1]

/-- a polynomial not divisible by `z − 1` is nonzero somewhere on `z = 1` -/
theorem exists_eval_one_ne {p : MvPolynomial (Option σ) ℂ}
    (hp : ¬ (X none - C 1 : MvPolynomial (Option σ) ℂ) ∣ p) :
    ∃ w : σ → ℂ, eval (fun o => Option.elim o 1 w) p ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hp
  have h0 : sub1 p = 0 := by
    apply MvPolynomial.funext
    intro x
    have hx : (fun o : Option σ => eval x (Option.elim o (1 : MvPolynomial (Option σ) ℂ) (fun b => X (some b)))) =
        fun o => Option.elim o 1 (fun b => x (some b)) := by
      funext o
      cases o <;> simp
    rw [sub1, eval_bind, map_zero, hx]
    exact hcon _
  simpa [h0] using dvd_sub_sub1 p

theorem not_isUnit_Z : ¬ IsUnit (X none - C 1 : MvPolynomial (Option σ) ℂ) := by
  intro h
  have := h.map (eval (fun _ : Option σ => (1 : ℂ)))
  simp at this

/-- the polynomial `f(z, 0)` in `z` -/
def toP (f : MvPolynomial (Option σ) ℂ) : Polynomial ℂ :=
  aeval (fun o : Option σ => Option.elim o Polynomial.X 0) f

theorem eval_toP (f : MvPolynomial (Option σ) ℂ) (z : ℂ) :
    (toP f).eval z = eval (fun o => Option.elim o z 0) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [toP]
  | add p q hp hq => simp only [toP, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p o hp =>
    simp only [toP, map_mul, Polynomial.eval_mul, aeval_X, eval_X] at hp ⊢
    rw [hp]
    cases o <;> simp

/-- with all `∂_a f = 0`, `f` depends on `z` only -/
theorem eval_of_pderiv_zero [Fintype σ] [DecidableEq σ] {f : MvPolynomial (Option σ) ℂ}
    (h : ∀ a : σ, pderiv (some a) f = 0) (z : ℂ) (x : σ → ℂ) :
    eval (fun o => Option.elim o z x) f = eval (fun o => Option.elim o z 0) f := by
  have hd : ∀ s : ℂ, HasDerivAt (fun s : ℂ => eval (fun o => Option.elim o z (s • x)) f) 0 s := by
    intro s
    have h1 := BranchLib.hasDerivAt_eval f (y := fun s o => Option.elim o z (s • x))
      (y' := fun o => Option.elim o 0 x) (s := s) (fun o => by
        cases o with
        | none => exact hasDerivAt_const _ _
        | some a => simpa using (hasDerivAt_id' s).mul_const (x a))
    have h0 : ∑ o, eval (fun o => Option.elim o z (s • x)) (pderiv o f) * Option.elim o 0 x = 0 := by
      rw [Fintype.sum_option]
      simp [h]
    rwa [h0] at h1
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) 1 0
  simpa using hc

theorem support_pderiv {i : σ} {p : MvPolynomial σ ℂ} {m : σ →₀ ℕ} (hm : m ∈ (pderiv i p).support) :
    m + Finsupp.single i 1 ∈ p.support := by
  classical
  rw [mem_support_iff, coeff_pderiv] at hm
  exact mem_support_iff.2 (left_ne_zero_of_mul hm)

end Poly

/-! ### the chart -/

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3}

theorem onlyList_pderiv (hf : OnlyList l f) (a : Idx m₁ m₂ m₃) : OnlyList l (pderiv (some a) f) := by
  intro c hc b hb
  refine hf _ (support_pderiv hc) b ?_
  simp only [FunLike.coe_add, Pi.add_apply]
  omega

theorem eval_congr_onlyList (hf : OnlyList l f) {x x' : ZX m₁ m₂ m₃ → ℂ} (h0 : x none = x' none)
    (h : ∀ b, listOf b = l → x (some b) = x' (some b)) : eval x f = eval x' f := by
  change eval₂ (RingHom.id ℂ) x f = eval₂ (RingHom.id ℂ) x' f
  apply eval₂_congr
  intro i c hi hc
  cases i with
  | none => exact h0
  | some b => exact h b (hf c (mem_support_iff.2 hc) b (Finsupp.mem_support_iff.1 hi))

/-- list `l` from `u`, the other lists from `w` -/
def mix (l : Fin 3) (u w : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ := fun b => if listOf b = l then u b else w b

/-- `projE'` as polynomials -/
def projPoly (b : Idx m₁ m₂ m₃) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  X b - C ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf b)).card : ℂ)⁻¹ *
    ∑ w ∈ Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf b), X w

theorem eval_projPoly (x : Idx m₁ m₂ m₃ → ℂ) (b : Idx m₁ m₂ m₃) : eval x (projPoly b) = projE' x b := by
  simp only [projPoly, projE', map_sub, map_mul, eval_X, eval_C, map_sum]
  rw [div_eq_inv_mul]

/-- the generic polynomial: `r₁(1, [projE' x on list l, w₀ elsewhere])` -/
def cPoly (l : Fin 3) (w₀ : Idx m₁ m₂ m₃ → ℂ) (r₁ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o 1 (fun b => if listOf b = l then projPoly b else C (w₀ b))) r₁

theorem eval_cPoly (l : Fin 3) (w₀ : Idx m₁ m₂ m₃ → ℂ) (r₁ : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (x : Idx m₁ m₂ m₃ → ℂ) :
    eval x (cPoly l w₀ r₁) = eval (fun o => Option.elim o 1 (mix l (projE' x) w₀)) r₁ := by
  have hx : (fun o : ZX m₁ m₂ m₃ => eval x (Option.elim o (1 : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
      (fun b => if listOf b = l then projPoly b else C (w₀ b)))) =
      fun o => Option.elim o 1 (mix l (projE' x) w₀) := by
    funext o
    cases o with
    | none => simp
    | some b =>
      by_cases hb : listOf b = l
      · simp [mix, hb, eval_projPoly]
      · simp [mix, hb]
  rw [cPoly, eval_bind, hx]

theorem exp_ne_one {t : ℂ} (h0 : t ≠ 0) (h1 : ‖t‖ < 1) : Complex.exp t ≠ 1 := by
  intro h
  have h2 := Complex.norm_exp_sub_one_sub_id_le h1.le
  rw [h, sub_self, zero_sub, norm_neg] at h2
  have h3 := norm_pos_iff.2 h0
  nlinarith

/-- some `∂_a f ≠ 0` -/
theorem exists_pderiv_ne (hG : IsFocalChart T Rsp G) (hf0 : ∀ pt ∈ G.graphPoints T, evalZX pt f = 0)
    (hne : f ≠ 0) : ∃ a : Idx m₁ m₂ m₃, pderiv (some a) f ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hne
  have hroot : ∀ s : ℝ, s ∈ Set.Ioo (0 : ℝ) G.ε → (toP f).IsRoot (Complex.exp (s : ℂ)) := by
    intro s hs
    have hpt : G.Pt (s : ℂ) G.v₀ := by
      refine ⟨?_, ?_, hG.1, ?_⟩
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.1
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2
      · rw [sub_self, norm_zero]; exact hG.2.2.1
    have h1 := graph_zero hf0 hpt
    rw [Polynomial.IsRoot, eval_toP, ← eval_of_pderiv_zero hcon _ (scl T (s : ℂ) (G.y (s : ℂ) G.v₀))]
    exact h1
  have hinj : Set.InjOn (fun s : ℝ => Complex.exp (s : ℂ)) (Set.Ioo (0 : ℝ) G.ε) := by
    intro s _ s' _ h
    simp only [← Complex.ofReal_exp] at h
    exact Real.exp_injective (Complex.ofReal_injective h)
  have hinf : Set.Infinite {z | (toP f).IsRoot z} :=
    ((Set.Ioo_infinite hG.2.1).image hinj).mono (by rintro _ ⟨s, hs, rfl⟩; exact hroot s hs)
  have hP : toP f = 0 := Polynomial.eq_zero_of_infinite_isRoot _ hinf
  apply MvPolynomial.funext
  intro x
  have hx : x = fun o => Option.elim o (x none) (fun b => x (some b)) := by
    funext o; cases o <;> rfl
  rw [hx, eval_of_pderiv_zero hcon, ← eval_toP, hP]
  simp

/-- **`ProjTransversal` for an irreducible projected equation** (w2-a6 `prop:w2-planes` (b), first sentence) -/
theorem projTransversal (hG : IsFocalChart T Rsp G) (hf : IsProjEq (G.graphPoints T) l f)
    (hirr : Irreducible f) : BranchLib.ProjTransversal G T f l := by
  classical
  have hf0 : ∀ pt ∈ G.graphPoints T, evalZX pt f = 0 := (hf.2 f hf.1).2 dvd_rfl
  obtain ⟨a, ha⟩ := exists_pderiv_ne hG hf0 hirr.ne_zero
  have hal : listOf a = l := by
    by_contra h
    exact ha (pderiv_eq_zero_of_onlyList hf.1 h)
  obtain ⟨A, B, r, hr, hru, hAB⟩ := exists_bezout (some a) f (pderiv (some a) f) hirr ha (PD.not_dvd_pderiv ha)
  obtain ⟨r₁, hfac, hnd⟩ := (FiniteMultiplicity.of_not_isUnit (not_isUnit_Z (σ := Idx m₁ m₂ m₃)) hr).exists_eq_pow_mul_and_not_dvd
  set Z : MvPolynomial (ZX m₁ m₂ m₃) ℂ := X none - C 1 with hZ
  set e := multiplicity Z r with he
  have hZe : Z ^ e ≠ 0 := fun h => hr (by rw [hfac, h, zero_mul])
  have hr₁u : pderiv (some a) r₁ = 0 := by
    have hZd : pderiv (some a) Z = 0 := by
      rw [hZ, map_sub, pderiv_C, sub_zero, pderiv_X_of_ne (by simp)]
    have h1 : pderiv (some a) (Z ^ e) = 0 := by
      rw [Derivation.leibniz_pow, hZd, smul_zero, smul_zero]
    rw [hfac, Derivation.leibniz, h1, smul_zero, add_zero, smul_eq_mul] at hru
    exact (mul_eq_zero.1 hru).resolve_left hZe
  obtain ⟨w₀, hw₀⟩ := exists_eval_one_ne hnd
  -- move `w₀` in the coordinate `a` to zero sum on list `l`
  set x₀ : Idx m₁ m₂ m₃ → ℂ := Function.update w₀ a (w₀ a - listSum l w₀) with hx₀
  have hx₀e : eval (fun o => Option.elim o 1 x₀) r₁ ≠ 0 := by
    have h1 : (fun o : ZX m₁ m₂ m₃ => Option.elim o (1 : ℂ) x₀) =
        Function.update (fun o => Option.elim o (1 : ℂ) w₀) (some a) (w₀ a - listSum l w₀) := by
      funext o
      cases o with
      | none => simp
      | some b =>
        by_cases hb : b = a
        · subst hb; simp [hx₀]
        · simp [hx₀, hb]
    rw [h1, eval_update_of_pderiv hr₁u]
    exact hw₀
  have hsum : ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), x₀ b = 0 := by
    have hmem : a ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hal⟩
    rw [hx₀, Finset.sum_update_of_mem hmem]
    have h2 : listSum l w₀ = w₀ a + ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l) \ {a}, w₀ b := by
      change ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), w₀ b = _
      rw [Finset.sdiff_singleton_eq_erase, Finset.add_sum_erase _ _ hmem]
    rw [h2]; ring
  have hmix : mix l (projE' x₀) w₀ = x₀ := by
    funext b
    by_cases hb : listOf b = l
    · simp only [mix, hb, ite_true, projE']
      rw [hsum, zero_div, sub_zero]
    · have hba : b ≠ a := fun h => hb (h ▸ hal)
      simp [mix, hb, hx₀, hba]
  refine ⟨cPoly l w₀ r₁, fun h => hx₀e (by rw [← hmix, ← eval_cPoly, h, map_zero]), fun x hx hxρ => ?_⟩
  rw [eval_cPoly] at hx
  set v₁ := projE' x with hv₁
  -- continuity of `r₁` along the modified graph map
  have hbox : ((0 : ℂ), v₁) ∈ S3.box G := (S3.mem_box_iff G _).2 ⟨by simpa using hG.2.1, hxρ⟩
  have hpc : ContinuousAt (S3.pu G) ((0 : ℂ), v₁) := (S3.differentiableAt_pu hG hbox).continuousAt
  have hyc : ContinuousAt (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.y tv.1 tv.2) ((0 : ℂ), v₁) := by
    have h1 : ContinuousAt (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ∑ i, G.p tv.1 tv.2 i • (eVec i : Idx m₁ m₂ m₃ → ℂ))
        ((0 : ℂ), v₁) := by
      have c : ∀ i : Fin 3, ContinuousAt (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
          G.p tv.1 tv.2 i • (eVec i : Idx m₁ m₂ m₃ → ℂ)) ((0 : ℂ), v₁) :=
        fun i => (continuousAt_pi.1 hpc i).smul continuousAt_const
      simp only [Fin.sum_univ_three]
      exact ((c 0).add (c 1)).add (c 2)
    exact continuousAt_snd.add (continuousAt_fst.smul h1)
  have hmap : ContinuousAt (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => fun o : ZX m₁ m₂ m₃ =>
      Option.elim o (Complex.exp tv.1) (mix l (scl T tv.1 (G.y tv.1 tv.2)) w₀)) ((0 : ℂ), v₁) := by
    rw [continuousAt_pi]
    intro o
    cases o with
    | none => exact (Complex.continuous_exp.continuousAt).comp continuousAt_fst
    | some b =>
      by_cases hb : listOf b = l
      · simp only [Option.elim_some, mix, hb, ite_true, scl_apply]
        exact ((Complex.continuous_exp.continuousAt).comp (continuousAt_fst.mul continuousAt_const)).mul
          (continuousAt_pi.1 hyc b)
      · simp only [Option.elim_some, mix, hb, ite_false]
        exact continuousAt_const
  have hh : ContinuousAt (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => eval (fun o : ZX m₁ m₂ m₃ =>
      Option.elim o (Complex.exp tv.1) (mix l (scl T tv.1 (G.y tv.1 tv.2)) w₀)) r₁) ((0 : ℂ), v₁) :=
    ((MvPolynomial.continuous_eval r₁).continuousAt).comp hmap
  have hh0 : eval (fun o : ZX m₁ m₂ m₃ =>
      Option.elim o (Complex.exp (0 : ℂ)) (mix l (scl T 0 (G.y 0 v₁)) w₀)) r₁ ≠ 0 := by
    have h1 : scl T 0 (G.y 0 v₁) = v₁ := by
      funext b
      simp [scl_apply, FocalChart.y]
    rw [h1, Complex.exp_zero]
    exact hx
  obtain ⟨δ, hδ, Hδ⟩ := Metric.eventually_nhds_iff.1 (hh.eventually_ne hh0)
  have hgap : 0 < G.ρ - ‖v₁ - G.v₀‖ := sub_pos.2 hxρ
  refine ⟨min δ (min 1 (min G.ε (G.ρ - ‖v₁ - G.v₀‖))),
    lt_min hδ (lt_min one_pos (lt_min hG.2.1 hgap)), fun t v hp => ?_⟩
  have hdist := FocalChart.sub_dist (BranchLib.sub_Pt_mono (min_le_left _ _) hp)
  obtain ⟨h1, h2, h3, h4⟩ := hp
  change ‖t‖ < min δ (min 1 (min G.ε (G.ρ - ‖v₁ - G.v₀‖))) at h2
  change ‖v - v₁‖ < min δ (min 1 (min G.ε (G.ρ - ‖v₁ - G.v₀‖))) at h4
  have ht1 : ‖t‖ < 1 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_left _ _))
  have htε : ‖t‖ < G.ε :=
    lt_of_lt_of_le h2 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hvρ : ‖v - G.v₀‖ < G.ρ := by
    have h5 : ‖v - v₁‖ < G.ρ - ‖v₁ - G.v₀‖ :=
      lt_of_lt_of_le h4 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h6 : ‖v - G.v₀‖ ≤ ‖v - v₁‖ + ‖v₁ - G.v₀‖ := by
      have : v - G.v₀ = (v - v₁) + (v₁ - G.v₀) := by abel
      rw [this]; exact norm_add_le _ _
    linarith
  have hPt : G.Pt t v := ⟨h1, htε, h3, hvρ⟩
  have hr₁ne := Hδ hdist
  have ht0 : t ≠ 0 := norm_pos_iff.1 h1
  set pt' : ZX m₁ m₂ m₃ → ℂ := fun o => Option.elim o (Complex.exp t) (mix l (scl T t (G.y t v)) w₀) with hpt'
  have hrne : eval pt' r ≠ 0 := by
    rw [hfac, map_mul, map_pow, hZ, map_sub, eval_X, eval_C]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 (exp_ne_one ht0 ht1))) hr₁ne
  have hgr : ∀ {g : MvPolynomial (ZX m₁ m₂ m₃) ℂ}, OnlyList l g → eval pt' g = evalZX (gpt G T t v) g := by
    intro g hg
    refine eval_congr_onlyList hg rfl fun b hb => ?_
    simp [hpt', mix, hb, gpt]
  have hf' : eval pt' f = 0 := by rw [hgr hf.1]; exact graph_zero hf0 hPt
  rw [← hAB, map_add, map_mul, map_mul, hf', mul_zero, zero_add, hgr (onlyList_pderiv hf.1 a)] at hrne
  exact transAt_of_ne hG hf.1 hf0 hPt a (right_ne_zero_of_mul hrne)

end PTrans

end S45

end Circle
