import P.Grid.LineResp
import P.Grid.LineScale
import P.Grid.LineRational
import P.Grid.HomogAux
import P.Grid.MvLine
import P.Circle.LineStatements

/-!
# Grid/LineLocal — local representatives of the residual vector (gradientoverlap.md l.141–166)

`KappaIndep T` (named hypothesis, the source's separation step l.141–166): generically, the `l`-th
component of the residual vector `κ` at a point of `E` does not change when the data of the other
two lists are replaced. `local_rep`: then `κ_l = N_l/D_l` generically on `E`, with `N_l, D_l`
polynomials in the variables of list `l` only (substitute generic constants for the other lists'
variables in `κ_l = W_l/D` of `kappa_rational`). Also: the projection `projE'` and list mixing, and
polynomials local to one list (`IsLocal`). Continued in `Grid/LineSep.lean`.
-/

open Matrix Module Finset MvPolynomial

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- list-`l` data of `x`, the other data of `y` -/
def mixV (l : Fin 3) (x y : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  fun a => if listOf a = l then x a else y a

/-- **separation of the residual vector** (gradientoverlap.md l.141–166), named hypothesis:
generically, the `l`-th component of `κ` at `projE' x` equals that at the point with the list-`l`
data of `x` and the other data of `y` -/
def KappaIndep (T : Trio m₁ m₂ m₃) : Prop :=
  ∀ l : Fin 3, Generically (σ := Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) (K := ℂ) fun z =>
    ∀ κ κ' : Fin 3 → ℂ,
      KappaProp (contract (T.Sexp (F := ℂ))
        (projE' (mixV l (fun a => z (Sum.inl a)) (fun a => z (Sum.inr a))))) κ →
      KappaProp (contract (T.Sexp (F := ℂ)) (projE' (fun a => z (Sum.inl a)))) κ' → κ l = κ' l

/-! ### the projection -/

theorem projE'_apply' (x : Idx m₁ m₂ m₃ → ℂ) (v : Idx m₁ m₂ m₃) :
    projE' x v = x v - (∑ w ∈ univ.filter (fun w => listOf w = listOf v), x w) /
      ((univ.filter fun w : Idx m₁ m₂ m₃ => listOf w = listOf v).card : ℂ) := rfl

theorem projE'_mixV (l : Fin 3) (x y : Idx m₁ m₂ m₃ → ℂ) :
    projE' (mixV l x y) = mixV l (projE' x) (projE' y) := by
  funext v
  simp only [mixV, projE'_apply']
  split_ifs with h
  · congr 2
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [if_pos ((Finset.mem_filter.1 hw).2.trans h)]
  · congr 2
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [if_neg (fun h' => h ((Finset.mem_filter.1 hw).2.symm.trans h'))]

theorem projE'_add_const (x : Idx m₁ m₂ m₃ → ℂ) (c : Fin 3 → ℂ) :
    projE' (fun a => x a + c (listOf a)) = projE' x := by
  funext v
  simp only [projE'_apply']
  have hc : ∑ w ∈ univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v), c (listOf w) =
      (univ.filter fun w : Idx m₁ m₂ m₃ => listOf w = listOf v).card * c (listOf v) := by
    rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2], Finset.sum_const,
      nsmul_eq_mul]
  rw [Finset.sum_add_distrib, hc, add_div]
  have hne : ((univ.filter fun w : Idx m₁ m₂ m₃ => listOf w = listOf v).card : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩)
  field_simp
  ring

theorem projE'_idem (x : Idx m₁ m₂ m₃ → ℂ) : projE' (projE' x) = projE' x := by
  have h : projE' x ∈ (zeroSum : Submodule ℂ _) := by rw [← projE'_eq]; exact projMat_mem ℂ _
  funext v
  rw [projE'_apply', ← listSum_eq_filter', (mem_zeroSum_iff_field _).1 h, zero_div, sub_zero]

theorem projE'_lscale (ls : Fin 3 → ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    projE' (lscale ls x) = lscale ls (projE' x) := by
  funext v
  simp only [projE'_apply', lscale]
  rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2], ← Finset.mul_sum]
  ring

theorem projE'_smul (c : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) : projE' (c • x) = c • projE' x := by
  funext v
  simp only [projE'_apply', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-! ### polynomial substitutions -/

theorem eval_aeval_sub {σ τ : Type*} (φ : σ → MvPolynomial τ ℂ) (v : τ → ℂ) (p : MvPolynomial σ ℂ) :
    eval v (aeval φ p) = eval (fun a => eval v (φ a)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

/-- polynomials in the variables of list `l` only -/
def IsLocal (l : Fin 3) (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) : Prop := ∀ a ∈ p.vars, listOf a = l

theorem IsLocal.eval_congr {l : Fin 3} {p : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hp : IsLocal l p)
    {f g : Idx m₁ m₂ m₃ → ℂ} (hfg : ∀ a, listOf a = l → f a = g a) : eval f p = eval g p := by
  apply eval₂_congr
  intro i c hi hc
  apply hfg
  exact hp i ((mem_vars_iff_mem_support i).2 ⟨c, Finsupp.mem_support_iff.2 (by simpa using hc), hi⟩)

theorem IsLocal.support {l : Fin 3} {p : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hp : IsLocal l p) :
    ∀ c ∈ p.support, ∀ a, c a ≠ 0 → listOf a = l := fun c hc a ha =>
  hp a ((mem_vars_iff_mem_support a).2 ⟨c, hc, Finsupp.mem_support_iff.2 ha⟩)

theorem IsLocal.of_aeval {l : Fin 3} {p : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hp : IsLocal l p)
    (φ : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hφ : ∀ a, listOf a = l → ∀ b ∈ (φ a).vars, listOf b = l) : IsLocal l (aeval φ p) := by
  intro b hb
  obtain ⟨a, ha, hb'⟩ := mem_vars_aeval φ p hb
  exact hφ a (hp a ha) b hb'

theorem IsLocal.component {l : Fin 3} {p : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hp : IsLocal l p)
    (n : ℕ) : IsLocal l (homogeneousComponent n p) := by
  intro a ha
  obtain ⟨c, hc, hac⟩ := (mem_vars_iff_mem_support a).1 ha
  rw [support_homogeneousComponent] at hc
  exact hp a ((mem_vars_iff_mem_support a).2 ⟨c, (Finset.mem_filter.1 hc).1, hac⟩)

theorem IsLocal.of_subst {l : Fin 3} (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (c : ℂ)
    (y : Idx m₁ m₂ m₃ → ℂ) :
    IsLocal l (aeval (fun a => if listOf a = l then X a + C c else C (y a)) p) := by
  intro b hb
  obtain ⟨a, _, hb'⟩ := mem_vars_aeval _ p hb
  by_cases ha : listOf a = l
  · rw [if_pos ha] at hb'
    have := vars_add_subset (X a : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (C c) hb'
    rw [vars_X, vars_C, Finset.union_empty, Finset.mem_singleton] at this
    rw [this]; exact ha
  · rw [if_neg ha, vars_C] at hb'
    exact absurd hb' (Finset.notMem_empty b)

/-- the polynomial projection of a block of variables -/
theorem eval_projVec {σ : Type*} (ι : Idx m₁ m₂ m₃ → σ) (z : σ → ℂ) :
    (fun a => eval z ((projMat (MvPolynomial σ ℂ) *ᵥ fun w => X (ι w)) a)) =
      projE' (fun a => z (ι a)) := by
  have hx' : ∀ c, (eval z) (algebraMap ℂ (MvPolynomial σ ℂ) c) = algebraMap ℂ ℂ c := fun c => by
    simp
  funext v
  rw [RingHom.map_mulVec, projMat_map (eval z) hx', ← projE'_eq]
  congr 1
  funext w
  simp

/-- the mean of a list -/
def lmean (x : Idx m₁ m₂ m₃ → ℂ) (k : Fin 3) : ℂ :=
  (∑ w ∈ univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = k), x w) /
    ((univ.filter fun w : Idx m₁ m₂ m₃ => listOf w = k).card : ℂ)

theorem projE'_add_lmean (x : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) :
    projE' x a + lmean x (listOf a) = x a := by
  rw [projE'_apply', lmean]; ring

/-- **local representatives** of `κ_l` -/
theorem local_rep (MM : MatchedMinimum m₁ m₂ m₃) (hsep : KappaIndep MM.T)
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

end Circle.Grid
