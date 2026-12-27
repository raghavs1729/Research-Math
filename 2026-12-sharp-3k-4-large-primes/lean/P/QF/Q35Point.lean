import P.QF.Q35Defs

/-!
# QF/Q35Point — `lem:w3-inj` at one point `X = G(T)ᵗ p` from (eq:fi1) and the spanning claim

The source's proof, first half: take `X = G(T)ᵗ p` with generic `p`; at `ξ = q^n`, `n < R`, `X(ξ)` is a generic
point of `ker u` (`surj_ker_u`), so `J_X(Y)(ξ) = B(X(ξ)) u(Y(ξ))` (eq:fi1) gives `u(Y(ξ)) = 0`; these `R`
conditions give `Y = G(T)ᵗ c` (`interp_kernel`); at `η = q^n`, `R ≤ n < Q`, `SpanInput35` gives `c = 0`.
* `dvd_uPoly_of_vanish`: a polynomial vanishing on `ker u_l` is divisible by `u_l`;
* **`point_inj`**: injectivity of `J_X` at one complex point.
-/

open MvPolynomial Circle.QC

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QF

open Circle.QB

variable {m₁ m₂ m₃ : ℕ}

lemma eval_aeval_mv {σ τ : Type*} (z : τ → ℂ) (φ : σ → MvPolynomial τ ℂ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval z (aeval φ p) = MvPolynomial.eval (fun i => MvPolynomial.eval z (φ i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- a polynomial vanishing on `ker u_l` is divisible by `u_l` -/
lemma dvd_uPoly_of_vanish (l : Fin 3) {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l)
    (Bp : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (h : ∀ z : Idx m₁ m₂ m₃ → ℂ, ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), z a = 0 →
      MvPolynomial.eval z Bp = 0) : uPoly l ∣ Bp := by
  classical
  have hmem : a₀ ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ha₀⟩
  set S := (Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l)).erase a₀
  set s : MvPolynomial (Idx m₁ m₂ m₃) ℂ := -∑ a ∈ S, X a
  set ψ : MvPolynomial (Idx m₁ m₂ m₃) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ) :=
    aeval fun a => if a = a₀ then Polynomial.X else Polynomial.C (X a)
  have hψ1 : ∀ p, (ψ p).eval (X a₀) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [ψ, Polynomial.eval_C]
    | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, hp]
      by_cases hi : i = a₀
      · subst hi; simp [ψ]
      · simp [ψ, hi]
  have hψ2 : ∀ p, (ψ p).eval s = aeval (fun a => if a = a₀ then s else X a) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [ψ, Polynomial.eval_C]
    | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, hp, map_mul]
      by_cases hi : i = a₀
      · subst hi; simp [ψ]
      · simp [ψ, hi]
  have hσ : aeval (fun a => if a = a₀ then s else X a) Bp = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [eval_aeval_mv, map_zero]
    apply h
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [if_true, s, map_neg, map_sum, eval_X]
    rw [neg_add_eq_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [if_neg (Finset.ne_of_mem_erase ha), eval_X]
  have hdvd := Polynomial.sub_dvd_eval_sub (X a₀) s (ψ Bp)
  rw [hψ1, hψ2, hσ, sub_zero] at hdvd
  have hu : X a₀ - s = uPoly l := by
    rw [uPoly, ← Finset.add_sum_erase _ _ hmem]
    simp [s, S]
  rwa [hu] at hdvd

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} {l : Fin 3}

lemma zq_prim (hQ : 0 < Q) : IsPrimitiveRoot (zq Q) Q := Complex.isPrimitiveRoot_exp Q hQ.ne'

lemma sum_filter_eq {M : Type*} [AddCommMonoid M] (g : Idx m₁ m₂ m₃ → M) :
    ∑ v ∈ Finset.univ.filter (fun v => listOf v = l), g v = ∑ a : ListIdx m₁ m₂ m₃ l, g a.1 :=
  Finset.sum_subtype _ (fun v => by simp) g

lemma Xt_list (G : LGrid T Q l) (p : ListIdx m₁ m₂ m₃ l → ℂ) (t : ℂ) (a : ListIdx m₁ m₂ m₃ l) :
    Xt G p t a.1 = ∑ u ∈ Finset.Icc (G.B a) (G.E a),
      polVal (q := zq Q) G.e p u * t ^ u / dPr (q := zq Q) G.B G.E u := by
  simp only [Xt, dif_pos a.2]

lemma Xt_off (G : LGrid T Q l) (p : ListIdx m₁ m₂ m₃ l → ℂ) (t : ℂ) {v : Idx m₁ m₂ m₃}
    (hv : listOf v ≠ l) : Xt G p t v = 0 := by
  simp only [Xt, dif_neg hv]

/-- a sum over the digits of list `l`, arc by arc -/
lemma sum_digU (hQ : 0 < Q) (G : LGrid T Q l) (g : ℤ → ℂ) :
    ∑ a : ListIdx m₁ m₂ m₃ l, ∑ u ∈ Finset.Icc (G.B a) (G.E a), g u = ∑ u ∈ digU G.B G.E, g u := by
  rw [digU, Finset.sum_biUnion (fun a _ a' _ h => icc_disjoint G.e hQ G.B G.E G.hBE G.hord G.hwrap h)]

lemma mem_icc_unique (hQ : 0 < Q) (G : LGrid T Q l) {a a' : ListIdx m₁ m₂ m₃ l} {u : ℤ}
    (h : u ∈ Finset.Icc (G.B a) (G.E a)) (h' : u ∈ Finset.Icc (G.B a') (G.E a')) : a = a' := by
  by_contra hne
  exact Finset.disjoint_left.1 (icc_disjoint G.e hQ G.B G.E G.hBE G.hord G.hwrap hne) h h'

lemma evalAt_root (x : Idx m₁ m₂ m₃ → ℤ → ℂ) {t : ℂ} (ht : t ^ Q = 1) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    evalAt T Q x t g = MvPolynomial.eval (evalArr T Q x t) (atOne g) := by
  rw [evalAt, atOne, eval_aeval_mv]
  refine congrArg (fun F => MvPolynomial.eval F g) (funext fun o => ?_)
  rcases o with _ | v
  · simp [ht]
  · simp

lemma pderiv_uPoly {v : Idx m₁ m₂ m₃} (hv : listOf v = l) : pderiv v (uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) = 1 := by
  classical
  rw [uPoly, map_sum]
  simp only [pderiv_X]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [Pi.single_apply, Ne.symm hb]
  · intro h; exact absurd (by simp [hv]) h

lemma eval_uPoly (z : Idx m₁ m₂ m₃ → ℂ) :
    MvPolynomial.eval z (uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) =
      ∑ v ∈ Finset.univ.filter (fun v => listOf v = l), z v := by
  simp [uPoly]

/-- the restriction to list `l` -/
def restr (l : Fin 3) (z : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ := fun v => if listOf v = l then z v else 0

/-- `B` depends only on list `l` -/
lemma eval_Bp_restr {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hf : OnlyList l f)
    {Bp : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hfB : atOne f = uPoly l * Bp) (z : Idx m₁ m₂ m₃ → ℂ) :
    MvPolynomial.eval z Bp = MvPolynomial.eval (restr l z) Bp := by
  classical
  set κ : MvPolynomial (Idx m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
    aeval fun v => if listOf v = l then X v else 0
  have hκ : ∀ w p, MvPolynomial.eval w (κ p) = MvPolynomial.eval (restr l w) p := by
    intro w p
    rw [eval_aeval_mv]
    refine congrArg (fun F => MvPolynomial.eval F p) (funext fun v => ?_)
    by_cases hv : listOf v = l <;> simp [restr, hv]
  have hA : κ (atOne f) = atOne f := by
    apply MvPolynomial.funext; intro w
    rw [hκ, atOne, eval_aeval_mv, eval_aeval_mv]
    apply eval_onlyList hf
    · simp
    · intro a ha; simp [restr, ha]
  have hu : κ (uPoly l) = uPoly l := by
    apply MvPolynomial.funext; intro w
    rw [hκ, eval_uPoly, eval_uPoly]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp [restr, (Finset.mem_filter.1 hv).2]
  have h1 : uPoly l * (Bp - κ Bp) = 0 := by
    rw [mul_sub, ← hfB, ← hu, ← map_mul, ← hfB, hA, sub_self]
  have hu0 : (uPoly l : MvPolynomial (Idx m₁ m₂ m₃) ℂ) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (Pi.single a₀ (1 : ℂ))) h0
    rw [eval_uPoly, Finset.sum_eq_single a₀ (fun b _ hb => by simp [Pi.single_apply, hb])
      (fun h => absurd (by simp [ha₀]) h)] at this
    simp at this
  have h2 : Bp = κ Bp := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hu0)
  conv_lhs => rw [h2]
  rw [hκ]

/-- the linear forms `p ↦ (G(t)ᵗ p)_v` as polynomials in `p` -/
def linPoly (G : LGrid T Q l) (t : ℂ) (v : Idx m₁ m₂ m₃) : MvPolynomial (ListIdx m₁ m₂ m₃ l) ℂ :=
  if hv : listOf v = l then
    ∑ u ∈ Finset.Icc (G.B ⟨v, hv⟩) (G.E ⟨v, hv⟩),
      (∑ a', X a' * C (zq Q ^ (((G.e a' : ℕ) : ℤ) * u))) * C (t ^ u / dPr (q := zq Q) G.B G.E u)
  else 0

lemma eval_linPoly (G : LGrid T Q l) (t : ℂ) (v : Idx m₁ m₂ m₃) (p : ListIdx m₁ m₂ m₃ l → ℂ) :
    MvPolynomial.eval p (linPoly G t v) = Xt G p t v := by
  unfold linPoly Xt
  split_ifs with hv
  · simp only [map_sum, map_mul, eval_X, eval_C, polVal]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_div_assoc]
  · simp

/-- **`lem:w3-inj` at one point** -/
theorem point_inj (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3) {Q : ℕ} (hQ : 0 < Q)
    (G : LGrid QM.T Q l) (hfi : Fi1 S3 l) (hspan : SpanInput35 G (S3.f l)) :
    ∃ x₀ : Idx m₁ m₂ m₃ → ℤ → ℂ, P35 QM S3 l Q x₀ := by
  classical
  set ζ := zq Q
  have hq : IsPrimitiveRoot ζ Q := zq_prim hQ
  have hq0 : ζ ≠ 0 := hq.ne_zero hQ.ne'
  have hf : OnlyList l (S3.f l) := (S3.hf l).1.1
  obtain ⟨Bp, hfB, hnd⟩ := hfi
  have hm := G.hm
  set a₀ : ListIdx m₁ m₂ m₃ l := G.e.symm ⟨0, by omega⟩
  set R := G.R
  have hrt : ∀ n : ℕ, (ζ ^ (n : ℤ)) ^ Q = 1 := fun n => by
    rw [zpow_natCast, ← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  have hpow : ∀ (n : ℕ) (u : ℤ), (ζ ^ (n : ℤ)) ^ u = ζ ^ ((n : ℤ) * u) := fun n u => by
    rw [← zpow_mul]
  -- a point of `ker u` off the zeros of `B`, supported on list `l`
  obtain ⟨z, hz, hBz⟩ : ∃ z : Idx m₁ m₂ m₃ → ℂ,
      ∑ v ∈ Finset.univ.filter (fun v => listOf v = l), z v = 0 ∧ MvPolynomial.eval z Bp ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hnd (dvd_uPoly_of_vanish l a₀.2 Bp hc)
  have hBr := eval_Bp_restr a₀.2 hf hfB
  -- for each `n < R` the polynomial `p ↦ B(G(q^n)ᵗ p)` is nonzero
  set Pn : ℕ → MvPolynomial (ListIdx m₁ m₂ m₃ l) ℂ := fun n => aeval (linPoly G (ζ ^ (n : ℤ))) Bp
  have hPn : ∀ n p, MvPolynomial.eval p (Pn n) = MvPolynomial.eval (Xt G p (ζ ^ (n : ℤ))) Bp := by
    intro n p
    simp only [Pn]
    rw [eval_aeval_mv]
    exact congrArg (fun F => MvPolynomial.eval F Bp) (funext fun v => eval_linPoly G _ v p)
  have hPn0 : ∀ n < R, Pn n ≠ 0 := by
    intro n hn h0
    obtain ⟨c, hc⟩ := surj_ker_u G.e hq hQ G.B G.E G.hBE G.hord G.hwrap (by omega) hn
      (fun a => z a.1) (by rw [← sum_filter_eq (l := l) z]; exact hz)
    have hX : Xt G c (ζ ^ (n : ℤ)) = restr l z := by
      funext v
      by_cases hv : listOf v = l
      · rw [show v = (⟨v, hv⟩ : ListIdx m₁ m₂ m₃ l).1 from rfl, Xt_list, hc]
        simp [restr, hv]
      · rw [Xt_off G c _ hv]; simp [restr, hv]
    have := hPn n c
    rw [h0, map_zero, hX, ← hBr] at this
    exact hBz this.symm
  set Pt := X a₀ * ∏ n ∈ Finset.range R, Pn n
  have hPt : Pt ≠ 0 := mul_ne_zero (X_ne_zero _)
    (Finset.prod_ne_zero_iff.2 fun n hn => hPn0 n (Finset.mem_range.1 hn))
  obtain ⟨p, hp⟩ : ∃ p, MvPolynomial.eval p Pt ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hPt (MvPolynomial.funext fun p => by rw [hc p, map_zero])
  have hp0 : p ≠ 0 := by
    intro h0; apply hp; simp [Pt, h0]
  have hpB : ∀ n < R, MvPolynomial.eval (Xt G p (ζ ^ (n : ℤ))) Bp ≠ 0 := by
    intro n hn h0
    apply hp
    simp only [Pt, map_mul, map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_range.2 hn) (by rw [hPn]; exact h0), mul_zero]
  -- the point
  set x₀ : Idx m₁ m₂ m₃ → ℤ → ℂ := fun v u => if hv : listOf v = l then
    (if u ∈ Finset.Icc (G.B ⟨v, hv⟩) (G.E ⟨v, hv⟩) then
      polVal (q := ζ) G.e p u / dPr (q := ζ) G.B G.E u else 0) else 0
  have hx₀ : ∀ t, evalArr QM.T Q x₀ t = Xt G p t := by
    intro t; funext v
    by_cases hv : listOf v = l
    · simp only [evalArr, Xt, dif_pos hv, x₀, G.hdig ⟨v, hv⟩]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [if_pos hu]; ring
    · simp only [evalArr, Xt, dif_neg hv, x₀]; simp
  refine ⟨x₀, fun y hy v hv u hu => ?_⟩
  -- the coefficients of `Y` on the digits of list `l`
  set yt : ℤ → ℂ := fun u => ∑ a : ListIdx m₁ m₂ m₃ l,
    if u ∈ Finset.Icc (G.B a) (G.E a) then y a.1 u else 0
  have hyt : ∀ a : ListIdx m₁ m₂ m₃ l, ∀ u ∈ Finset.Icc (G.B a) (G.E a), yt u = y a.1 u := by
    intro a u hu
    simp only [yt]
    rw [Finset.sum_eq_single a]
    · rw [if_pos hu]
    · intro b _ hb
      rw [if_neg]; intro hb'; exact hb (mem_icc_unique hQ G hb' hu)
    · simp
  have harr : ∀ (a : ListIdx m₁ m₂ m₃ l) t, evalArr QM.T Q y t a.1 =
      ∑ u ∈ Finset.Icc (G.B a) (G.E a), yt u * t ^ u := by
    intro a t
    rw [evalArr, G.hdig a]
    exact Finset.sum_congr rfl fun u hu => by rw [hyt a u hu]
  -- the derivative of `f(1, ·)` along list `l`
  have hJ : ∀ (t : ℂ), t ^ Q = 1 → ∀ v ∈ Finset.univ.filter (fun v => listOf v = l),
      evalAt QM.T Q x₀ t (pderiv (some v) (S3.f l)) =
        MvPolynomial.eval (Xt G p t) (pderiv v (atOne (S3.f l))) := by
    intro t ht v _
    rw [evalAt_root x₀ ht, hx₀, atOne_pderiv]
  -- (a) the `R` conditions
  have hS : ∀ n < R, ∑ u ∈ digU G.B G.E, yt u * ζ ^ ((n : ℤ) * u) = 0 := by
    intro n hn
    set t := ζ ^ (n : ℤ)
    have ht0 : t ≠ 0 := zpow_ne_zero _ hq0
    have h1 := hy t ht0
    rw [Finset.sum_congr rfl fun v hv => by rw [hJ t (hrt n) v hv]] at h1
    have h2 : ∀ v ∈ Finset.univ.filter (fun v => listOf v = l),
        MvPolynomial.eval (Xt G p t) (pderiv v (atOne (S3.f l))) =
          MvPolynomial.eval (Xt G p t) Bp := by
      intro v hv
      have hu0 : MvPolynomial.eval (Xt G p t) (uPoly l) = 0 := by
        rw [eval_uPoly, sum_filter_eq]
        rw [Finset.sum_congr rfl fun a _ => Xt_list G p t a, sum_digU hQ G]
        have := sum_polVal_zero G.e hq hQ G.B G.E G.hBE G.hord G.hwrap p hn
        rw [← this]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hpow]
      rw [hfB, Derivation.leibniz, pderiv_uPoly (Finset.mem_filter.1 hv).2]
      simp [hu0]
    rw [Finset.sum_congr rfl fun v hv => by rw [h2 v hv], ← Finset.mul_sum] at h1
    have h3 := (mul_eq_zero.1 h1).resolve_left (hpB n hn)
    rw [sum_filter_eq] at h3
    rw [Finset.sum_congr rfl fun a _ => harr a t, sum_digU hQ G] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hpow]
  obtain ⟨c, hc⟩ := interp_kernel G.e hq hQ G.B G.E G.hBE G.hord G.hwrap (by omega) yt hS
  -- (b) the spanning claim
  have hc0 : c = 0 := by
    refine hspan p c hp0 fun n hn1 hn2 => ?_
    set t := ζ ^ (n : ℤ)
    have ht0 : t ≠ 0 := zpow_ne_zero _ hq0
    have h1 := hy t ht0
    rw [Finset.sum_congr rfl fun v hv => by rw [hJ t (hrt n) v hv], sum_filter_eq] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [harr, Xt_list]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' : u ∈ digU G.B G.E := Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, hu⟩
    rw [hc u hu']; ring
  -- (c) conclusion
  have hvl : (⟨v, hv⟩ : ListIdx m₁ m₂ m₃ l).1 = v := rfl
  rw [G.hdig ⟨v, hv⟩] at hu
  have hu' : u ∈ digU G.B G.E := Finset.mem_biUnion.2 ⟨⟨v, hv⟩, Finset.mem_univ _, hu⟩
  rw [← hyt ⟨v, hv⟩ u hu, hc u hu', hc0]
  simp [polVal]

end Circle.QF
