import P.Grid.GoodGeneric

/-!
# Grid/SepResp — the line property for an unseparated rational response

Step S2 of the separation. The first-order line relation (`line_dot`),
the generic conditions at the grid data (`GoodAt`, `goodAt_generic`) and the position of the
extension values on the line (`ext_on_line`) were written for a `SeparatedResponse`; their proofs use
only the numerators and denominators. Here they are restated, with the same proofs, for a response
`GResp` with arbitrary polynomial numerators and denominators (no locality, no homogeneity), so that
they apply to the residual vector `κ = W/D` of `kappa_rational` before separation is known.
Names carry a prefix `g`.
-/

open Finset Matrix Module

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- a rational response without locality or homogeneity -/
structure GResp (m₁ m₂ m₃ : ℕ) where
  num : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ
  den : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ

namespace GResp

variable (Rsp : GResp m₁ m₂ m₃)

/-- `F_l(v)` -/
def F (l : Fin 3) (v : Idx m₁ m₂ m₃ → ℂ) : ℂ := MvPolynomial.eval v (Rsp.num l) / MvPolynomial.eval v (Rsp.den l)

/-- `∂_a F_l(v)` by the quotient rule -/
def grad (l : Fin 3) (v : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) : ℂ :=
  (MvPolynomial.eval v (MvPolynomial.pderiv a (Rsp.num l)) * MvPolynomial.eval v (Rsp.den l) -
    MvPolynomial.eval v (Rsp.num l) * MvPolynomial.eval v (MvPolynomial.pderiv a (Rsp.den l))) /
      MvPolynomial.eval v (Rsp.den l) ^ 2

end GResp

/-- the line property for a response (as `IsLineResponse`) -/
def gIsLine (T : Trio m₁ m₂ m₃) (Rsp : GResp m₁ m₂ m₃) : Prop :=
  Generically (σ := Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) (K := ℂ) fun xp =>
    let v := projE' (fun a => xp (Sum.inl a))
    let p := fun a => xp (Sum.inr a)
    (∀ l, MvPolynomial.eval v (Rsp.den l) ≠ 0) ∧
    Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
        (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) v + contract Jform p))) =
      Submodule.span ℂ {fun l => listSum l p + Rsp.F l v}

section LD
open Polynomial

/-- line coordinates `r_l(v, p) = u_l(p) + F_l(v)` -/
def grco (Rsp : GResp m₁ m₂ m₃) (v p : Idx m₁ m₂ m₃ → ℂ) : Fin 3 → ℂ :=
  fun l => listSum l p + Rsp.F l v

/-- their derivative along `(V̇, Ṗ)` -/
def grdot (Rsp : GResp m₁ m₂ m₃) (v vd pd : Idx m₁ m₂ m₃ → ℂ) : Fin 3 → ℂ :=
  fun l => listSum l pd + ∑ a, Rsp.grad l v a * vd a

/-- the line property at one point -/
def gLineAt (Rsp : GResp m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (v p : Idx m₁ m₂ m₃ → ℂ) :
    Prop :=
  (∀ l, MvPolynomial.eval v (Rsp.den l) ≠ 0) ∧
    Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
        (LinearMap.ker (Matrix.mulVecLin (Btest T v p))) = Submodule.span ℂ {grco Rsp v p}
theorem gcross_of_LineAt {Rsp : GResp m₁ m₂ m₃} {T : Trio m₁ m₂ m₃}
    {v p : Idx m₁ m₂ m₃ → ℂ} (h : gLineAt Rsp T v p) (z : Idx m₁ m₂ m₃ → ℂ)
    (hz : Btest T v p *ᵥ z = 0) : uvec z ⨯₃ grco Rsp v p = 0 := by
  have hmem : uvec z ∈ Submodule.span ℂ {grco Rsp v p} := by
    rw [← h.2]
    exact ⟨z, hz, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  rw [← hc, LinearMap.map_smul₂, cross_self, smul_zero]

/-- **first-order line relation** -/
theorem gline_dot (Rsp : GResp m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (V Vd P Pd : Idx m₁ m₂ m₃ → ℂ)
    (hVd : Vd ∈ zeroSum) (hV : V ∈ zeroSum)
    (hmax : ∀ v' ∈ zeroSum, ∀ p', (Btest T v' p').rank ≤ (Btest T V P).rank)
    (bad : Finset ℂ) (hline : ∀ t ∉ bad, gLineAt Rsp T (V + t • Vd) (P + t • Pd))
    (hden : ∀ l, MvPolynomial.eval V (Rsp.den l) ≠ 0)
    (y yd : Idx m₁ m₂ m₃ → ℂ) (hy : Btest T V P *ᵥ y = 0)
    (hyd : Btest T V P *ᵥ yd + Btest T Vd Pd *ᵥ y = 0)
    (hyr : uvec y ⨯₃ grco Rsp V P = 0) :
    uvec yd ⨯₃ grco Rsp V P + uvec y ⨯₃ grdot Rsp V Vd Pd = 0 := by
  classical
  set e : Fin 3 → ℂ[X] := fun l => lineAeval V Vd (Rsp.den l)
  set nn : Fin 3 → ℂ[X] := fun l => lineAeval V Vd (Rsp.num l)
  set E : ℂ[X] := ∏ l, e l
  set N : Fin 3 → ℂ[X] := fun l =>
    E * (C (listSum l P) + X * C (listSum l Pd)) + nn l * ∏ l' ∈ Finset.univ.erase l, e l'
  have he : ∀ l t, (e l).eval t = MvPolynomial.eval (V + t • Vd) (Rsp.den l) := fun l t =>
    lineAeval_eval V Vd _ t
  have hn : ∀ l t, (nn l).eval t = MvPolynomial.eval (V + t • Vd) (Rsp.num l) := fun l t =>
    lineAeval_eval V Vd _ t
  have hsplit : ∀ l, E = e l * ∏ l' ∈ Finset.univ.erase l, e l' := fun l =>
    (Finset.mul_prod_erase _ _ (Finset.mem_univ l)).symm
  -- `N(t) = E(t) • r(t)` where the denominators do not vanish
  have hNt : ∀ t, (∀ l, (e l).eval t ≠ 0) →
      evV t N = E.eval t • grco Rsp (V + t • Vd) (P + t • Pd) := by
    intro t ht
    funext l
    have hEl := congrArg (eval t) (hsplit l)
    rw [eval_mul] at hEl
    simp only [evV, N, grco, GResp.F, Pi.smul_apply, smul_eq_mul, map_add,
      map_smul, eval_add, eval_mul, eval_C, eval_X, ← hn, ← he]
    rw [hEl]
    field_simp [ht l]
    try ring
  have hlineN : ∀ t ∉ bad, ∀ z, (Btest T V P + t • Btest T Vd Pd) *ᵥ z = 0 →
      (Pmat *ᵥ z) ⨯₃ evV t N = 0 := by
    intro t ht z hz
    have hL := hline t ht
    rw [← Btest_add_smul] at hz
    have hnz : ∀ l, (e l).eval t ≠ 0 := fun l => by rw [he]; exact hL.1 l
    rw [hNt t hnz, Pmat_mulVec, LinearMap.map_smul, gcross_of_LineAt hL z hz, smul_zero]
  have hmax' : ∀ t : ℂ, (Btest T V P + t • Btest T Vd Pd).rank ≤ (Btest T V P).rank := by
    intro t
    rw [← Btest_add_smul]
    exact hmax _ (Submodule.add_mem _ hV (Submodule.smul_mem _ t hVd)) _
  have key := first_order_line (Btest T V P) (Btest T Vd Pd) Pmat N bad hmax' hlineN y yd hy hyd
  rw [Pmat_mulVec, Pmat_mulVec] at key
  -- values at `0`
  have he0 : ∀ l, (e l).eval 0 ≠ 0 := fun l => by rw [he, zero_smul, add_zero]; exact hden l
  have hN0 : evV 0 N = E.eval 0 • grco Rsp V P := by
    rw [hNt 0 he0, zero_smul, add_zero, zero_smul, add_zero]
  have hE0 : E.eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]; exact Finset.prod_ne_zero_iff.2 fun l _ => he0 l
  have hND : evV 0 (derV N) = E.derivative.eval 0 • grco Rsp V P +
      E.eval 0 • grdot Rsp V Vd Pd := by
    funext l
    have hEl := hsplit l
    set π₁ := ∏ l' ∈ Finset.univ.erase l, e l'
    have hdn := lineAeval_deriv V Vd (Rsp.num l)
    have hde := lineAeval_deriv V Vd (Rsp.den l)
    have hn0 := hn l 0
    have hd0 := he l 0
    simp only [zero_smul, add_zero] at hn0 hd0
    have hEd : E.derivative = (e l).derivative * π₁ + e l * π₁.derivative := by
      rw [hEl, derivative_mul]
    simp only [evV, derV, N, grco, grdot, GResp.F, GResp.grad,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, derivative_add, derivative_mul, derivative_C,
      derivative_X, eval_add, eval_mul, eval_C, eval_X, zero_mul, add_zero, one_mul, mul_zero,
      zero_add]
    rw [hEd, hEl]
    simp only [eval_add, eval_mul]
    have hsum : ∑ a, (MvPolynomial.eval V (MvPolynomial.pderiv a (Rsp.num l)) *
        MvPolynomial.eval V (Rsp.den l) - MvPolynomial.eval V (Rsp.num l) *
        MvPolynomial.eval V (MvPolynomial.pderiv a (Rsp.den l))) /
        MvPolynomial.eval V (Rsp.den l) ^ 2 * Vd a =
        ((nn l).derivative.eval 0 * (e l).eval 0 - (nn l).eval 0 * (e l).derivative.eval 0) /
          (e l).eval 0 ^ 2 := by
      rw [hdn, hde, hn0, hd0, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hsum, hn0, hd0]
    have h0 := he0 l
    rw [hd0] at h0
    field_simp
    ring
  rw [hN0, hND] at key
  simp only [map_add, map_smul, hyr, smul_zero, zero_add] at key
  rw [← smul_add] at key
  exact (smul_eq_zero.1 key).resolve_left hE0

end LD

section GoodSec
variable (Q : ℕ) [NeZero Q]

/-- the generic conditions at the grid data -/
def gGoodAt (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : GResp m₁ m₂ m₃) (R : ℕ)
    (a : Fin 3 → ZMod Q → ℂ) : Prop :=
  ∀ s ∈ Srun Q R,
    (∀ l, MvPolynomial.eval (Vz MM.T Q a (ell Q s)) (Rsp.den l) ≠ 0) ∧
    (∀ v' ∈ zeroSum, ∀ p', (Btest MM.T v' p').rank ≤
      (Btest MM.T (Vz MM.T Q a (ell Q s)) (Pz MM.T Q a (ell Q s))).rank) ∧
    ∀ ad : Fin 3 → ZMod Q → ℂ, (∀ l u, u ∉ digits MM Q l → ad l u = 0) →
      (∀ l, transformOf Q (ad l) s = 0) → ∃ bad : Finset ℂ, ∀ t ∉ bad,
        gLineAt Rsp MM.T (Vz MM.T Q a (ell Q s) + t • Vz MM.T Q ad (ell Q s))
          (Pz MM.T Q a (ell Q s) + t • Pz MM.T Q ad (ell Q s))

end GoodSec

section GP
open MvPolynomial

/-- **the line property and maximal rank off one hypersurface of `E × ℂ^Idx`** -/
theorem gline_poly (T : Trio m₁ m₂ m₃) (Rsp : GResp m₁ m₂ m₃) (hR : gIsLine T Rsp) :
    ∃ G : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ, ∃ e0 p0 : Idx m₁ m₂ m₃ → ℂ, e0 ∈ zeroSum ∧
      eval (Sum.elim e0 p0) G ≠ 0 ∧
      (∀ e p p', (∀ l, listSum l p = listSum l p') →
        eval (Sum.elim e p) G = eval (Sum.elim e p') G) ∧
      ∀ e ∈ zeroSum, ∀ p, eval (Sum.elim e p) G ≠ 0 →
        gLineAt Rsp T e p ∧ ∀ v' ∈ zeroSum, ∀ p', (Btest T v' p').rank ≤ (Btest T e p).rank := by
  classical
  obtain ⟨G0, hG0, hP⟩ := hR.and (generically_rank_eval_eq_genRank (Bpoly T))
  obtain ⟨xp0, hx0⟩ := exists_eval_ne_zero G0 hG0
  set v0 : Idx m₁ m₂ m₃ → ℂ := fun a => xp0 (Sum.inl a)
  set p0 : Idx m₁ m₂ m₃ → ℂ := fun a => xp0 (Sum.inr a)
  set e0 := projE' v0
  let sh : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ := fun k =>
    match k with
    | Sum.inl a => X (Sum.inl a) + C (v0 a - e0 a)
    | Sum.inr a => (∑ w ∈ univ.filter (fun w => listOf w = listOf a), X (Sum.inr w)) *
        C (1 / ((univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf a)).card : ℂ)) +
          C (projE' p0 a)
  have hsh : ∀ e p, (fun k => eval (Sum.elim e p) (sh k)) =
      Sum.elim (e + (v0 - e0)) (p - projE' p + projE' p0) := by
    intro e p; funext k; rcases k with a | a
    · simp [sh]
    · simp only [sh, map_add, map_mul, map_sum, eval_X, eval_C, Sum.elim_inr, Pi.add_apply,
        Pi.sub_apply, projE'_apply, listSum_eq_sum_filter]
      ring
  have hpp : ∀ p : Idx m₁ m₂ m₃ → ℂ, (p - projE' p + projE' p0) - p ∈ zeroSum := by
    intro p
    rw [show p - projE' p + projE' p0 - p = projE' (p0 - p) by rw [projE'_sub]; ring]
    exact projE'_mem _
  have hve : ∀ e ∈ zeroSum, projE' (e + (v0 - e0)) = e := by
    intro e he
    rw [projE'_add, projE'_sub, projE'_of_mem he, projE'_of_mem (projE'_mem v0), sub_self, add_zero]
  refine ⟨aeval sh G0, e0, p0, projE'_mem v0, ?_, ?_⟩
  · rw [eval_aeval', hsh]
    have : Sum.elim (e0 + (v0 - e0)) (p0 - projE' p0 + projE' p0) = xp0 := by
      funext k; rcases k with a | a <;> simp [v0, p0]
    rw [this]; exact hx0
  refine ⟨fun e p p' h => ?_, ?_⟩
  · rw [eval_aeval', eval_aeval', hsh, hsh]
    have : p - projE' p + projE' p0 = p' - projE' p' + projE' p0 := by
      funext v
      simp only [Pi.add_apply, Pi.sub_apply, projE'_apply, h]
      ring
    rw [this]
  intro e he p hne
  rw [eval_aeval', hsh] at hne
  obtain ⟨⟨hden, hker⟩, hrank⟩ := hP _ hne
  simp only [Sum.elim_inl, Sum.elim_inr] at hden hker hrank
  have hv : projE' (fun a => (e + (v0 - e0)) a) = e := hve e he
  rw [hv] at hden hker
  rw [Bpoly_eval] at hrank
  simp only [Sum.elim_inl, Sum.elim_inr] at hrank
  rw [hv, Btest_eq_of_sub_mem T e (hpp p)] at hrank
  have hsum : ∀ l, listSum l (p - projE' p + projE' p0) = listSum l p := by
    intro l
    have := (mem_zeroSum_iff _).1 (hpp p) l
    rw [map_sub, sub_eq_zero] at this
    exact this
  refine ⟨⟨hden, ?_⟩, fun v' hv' p' => ?_⟩
  · have hB := Btest_eq_of_sub_mem T e (hpp p)
    simp only [Btest] at hB
    rw [hB] at hker
    simp only [hsum] at hker
    exact hker
  · rw [hrank]
    have := rank_eval_le_genRank (Bpoly T) (Sum.elim v' p')
    rw [Bpoly_eval] at this
    simpa [projE'_of_mem hv'] using this

end GP

section GoodGen
open MvPolynomial
variable (Q : ℕ) [NeZero Q]

/-- **`gGoodAt` at generic inputs**, given the surjectivity of B2.8 at each run frequency -/
theorem ggoodAt_generic (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : GResp m₁ m₂ m₃) (R : ℕ)
    (hR : gIsLine MM.T Rsp)
    (hsurj : ∀ s ∈ Srun Q R, ∀ e ∈ zeroSum, ∀ p : Idx m₁ m₂ m₃ → ℂ,
      ∃ x : Fin 3 → ZMod Q → ℂ, (∀ l, x l ∈ Wspace Q (digits MM Q l) R) ∧
        Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s) = e ∧
        ∀ l, listSum l (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) = listSum l p) :
    Generically (σ := InVar Q R (digits MM Q)) (K := ℂ)
      (fun c => gGoodAt Q MM Rsp R (fun l u => coefL Q u (inputsOf Q R (digits MM Q) c l))) := by
  classical
  obtain ⟨G, e0, p0, he0, hG0, hinv, hG⟩ := gline_poly MM.T Rsp hR
  set X0 := digits MM Q
  choose φ hφ using dataPt_poly Q MM R
  set Ψ : ZMod Q → MvPolynomial (InVar Q R X0) ℂ := fun s => aeval (φ s) G
  have hΨ : ∀ s c, eval c (Ψ s) = eval (dataPt Q MM R s c) G := by
    intro s c
    simp only [Ψ]
    rw [eval_aeval', show (fun k => eval c (φ s k)) = dataPt Q MM R s c from
      funext fun k => hφ s k c]
  have hΨne : ∀ s ∈ Srun Q R, Ψ s ≠ 0 := by
    intro s hs h0
    obtain ⟨x, hxW, hV, hP⟩ := hsurj s hs e0 he0 p0
    obtain ⟨c0, hc0⟩ := exists_inputsOf Q R X0 x hxW
    apply hG0
    have h1 := hΨ s c0
    rw [h0, map_zero] at h1
    rw [h1, ← hinv e0 _ p0 hP, ← hV]
    simp only [dataPt]
    rw [show inputsOf Q R (digits MM Q) c0 = x from hc0]
  refine ⟨∏ s ∈ univ.filter (fun s => s ∈ Srun Q R), Ψ s,
    Finset.prod_ne_zero_iff.2 fun s hs => hΨne s (mem_filter.1 hs).2, fun c hc => ?_⟩
  rw [eval_prod, Finset.prod_ne_zero_iff] at hc
  intro s hs
  have hne : eval (dataPt Q MM R s c) G ≠ 0 := by
    rw [← hΨ]; exact hc s (mem_filter.2 ⟨mem_univ _, hs⟩)
  set x := inputsOf Q R X0 c
  set a : Fin 3 → ZMod Q → ℂ := fun l u => coefL Q u (x l)
  have hxW : ∀ l, x l ∈ Wspace Q (X0 l) R := inputsOf_mem Q R X0 c
  have ha : ∀ l u, u ∉ X0 l → a l u = 0 := fun l u hu => (eq_sum_coef Q _ (hxW l).1).2 u hu
  have hV : Vz MM.T Q a (ell Q s) ∈ zeroSum := Vz_mem_zeroSum Q MM a ha fun l => by
    rw [transformOf_coef Q (hxW l).1]; exact (hxW l).2 s hs
  have hD : dataPt Q MM R s c = Sum.elim (Vz MM.T Q a (ell Q s)) (Pz MM.T Q a (ell Q s)) := rfl
  rw [hD] at hne
  obtain ⟨hline, hrank⟩ := hG _ hV _ hne
  refine ⟨hline.1, hrank, fun ad had hadS => ?_⟩
  have hVd : Vz MM.T Q ad (ell Q s) ∈ zeroSum := Vz_mem_zeroSum Q MM ad had hadS
  set q := lineAeval (Sum.elim (Vz MM.T Q a (ell Q s)) (Pz MM.T Q a (ell Q s)))
    (Sum.elim (Vz MM.T Q ad (ell Q s)) (Pz MM.T Q ad (ell Q s))) G
  have hq : ∀ t, q.eval t = eval (Sum.elim (Vz MM.T Q a (ell Q s) + t • Vz MM.T Q ad (ell Q s))
      (Pz MM.T Q a (ell Q s) + t • Pz MM.T Q ad (ell Q s))) G := by
    intro t
    rw [lineAeval_eval]
    congr 2
    funext k; rcases k with b | b <;> simp
  have hq0 : q ≠ 0 := by
    intro h
    apply hne
    have := hq 0
    rw [h] at this
    simpa using this.symm
  refine ⟨q.roots.toFinset, fun t ht => ?_⟩
  have hqt : q.eval t ≠ 0 := fun h0 =>
    ht (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hq0).2 h0))
  rw [hq] at hqt
  exact (hG _ (add_mem hV (Submodule.smul_mem _ t hVd)) _ hqt).1

end GoodGen

section ExtSec
variable (Q : ℕ) [NeZero Q]

theorem gzero_transformOf : transformOf Q (fun _ => (0 : ℂ)) = 0 := by
  funext s; simp [transformOf]

/-- the extension values at a run frequency lie on the line `r(s)` -/
theorem gext_on_line (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : GResp m₁ m₂ m₃) (R : ℕ)
    (x : Fin 3 → ZMod Q → ℂ) (hxW : ∀ l, x l ∈ Wspace Q (digits MM Q l) R)
    (hgood : gGoodAt Q MM Rsp R (fun l u => coefL Q u (x l)))
    {s : ZMod Q} (hs : s ∈ Srun Q R) {f : ZMod Q → ℂ} (hf : f ∈ multipliers Q R (digits MM Q) x) :
    ∃ μ : ℂ, ∀ l, extOf Q R (digits MM Q) x l f s =
      μ * grco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
        (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) l := by
  classical
  set X0 := digits MM Q
  set a : Fin 3 → ZMod Q → ℂ := fun l u => coefL Q u (x l)
  have ha : ∀ l u, u ∉ X0 l → a l u = 0 := fun l u hu => (eq_sum_coef Q _ (hxW l).1).2 u hu
  have hatr : ∀ l, transformOf Q (a l) = x l := fun l => transformOf_coef Q (hxW l).1
  -- the line property at the data
  obtain ⟨-, -, hline⟩ := hgood s hs
  obtain ⟨bad, hbad⟩ := hline (fun _ _ => 0) (fun _ _ _ => rfl)
    (fun l => by rw [gzero_transformOf]; rfl)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  have hL := hbad t ht
  rw [Vz_zero, Pz_zero, smul_zero, add_zero, add_zero] at hL
  -- B2.9 at zero order
  set cb : Fin 3 → ZMod Q → ℂ := fun l u => coefL Q u (extOf Q R X0 x l f)
  have hEV : ∀ l, extOf Q R X0 x l f ∈ Vspace Q (X0 l) := fun l => (extOf_spec Q R X0 x hf l).1
  have hcb : ∀ l u, u ∉ X0 l → cb l u = 0 := fun l u hu => (eq_sum_coef Q _ (hEV l)).2 u hu
  have hcbtr : ∀ l, transformOf Q (cb l) = extOf Q R X0 x l f := fun l => transformOf_coef Q (hEV l)
  have hy0 := tripleDot Q MM R a (fun _ _ => 0) cb cb f f ha (fun _ _ _ => rfl) hcb hcb
    (fun l s hs => by rw [hatr]; exact (hxW l).2 s hs)
    (fun l s _ => by simp [transformOf])
    (fun l t ht => by rw [hcbtr, hatr]; exact (extOf_spec Q R X0 x hf l).2 t ht)
    (fun l t ht => by
      rw [hcbtr, hatr, (extOf_spec Q R X0 x hf l).2 t ht]; simp [transformOf])
    s hs
  rw [Vz_zero, Pz_zero] at hy0
  have hcz : contract (MM.T.Sexp (F := ℂ)) (0 : Idx m₁ m₂ m₃ → ℂ) + contract Jform 0 = 0 := by
    have := Btest_zero (T := MM.T); simpa [Btest] using this
  rw [hcz, Matrix.zero_mulVec, add_zero] at hy0
  have hmem : uvec (Vz MM.T Q cb (ell Q s)) ∈ Submodule.span ℂ
      {grco Rsp (Vz MM.T Q a (ell Q s)) (Pz MM.T Q a (ell Q s))} := by
    rw [← hL.2]
    exact Submodule.mem_map.2 ⟨_, LinearMap.mem_ker.2 (by rw [Matrix.mulVecLin_apply]; exact hy0), rfl⟩
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.1 hmem
  refine ⟨μ, fun l => ?_⟩
  rw [← listSum_Vz_ext Q MM hEV l s, ← hμ]
  rfl

end ExtSec

end Circle.Grid
