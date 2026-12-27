import P.S5.MarkedPoints
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix

/-!
# S5/MovedB — B5.7(b) at moved marked points

graphroots.md l.169–171, w2-a89.tex "With these coefficients fixed (and so the marked roots), the other
two lists still have submersive evaluations at each unmarked root". B5.7(b) keeps the
marked points on the grid (`t = ξs`); B5.8 needs it at solutions of (3) whose marked points `t_s` have
moved off the grid. Here:

* `movMat`: the matrix of the linearized list-`j` equations at the points `t_s`, on interpolating
  families; at the initial tuple it is diagonal with entries `B_j(X0(ξ_s)) ≠ 0` (`movMat_base`), so its
  determinant is nonzero at all solutions near the initial tuple (`movMat_det_ne`).
* `moved_b_at`: at a solution with that determinant nonzero, the values of list `j` at any `t₀ ≠ 0`,
  `t₀ ∉ {t_s}`, can be prescribed near the current ones by a small change of list `j` only, keeping (3)
  with the same `t` (local surjectivity, `local_onto`; the perturbation is
  `d (T/t₀)^{lo} + (T − t₀) Λ(e)`).
* `moved_b`: the combination, with one radius `ε₁` around the initial tuple.
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- evaluation of a polynomial of `(z, x_l)` only sees `z` and list `l` -/
theorem evalZX_congr_list {l : Fin 3} {g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hg : OnlyList l g)
    (z : ℂ) {x x' : Idx m₁ m₂ m₃ → ℂ} (h : ∀ a, listOf a = l → x a = x' a) :
    evalZX (z, x) g = evalZX (z, x') g := by
  unfold evalZX
  change MvPolynomial.eval₂ (RingHom.id ℂ) _ g = MvPolynomial.eval₂ (RingHom.id ℂ) _ g
  apply MvPolynomial.eval₂_congr
  intro i c hi hc
  cases i with
  | none => rfl
  | some a =>
    simp only [Option.elim_some]
    exact h a (hg c (MvPolynomial.mem_support_iff.mpr hc) a (Finsupp.mem_support_iff.mp hi))

theorem continuous_evalZX (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    Continuous fun pt : ℂ × (Idx m₁ m₂ m₃ → ℂ) => evalZX pt g := by
  have h1 : Continuous fun pt : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      (fun o : ZX m₁ m₂ m₃ => Option.elim o pt.1 pt.2) := by
    refine continuous_pi fun o => ?_
    cases o with
    | none => exact continuous_fst
    | some a => exact (continuous_apply a).comp continuous_snd
  exact (MvPolynomial.continuous_eval g).comp h1

/-- the matrix of the linearized list equations at the points `t`, on the families `Λ (e_k)` -/
def movMat (Q : ℕ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) {m : ℕ}
    (Λ : (Fin m → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ[X])) (t : Fin m → ℂ) (Xf : Idx m₁ m₂ m₃ → ℂ[X]) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun s k => ∑ a, evalZX ((t s) ^ Q, evalFamily Xf (t s)) (MvPolynomial.pderiv (some a) g) *
    (Λ (Pi.single k 1) a).eval (t s)

theorem movMat_mulVec (Q : ℕ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) {m : ℕ}
    (Λ : (Fin m → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ[X])) (t : Fin m → ℂ) (Xf : Idx m₁ m₂ m₃ → ℂ[X])
    (e : Fin m → ℂ) :
    movMat Q g Λ t Xf *ᵥ e = fun s => ∑ a, evalZX ((t s) ^ Q, evalFamily Xf (t s))
      (MvPolynomial.pderiv (some a) g) * (Λ e a).eval (t s) := by
  classical
  funext s
  have he : e = ∑ k, e k • (Pi.single k 1 : Fin m → ℂ) := by
    funext s'
    simp [Finset.sum_apply, Pi.single_apply]
  have hΛ : ∀ a, (Λ e a).eval (t s) = ∑ k, e k * (Λ (Pi.single k 1) a).eval (t s) := by
    intro a
    conv_lhs => rw [he]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_smul, smul_eq_mul]
  simp only [mulVec, dotProduct, movMat, hΛ, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring

/-- at the initial tuple the matrix is diagonal with entries `B_j(X0(ξ_s))` -/
theorem movMat_base (lo hi : Idx m₁ m₂ m₃ → ℤ) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (j : Fin 3) {m : ℕ} (ξs : Fin m → ℂ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hB : atOne f = uPoly j * B) (hξQ : ∀ s, ξs s ^ Q = 1)
    (hsum : ∀ s, listSum j (evalFamily (digitFamily lo hi ξ0) (ξs s)) = 0)
    (Λ : (Fin m → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ[X]))
    (hΛe : ∀ g s, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = j),
      (Λ g a).eval (ξs s) = g s) :
    movMat Q f Λ ξs (digitFamily lo hi ξ0) = Matrix.diagonal fun s =>
      MvPolynomial.eval (evalFamily (digitFamily lo hi ξ0) (ξs s)) B := by
  classical
  ext s k
  simp only [movMat, hξQ s, pderiv_at_one j f B hB _ (hsum s), ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum, hΛe, Matrix.diagonal_apply,
    Pi.single_apply]
  by_cases h : s = k <;> simp [h]

/-- **nondegeneracy near the initial tuple** -/
theorem movMat_det_ne (lo hi : Idx m₁ m₂ m₃ → ℤ) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (j : Fin 3) {m : ℕ} (ξs : Fin m → ℂ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hB : atOne f = uPoly j * B) (hξQ : ∀ s, ξs s ^ Q = 1)
    (hsum : ∀ s, listSum j (evalFamily (digitFamily lo hi ξ0) (ξs s)) = 0)
    (hBne : ∀ s, MvPolynomial.eval (evalFamily (digitFamily lo hi ξ0) (ξs s)) B ≠ 0)
    (Λ : (Fin m → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ[X]))
    (hΛe : ∀ g s, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = j),
      (Λ g a).eval (ξs s) = g s) :
    ∃ ε₁ > 0, ∀ (t : Fin m → ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ), (∀ s, ‖t s - ξs s‖ < ε₁) →
      (∀ a u, ‖ξ a u - ξ0 a u‖ < ε₁) → (movMat Q f Λ t (digitFamily lo hi ξ)).det ≠ 0 := by
  classical
  let F : (digs lo hi → ℂ) × (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ := fun q =>
    movMat Q f Λ (fun s => ξs s + q.2 s) (digitFamily lo hi (coefAdd ξ0 q.1))
  have hF : Continuous F := by
    refine continuous_pi fun s => continuous_pi fun k => ?_
    refine continuous_finsetSum _ fun a _ => Continuous.mul ?_ ?_
    · have h1 := continuous_markedPt lo hi Q ξ0 (ξs s)
      have h2 : Continuous fun q : (digs lo hi → ℂ) × (Fin m → ℂ) => (q.1, q.2 s) :=
        continuous_fst.prodMk ((continuous_apply s).comp continuous_snd)
      exact (continuous_evalZX _).comp (h1.comp h2)
    · exact (Polynomial.continuous _).comp (continuous_const.add
        ((continuous_apply s).comp continuous_snd))
  have hdet : Continuous fun q => (F q).det := hF.matrix_det
  have h0 : (F 0).det ≠ 0 := by
    have : F 0 = movMat Q f Λ ξs (digitFamily lo hi ξ0) := by
      simp only [F, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, add_zero, coefAdd_zero]
    rw [this, movMat_base lo hi Q f j ξs ξ0 B hB hξQ hsum Λ hΛe, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun s _ => hBne s
  obtain ⟨ε₁, hε₁, hc⟩ := Metric.continuousAt_iff.mp hdet.continuousAt ‖(F 0).det‖ (norm_pos_iff.mpr h0)
  refine ⟨ε₁, hε₁, fun t ξ ht hξ => ?_⟩
  have hq : dist ((diffOf (lo := lo) (hi := hi) ξ ξ0), fun s => t s - ξs s) 0 < ε₁ := by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff, pi_norm_lt_iff hε₁, pi_norm_lt_iff hε₁]
    exact ⟨fun d => hξ _ _, fun s => ht s⟩
  have h := hc hq
  have hFq : F ((diffOf (lo := lo) (hi := hi) ξ ξ0), fun s => t s - ξs s) =
      movMat Q f Λ t (digitFamily lo hi ξ) := by
    simp only [F, add_sub_cancel, digitFamily_diffOf]
  rw [hFq, dist_eq_norm] at h
  intro hz
  rw [hz, zero_sub, norm_neg] at h
  exact lt_irrefl _ h

/-- **moved B5.7(b) at one solution** -/
theorem moved_b_at (lo hi : Idx m₁ m₂ m₃ → ℤ) (hlo : ∀ a, 0 ≤ lo a) (hwin : ∀ a, lo a ≤ hi a)
    (Q : ℕ) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hOnly : ∀ l, OnlyList l (f l)) {m : ℕ}
    (j : Fin 3) (Λ : (Fin m → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ[X]))
    (hΛ0 : ∀ g a, listOf a ≠ j → Λ g a = 0)
    (hΛw : ∀ g a n, (Λ g a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1)
    (t : Fin m → ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ) (hsys : MarkedSystem f Q m lo hi t ξ)
    (hdet : (movMat Q (f j) Λ t (digitFamily lo hi ξ)).det ≠ 0)
    (t₀ : ℂ) (ht₀ : t₀ ≠ 0) (hts : ∀ s, t₀ ≠ t s) (ε'' : ℝ) (hε'' : 0 < ε'') :
    ∃ δ > 0, ∀ w : Idx m₁ m₂ m₃ → ℂ,
      (∀ a, listOf a = j → ‖w a - (digitFamily lo hi ξ a).eval t₀‖ < δ) →
      ∃ ξ' : Idx m₁ m₂ m₃ → ℤ → ℂ, MarkedSystem f Q m lo hi t ξ' ∧
        (∀ a u, listOf a ≠ j → ξ' a u = ξ a u) ∧
        (∀ a, listOf a = j → (digitFamily lo hi ξ' a).eval t₀ = w a) ∧
        (∀ a u, u ∉ Finset.Icc (lo a) (hi a) → ξ' a u = ξ a u) ∧
        ∀ a u, ‖ξ' a u - ξ a u‖ < ε'' := by
  classical
  -- the perturbation `Γ(d, e) = d (T/t₀)^{lo} + (T − t₀) Λ(e)` on list `j`
  let monoL : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ[X]) := LinearMap.pi fun a =>
    if listOf a = j then (Polynomial.monomial (lo a).toNat).comp
      ((t₀⁻¹ ^ (lo a).toNat) • LinearMap.proj a) else 0
  let corrL : (Idx m₁ m₂ m₃ → ℂ[X]) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ[X]) := LinearMap.pi fun a =>
    (LinearMap.mulLeft ℂ (X - C t₀)).comp (LinearMap.proj a)
  let ΓL : ((Idx m₁ m₂ m₃ → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ[X]) :=
    monoL.comp (LinearMap.fst ℂ _ _) + (corrL.comp Λ).comp (LinearMap.snd ℂ _ _)
  have hΓ : ∀ q a, ΓL q a = (if listOf a = j then C (t₀⁻¹ ^ (lo a).toNat * q.1 a) *
      X ^ (lo a).toNat else 0) + (X - C t₀) * Λ q.2 a := by
    intro q a
    simp only [ΓL, monoL, corrL, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.pi_apply,
      Pi.add_apply, LinearMap.proj_apply, LinearMap.mulLeft_apply, LinearMap.fst_apply,
      LinearMap.snd_apply]
    split_ifs
    · simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, add_left_inj]
      rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
        Polynomial.C_mul_X_pow_eq_monomial]
    · simp
  have hΓoff : ∀ q a, listOf a ≠ j → ΓL q a = 0 := by
    intro q a ha
    rw [hΓ, if_neg ha, hΛ0 q.2 a ha, mul_zero, zero_add]
  have hΓw : ∀ q a n, (ΓL q a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a := by
    intro q a n hn
    rw [hΓ, coeff_add] at hn
    by_cases h1 : (if listOf a = j then C (t₀⁻¹ ^ (lo a).toNat * q.1 a) * X ^ (lo a).toNat
        else 0).coeff n = 0
    · rw [h1, zero_add, sub_mul, coeff_sub, coeff_C_mul] at hn
      have hw := hΛw q.2 a
      by_cases h2 : t₀ * (Λ q.2 a).coeff n = 0
      · rw [h2, sub_zero] at hn
        cases n with
        | zero => simp at hn
        | succ n =>
          rw [coeff_X_mul] at hn
          have := hw n hn
          push_cast; omega
      · have := hw n (right_ne_zero_of_mul h2)
        have h0 := hlo a
        omega
    · split_ifs at h1 with ha
      · rw [coeff_C_mul_X_pow] at h1
        split_ifs at h1 with hn'
        · subst hn'
          have h0 := hlo a; have := hwin a
          constructor <;> omega
        · exact absurd rfl h1
      · exact absurd (coeff_zero n) h1
  -- the equations of list `j` at the points `t`
  let ℓ : Idx m₁ m₂ m₃ → Fin m → ((Idx m₁ m₂ m₃ → ℂ) × (Fin m → ℂ)) →L[ℂ] ℂ := fun a s =>
    LinearMap.toContinuousLinearMap ((Polynomial.leval (t s)).comp ((LinearMap.proj a).comp ΓL))
  have hℓ : ∀ a s q, ℓ a s q = (ΓL q a).eval (t s) := fun a s q => rfl
  let Xt : Fin m → Idx m₁ m₂ m₃ → ℂ := fun s => evalFamily (digitFamily lo hi ξ) (t s)
  let G : (Idx m₁ m₂ m₃ → ℂ) × (Fin m → ℂ) → (Fin m → ℂ) := fun q s =>
    evalZX ((t s) ^ Q, fun a => Xt s a + ℓ a s q) (f j)
  have hGa : AnalyticAt ℂ G (0, 0) := by
    refine analyticAt_pi_iff.mpr fun s => ?_
    exact analyticAt_evalZX_comp (fun q => ((t s) ^ Q, fun a => Xt s a + ℓ a s q)) _
      (analyticAt_const.prod (analyticAt_pi_iff.mpr fun a =>
        analyticAt_const.add ((ℓ a s).analyticAt _))) (f j)
  have hG0 : G (0, 0) = 0 := by
    funext s
    have h0 : ∀ a, ℓ a s (0, 0) = 0 := fun a => by
      rw [show ((0, 0) : (Idx m₁ m₂ m₃ → ℂ) × (Fin m → ℂ)) = 0 from rfl, map_zero]
    simp only [G, h0, add_zero, Pi.zero_apply]
    exact hsys j s
  have hD := hGa.differentiableAt.hasFDerivAt
  have hsurj : ∀ y : Fin m → ℂ, ∃ e : Fin m → ℂ, (fderiv ℂ G (0, 0)) (0, e) = y := by
    intro y
    set M := movMat Q (f j) Λ t (digitFamily lo hi ξ) with hM
    let e : Fin m → ℂ := M⁻¹ *ᵥ fun s => y s / (t s - t₀)
    refine ⟨e, ?_⟩
    have hline : HasDerivAt (fun ε : ℂ => G ((0, 0) + ε • (0, e)))
        (fun s => ∑ a, evalZX ((t s) ^ Q, Xt s) (MvPolynomial.pderiv (some a) (f j)) *
          ((t s - t₀) * (Λ e a).eval (t s))) 0 := by
      refine hasDerivAt_pi.mpr fun s => ?_
      have hv : ∀ a, ℓ a s (0, e) = (t s - t₀) * (Λ e a).eval (t s) := by
        intro a
        rw [hℓ, hΓ]
        split_ifs <;> simp
      have hfun : (fun ε : ℂ => G ((0, 0) + ε • (0, e)) s) =
          fun ε => evalZX ((t s) ^ Q, fun a => Xt s a + ε * ℓ a s (0, e)) (f j) := by
        funext ε
        have hlin : ∀ a, ℓ a s ((0, 0) + ε • (0, e)) = ε * ℓ a s (0, e) := fun a => by
          rw [show ((0, 0) : (Idx m₁ m₂ m₃ → ℂ) × (Fin m → ℂ)) + ε • (0, e) = ε • (0, e) by simp,
            map_smul, smul_eq_mul]
        simp only [G, hlin]
      rw [hfun]
      have h := hasDerivAt_evalZX (f j) (fun _ => (t s) ^ Q)
        (fun ε a => Xt s a + ε * ℓ a s (0, e)) 0 (fun a => ℓ a s (0, e)) 0
        (hasDerivAt_const _ _) (fun a => by
          simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (ℓ a s (0, e))).const_add (Xt s a))
      convert h using 1
      simp only [mul_zero, zero_mul, add_zero, zero_add, hv]
    rw [HasFDerivAt.apply_eq_of_line hD hline]
    funext s
    have hMe := congrFun (movMat_mulVec Q (f j) Λ t (digitFamily lo hi ξ) e) s
    have hinv : M *ᵥ e = fun s => y s / (t s - t₀) := by
      simp only [e, mulVec_mulVec]
      rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
    rw [hinv] at hMe
    have hne : t s - t₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm (hts s))
    calc ∑ a, evalZX ((t s) ^ Q, Xt s) (MvPolynomial.pderiv (some a) (f j)) *
          ((t s - t₀) * (Λ e a).eval (t s))
        = (t s - t₀) * ∑ a, evalZX ((t s) ^ Q, Xt s) (MvPolynomial.pderiv (some a) (f j)) *
          (Λ e a).eval (t s) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = y s := by
          rw [← hMe]; field_simp
  -- smallness of the coefficient change
  let Φ : ((Idx m₁ m₂ m₃ → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (digs lo hi → ℂ) := (coefL lo hi).comp ΓL
  have hΦc : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  obtain ⟨ρ, hρ, hΦρ⟩ := Metric.continuousAt_iff.mp hΦc.continuousAt ε'' hε''
  obtain ⟨δ, hδ, hloc⟩ := local_onto G 0 0 (fderiv ℂ G (0, 0)) hGa.hasStrictFDerivAt hG0 hsurj ρ hρ
  refine ⟨min δ ρ, lt_min hδ hρ, fun w hw => ?_⟩
  let d : Idx m₁ m₂ m₃ → ℂ := fun a =>
    if listOf a = j then w a - (digitFamily lo hi ξ a).eval t₀ else 0
  have hd : ‖d‖ < min δ ρ := by
    rw [pi_norm_lt_iff (lt_min hδ hρ)]
    intro a
    simp only [d]
    split_ifs with ha
    · exact hw a ha
    · simpa using lt_min hδ hρ
  obtain ⟨e, he, hGe⟩ := hloc d (by rw [sub_zero]; exact lt_of_lt_of_le hd (min_le_left _ _))
  rw [sub_zero] at he
  have hΦd : ‖coefL lo hi (ΓL (d, e))‖ < ε'' := by
    have h := hΦρ (x := (d, e)) (by
      rw [dist_zero_right, Prod.norm_def, max_lt_iff]
      exact ⟨lt_of_lt_of_le hd (min_le_right _ _), he⟩)
    rwa [map_zero, dist_zero_right] at h
  have hpert : ∀ a, pertPoly (coefL lo hi (ΓL (d, e))) a = ΓL (d, e) a := fun a => by
    rw [coefL_apply]; exact pertPoly_coefOf lo hi hlo _ a (hΓw _ a)
  have hfam : ∀ a, digitFamily lo hi (coefAdd ξ (coefL lo hi (ΓL (d, e)))) a =
      digitFamily lo hi ξ a + ΓL (d, e) a := fun a => by rw [digitFamily_coefAdd, hpert]
  refine ⟨coefAdd ξ (coefL lo hi (ΓL (d, e))), fun l s => ?_, fun a u ha => ?_, fun a ha => ?_,
    fun a u hu => ?_, fun a u => ?_⟩
  · by_cases hl : l = j
    · subst hl
      have h := congrFun hGe s
      simp only [G, Pi.zero_apply] at h
      convert h using 3
      funext a
      simp only [evalFamily, hfam, eval_add, hℓ, Xt]
    · rw [evalZX_congr_list (hOnly l) _ (x' := evalFamily (digitFamily lo hi ξ) (t s))]
      · exact hsys l s
      · intro a ha
        simp only [evalFamily, hfam, eval_add, hΓoff _ a (by rw [ha]; exact hl), eval_zero, add_zero]
  · simp only [coefAdd]
    split_ifs with hdu
    · rw [coefL_apply]
      simp [coefOf, hΓoff _ a ha]
    · simp
  · rw [hfam, eval_add, hΓ, if_pos ha]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub, sub_self, zero_mul,
      add_zero, d, if_pos ha]
    have h1 : t₀ ^ (lo a).toNat * t₀⁻¹ ^ (lo a).toNat = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ ht₀, one_pow]
    linear_combination (w a - eval t₀ (digitFamily lo hi ξ a)) * h1
  · simp only [coefAdd]
    rw [dif_neg (fun h => hu (mem_digs.mp h)), add_zero]
  · simp only [coefAdd, add_sub_cancel_left]
    split_ifs with hdu
    · exact lt_of_le_of_lt (norm_le_pi_norm _ _) hΦd
    · simpa using hε''

/-- **moved B5.7(b)**: one radius `ε₁` around a nondegenerate initial tuple (u-sums zero at the
marked roots, `B_l(X0(ξ_s)) ≠ 0`, interpolation on every list) such that at every solution of (3)
within `ε₁`, the values of any list at any `t₀ ≠ 0` off the marked points can be prescribed near the
current ones, by a small change of that list only, with the same marked points -/
theorem moved_b (lo hi : Idx m₁ m₂ m₃ → ℤ) (hlo : ∀ a, 0 ≤ lo a) (hwin : ∀ a, lo a ≤ hi a)
    (Q : ℕ) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hOnly : ∀ l, OnlyList l (f l)) {m : ℕ}
    (ξs : Fin m → ℂ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (B : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hB : ∀ l, atOne (f l) = uPoly l * B l) (hξQ : ∀ s, ξs s ^ Q = 1)
    (hsum : ∀ l s, listSum l (evalFamily (digitFamily lo hi ξ0) (ξs s)) = 0)
    (hBne : ∀ l s, MvPolynomial.eval (evalFamily (digitFamily lo hi ξ0) (ξs s)) (B l) ≠ 0)
    (hint : ∀ l, InterpOK lo hi ξs l) :
    ∃ ε₁ > 0, ∀ (t : Fin m → ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ), MarkedSystem f Q m lo hi t ξ →
      (∀ s, ‖t s - ξs s‖ < ε₁) → (∀ a u, ‖ξ a u - ξ0 a u‖ < ε₁) →
      ∀ (j : Fin 3) (t₀ : ℂ), t₀ ≠ 0 → (∀ s, t₀ ≠ t s) → ∀ ε'' > 0, ∃ δ > 0,
        ∀ w : Idx m₁ m₂ m₃ → ℂ,
          (∀ a, listOf a = j → ‖w a - (digitFamily lo hi ξ a).eval t₀‖ < δ) →
          ∃ ξ' : Idx m₁ m₂ m₃ → ℤ → ℂ, MarkedSystem f Q m lo hi t ξ' ∧
            (∀ a u, listOf a ≠ j → ξ' a u = ξ a u) ∧
            (∀ a, listOf a = j → (digitFamily lo hi ξ' a).eval t₀ = w a) ∧
            (∀ a u, u ∉ Finset.Icc (lo a) (hi a) → ξ' a u = ξ a u) ∧
            ∀ a u, ‖ξ' a u - ξ a u‖ < ε'' := by
  classical
  have hΛ := fun j => exists_linear_interp lo hi ξs j (hint j)
  choose Λ hΛ using hΛ
  have hε := fun j => movMat_det_ne lo hi Q (f j) j ξs ξ0 (B j) (hB j) hξQ (hsum j) (hBne j) (Λ j)
    (fun g s => (hΛ j g).2.2 s)
  choose ε₁ hε₁ hdet using hε
  obtain ⟨ε, hε, hle⟩ := exists_pos_le_all ε₁ hε₁
  refine ⟨ε, hε, fun t ξ hsys ht hξ j t₀ ht₀ hts ε'' hε'' => ?_⟩
  exact moved_b_at lo hi hlo hwin Q f hOnly j (Λ j) (fun g a ha => (hΛ j g).1 a ha)
    (fun g a n hn => (hΛ j g).2.1 a n hn) t ξ hsys
    (hdet j t ξ (fun s => lt_of_lt_of_le (ht s) (hle j)) (fun a u => lt_of_lt_of_le (hξ a u) (hle j)))
    t₀ ht₀ hts ε'' hε''

end Circle.S5c
