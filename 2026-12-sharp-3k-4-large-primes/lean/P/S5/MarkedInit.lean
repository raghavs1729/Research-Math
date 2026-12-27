import P.S5.MarkedProj

/-!
# S5/MarkedInit — the generic initial tuple of B5.7

graphroots.md l.58–103; w2-a89.tex "Start from a tuple with `u_j(X_j(ξ_s)) = 0` … generic". On the
linear space of tuples with all `u_l(X_l(ξ_s)) = 0` (image of `projW`), each of the conditions
* `B_l(X(ξ_s)) ≠ 0` (witness: `prescribe_at` with a point of `exists_ker_list`'s kind),
* `rootDer_l(s) ≠ 0` (simple roots; witness: the above plus a multiple of `bump_at`),
* `q(X(ξ_s)) ≠ 0` for a polynomial `q` nonzero at a point of `E` (charts; witness: `prescribe_at`),
is a polynomial function of the coefficients that is nonzero somewhere, so all hold at once
(`exists_common`).
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

theorem pertPoly_add {lo hi : Idx m₁ m₂ m₃ → ℤ} (c c' : digs lo hi → ℂ) (a : Idx m₁ m₂ m₃) :
    pertPoly (c + c') a = pertPoly c a + pertPoly c' a := by
  simp only [pertPoly, Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib]

theorem digitFamily_coefAdd_zero {lo hi : Idx m₁ m₂ m₃ → ℤ} (c : digs lo hi → ℂ)
    (a : Idx m₁ m₂ m₃) : digitFamily lo hi (coefAdd 0 c) a = pertPoly c a := by
  rw [digitFamily_coefAdd, digitFamily_zero, zero_add]

/-- evaluation of the perturbation at `t` as a linear map -/
def evL (lo hi : Idx m₁ m₂ m₃ → ℤ) (t : ℂ) : (digs lo hi → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) :=
  LinearMap.pi fun a => ∑ u ∈ (Finset.Icc (lo a) (hi a)).attach,
    (t ^ u.1.toNat) • LinearMap.proj (⟨(a, u.1), mem_digs.mpr u.2⟩ : digs lo hi)

theorem evL_apply (lo hi : Idx m₁ m₂ m₃ → ℤ) (t : ℂ) (c : digs lo hi → ℂ) :
    evL lo hi t c = evalFamily (pertPoly c) t := by
  funext a
  simp only [evL, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, evalFamily, eval_pertPoly]
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

/-- the derivative of the perturbation at `t` as a linear map -/
def derL (lo hi : Idx m₁ m₂ m₃ → ℤ) (t : ℂ) : (digs lo hi → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) :=
  LinearMap.pi fun a => ∑ u ∈ (Finset.Icc (lo a) (hi a)).attach,
    ((u.1.toNat : ℂ) * t ^ (u.1.toNat - 1)) •
      LinearMap.proj (⟨(a, u.1), mem_digs.mpr u.2⟩ : digs lo hi)

theorem derL_apply (lo hi : Idx m₁ m₂ m₃ → ℤ) (t : ℂ) (c : digs lo hi → ℂ) :
    derL lo hi t c = fun a => (pertPoly c a).derivative.eval t := by
  funext a
  simp only [derL, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, pertPoly, derivative_sum, derivative_C_mul_X_pow,
    Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun u _ => ?_
  push_cast
  ring

/-- the polynomial in `(x, x')` whose value is `rootDer` at a grid point -/
def rootDerPoly (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (ξ : ℂ) :
    MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ :=
  MvPolynomial.C ((Q : ℂ) * ξ ^ (Q - 1)) *
      MvPolynomial.rename Sum.inl (atOne (MvPolynomial.pderiv none f)) +
    ∑ a, MvPolynomial.rename Sum.inl (atOne (MvPolynomial.pderiv (some a) f)) *
      MvPolynomial.X (Sum.inr a)

theorem rootDer_eq (lo hi : Idx m₁ m₂ m₃ → ℤ) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) {m : ℕ}
    (ξs : Fin m → ℂ) (hξQ : ∀ s, ξs s ^ Q = 1) (c : digs lo hi → ℂ) (s : Fin m) :
    rootDer lo hi Q f ξs (coefAdd 0 c) s =
      MvPolynomial.eval (Sum.elim (evL lo hi (ξs s) c) (derL lo hi (ξs s) c))
        (rootDerPoly Q f (ξs s)) := by
  have hfam : evalFamily (digitFamily lo hi (coefAdd 0 c)) (ξs s) = evL lo hi (ξs s) c := by
    rw [evL_apply]; funext a; exact congrArg (eval (ξs s)) (digitFamily_coefAdd_zero c a)
  simp only [rootDer, basePt, hξQ s, hfam, rootDerPoly, map_add, map_mul, map_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_rename, MvPolynomial.eval_X, Sum.elim_comp_inl,
    Sum.elim_inr, ← eval_atOne, derL_apply, digitFamily_coefAdd_zero]
  ring

theorem evL_sum {lo hi : Idx m₁ m₂ m₃ → ℤ} (t : ℂ) (c : Fin 3 → digs lo hi → ℂ) :
    evL lo hi t (∑ l, c l) = ∑ l, evL lo hi t (c l) := map_sum _ _ _

/-- a perturbation supported on list `l` evaluates to zero off `l` -/
theorem evL_off {lo hi : Idx m₁ m₂ m₃ → ℤ} (t : ℂ) (l : Fin 3) (c : digs lo hi → ℂ)
    (hc : ∀ d : digs lo hi, listOf d.1.1 ≠ l → c d = 0) (a : Idx m₁ m₂ m₃) (ha : listOf a ≠ l) :
    evL lo hi t c a = 0 := by
  rw [evL_apply]
  change (pertPoly c a).eval t = 0
  rw [eval_pertPoly]
  exact Finset.sum_eq_zero fun u _ => by rw [hc _ ha, zero_mul]

/-- two linear maps into `σ → ℂ` combined into one into `σ ⊕ σ → ℂ` -/
def elimL {D σ : Type*} (A B : (D → ℂ) →ₗ[ℂ] (σ → ℂ)) : (D → ℂ) →ₗ[ℂ] (σ ⊕ σ → ℂ) :=
  LinearMap.pi (Sum.elim (fun a => (LinearMap.proj a).comp A) (fun a => (LinearMap.proj a).comp B))

theorem elimL_apply {D σ : Type*} (A B : (D → ℂ) →ₗ[ℂ] (σ → ℂ)) (c : D → ℂ) :
    elimL A B c = Sum.elim (A c) (B c) := by
  funext i; cases i <;> rfl

/-- **the generic initial tuple** -/
theorem exists_initial (lo hi : Idx m₁ m₂ m₃ → ℤ) (hlo : ∀ a, 0 ≤ lo a) (hwin : ∀ a, lo a ≤ hi a)
    (Q : ℕ) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) {m : ℕ} (ξs : Fin m → ℂ)
    (hξQ : ∀ s, ξs s ^ Q = 1) (hξ0 : ∀ s, ξs s ≠ 0)
    (B : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hB : ∀ l, atOne (f l) = uPoly l * B l)
    (hBex : ∀ l, ∃ v : Idx m₁ m₂ m₃ → ℂ, listSum l v = 0 ∧ (∀ a, listOf a ≠ l → v a = 0) ∧
      MvPolynomial.eval v (B l) ≠ 0)
    (hint : ∀ l, InterpOK lo hi ξs l)
    (q : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (vs : Idx m₁ m₂ m₃ → ℂ) (hvs : ∀ l, listSum l vs = 0)
    (hq : MvPolynomial.eval vs q ≠ 0) :
    ∃ ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ,
      (∀ l s, listSum l (evalFamily (digitFamily lo hi ξ0) (ξs s)) = 0) ∧
      (∀ l s, MvPolynomial.eval (evalFamily (digitFamily lo hi ξ0) (ξs s)) (B l) ≠ 0) ∧
      (∀ l s, rootDer lo hi Q (f l) ξs ξ0 s ≠ 0) ∧
      (∀ s, MvPolynomial.eval (evalFamily (digitFamily lo hi ξ0) (ξs s)) q ≠ 0) := by
  classical
  obtain ⟨I⟩ := nonempty_interpData lo hi ξs hint
  set P := projW lo hi ξs I
  have hfam : ∀ (c : digs lo hi → ℂ) (s : Fin m),
      evalFamily (digitFamily lo hi (coefAdd 0 c)) (ξs s) = evL lo hi (ξs s) c := by
    intro c s; rw [evL_apply]; funext a; exact congrArg (eval (ξs s)) (digitFamily_coefAdd_zero c a)
  -- the conditions as functions of `c`
  let φ : ((Fin 3 × Fin m) ⊕ (Fin 3 × Fin m) ⊕ Fin m) → (digs lo hi → ℂ) → ℂ
    | Sum.inl ls => fun c => MvPolynomial.eval (evL lo hi (ξs ls.2) (P c)) (B ls.1)
    | Sum.inr (Sum.inl ls) => fun c => rootDer lo hi Q (f ls.1) ξs (coefAdd 0 (P c)) ls.2
    | Sum.inr (Sum.inr s) => fun c => MvPolynomial.eval (evL lo hi (ξs s) (P c)) q
  have hpoly : ∀ k, IsPolyFn (φ k) := by
    rintro (ls | ls | s)
    · exact isPolyFn_eval_linear (B ls.1) ((evL lo hi (ξs ls.2)).comp P)
    · obtain ⟨R, hR⟩ := isPolyFn_eval_linear (rootDerPoly Q (f ls.1) (ξs ls.2))
        (elimL ((evL lo hi (ξs ls.2)).comp P) ((derL lo hi (ξs ls.2)).comp P))
      refine ⟨R, fun c => ?_⟩
      have h1 := hR c
      simp only [elimL_apply, LinearMap.comp_apply] at h1
      rw [← h1]
      exact rootDer_eq lo hi Q (f ls.1) ξs hξQ (P c) ls.2
    · exact isPolyFn_eval_linear q ((evL lo hi (ξs s)).comp P)
  -- witnesses
  have hW1 : ∀ l (s : Fin m), ∃ c : digs lo hi → ℂ, (∀ l', uValL lo hi ξs l' c = 0) ∧
      ∃ v : Idx m₁ m₂ m₃ → ℂ, evL lo hi (ξs s) c = v ∧ listSum l v = 0 ∧
        MvPolynomial.eval v (B l) ≠ 0 := by
    intro l s
    obtain ⟨v, hv0, hvoff, hvB⟩ := hBex l
    obtain ⟨c, hcoff, hcv, hcu⟩ := prescribe_at lo hi hlo hwin ξs l (hint l) (ξs s) (hξ0 s) v hv0
    refine ⟨c, hcu, v, ?_, hv0, hvB⟩
    funext a
    by_cases ha : listOf a = l
    · rw [evL_apply]; exact hcv a ha
    · rw [evL_off _ l c hcoff a ha, hvoff a ha]
  have hw : ∀ k, ∃ c, φ k c ≠ 0 := by
    rintro (⟨l, s⟩ | ⟨l, s⟩ | s)
    · obtain ⟨c, hcu, v, hcv, -, hvB⟩ := hW1 l s
      refine ⟨c, ?_⟩
      simp only [φ, P, projW_of lo hi ξs I c hcu, hcv]
      exact hvB
    · obtain ⟨c1, hc1u, v, hc1v, hv0, hvB⟩ := hW1 l s
      obtain ⟨c2, hc2v, hc2d, hc2u⟩ := bump_at lo hi hlo ξs l (hint l) s
      set u1 := ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        (pertPoly c1 a).derivative.eval (ξs s)
      obtain ⟨lam, hlam⟩ : ∃ lam : ℂ,
          evalZX (1, v) (MvPolynomial.pderiv none (f l)) * ((Q : ℂ) * ξs s ^ (Q - 1)) +
            MvPolynomial.eval v (B l) * (u1 + lam) = MvPolynomial.eval v (B l) :=
        ⟨(MvPolynomial.eval v (B l) -
            evalZX (1, v) (MvPolynomial.pderiv none (f l)) * ((Q : ℂ) * ξs s ^ (Q - 1))) /
              MvPolynomial.eval v (B l) - u1, by field_simp; ring⟩
      refine ⟨c1 + lam • c2, ?_⟩
      have hcu : ∀ l', uValL lo hi ξs l' (c1 + lam • c2) = 0 := fun l' => by
        rw [map_add, map_smul, hc1u, hc2u, smul_zero, add_zero]
      simp only [φ, P, projW_of lo hi ξs I _ hcu]
      have hx : evalFamily (digitFamily lo hi (coefAdd 0 (c1 + lam • c2))) (ξs s) = v := by
        rw [hfam, map_add, map_smul, hc1v]
        have : evL lo hi (ξs s) c2 = 0 := by rw [evL_apply]; funext a; exact hc2v a
        rw [this, smul_zero, add_zero]
      simp only [rootDer, basePt, hξQ s, hx]
      rw [sum_pderiv_pert l (f l) (B l) (hB l) v hv0]
      have hder : listSum l (fun a => (digitFamily lo hi (coefAdd 0 (c1 + lam • c2)) a).derivative.eval
          (ξs s)) = u1 + lam := by
        change ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), _ = _
        simp only [digitFamily_coefAdd_zero, pertPoly_add, pertPoly_smul, derivative_add,
          derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul, eval_C,
          Finset.sum_add_distrib, ← Finset.mul_sum, hc2d, mul_one, u1]
      rw [hder, hlam]
      exact hvB
    · -- the chart condition
      have hc : ∀ l, ∃ c : digs lo hi → ℂ, (∀ d : digs lo hi, listOf d.1.1 ≠ l → c d = 0) ∧
          (∀ a, listOf a = l → (pertPoly c a).eval (ξs s) = vs a) ∧
          ∀ l', uValL lo hi ξs l' c = 0 := fun l =>
        prescribe_at lo hi hlo hwin ξs l (hint l) (ξs s) (hξ0 s) vs (hvs l)
      choose cl hcloff hclv hclu using hc
      refine ⟨∑ l, cl l, ?_⟩
      have hcu : ∀ l', uValL lo hi ξs l' (∑ l, cl l) = 0 := fun l' => by
        rw [map_sum]; simp [hclu]
      simp only [φ, P, projW_of lo hi ξs I _ hcu]
      have hv : evL lo hi (ξs s) (∑ l, cl l) = vs := by
        funext a
        rw [evL_sum, Finset.sum_apply, Finset.sum_eq_single (listOf a)]
        · rw [evL_apply]; exact hclv _ a rfl
        · intro l _ hl; exact evL_off _ l (cl l) (hcloff l) a (Ne.symm hl)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hv]; exact hq
  obtain ⟨c, hcall⟩ := exists_common φ hpoly hw
  refine ⟨coefAdd 0 (P c), fun l s => ?_, fun l s => ?_, fun l s => ?_, fun s => ?_⟩
  · rw [hfam, evL_apply]; exact listSum_projW lo hi hlo ξs I l c s
  · rw [hfam]; exact hcall (Sum.inl (l, s))
  · exact hcall (Sum.inr (Sum.inl (l, s)))
  · rw [hfam]; exact hcall (Sum.inr (Sum.inr s))

end Circle.S5c
