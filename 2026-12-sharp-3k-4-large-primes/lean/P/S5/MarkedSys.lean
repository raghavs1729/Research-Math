import P.S5.Germ

/-!
# S5/MarkedSys — the system (3) of graphroots.md on a finite coefficient space

`digs lo hi` are the digits `(a, u)`, `u ∈ [lo a, hi a]`; `coefAdd ξ0 c` perturbs the coefficients by
`c` on the digits. `sysMap` is `(c, τ) ↦ (f_j((ξ_s + τ_s)^Q, X_{ξ0 + c}(ξ_s + τ_s)))_{j,s}`; it is
analytic, and `hasDerivAt_sysMap` gives its derivative along a line through `(0, 0)`.
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.S5c

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the digits `(a, u)`, `lo a ≤ u ≤ hi a` -/
def digs (lo hi : Idx m₁ m₂ m₃ → ℤ) : Finset (Idx m₁ m₂ m₃ × ℤ) :=
  Finset.univ.biUnion fun a => (Finset.Icc (lo a) (hi a)).image fun u => (a, u)

theorem mem_digs {lo hi : Idx m₁ m₂ m₃ → ℤ} {a : Idx m₁ m₂ m₃} {u : ℤ} :
    (a, u) ∈ digs lo hi ↔ u ∈ Finset.Icc (lo a) (hi a) := by
  simp [digs]

/-- the perturbation of `ξ0` by `c` on the digits -/
def coefAdd {lo hi : Idx m₁ m₂ m₃ → ℤ} (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (c : digs lo hi → ℂ) :
    Idx m₁ m₂ m₃ → ℤ → ℂ := fun a u =>
  ξ0 a u + if h : (a, u) ∈ digs lo hi then c ⟨(a, u), h⟩ else 0

/-- the polynomial `Γ_a(T) = Σ_u c(a,u) T^u` of a perturbation -/
def pertPoly {lo hi : Idx m₁ m₂ m₃ → ℤ} (c : digs lo hi → ℂ) (a : Idx m₁ m₂ m₃) : ℂ[X] :=
  ∑ u ∈ (Finset.Icc (lo a) (hi a)).attach,
    C (c ⟨(a, u.1), mem_digs.mpr u.2⟩) * X ^ u.1.toNat

theorem digitFamily_coefAdd {lo hi : Idx m₁ m₂ m₃ → ℤ} (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (c : digs lo hi → ℂ) (a : Idx m₁ m₂ m₃) :
    digitFamily lo hi (coefAdd ξ0 c) a = digitFamily lo hi ξ0 a + pertPoly c a := by
  simp only [digitFamily, coefAdd, pertPoly, C_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [dif_pos (mem_digs.mpr u.2)]

theorem pertPoly_smul {lo hi : Idx m₁ m₂ m₃ → ℤ} (r : ℂ) (c : digs lo hi → ℂ)
    (a : Idx m₁ m₂ m₃) : pertPoly (r • c) a = C r * pertPoly c a := by
  simp only [pertPoly, Pi.smul_apply, smul_eq_mul, C_mul, Finset.mul_sum, mul_assoc]

/-- the system (3) as a function of the perturbation `c` and the offsets `τ` -/
def sysMap (lo hi : Idx m₁ m₂ m₃ → ℤ) (Q : ℕ) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) {m : ℕ}
    (ξs : Fin m → ℂ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (q : (digs lo hi → ℂ) × (Fin m → ℂ)) :
    Fin 3 × Fin m → ℂ := fun js =>
  evalZX ((ξs js.2 + q.2 js.2) ^ Q,
    evalFamily (digitFamily lo hi (coefAdd ξ0 q.1)) (ξs js.2 + q.2 js.2)) (f js.1)

theorem analyticAt_sysMap (lo hi : Idx m₁ m₂ m₃ → ℤ) (Q : ℕ)
    (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) {m : ℕ} (ξs : Fin m → ℂ)
    (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (q0 : (digs lo hi → ℂ) × (Fin m → ℂ)) :
    AnalyticAt ℂ (sysMap lo hi Q f ξs ξ0) q0 := by
  refine analyticAt_pi_iff.mpr fun js => ?_
  have hT : AnalyticAt ℂ (fun q : (digs lo hi → ℂ) × (Fin m → ℂ) => ξs js.2 + q.2 js.2) q0 :=
    analyticAt_const.add ((analyticAt_pi_iff.mp analyticAt_snd) js.2)
  refine analyticAt_evalZX_comp _ _ (hT.pow Q |>.prod ?_) _
  refine analyticAt_pi_iff.mpr fun a => ?_
  simp only [evalFamily, digitFamily_coefAdd, eval_add]
  refine AnalyticAt.add ?_ ?_
  · exact ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (digitFamily lo hi ξ0 a)) _
      (Set.mem_univ _)).comp hT
  · have heq : (fun q : (digs lo hi → ℂ) × (Fin m → ℂ) => (pertPoly q.1 a).eval (ξs js.2 + q.2 js.2)) =
        fun q => ∑ u ∈ (Finset.Icc (lo a) (hi a)).attach,
          q.1 ⟨(a, u.1), mem_digs.mpr u.2⟩ * (ξs js.2 + q.2 js.2) ^ u.1.toNat := by
      funext q
      simp only [pertPoly, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [heq]
    exact Finset.analyticAt_fun_sum _ fun u _ =>
      ((analyticAt_pi_iff.mp (analyticAt_fst (p := q0))) _).mul (hT.pow _)

/-- the base point `(ξ_s^Q, X0(ξ_s))` -/
abbrev basePt (lo hi : Idx m₁ m₂ m₃ → ℤ) (Q : ℕ) {m : ℕ} (ξs : Fin m → ℂ)
    (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (s : Fin m) : ℂ × (Idx m₁ m₂ m₃ → ℂ) :=
  (ξs s ^ Q, evalFamily (digitFamily lo hi ξ0) (ξs s))

/-- the derivative of `T ↦ f_j(T^Q, X0(T))` at `ξ_s` (the simple-root quantity) -/
def rootDer (lo hi : Idx m₁ m₂ m₃ → ℤ) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) {m : ℕ}
    (ξs : Fin m → ℂ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (s : Fin m) : ℂ :=
  evalZX (basePt lo hi Q ξs ξ0 s) (MvPolynomial.pderiv none f) * ((Q : ℂ) * ξs s ^ (Q - 1)) +
    ∑ a, evalZX (basePt lo hi Q ξs ξ0 s) (MvPolynomial.pderiv (some a) f) *
      (digitFamily lo hi ξ0 a).derivative.eval (ξs s)

/-- **derivative of the system** along the line `ε (γ, δτ)` through the base point -/
theorem hasDerivAt_sysMap (lo hi : Idx m₁ m₂ m₃ → ℤ) (Q : ℕ)
    (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) {m : ℕ} (ξs : Fin m → ℂ)
    (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (γ : digs lo hi → ℂ) (δτ : Fin m → ℂ) (js : Fin 3 × Fin m) :
    HasDerivAt (fun ε : ℂ => sysMap lo hi Q f ξs ξ0 ((0, 0) + ε • (γ, δτ)) js)
      (rootDer lo hi Q (f js.1) ξs ξ0 js.2 * δτ js.2 +
        ∑ a, evalZX (basePt lo hi Q ξs ξ0 js.2) (MvPolynomial.pderiv (some a) (f js.1)) *
          (pertPoly γ a).eval (ξs js.2)) 0 := by
  obtain ⟨j, s⟩ := js
  have hℓ : HasDerivAt (fun ε : ℂ => ξs s + ε * δτ s) (δτ s) 0 := by
    have := (hasDerivAt_id (0 : ℂ)).mul_const (δτ s)
    simpa using (hasDerivAt_const_add_iff (ξs s)).mpr this
  have hfun : (fun ε : ℂ => sysMap lo hi Q f ξs ξ0 ((0, 0) + ε • (γ, δτ)) (j, s)) =
      fun ε => evalZX ((ξs s + ε * δτ s) ^ Q, fun a =>
        (digitFamily lo hi ξ0 a).eval (ξs s + ε * δτ s) +
          ε * (pertPoly γ a).eval (ξs s + ε * δτ s)) (f j) := by
    funext ε
    simp only [sysMap, Prod.smul_mk, Prod.mk_add_mk, zero_add, Pi.smul_apply, smul_eq_mul]
    congr 2
    funext a
    change (digitFamily lo hi (coefAdd ξ0 (ε • γ)) a).eval _ = _
    rw [digitFamily_coefAdd, pertPoly_smul, eval_add, eval_mul, eval_C]
  rw [hfun]
  have hz : HasDerivAt (fun ε : ℂ => (ξs s + ε * δτ s) ^ Q)
      ((Q : ℂ) * (ξs s + 0 * δτ s) ^ (Q - 1) * δτ s) 0 := hℓ.pow Q
  have hx : ∀ a, HasDerivAt (fun ε : ℂ => (digitFamily lo hi ξ0 a).eval (ξs s + ε * δτ s) +
      ε * (pertPoly γ a).eval (ξs s + ε * δτ s))
      ((digitFamily lo hi ξ0 a).derivative.eval (ξs s + 0 * δτ s) * δτ s +
        (1 * (pertPoly γ a).eval (ξs s + 0 * δτ s) +
          0 * ((pertPoly γ a).derivative.eval (ξs s + 0 * δτ s) * δτ s))) 0 := by
    intro a
    refine HasDerivAt.add ?_ ?_
    · exact ((digitFamily lo hi ξ0 a).hasDerivAt _).comp (0 : ℂ) hℓ
    · exact (hasDerivAt_id (0 : ℂ)).mul (((pertPoly γ a).hasDerivAt _).comp (0 : ℂ) hℓ)
  have h := hasDerivAt_evalZX (f j) _ _ _ _ 0 hz hx
  convert h using 1
  · simp only [zero_mul, add_zero, zero_add, one_mul, rootDer, basePt, evalFamily,
      Finset.sum_add_distrib, add_mul, mul_add, Finset.mul_sum]
    have hev : evalFamily (digitFamily lo hi ξ0) (ξs s) =
        fun a => eval (ξs s) (digitFamily lo hi ξ0 a) := rfl
    rw [hev]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [mul_assoc, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring

end Circle.S5c
