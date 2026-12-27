import P.S3.GraphPtOrbit

/-!
# S3/GraphPtSpec — block A: the orbit product at a point is the specialised orbit polynomial

`branchVal_orbit_eval`: let `Y` be a polynomial vector, `Δ` a set of indices and `Q ∈ 𝕂[X]` with
`Q = ∏_{u ∈ Δ} (X − λ_u(Y))` over `K̄` (`orbitPoly_exists`), written `D · Q = N` with `D ∈ ℂ[z,x]`,
`N ∈ ℂ[z,x][X]`. Then for every system of values `Lam` at `p` (`S3.G16.BranchVal`) and every `β`:
`D(p) · ∏_{u ∈ Δ} (β − Σ_a Lam_u,a · Y_a(p)) = N(p)(β)`.
So the product of `S3.GPt.OrbitRoot` is the value of one polynomial in `(z, x)` and the root.
-/

open Circle

noncomputable section

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "A" ED => MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin (EigenData.n ED) × Idx m₁ m₂ m₃)) ℂ

/-- `aeval eigVals` on polynomials in `(z, x)` alone -/
theorem aeval_eigVals_inl {T : Trio m₁ m₂ m₃} (ED : EigenData T) (q : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    MvPolynomial.aeval (eigVals ED) (MvPolynomial.rename Sum.inl q) =
      algebraMap K Kb (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K q) := by
  rw [MvPolynomial.aeval_rename]
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.aeval_X]
    rfl

/-- the linear form on a polynomial vector, through the coefficients `λ_u(e_a)` -/
theorem lam_toBar_eq_sum {T : Trio m₁ m₂ m₃} (ED : EigenData T) (u : Fin ED.n)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    ED.lam u (toBar fun a => algebraMap _ K (Y a)) =
      ∑ a, ED.lam u (fun b => if a = b then 1 else 0) *
        algebraMap K Kb (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K (Y a)) := by
  classical
  have e : (toBar fun a => algebraMap _ K (Y a) : Idx m₁ m₂ m₃ → Kb) =
      ∑ a, algebraMap K Kb (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K (Y a)) •
        (fun b => if a = b then (1 : Kb) else 0) := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single b
      (fun a _ hab => by simp only [Pi.smul_apply, if_neg hab, smul_zero])
      (fun h => absurd (Finset.mem_univ b) h)]
    simp only [toBar, Pi.smul_apply, ↓reduceIte, smul_eq_mul, mul_one]
  rw [e, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- **the orbit product at a point** -/
theorem branchVal_orbit_eval {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n))
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Q : Polynomial K)
    (hQ : Q.map (algebraMap K Kb) =
      ∏ u ∈ Δ, (Polynomial.X - Polynomial.C (ED.lam u (toBar fun a => algebraMap _ K (Y a)))))
    (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (N : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ))
    (hN : N.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D) * Q)
    (p : ZX m₁ m₂ m₃ → ℂ) (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) (hLam : BranchVal ED p Lam) (β : ℂ) :
    MvPolynomial.eval p D * ∏ u ∈ Δ, (β - ∑ a, Lam u a * MvPolynomial.eval p (Y a)) =
      (N.map (MvPolynomial.eval p)).eval β := by
  classical
  set ι : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* (A ED) := (MvPolynomial.rename Sum.inl).toRingHom with hι
  set ev : (A ED) →+* Kb := (MvPolynomial.aeval (eigVals ED)).toRingHom with hev
  set sp : (A ED) →+* ℂ := MvPolynomial.eval (Sum.elim p (fun sa => Lam sa.1 sa.2)) with hsp
  have hevι : ∀ q, ev (ι q) = algebraMap K Kb (algebraMap _ K q) := fun q => aeval_eigVals_inl ED q
  have hspι : ∀ q, sp (ι q) = MvPolynomial.eval p q := fun q => by
    simp only [hsp, hι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.eval_rename]
    rfl
  set L : Fin ED.n → (A ED) := fun u => ∑ a, MvPolynomial.X (Sum.inr (u, a)) * ι (Y a) with hL
  set W : Polynomial (A ED) :=
    Polynomial.C (ι D) * ∏ u ∈ Δ, (Polynomial.X - Polynomial.C (L u)) - N.map ι with hW
  have hevL : ∀ u, ev (L u) = ED.lam u (toBar fun a => algebraMap _ K (Y a)) := fun u => by
    rw [lam_toBar_eq_sum, hL, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, hevι]
    congr 1
    simp only [hev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    rfl
  have hspL : ∀ u, sp (L u) = ∑ a, Lam u a * MvPolynomial.eval p (Y a) := fun u => by
    rw [hL, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, hspι, hsp, MvPolynomial.eval_X]; rfl
  have hWev : W.map ev = 0 := by
    have hNev : (N.map ι).map ev = Polynomial.C (algebraMap K Kb (algebraMap _ K D)) * Q.map (algebraMap K Kb) := by
      rw [Polynomial.map_map]
      have : ev.comp ι = (algebraMap K Kb).comp (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K) :=
        RingHom.ext hevι
      rw [this, ← Polynomial.map_map, hN, Polynomial.map_mul, Polynomial.map_C]
    rw [hW, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, hNev, hevι, hQ]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hevL, sub_self]
  have hWsp : W.map sp = 0 := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    refine hLam (W.coeff n) ?_
    have := congrArg (fun P : Polynomial Kb => P.coeff n) hWev
    simpa [Polynomial.coeff_map, hev] using this
  have hfin := congrArg (Polynomial.eval β) hWsp
  rw [hW, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_map,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_zero,
    sub_eq_zero, hspι] at hfin
  have hcomp : sp.comp ι = (MvPolynomial.eval p : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* ℂ) := RingHom.ext hspι
  rw [hcomp] at hfin
  rw [← hfin]
  congr 1
  refine Finset.prod_congr rfl fun u _ => ?_
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, hspL]

end S3.GPt
