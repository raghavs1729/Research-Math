import P.QA.KappaLK
import P.QA.KappaKer
import P.QA.KappaLim

/-!
# QA/KappaRep — the constant as a compressed determinant at each `(z, g)` (step R1 of `lem:w3-kappa`) and the
polynomials of the Baire step

* `rep_C`: for the constant `C` of `QA.covariant_const`, `C(k) = 𝒫(σ_z)(actK (blk3 Ψ₊(z) · g) k)`.
* `closureUV_unitary'`, `isUnit_det_of_memG`: the elements of `G` are unitary.
* `kOf_decomp`: every input is `kOf x y U W`.
* `minorPolyR`: a polynomial whose nonvanishing gives `x` of maximal rank for `τ_z ∘ N`.
-/

open Matrix Circle CirclePlan.Poly Fuchs

open scoped Kronecker

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

theorem closureUV_unitary' {n : Type*} [Fintype n] [DecidableEq n] (a a' : unitary (Matrix n n ℂ)) :
    closureUV a a' ⊆ unitary (Matrix n n ℂ) := by
  refine closure_minimal ?_ Matrix.isCompact_unitary.isClosed
  have : Submonoid.closure {(a : Matrix n n ℂ), (a' : Matrix n n ℂ)} ≤ unitary (Matrix n n ℂ) := by
    rw [Submonoid.closure_le]
    rintro x (rfl | rfl)
    · exact a.2
    · exact a'.2
  exact this

theorem isUnit_det_of_memG {g : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ} (hg : g ∈ closureUV (gU T) (gV T)) :
    IsUnit g.det := by
  have hu := closureUV_unitary' _ _ hg
  exact Matrix.isUnit_det_of_left_inverse (Unitary.star_mul_self_of_mem hu)

theorem kOf_decomp {n₀ q : ℕ} (k : Fuchs.PIn n₀ q → Idx m₁ m₂ m₃ → ℂ) :
    k = Fuchs.kOf (k (Sum.inl ())) (fun t => k (Sum.inr (Sum.inl t)))
      (fun a c => k (Sum.inr (Sum.inr (0, c, a.2))) a.1) (fun a c => k (Sum.inr (Sum.inr (1, c, a.2))) a.1) := by
  funext c a
  rcases c with _ | t | ⟨σ, s, e⟩
  · rfl
  · rfl
  · simp only [Fuchs.kOf]
    have h2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun t => by fin_cases t <;> simp
    rcases h2 σ with rfl | rfl <;> simp

/-- **the constant at one representation** -/
theorem rep_C {n₀ q b : ℕ} (il : Fin n₀ → Fin 3)
    (FA : Fuchs.MonoFrame T.A.b T.A.e) (FB : Fuchs.MonoFrame T.B.b T.B.e) (FC : Fuchs.MonoFrame T.C.b T.C.e)
    (C : (Fuchs.PIn n₀ q → Idx m₁ m₂ m₃ → ℂ) → ℂ)
    (hC : ∀ z : ℂ, 0 < z.im → ∀ k, Fuchs.Ev (Fuchs.Pcov m₁ m₂ m₃ il q b) (Fuchs.Fp FA FB FC z) k = C k)
    (hG : ∀ g ∈ closureUV (gU T) (gV T), ∀ k, C (Fuchs.actK g k) = C k)
    {z : ℂ} (hz : 0 < z.im) {g : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ} (hg : g ∈ closureUV (gU T) (gV T))
    (k : Fuchs.PIn n₀ q → Idx m₁ m₂ m₃ → ℂ) :
    C k = Fuchs.Pval il b (Fuchs.sig T z) (Fuchs.actK (Fuchs.blk3 (FA.Ψp z) (FB.Ψp z) (FC.Ψp z) * g) k) := by
  rw [← hG g hg k, ← hC z hz, Fuchs.Fp, Fuchs.isCovB_Pcov, ← Fuchs.actK_mul, Fuchs.ev_Pcov]

section polys

variable {σ : Type*}

/-- the polynomial matrix of `x ↦ ι_{N x} τ` -/
def contrPoly (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (N : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ)
    (ix : Idx m₁ m₂ m₃ → σ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (MvPolynomial σ ℂ) :=
  fun v w => ∑ u, (∑ l, MvPolynomial.C (N u l) * MvPolynomial.X (ix l)) * MvPolynomial.C (τ u v w)

theorem eval_contrPoly (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (N : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (ix : Idx m₁ m₂ m₃ → σ) (a : σ → ℂ) :
    (contrPoly τ N ix).map (MvPolynomial.eval a) = contract τ (N *ᵥ (a ∘ ix)) := by
  ext v w
  simp [contrPoly, contract, mulVec, dotProduct, map_sum]

/-- the inputs as polynomials: base and directions variable, `U`, `W` fixed -/
def kvar {n₀ q : ℕ} (ix : Idx m₁ m₂ m₃ → σ) (iy : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → σ)
    (U W : Matrix (Idx m₁ m₂ m₃ × Fuchs.Ax n₀) (Fin q) ℂ) : Fuchs.PIn n₀ q × Idx m₁ m₂ m₃ → MvPolynomial σ ℂ
  | (Sum.inl _, u) => MvPolynomial.X (ix u)
  | (Sum.inr (Sum.inl t), u) => MvPolynomial.X (iy t u)
  | (Sum.inr (Sum.inr (s, c, e)), u) => MvPolynomial.C (if s = 0 then U (u, e) c else W (u, e) c)

/-- a covariant at fixed `τ`, `U`, `W` as a polynomial in the base and directions -/
def CP {n₀ q : ℕ} (p : MvPolynomial (Fuchs.CVar (Idx m₁ m₂ m₃) (Fuchs.PIn n₀ q)) ℂ)
    (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (ix : Idx m₁ m₂ m₃ → σ)
    (iy : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → σ) (U W : Matrix (Idx m₁ m₂ m₃ × Fuchs.Ax n₀) (Fin q) ℂ) :
    MvPolynomial σ ℂ :=
  MvPolynomial.aeval (Sum.elim (fun t => MvPolynomial.C (τ t.1 t.2.1 t.2.2)) (kvar ix iy U W)) p

theorem eval_CP {n₀ q : ℕ} (p : MvPolynomial (Fuchs.CVar (Idx m₁ m₂ m₃) (Fuchs.PIn n₀ q)) ℂ)
    (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (ix : Idx m₁ m₂ m₃ → σ)
    (iy : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → σ) (U W : Matrix (Idx m₁ m₂ m₃ × Fuchs.Ax n₀) (Fin q) ℂ) (a : σ → ℂ) :
    MvPolynomial.eval a (CP p τ ix iy U W) = Fuchs.Ev p τ (Fuchs.kOf (a ∘ ix) (fun t u => a (iy t u)) U W) := by
  rw [CP]
  change MvPolynomial.aeval a (MvPolynomial.aeval _ p) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, Fuchs.Ev]
  congr 2
  funext i
  rcases i with t | ⟨c, u⟩
  · simp
  · rcases c with _ | t | ⟨s, col, e⟩
    · simp [kvar, Fuchs.kOf]
    · simp [kvar, Fuchs.kOf]
    · simp only [Sum.elim_inr, kvar, MvPolynomial.aeval_C, Fuchs.kOf]
      split_ifs <;> rfl

end polys

end QA
