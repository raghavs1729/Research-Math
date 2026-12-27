import P.Circle.ValStatements

/-!
# S45/TangentDiv — B4.7 (`tangentDivisor`) (c) from (b)

(c), `D(z, x + cY) = D(z, x)` for a polynomial field `Y` of a positive plane, follows from
(b) (`D(z,h) = D(z,x) ∏ ℓ_s(h)^{n_s}` on `H` with `n_s = 0` on `Δ`) as in the source (w2-a7.tex
l.347–371, "Inactive `λ` vanish on positive fields and `λ(x) = 1`"): `x ∈ H` (Euler: `τ` alternates, so
`ω x = τ(x, ·, x) = 0`, `x_mem_Hgen`), `ℓ_s(x) = 1` (`EigenData.at_x`), `ℓ_s(Y) = 0` for `s ∉ Δ = active 𝒰`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

theorem altExtend_swap13 {F : Type*} [Field F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F)
    (u v w : Idx m₁ m₂ m₃) : altExtend g u v w = -altExtend g w v u := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp only [altExtend, neg_neg, neg_zero]

/-- **Euler**: the position vector `x` lies in the generic kernel `H = ker ω` -/
theorem x_mem_Hgen (T : Trio m₁ m₂ m₃) :
    (fun v => genPt (some v) : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) ∈ Hgen T := by
  show (omegaGen T).mulVec _ = 0
  funext v
  set x : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun v => genPt (some v)
  set τ := T.tauZ (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃)
  have hsw : ∀ u w, τ w v u = -τ u v w := fun u w => by
    simp only [τ, Trio.tauZ]; exact altExtend_swap13 _ w v u
  have e1 : ∑ w, (∑ u, x u * τ u v w) * x w = ∑ w, ∑ u, x u * x w * τ u v w := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by ring
  have e2 : ∑ w, ∑ u, x u * x w * τ u v w = -∑ w, ∑ u, x u * x w * τ u v w := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hsw w u]; ring
  have hS : ∑ w, (∑ u, x u * τ u v w) * x w = -∑ w, (∑ u, x u * τ u v w) * x w := by
    rw [e1]; exact e2
  have h2 : (2 : Kzx m₁ m₂ m₃) * ∑ w, (∑ u, x u * τ u v w) * x w = 0 := by
    linear_combination hS
  have := (mul_eq_zero.1 h2).resolve_left two_ne_zero
  simpa [Matrix.mulVec, dotProduct, omegaGen, contract] using this

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)}

/-- **B4.7 (c) from (b)** -/
theorem tangent_c_of_b (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (n : Fin ED.n → ℕ)
    (hn : ∀ s ∈ Δ, n s = 0)
    (hb : ∀ h ∈ Hgen MM.T, algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec D h) =
      polyBar D * ∏ s, ED.lam s (toBar h) ^ n s) :
    ∀ 𝒰, PosPlaneAt MM S3 ED Δ 𝒰 → ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 → ∀ c : ℂ,
      aeval (fun o => Option.elim o (X none) (fun a => X (some a) + C c * Y a)) D = D := by
  intro 𝒰 h𝒰 Y hY c
  obtain ⟨dF, L, q₀, Q, k, η, _, -, -, -, -, h⟩ := h𝒰
  obtain ⟨-, -, -, hle, hact⟩ := h
  set xv : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun v => genPt (some v)
  set Yk : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)
  set cK : Kzx m₁ m₂ m₃ := algebraMap ℂ _ c
  have hh : xv + cK • Yk ∈ Hgen MM.T :=
    Submodule.add_mem _ (x_mem_Hgen MM.T) (Submodule.smul_mem _ _ (hle hY))
  have hprod : ∏ s, ED.lam s (toBar (xv + cK • Yk)) ^ n s = 1 := by
    refine Finset.prod_eq_one fun s _ => ?_
    by_cases hs : s ∈ Δ
    · rw [hn s hs, pow_zero]
    · have hY0 : ED.lam s (toBar Yk) = 0 := by
        by_contra h0
        exact hs (by rw [← Finset.mem_coe, ← hact]; exact ⟨Yk, hY, h0⟩)
      have e : toBar (xv + cK • Yk) = toBar xv + algebraMap _ (Kbar m₁ m₂ m₃) cK • toBar Yk := by
        funext a; simp [toBar, Algebra.smul_def]
      rw [e, map_add, map_smul, hY0, smul_zero, add_zero, ED.at_x, one_pow]
  have h1 := hb _ hh
  rw [hprod, mul_one] at h1
  have h2 : evalAtVec D (xv + cK • Yk) = algebraMap _ (Kzx m₁ m₂ m₃) D :=
    (algebraMap (Kzx m₁ m₂ m₃) 𝕂).injective h1
  have hcomp : (IsScalarTower.toAlgHom ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)).comp
      (aeval fun o => Option.elim o (X none) (fun a => X (some a) + C c * Y a)) =
      aeval fun o => Option.elim o (genPt none) (xv + cK • Yk) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | none => simp [genPt]
    | some a =>
      simp only [AlgHom.comp_apply, aeval_X, Option.elim, IsScalarTower.coe_toAlgHom', map_add,
        map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, xv, Yk, cK, genPt]
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃),
        MvPolynomial.algebraMap_eq]
  apply IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
  have := DFunLike.congr_fun hcomp D
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at this
  rw [this, ← h2]
  rfl
