import P.Claim4.R1Kron

/-!
# (R1): the specialization point `ψ`

* `powHom`: the field map `ℂ(z, x) → ℂ(z, x)`, `z ↦ z^Q`, `x ↦ x^Q` (from `MvPolynomial.expand`);
* `contract_tauZ_map`: field maps commute with `ι_x τ_z`;
* `FF N = Frac(ℂ(z,x)[U])` (`U` the direction variables, `DirIdx N = Fin N × Fin 2 × Idx`), `embed`, `wF = z`,
  `psiTF : ℂ[T] → FF`, `T ↦ z`, injective.
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-! ### `z ↦ z^Q` on `ℂ(z, x)` -/

theorem expand_comp_injective (Q : ℕ) (hQ : 0 < Q) :
    Function.Injective ((algebraMap (MvPolynomial (Option (Idx m₁ m₂ m₃)) ℂ) (K1 m₁ m₂ m₃)).comp
      (MvPolynomial.expand Q (R := ℂ) (σ := Option (Idx m₁ m₂ m₃))).toRingHom) :=
  (IsFractionRing.injective _ _).comp (MvPolynomial.expand_injective hQ)

/-- **`z ↦ z^Q`, `x ↦ x^Q`** -/
def powHom (Q : ℕ) (hQ : 0 < Q) : K1 m₁ m₂ m₃ →+* K1 m₁ m₂ m₃ :=
  IsFractionRing.lift (expand_comp_injective Q hQ)

theorem powHom_algebraMap (Q : ℕ) (hQ : 0 < Q) (p : MvPolynomial (Option (Idx m₁ m₂ m₃)) ℂ) :
    powHom Q hQ (algebraMap _ (K1 m₁ m₂ m₃) p) = algebraMap _ (K1 m₁ m₂ m₃) (MvPolynomial.expand Q p) :=
  IsFractionRing.lift_algebraMap _ _

theorem powHom_genPt (Q : ℕ) (hQ : 0 < Q) (o : Option (Idx m₁ m₂ m₃)) :
    powHom Q hQ (genPt o : K1 m₁ m₂ m₃) = (genPt o) ^ Q := by
  rw [genPt, powHom_algebraMap, MvPolynomial.expand_X, map_pow]

theorem powHom_zGen (Q : ℕ) (hQ : 0 < Q) : powHom Q hQ (zGen : K1 m₁ m₂ m₃) = zGen ^ Q :=
  powHom_genPt Q hQ none

theorem powHom_xGen (Q : ℕ) (hQ : 0 < Q) (v : Idx m₁ m₂ m₃) :
    powHom Q hQ (xGen v : K1 m₁ m₂ m₃) = (xGen v) ^ Q :=
  powHom_genPt Q hQ (some v)

/-! ### field maps and `ι_x τ_z` -/

theorem tauZ_map {F G : Type*} [Field F] [Field G] (f : F →+* G) (T : Trio m₁ m₂ m₃) (z : F)
    (u v w : Idx m₁ m₂ m₃) : f (T.tauZ z u v w) = T.tauZ (f z) u v w := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [Trio.tauZ, altExtend, map_zpow₀]

theorem contract_tauZ_map {F G : Type*} [Field F] [Field G] (f : F →+* G) (T : Trio m₁ m₂ m₃) (z : F)
    (x : Idx m₁ m₂ m₃ → F) :
    (contract (T.tauZ z) x).map f = contract (T.tauZ (f z)) (fun u => f (x u)) := by
  ext v w; simp [contract, map_sum, map_mul, tauZ_map]

theorem contract_smul_C4 {F : Type*} [Field F] (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F) (a : F)
    (x : Idx m₁ m₂ m₃ → F) : contract τ (a • x) = a • contract τ x := by
  ext v w
  simp only [contract, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem contract_add_C4 {F : Type*} [Field F] (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F)
    (x y : Idx m₁ m₂ m₃ → F) : contract τ (x + y) = contract τ x + contract τ y := by
  ext v w; simp [contract, add_mul, Finset.sum_add_distrib]

theorem contract_neg {F : Type*} [Field F] (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F)
    (x : Idx m₁ m₂ m₃ → F) : contract τ (-x) = -contract τ x := by
  ext v w; simp [contract]

/-! ### the field `FF N` -/

variable (m₁ m₂ m₃) in
/-- the direction variables -/
abbrev DirIdx (N : ℕ) := Fin N × Fin 2 × Idx m₁ m₂ m₃

variable (m₁ m₂ m₃) in
/-- `ℂ(z, x)[U]` -/
abbrev RF (N : ℕ) := MvPolynomial (DirIdx m₁ m₂ m₃ N) (K1 m₁ m₂ m₃)

variable (m₁ m₂ m₃) in
/-- `FF = ℂ(z, x)(U)` -/
abbrev FF (N : ℕ) := FractionRing (RF m₁ m₂ m₃ N)

variable (m₁ m₂ m₃) in
/-- `ℂ(z, x) → FF` -/
def embed (N : ℕ) : K1 m₁ m₂ m₃ →+* FF m₁ m₂ m₃ N :=
  (algebraMap (RF m₁ m₂ m₃ N) (FF m₁ m₂ m₃ N)).comp MvPolynomial.C

variable (m₁ m₂ m₃) in
/-- `ℂ → FF` -/
def cF (N : ℕ) : ℂ →+* FF m₁ m₂ m₃ N := (embed m₁ m₂ m₃ N).comp (algebraMap ℂ (K1 m₁ m₂ m₃))

variable (m₁ m₂ m₃) in
/-- the value of `T` -/
def wF (N : ℕ) : FF m₁ m₂ m₃ N := embed m₁ m₂ m₃ N zGen

variable (m₁ m₂ m₃) in
/-- `T ↦ z` -/
def psiTF (N : ℕ) : ℂ[X] →+* FF m₁ m₂ m₃ N := Polynomial.eval₂RingHom (cF m₁ m₂ m₃ N) (wF m₁ m₂ m₃ N)

theorem embed_injective (N : ℕ) : Function.Injective (embed m₁ m₂ m₃ N) := (embed m₁ m₂ m₃ N).injective

theorem wF_ne_zero (N : ℕ) : wF m₁ m₂ m₃ N ≠ 0 :=
  (map_ne_zero_iff _ (embed_injective N)).2 zGen_ne_zero

theorem psiTF_injective (N : ℕ) : Function.Injective (psiTF m₁ m₂ m₃ N) := by
  have e : psiTF m₁ m₂ m₃ N = (embed m₁ m₂ m₃ N).comp ((algebraMap (MvPolynomial (Option (Idx m₁ m₂ m₃)) ℂ)
      (K1 m₁ m₂ m₃)).comp (Polynomial.toMvPolynomial none).toRingHom) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [psiTF, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.toMvPolynomial_C, cF]
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    · simp only [psiTF, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingHom.coe_comp, Function.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.toMvPolynomial_X, wF]
      rfl
  rw [e]
  have h1 : Function.Injective ((algebraMap (MvPolynomial (Option (Idx m₁ m₂ m₃)) ℂ)
      (K1 m₁ m₂ m₃)).comp (Polynomial.toMvPolynomial none).toRingHom) := by
    intro p q h
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    exact Polynomial.toMvPolynomial_injective none
      (IsFractionRing.injective (MvPolynomial (Option (Idx m₁ m₂ m₃)) ℂ) (K1 m₁ m₂ m₃) h)
  exact (embed_injective N).comp h1

end Circle
