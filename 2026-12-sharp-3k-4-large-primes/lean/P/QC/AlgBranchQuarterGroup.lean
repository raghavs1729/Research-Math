import P.QC.AlgBranchCompanion
import P.QC.ShortTest2
import P.QA.BlockGroup
import P.QA.BlocksAlg
import P.QA.Complexify
import P.QA.Rotate

/-!
# QC/AlgBranchQuarterGroup — the group input `QuarterGroupInput` (w3-mono.tex thm:w3-blocks(a), cor:w3-joint-companion)

`quarterGroupInput : ∀ QM, QuarterGroupInput QM` (statement of `P/QC/ShortTest2.lean`, verbatim).

* linear algebra over a field `k ⊇ ℂ` (`stab`, `top_of_kron`, `sym_of_kron`): the complex matrices preserving a
  `k`-subspace `L` form a complex subspace closed under products. If it contains every `X ⊗ Y`, then a nonzero
  pure tensor in `L` forces `L = ⊤`. If it contains every `X ⊗ φ X ψ` (`ψ = φ⁻¹`), then it forces
  `a ⊗ φ a ∈ L` for all `a` (polarization);
* calculus (`kron_deriv`, `extend_su`): if it contains `(A e^{tx} A') ⊗ (B e^{ty} B')` for all real `t`, it contains
  the derivative at `0`; a complex-linear condition that holds on `su(m)` and at `1` holds everywhere;
* group (`stab_G`, `kron_of_lie`): the closure `G` of the joint monodromy group maps into it, and every element of the
  Lie algebra `𝔤` of `G` gives a derivative;
* blocks (`dichs`): by `QA.blocks_algebra` on `QA.lieH`, two lists are either independent in `𝔤`, or tied by a
  unitary `P` (`Dich`);
* companions (`data0`–`data2`): `compQ l` is conjugate to the unitary pair of list `l` (`companion_model`).
-/

open Matrix Fuchs CirclePlan.Poly
open scoped Kronecker

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle

namespace QC

namespace AlgBranchQG

section lin

variable {k : Type*} [Field k] [Algebra ℂ k] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
  [DecidableEq ι₂]

/-- the complex matrices that preserve the `k`-subspace `L` -/
def stab (L : Submodule k (ι₁ × ι₂ → k)) : Submodule ℂ (Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) where
  carrier := {A | ∀ y ∈ L, A.map (algebraMap ℂ k) *ᵥ y ∈ L}
  add_mem' {A B} hA hB := fun y hy => by
    have e : (A + B).map (algebraMap ℂ k) = A.map (algebraMap ℂ k) + B.map (algebraMap ℂ k) :=
      Matrix.map_add _ (map_add _) A B
    rw [e, add_mulVec]; exact L.add_mem (hA y hy) (hB y hy)
  zero_mem' := fun y _ => by
    have e : (0 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ).map (algebraMap ℂ k) = 0 := Matrix.map_zero _ (map_zero _)
    rw [e, zero_mulVec]; exact L.zero_mem
  smul_mem' c A hA := fun y hy => by
    have e : (c • A).map (algebraMap ℂ k) = algebraMap ℂ k c • A.map (algebraMap ℂ k) := by
      ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    rw [e, smul_mulVec]; exact L.smul_mem _ (hA y hy)

theorem mem_stab {L : Submodule k (ι₁ × ι₂ → k)} {A : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ} :
    A ∈ stab L ↔ ∀ y ∈ L, A.map (algebraMap ℂ k) *ᵥ y ∈ L := Iff.rfl

theorem stab_mul {L : Submodule k (ι₁ × ι₂ → k)} {A B : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ} (hA : A ∈ stab L)
    (hB : B ∈ stab L) : A * B ∈ stab L := fun y hy => by
  rw [Matrix.map_mul, ← mulVec_mulVec]; exact hA _ (hB y hy)

theorem stab_one (L : Submodule k (ι₁ × ι₂ → k)) : (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) ∈ stab L := fun y hy => by
  rw [Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]; exact hy

/-- the pure tensor `u ⊗ v` -/
def pure (u : ι₁ → k) (v : ι₂ → k) : ι₁ × ι₂ → k := fun c => u c.1 * v c.2

theorem kron_mulVec_pure (X : Matrix ι₁ ι₁ ℂ) (Y : Matrix ι₂ ι₂ ℂ) (u : ι₁ → k) (v : ι₂ → k) :
    (X ⊗ₖ Y).map (algebraMap ℂ k) *ᵥ pure u v =
      pure (X.map (algebraMap ℂ k) *ᵥ u) (Y.map (algebraMap ℂ k) *ᵥ v) := by
  ext ⟨a, b⟩
  simp only [pure, mulVec, dotProduct, Matrix.map_apply, kronecker_apply, Fintype.sum_prod_type, map_mul,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

theorem pure_single (p : ι₁) (q : ι₂) :
    pure (Pi.single p (1 : k)) (Pi.single q (1 : k)) = Pi.single (p, q) 1 := by
  ext ⟨a, b⟩
  by_cases ha : a = p <;> by_cases hb : b = q <;> simp [pure, Pi.single_apply, ha, hb]

theorem pure_smul (c d : k) (u : ι₁ → k) (v : ι₂ → k) : pure (c • u) (d • v) = (c * d) • pure u v := by
  ext x; simp only [pure, Pi.smul_apply, smul_eq_mul]; ring

/-- `f · u = Σ f_c u_c` for a complex `f` and a `k`-vector `u` -/
def ell (f : ι₁ → ℂ) (u : ι₁ → k) : k := ∑ c, algebraMap ℂ k (f c) * u c

theorem ell_single (p : ι₁) (u : ι₁ → k) : ell (Pi.single p 1) u = u p := by
  simp [ell, Pi.single_apply]

theorem ell_add (f g : ι₁ → ℂ) (u : ι₁ → k) : ell (f + g) u = ell f u + ell g u := by
  simp only [ell, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem vmv_mulVec (p : ι₁) (f : ι₁ → ℂ) (u : ι₁ → k) :
    (vecMulVec (Pi.single p 1) f).map (algebraMap ℂ k) *ᵥ u = ell f u • Pi.single p 1 := by
  ext a
  by_cases ha : a = p
  · subst ha; simp [mulVec, dotProduct, vecMulVec_apply, ell]
  · simp [mulVec, dotProduct, vecMulVec_apply, ha]

theorem vmv_mulVec' (c : ι₁ → ℂ) (p : ι₁) (u : ι₁ → k) :
    (vecMulVec c (Pi.single p 1)).map (algebraMap ℂ k) *ᵥ u = u p • fun i => algebraMap ℂ k (c i) := by
  ext a
  simp [mulVec, dotProduct, vecMulVec_apply, Pi.single_apply, mul_comm, apply_ite (algebraMap ℂ k), mul_ite,
    Finset.sum_ite_eq']

theorem exists_f {u v : ι₁ → k} (hu : u ≠ 0) (hv : v ≠ 0) : ∃ f : ι₁ → ℂ, ell f u ≠ 0 ∧ ell f v ≠ 0 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hu
  obtain ⟨q, hq⟩ := Function.ne_iff.mp hv
  simp only [Pi.zero_apply] at hp hq
  by_cases h1 : v p = 0
  · by_cases h2 : u q = 0
    · refine ⟨Pi.single p 1 + Pi.single q 1, ?_, ?_⟩ <;> rw [ell_add, ell_single, ell_single]
      · rwa [h2, add_zero]
      · rwa [h1, zero_add]
    · exact ⟨Pi.single q 1, by rwa [ell_single], by rwa [ell_single]⟩
  · exact ⟨Pi.single p 1, by rwa [ell_single], by rwa [ell_single]⟩

theorem sum_single_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → k) :
    ∑ p, a p • (Pi.single p 1 : ι → k) = a := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

/-- **all of `X ⊗ Y`**: a nonzero pure tensor generates everything -/
theorem top_of_kron {L : Submodule k (ι₁ × ι₂ → k)}
    (hK : ∀ (X : Matrix ι₁ ι₁ ℂ) (Y : Matrix ι₂ ι₂ ℂ), X ⊗ₖ Y ∈ stab L) {u : ι₁ → k} {v : ι₂ → k}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : pure u v ∈ L) : L = ⊤ := by
  obtain ⟨p0, hp0⟩ := Function.ne_iff.mp hu
  obtain ⟨q0, hq0⟩ := Function.ne_iff.mp hv
  simp only [Pi.zero_apply] at hp0 hq0
  have hb : ∀ c : ι₁ × ι₂, (Pi.single c 1 : ι₁ × ι₂ → k) ∈ L := by
    rintro ⟨p, q⟩
    have h := hK (vecMulVec (Pi.single p 1) (Pi.single p0 1)) (vecMulVec (Pi.single q 1) (Pi.single q0 1)) _ huv
    rw [kron_mulVec_pure, vmv_mulVec, vmv_mulVec, ell_single, ell_single, pure_smul, pure_single] at h
    exact (L.smul_mem_iff (mul_ne_zero hp0 hq0)).mp h
  rw [eq_top_iff]
  intro y _
  rw [← sum_single_smul y]
  exact L.sum_mem fun c _ => L.smul_mem _ (hb c)

theorem algebraMap_single (p : ι₁) : (fun i => algebraMap ℂ k ((Pi.single p 1 : ι₁ → ℂ) i)) = Pi.single p 1 := by
  ext i; by_cases h : i = p <;> simp [Pi.single_apply, h]

theorem algebraMap_single_apply (p i : ι₁) :
    algebraMap ℂ k ((Pi.single p 1 : ι₁ → ℂ) i) = (Pi.single p 1 : ι₁ → k) i := by
  by_cases h : i = p <;> simp [h]

theorem two_ne_zero' : (2 : k) ≠ 0 := by
  have h : algebraMap ℂ k 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
  rwa [map_ofNat] at h

/-- **all of `X ⊗ φ X ψ`**: a nonzero pure tensor gives every `a ⊗ φ a` -/
theorem sym_of_kron {L : Submodule k (ι₁ × ι₂ → k)} {φ : Matrix ι₂ ι₁ ℂ} {ψ : Matrix ι₁ ι₂ ℂ} (hψφ : ψ * φ = 1)
    (hφψ : φ * ψ = 1) (hK : ∀ X : Matrix ι₁ ι₁ ℂ, X ⊗ₖ (φ * X * ψ) ∈ stab L) {u : ι₁ → k} {v : ι₂ → k}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : pure u v ∈ L) :
    ∀ a : ι₁ → k, pure a (φ.map (algebraMap ℂ k) *ᵥ a) ∈ L := by
  set ι := algebraMap ℂ k
  have hone₁ : (ψ * φ).map ι = 1 := by rw [hψφ]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hone₂ : (φ * ψ).map ι = 1 := by rw [hφψ]; exact Matrix.map_one _ (map_zero _) (map_one _)
  set v' := ψ.map ι *ᵥ v
  have hv'v : φ.map ι *ᵥ v' = v := by rw [mulVec_mulVec, ← Matrix.map_mul, hone₂, one_mulVec]
  have hv' : v' ≠ 0 := fun h => hv (by rw [← hv'v, h, mulVec_zero])
  obtain ⟨f, hfu, hfv⟩ := exists_f hu hv'
  have h1 : ∀ p, pure (Pi.single p 1) (φ.map ι *ᵥ Pi.single p 1) ∈ L := by
    intro p
    have h := hK (vecMulVec (Pi.single p 1) f) _ huv
    rw [kron_mulVec_pure, vmv_mulVec] at h
    have e : (φ * vecMulVec (Pi.single p 1) f * ψ).map ι *ᵥ v = ell f v' • (φ.map ι *ᵥ Pi.single p 1) := by
      rw [Matrix.map_mul, Matrix.map_mul, ← mulVec_mulVec, ← mulVec_mulVec, vmv_mulVec, mulVec_smul]
    rw [e, pure_smul] at h
    exact (L.smul_mem_iff (mul_ne_zero hfu hfv)).mp h
  obtain ⟨p0, -⟩ := Function.ne_iff.mp hu
  have h2 : ∀ c : ι₁ → ℂ, pure (fun i => ι (c i)) (φ.map ι *ᵥ fun i => ι (c i)) ∈ L := by
    intro c
    have h := hK (vecMulVec c (Pi.single p0 1)) _ (h1 p0)
    rw [kron_mulVec_pure, vmv_mulVec', Pi.single_eq_same, one_smul] at h
    have e : (φ * vecMulVec c (Pi.single p0 1) * ψ).map ι *ᵥ (φ.map ι *ᵥ Pi.single p0 1) =
        φ.map ι *ᵥ fun i => ι (c i) := by
      rw [Matrix.map_mul, Matrix.map_mul, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ (ψ.map ι),
        ← Matrix.map_mul, hone₁, one_mulVec, vmv_mulVec', Pi.single_eq_same, one_smul]
    rwa [e] at h
  -- polarization
  let Bq : (ι₁ → k) →ₗ[k] (ι₁ → k) →ₗ[k] (ι₁ × ι₂ → k) :=
    LinearMap.mk₂ k (fun a b => pure a (φ.map ι *ᵥ b))
      (fun a a' b => by ext x; simp [pure, add_mul])
      (fun c a b => by ext x; simp [pure, mul_assoc])
      (fun a b b' => by ext x; simp [pure, mulVec_add, mul_add])
      (fun c a b => by ext x; simp [pure, mulVec_smul]; ring)
  have hBq : ∀ a b, Bq a b = pure a (φ.map ι *ᵥ b) := fun a b => rfl
  have hpq : ∀ p q, Bq (Pi.single p 1) (Pi.single q 1) + Bq (Pi.single q 1) (Pi.single p 1) ∈ L := by
    intro p q
    have hc : (fun i => ι ((Pi.single p 1 + Pi.single q 1 : ι₁ → ℂ) i)) = Pi.single p 1 + Pi.single q 1 := by
      ext i; simp only [Pi.add_apply, map_add]
      exact congrArg₂ (· + ·) (algebraMap_single_apply p i) (algebraMap_single_apply q i)
    have h := L.sub_mem (L.sub_mem (h2 (Pi.single p 1 + Pi.single q 1)) (h2 (Pi.single p 1))) (h2 (Pi.single q 1))
    rw [hc, algebraMap_single, algebraMap_single, ← hBq, ← hBq, ← hBq] at h
    simp only [map_add, LinearMap.add_apply] at h
    convert h using 1; abel
  have hall : ∀ a b, Bq a b + Bq b a ∈ L := by
    intro a b
    have e : Bq a b + Bq b a = (Bq + Bq.flip) a b := rfl
    rw [e, ← sum_single_smul a, ← sum_single_smul b]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact L.sum_mem fun _ _ => L.smul_mem _ (L.sum_mem fun _ _ => L.smul_mem _ (hpq _ _))
  intro a
  have h := L.smul_mem (2 : k)⁻¹ (hall a a)
  rw [← two_smul k (Bq a a), smul_smul, inv_mul_cancel₀ two_ne_zero', one_smul] at h
  exact h

end lin

section deriv

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- **the derivative at `0`** of `t ↦ (A e^{tx} A') ⊗ (B e^{ty} B')` stays in a complex subspace -/
theorem kron_deriv {m m' : ℕ} (S : Submodule ℂ (Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ)) (A : Matrix ι₁ (Fin m) ℂ)
    (A' : Matrix (Fin m) ι₁ ℂ) (B : Matrix ι₂ (Fin m') ℂ) (B' : Matrix (Fin m') ι₂ ℂ)
    (x : Matrix (Fin m) (Fin m) ℂ) (y : Matrix (Fin m') (Fin m') ℂ)
    (h : ∀ t : ℝ, (A * NormedSpace.exp (t • x) * A') ⊗ₖ (B * NormedSpace.exp (t • y) * B') ∈ S) :
    (A * x * A') ⊗ₖ (B * B') + (A * A') ⊗ₖ (B * y * B') ∈ S := by
  let L₁ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℝ] Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
    { toFun := fun X => (A * X * A') ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul, add_kronecker]
      map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul, smul_kronecker]; rfl }
  let L₂ : Matrix (Fin m') (Fin m') ℂ →ₗ[ℝ] Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
    { toFun := fun Y => (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (B * Y * B')
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul, kronecker_add]
      map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul, kronecker_smul]; rfl }
  have hd₁ : HasDerivAt (fun t : ℝ => L₁ (NormedSpace.exp (t • x))) (L₁ x) 0 := by
    have h0 := hasDerivAt_exp_smul_const (𝕂 := ℝ) x 0
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h0
    exact (LinearMap.toContinuousLinearMap L₁).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0
  have hd₂ : HasDerivAt (fun t : ℝ => L₂ (NormedSpace.exp (t • y))) (L₂ y) 0 := by
    have h0 := hasDerivAt_exp_smul_const (𝕂 := ℝ) y 0
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h0
    exact (LinearMap.toContinuousLinearMap L₂).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0
  have hprod := hd₁.mul hd₂
  have hf : ∀ t : ℝ, L₁ (NormedSpace.exp (t • x)) * L₂ (NormedSpace.exp (t • y)) =
      (A * NormedSpace.exp (t • x) * A') ⊗ₖ (B * NormedSpace.exp (t • y) * B') := by
    intro t
    show (A * NormedSpace.exp (t • x) * A') ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) *
      (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (B * NormedSpace.exp (t • y) * B') = _
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hm := QA.deriv_mem (S.restrictScalars ℝ) hprod (fun t => by rw [Pi.mul_apply, hf]; exact h t)
  have e : L₁ x * L₂ (NormedSpace.exp ((0 : ℝ) • y)) + L₁ (NormedSpace.exp ((0 : ℝ) • x)) * L₂ y =
      (A * x * A') ⊗ₖ (B * B') + (A * A') ⊗ₖ (B * y * B') := by
    simp only [zero_smul, NormedSpace.exp_zero]
    show (A * x * A') ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) * (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (B * 1 * B') +
      (A * 1 * A') ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) * (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (B * y * B') = _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  rw [← e]; exact hm

end deriv

/-- **a complex-linear condition on `su(m)` and at `1` holds on all matrices** -/
theorem extend_su {V : Type*} [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V) {m : ℕ} (hm : m ≠ 0)
    (F : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] V) (h : ∀ x ∈ QA.suSet m, F x ∈ S) (h1 : F 1 ∈ S)
    (X : Matrix (Fin m) (Fin m) ℂ) : F X ∈ S := by
  set X₀ := X - (X.trace / m) • (1 : Matrix (Fin m) (Fin m) ℂ)
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have ht : X₀.trace = 0 := by
    simp only [X₀, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp; ring
  have hX : X = QA.reP X₀ + Complex.I • QA.imP X₀ + (X.trace / m) • 1 := by
    rw [QA.re_add_im]; simp [X₀]
  rw [hX, map_add, map_add, map_smul, map_smul]
  exact S.add_mem (S.add_mem (h _ (QA.reP_mem ht)) (S.smul_mem _ (h _ (QA.imP_mem ht)))) (S.smul_mem _ h1)

section group

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

open QA

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

local notation "Blk" => Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ

/-- a block projection: multiplicative on block-diagonal matrices and compatible with `exp` -/
structure Good {m : ℕ} (e : Fin m → Idx m₁ m₂ m₃) : Prop where
  mul : ∀ a ∈ blkSub m₁ m₂ m₃, ∀ b ∈ blkSub m₁ m₂ m₃, pr e (a * b) = pr e a * pr e b
  one : pr e (1 : Blk) = 1
  exp : ∀ a ∈ blkSub m₁ m₂ m₃, pr e (NormedSpace.exp a) = NormedSpace.exp (pr e a)

theorem good₁ : Good (i₁ : Fin m₁ → Idx m₁ m₂ m₃) where
  mul := by rintro _ ⟨X, Y, Z, rfl⟩ _ ⟨X', Y', Z', rfl⟩; rw [blk3_mul]; rfl
  one := by rw [← blk3_one]; rfl
  exp := by rintro _ ⟨X, Y, Z, rfl⟩; rw [exp_blk3]; rfl

theorem good₂ : Good (i₂ : Fin m₂ → Idx m₁ m₂ m₃) where
  mul := by rintro _ ⟨X, Y, Z, rfl⟩ _ ⟨X', Y', Z', rfl⟩; rw [blk3_mul]; rfl
  one := by rw [← blk3_one]; rfl
  exp := by rintro _ ⟨X, Y, Z, rfl⟩; rw [exp_blk3]; rfl

theorem good₃ : Good (i₃ : Fin m₃ → Idx m₁ m₂ m₃) where
  mul := by rintro _ ⟨X, Y, Z, rfl⟩ _ ⟨X', Y', Z', rfl⟩; rw [blk3_mul]; rfl
  one := by rw [← blk3_one]; rfl
  exp := by rintro _ ⟨X, Y, Z, rfl⟩; rw [exp_blk3]; rfl

theorem sandwich {ι : Type*} [Fintype ι] {m : ℕ} {A : Matrix ι (Fin m) ℂ} {A' : Matrix (Fin m) ι ℂ}
    (hA : A' * A = 1) (X Y : Matrix (Fin m) (Fin m) ℂ) : A * X * A' * (A * Y * A') = A * (X * Y) * A' := by
  calc A * X * A' * (A * Y * A') = A * X * (A' * A) * Y * A' := by simp only [Matrix.mul_assoc]
    _ = A * (X * Y) * A' := by rw [hA, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem continuous_kron {X ι₁ ι₂ : Type*} [TopologicalSpace X] [Fintype ι₁] [Fintype ι₂]
    {f : X → Matrix ι₁ ι₁ ℂ} {g : X → Matrix ι₂ ι₂ ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => f x ⊗ₖ g x :=
  continuous_pi fun i => continuous_pi fun j => (hf.matrix_elem i.1 j.1).mul (hg.matrix_elem i.2 j.2)

variable {k : Type*} [Field k] [Algebra ℂ k] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
  [DecidableEq ι₂]

/-- **the joint monodromy closure acts on the pair** -/
theorem stab_G (L : Submodule k (ι₁ × ι₂ → k)) {m m' : ℕ} {e : Fin m → Idx m₁ m₂ m₃}
    {e' : Fin m' → Idx m₁ m₂ m₃} (he : Good e) (he' : Good e') {A : Matrix ι₁ (Fin m) ℂ}
    {A' : Matrix (Fin m) ι₁ ℂ} {B : Matrix ι₂ (Fin m') ℂ} {B' : Matrix (Fin m') ι₂ ℂ} (hA : A' * A = 1)
    (hA' : A * A' = 1) (hB : B' * B = 1) (hB' : B * B' = 1)
    (hU : (A * pr e (jU T) * A') ⊗ₖ (B * pr e' (jU T) * B') ∈ stab L)
    (hV : (A * pr e (jU T * jR T) * A') ⊗ₖ (B * pr e' (jU T * jR T) * B') ∈ stab L) :
    ∀ g ∈ closureUV (gU T) (gV T), (A * pr e g * A') ⊗ₖ (B * pr e' g * B') ∈ stab L := by
  set Φ : Blk → Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ := fun g => (A * pr e g * A') ⊗ₖ (B * pr e' g * B') with hΦ
  have hmulΦ : ∀ a ∈ blkSub m₁ m₂ m₃, ∀ b ∈ blkSub m₁ m₂ m₃, Φ (a * b) = Φ a * Φ b := by
    intro a ha b hb
    simp only [hΦ]
    rw [he.mul a ha b hb, he'.mul a ha b hb, ← sandwich hA, ← sandwich hB, mul_kronecker_mul]
  have hcont : Continuous Φ :=
    continuous_kron ((continuous_const.matrix_mul (pr e).continuous).matrix_mul continuous_const)
      ((continuous_const.matrix_mul (pr e').continuous).matrix_mul continuous_const)
  have hcl : IsClosed (Φ ⁻¹' (stab L : Set (Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ))) :=
    (Submodule.closed_of_finiteDimensional _).preimage hcont
  intro g hg
  refine closure_minimal (fun M hM => ?_) hcl hg
  have key : M ∈ blkSub m₁ m₂ m₃ ∧ Φ M ∈ stab L := by
    refine Submonoid.closure_induction (motive := fun M _ => M ∈ blkSub m₁ m₂ m₃ ∧ Φ M ∈ stab L) ?_ ?_ ?_ hM
    · rintro _ (rfl | rfl)
      · exact ⟨⟨_, _, _, rfl⟩, hU⟩
      · exact ⟨⟨_, _, _, blk3_mul _ _ _ _ _ _⟩, hV⟩
    · refine ⟨⟨1, 1, 1, blk3_one.symm⟩, ?_⟩
      simp only [hΦ]
      rw [he.one, he'.one, Matrix.mul_one, Matrix.mul_one, hA', hB', one_kronecker_one]
      exact stab_one L
    · rintro a b _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩
      exact ⟨(mem_blkSub).mpr (by
        obtain ⟨X, Y, Z, rfl⟩ := ha; obtain ⟨X', Y', Z', rfl⟩ := hb; exact ⟨_, _, _, blk3_mul _ _ _ _ _ _⟩),
        by rw [hmulΦ a ha b hb]; exact stab_mul ha' hb'⟩
  exact key.2

/-- **an element of the Lie algebra of `G` gives a derivative** -/
theorem kron_of_lie (L : Submodule k (ι₁ × ι₂ → k)) {m m' : ℕ} {e : Fin m → Idx m₁ m₂ m₃}
    {e' : Fin m' → Idx m₁ m₂ m₃} (he : Good e) (he' : Good e') {A : Matrix ι₁ (Fin m) ℂ}
    {A' : Matrix (Fin m) ι₁ ℂ} {B : Matrix ι₂ (Fin m') ℂ} {B' : Matrix (Fin m') ι₂ ℂ} (hA : A' * A = 1)
    (hA' : A * A' = 1) (hB : B' * B = 1) (hB' : B * B' = 1)
    (hU : (A * pr e (jU T) * A') ⊗ₖ (B * pr e' (jU T) * B') ∈ stab L)
    (hV : (A * pr e (jU T * jR T) * A') ⊗ₖ (B * pr e' (jU T * jR T) * B') ∈ stab L)
    {g : Blk} (hg : g ∈ lieOfClosure (gU T) (gV T)) :
    (A * pr e g * A') ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) + (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (B * pr e' g * B') ∈ stab L := by
  have hb := lie_blk T hg
  have h := kron_deriv (stab L) A A' B B' (pr e g) (pr e' g) fun t => by
    have h1 := stab_G T L he he' hA hA' hB hB' hU hV _ ((mem_lieOfClosure _ _ _).mp hg t)
    have hs : t • g ∈ blkSub m₁ m₂ m₃ := (blkSub m₁ m₂ m₃).smul_mem t hb
    rwa [he.exp _ hs, he'.exp _ hs, map_smul, map_smul] at h1
  rwa [hA', hB'] at h

end group

section pairs

open QA

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

variable {k : Type*} [Field k] [Algebra ℂ k] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
  [DecidableEq ι₂]

/-- two lists are independent in the Lie algebra `𝔤` of `G`, or tied by a unitary `P` -/
def Dich {m m' : ℕ} (e : Fin m → Idx m₁ m₂ m₃) (e' : Fin m' → Idx m₁ m₂ m₃) : Prop :=
  ((∀ x ∈ suSet m, ∃ g ∈ lieOfClosure (gU T) (gV T), pr e g = x ∧ pr e' g = 0) ∧
    (∀ y ∈ suSet m', ∃ g ∈ lieOfClosure (gU T) (gV T), pr e g = 0 ∧ pr e' g = y)) ∨
  ∃ P : Matrix (Fin m') (Fin m) ℂ, Pᴴ * P = 1 ∧ P * Pᴴ = 1 ∧
    ∀ x ∈ suSet m, ∃ g ∈ lieOfClosure (gU T) (gV T), pr e g = x ∧ pr e' g = P * x * Pᴴ

/-- **`GroupHyp` for one pair of lists**, from the dichotomy -/
theorem groupHyp_of_dich {m m' : ℕ} {e : Fin m → Idx m₁ m₂ m₃} {e' : Fin m' → Idx m₁ m₂ m₃} (he : Good e)
    (he' : Good e') (hm : m ≠ 0) (hm' : m' ≠ 0) (D : Dich T e e') {A : Matrix ι₁ (Fin m) ℂ}
    {A' : Matrix (Fin m) ι₁ ℂ} {B : Matrix ι₂ (Fin m') ℂ} {B' : Matrix (Fin m') ι₂ ℂ} (hA : A' * A = 1)
    (hA' : A * A' = 1) (hB : B' * B = 1) (hB' : B * B' = 1) {CB₁ CE₁ : Matrix ι₁ ι₁ ℂ}
    {CB₂ CE₂ : Matrix ι₂ ι₂ ℂ} (h1 : CB₁ = A * pr e (jU T) * A') (h2 : CE₁ = A * pr e (jU T * jR T) * A')
    (h3 : CB₂ = B * pr e' (jU T) * B') (h4 : CE₂ = B * pr e' (jU T * jR T) * B') :
    GroupHyp k (CB₁ ⊗ₖ CB₂) (CE₁ ⊗ₖ CE₂) := by
  intro L hLB hLE ⟨u, v, hu, hv, huv⟩
  have hU : (A * pr e (jU T) * A') ⊗ₖ (B * pr e' (jU T) * B') ∈ stab L := by rw [← h1, ← h3]; exact hLB
  have hV : (A * pr e (jU T * jR T) * A') ⊗ₖ (B * pr e' (jU T * jR T) * B') ∈ stab L := by
    rw [← h2, ← h4]; exact hLE
  have hlie : ∀ {g}, g ∈ lieOfClosure (gU T) (gV T) →
      (A * pr e g * A') ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) + (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (B * pr e' g * B') ∈ stab L :=
    fun hg => kron_of_lie T L he he' hA hA' hB hB' hU hV hg
  have e1 : ∀ Z : Matrix ι₁ ι₁ ℂ, A * (A' * Z * A) * A' = Z := fun Z => by
    simp only [Matrix.mul_assoc]; rw [hA', Matrix.mul_one, ← Matrix.mul_assoc, hA', Matrix.one_mul]
  rcases D with ⟨hx, hy⟩ | ⟨P, hP1, hP2, hx⟩
  · left
    have hX : ∀ X : Matrix (Fin m) (Fin m) ℂ, (A * X * A') ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) ∈ stab L := by
      refine extend_su (stab L) hm
        { toFun := fun X => (A * X * A') ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)
          map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul, add_kronecker]
          map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul, smul_kronecker]; rfl } ?_ ?_
      · intro x hx'
        obtain ⟨g, hg, hge, hge'⟩ := hx x hx'
        have := hlie hg
        rwa [hge, hge', Matrix.mul_zero, Matrix.zero_mul, kronecker_zero, add_zero] at this
      · show (A * 1 * A') ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) ∈ stab L
        rw [Matrix.mul_one, hA', one_kronecker_one]; exact stab_one L
    have hY : ∀ Y : Matrix (Fin m') (Fin m') ℂ, (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (B * Y * B') ∈ stab L := by
      refine extend_su (stab L) hm'
        { toFun := fun Y => (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (B * Y * B')
          map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul, kronecker_add]
          map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul, kronecker_smul]; rfl } ?_ ?_
      · intro y hy'
        obtain ⟨g, hg, hge, hge'⟩ := hy y hy'
        have := hlie hg
        rwa [hge, hge', Matrix.mul_zero, Matrix.zero_mul, zero_kronecker, zero_add] at this
      · show (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (B * 1 * B') ∈ stab L
        rw [Matrix.mul_one, hB', one_kronecker_one]; exact stab_one L
    have e2 : ∀ Z : Matrix ι₂ ι₂ ℂ, B * (B' * Z * B) * B' = Z := fun Z => by
      simp only [Matrix.mul_assoc]; rw [hB', Matrix.mul_one, ← Matrix.mul_assoc, hB', Matrix.one_mul]
    refine top_of_kron (fun Z₁ Z₂ => ?_) hu hv huv
    have := stab_mul (hX (A' * Z₁ * A)) (hY (B' * Z₂ * B))
    rwa [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, e1, e2] at this
  · right
    have hB₂ : Pᴴ * B' * (B * P) = 1 := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc B', hB, Matrix.one_mul, hP1]
    have hB₂' : B * P * (Pᴴ * B') = 1 := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P, hP2, Matrix.one_mul, hB']
    let F : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
      { toFun := fun X => (A * X * A') ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) + (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (B * P * X * (Pᴴ * B'))
        map_add' := fun X Y => by
          simp only [Matrix.mul_add, Matrix.add_mul, add_kronecker, kronecker_add]; abel
        map_smul' := fun c X => by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_kronecker, kronecker_smul, smul_add]; rfl }
    have hFa : ∀ X, F X = (A * X * A') ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) +
        (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (B * P * X * (Pᴴ * B')) := fun X => rfl
    have hF : ∀ X : Matrix (Fin m) (Fin m) ℂ, F X ∈ stab L := by
      refine extend_su (stab L) hm F ?_ ?_
      · intro x hx'
        obtain ⟨g, hg, hge, hge'⟩ := hx x hx'
        have := hlie hg
        rw [hge, hge'] at this
        have e : B * P * x * (Pᴴ * B') = B * (P * x * Pᴴ) * B' := by simp only [Matrix.mul_assoc]
        rw [hFa, e]; exact this
      · rw [hFa, Matrix.mul_one, Matrix.mul_one, hA', hB₂', one_kronecker_one]
        exact (stab L).add_mem (stab_one L) (stab_one L)
    have hG : ∀ X : Matrix (Fin m) (Fin m) ℂ, (A * X * A') ⊗ₖ (B * P * X * (Pᴴ * B')) ∈ stab L := by
      intro X
      have key : F X * F X - F (X * X) = (2 : ℂ) • ((A * X * A') ⊗ₖ (B * P * X * (Pᴴ * B'))) := by
        rw [hFa, hFa]
        simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          sandwich hA, sandwich hB₂]
        rw [two_smul]; abel
      have h5 := (stab L).smul_mem (1 / 2 : ℂ) ((stab L).sub_mem (stab_mul (hF X) (hF X)) (hF (X * X)))
      rwa [key, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at h5
    refine ⟨B * P * A', A * (Pᴴ * B'), ?_, ?_, ?_⟩
    · simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc B', hB, Matrix.one_mul, ← Matrix.mul_assoc Pᴴ, hP1,
        Matrix.one_mul, hA']
    · simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc A', hA, Matrix.one_mul, ← Matrix.mul_assoc P, hP2,
        Matrix.one_mul, hB']
    · refine sym_of_kron (φ := B * P * A') (ψ := A * (Pᴴ * B')) ?_ ?_ (fun Z => ?_) hu hv huv
      · simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc B', hB, Matrix.one_mul, ← Matrix.mul_assoc Pᴴ, hP1,
          Matrix.one_mul, hA']
      · simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc A', hA, Matrix.one_mul, ← Matrix.mul_assoc P, hP2,
          Matrix.one_mul, hB']
      · have := hG (A' * Z * A)
        have e3 : B * P * (A' * Z * A) * (Pᴴ * B') = B * P * A' * Z * (A * (Pᴴ * B')) := by
          simp only [Matrix.mul_assoc]
        rwa [e1, e3] at this

theorem unconj {m m' : ℕ} {P : Matrix (Fin m') (Fin m) ℂ} (hP : P * Pᴴ = 1) (y : Matrix (Fin m') (Fin m') ℂ) :
    P * (Pᴴ * y * P) * Pᴴ = y := by
  simp only [← Matrix.mul_assoc]; rw [hP, Matrix.one_mul, Matrix.mul_assoc, hP, Matrix.mul_one]

theorem conj_mem' {m m' : ℕ} {P : Matrix (Fin m') (Fin m) ℂ} (hP : P * Pᴴ = 1) {y : Matrix (Fin m') (Fin m') ℂ}
    (hy : y ∈ suSet m') : Pᴴ * y * P ∈ suSet m := by
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hy.1]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hP, Matrix.mul_one]; exact hy.2

theorem conj_mem'' {m m' : ℕ} {P : Matrix (Fin m') (Fin m) ℂ} (hP : Pᴴ * P = 1) {x : Matrix (Fin m) (Fin m) ℂ}
    (hx : x ∈ suSet m) : P * x * Pᴴ ∈ suSet m' := by
  have := conj_mem' (P := Pᴴ) (by rw [conjTranspose_conjTranspose]; exact hP) hx
  rwa [conjTranspose_conjTranspose] at this

theorem dich_symm {m m' : ℕ} {e : Fin m → Idx m₁ m₂ m₃} {e' : Fin m' → Idx m₁ m₂ m₃} (D : Dich T e e') :
    Dich T e' e := by
  rcases D with ⟨h1, h2⟩ | ⟨P, hP1, hP2, hx⟩
  · exact Or.inl ⟨fun y hy => (h2 y hy).imp fun g ⟨hg, a, b⟩ => ⟨hg, b, a⟩,
      fun x hx => (h1 x hx).imp fun g ⟨hg, a, b⟩ => ⟨hg, b, a⟩⟩
  · refine Or.inr ⟨Pᴴ, by rw [conjTranspose_conjTranspose]; exact hP2,
      by rw [conjTranspose_conjTranspose]; exact hP1, fun y hy => ?_⟩
    have hx' : Pᴴ * y * P ∈ suSet m := conj_mem' hP2 hy
    obtain ⟨g, hg, h1, h2⟩ := hx _ hx'
    refine ⟨g, hg, ?_, ?_⟩
    · rw [h2]; simp only [← Matrix.mul_assoc]; rw [hP2, Matrix.one_mul, Matrix.mul_assoc, hP2, Matrix.mul_one]
    · rw [h1, conjTranspose_conjTranspose]

theorem coe_zero_su {m : ℕ} : ((0 : suLie m) : Matrix (Fin m) (Fin m) ℂ) = 0 := rfl


theorem mk_mem {x : suLie m₁} {y : suLie m₂} {z : suLie m₃} (h : (x, (y, z)) ∈ lieH T) :
    blk3 (x : Matrix (Fin m₁) (Fin m₁) ℂ) (y : Matrix (Fin m₂) (Fin m₂) ℂ) (z : Matrix (Fin m₃) (Fin m₃) ℂ) ∈
      lieOfClosure (gU T) (gV T) := h

theorem free12 (h1 : ∀ x : suLie m₁, ∃ z, (x, (0, z)) ∈ lieH T) (h2 : ∀ y : suLie m₂, ∃ z, (0, (y, z)) ∈ lieH T) :
    Dich T i₁ i₂ :=
  Or.inl ⟨fun x hx => by obtain ⟨z, h⟩ := h1 ⟨x, hx⟩; exact ⟨_, mk_mem T h, rfl, rfl⟩,
    fun y hy => by obtain ⟨z, h⟩ := h2 ⟨y, hy⟩; exact ⟨_, mk_mem T h, rfl, rfl⟩⟩

theorem free13 (h1 : ∀ x : suLie m₁, ∃ y, (x, (y, 0)) ∈ lieH T) (h2 : ∀ z : suLie m₃, ∃ y, (0, (y, z)) ∈ lieH T) :
    Dich T i₁ i₃ :=
  Or.inl ⟨fun x hx => by obtain ⟨y, h⟩ := h1 ⟨x, hx⟩; exact ⟨_, mk_mem T h, rfl, rfl⟩,
    fun z hz => by obtain ⟨y, h⟩ := h2 ⟨z, hz⟩; exact ⟨_, mk_mem T h, rfl, rfl⟩⟩

theorem free23 (h1 : ∀ y : suLie m₂, ∃ x, (x, (y, 0)) ∈ lieH T) (h2 : ∀ z : suLie m₃, ∃ x, (x, (0, z)) ∈ lieH T) :
    Dich T i₂ i₃ :=
  Or.inl ⟨fun y hy => by obtain ⟨x, h⟩ := h1 ⟨y, hy⟩; exact ⟨_, mk_mem T h, rfl, rfl⟩,
    fun z hz => by obtain ⟨x, h⟩ := h2 ⟨z, hz⟩; exact ⟨_, mk_mem T h, rfl, rfl⟩⟩

theorem graph12 (P : Matrix (Fin m₂) (Fin m₁) ℂ) (hP : Pᴴ * P = 1) (hP' : P * Pᴴ = 1)
    (h : ∀ x : suLie m₁, ∃ y z, (x, (y, z)) ∈ lieH T ∧ (y : Matrix (Fin m₂) (Fin m₂) ℂ) = P * (x : Matrix (Fin m₁) (Fin m₁) ℂ) * Pᴴ) :
    Dich T i₁ i₂ :=
  Or.inr ⟨P, hP, hP', fun x hx => by obtain ⟨y, z, h, e⟩ := h ⟨x, hx⟩; exact ⟨_, mk_mem T h, rfl, e⟩⟩

theorem graph13 (P : Matrix (Fin m₃) (Fin m₁) ℂ) (hP : Pᴴ * P = 1) (hP' : P * Pᴴ = 1)
    (h : ∀ x : suLie m₁, ∃ y z, (x, (y, z)) ∈ lieH T ∧ (z : Matrix (Fin m₃) (Fin m₃) ℂ) = P * (x : Matrix (Fin m₁) (Fin m₁) ℂ) * Pᴴ) :
    Dich T i₁ i₃ :=
  Or.inr ⟨P, hP, hP', fun x hx => by obtain ⟨y, z, h, e⟩ := h ⟨x, hx⟩; exact ⟨_, mk_mem T h, rfl, e⟩⟩

theorem graph23 (P : Matrix (Fin m₃) (Fin m₂) ℂ) (hP : Pᴴ * P = 1) (hP' : P * Pᴴ = 1)
    (h : ∀ y : suLie m₂, ∃ x z, (x, (y, z)) ∈ lieH T ∧ (z : Matrix (Fin m₃) (Fin m₃) ℂ) = P * (y : Matrix (Fin m₂) (Fin m₂) ℂ) * Pᴴ) :
    Dich T i₂ i₃ :=
  Or.inr ⟨P, hP, hP', fun y hy => by obtain ⟨x, z, h, e⟩ := h ⟨y, hy⟩; exact ⟨_, mk_mem T h, rfl, e⟩⟩

/-- `P x P*` as an element of `su` -/
def cj {m m' : ℕ} (P : Matrix (Fin m') (Fin m) ℂ) (hP : Pᴴ * P = 1) (x : suLie m) : suLie m' :=
  ⟨P * (x : Matrix (Fin m) (Fin m) ℂ) * Pᴴ, conj_mem'' hP x.2⟩

theorem coe_cj {m m' : ℕ} (P : Matrix (Fin m') (Fin m) ℂ) (hP : Pᴴ * P = 1) (x : suLie m) :
    ((cj P hP x : suLie m') : Matrix (Fin m') (Fin m') ℂ) = P * (x : Matrix (Fin m) (Fin m) ℂ) * Pᴴ := rfl

theorem cj_cj {m m' : ℕ} (P : Matrix (Fin m') (Fin m) ℂ) (hP' : P * Pᴴ = 1) (y : suLie m') :
    ((y : suLie m') : Matrix (Fin m') (Fin m') ℂ) =
      P * ((cj Pᴴ (by rw [conjTranspose_conjTranspose]; exact hP') y : suLie m) : Matrix (Fin m) (Fin m) ℂ) * Pᴴ := by
  rw [coe_cj, conjTranspose_conjTranspose, unconj hP']

variable {T}

/-- **the dichotomy for the three pairs** (from `QA.blocks_algebra`) -/
theorem dichs (h : ListsOK T) : Dich T i₁ i₂ ∧ Dich T i₁ i₃ ∧ Dich T i₂ i₃ := by
  obtain ⟨c₁, c₂, c₃⟩ := h.counts
  have hw₁ := star_sv_dot T.A (by omega)
  have hw₂ := star_sv_dot T.B (by omega)
  have hw₃ := star_sv_dot T.C (by omega)
  obtain ⟨o1, o2, o3⟩ := lieH_onto h
  have hstab : ∀ a b c, (a, (b, c)) ∈ lieH T → (AdR hw₁ a, (AdR hw₂ b, AdR hw₃ c)) ∈ lieH T := by
    intro a b c habc
    refine lieH_conj (gA := Rf _) (gB := Rf _) (gC := Rf _) (gA' := Rfi _) (gB' := Rfi _) (gC' := Rfi _) ?_
      (Rf_mul_Rfi_sv _ h.mA) (Rf_mul_Rfi_sv _ h.mB) (Rf_mul_Rfi_sv _ h.mC) habc rfl rfl rfl
    rw [Rf_sv _ h.mA, Rf_sv _ h.mB, Rf_sv _ h.mC]; exact jR_memG
  have z0 : ∀ {m m' : ℕ} (P : Matrix (Fin m') (Fin m) ℂ), ((0 : suLie m') : Matrix (Fin m') (Fin m') ℂ) =
      P * ((0 : suLie m) : Matrix (Fin m) (Fin m) ℂ) * Pᴴ := fun P => by
    rw [coe_zero_su, coe_zero_su, Matrix.mul_zero, Matrix.zero_mul]
  rcases blocks_algebra (by omega) (by omega) (by omega) hw₁ hw₂ hw₃ (lieH T) o1 o2 o3 hstab with
    hall | ⟨rfl, P, hP, -, hiff⟩ | ⟨rfl, P, hP, -, hiff⟩ | ⟨rfl, P, hP, -, hiff⟩ |
      ⟨rfl, rfl, P, Q, hP, -, hQ, -, hiff⟩
  · exact ⟨free12 T (fun x => ⟨0, hall _ _ _⟩) (fun y => ⟨0, hall _ _ _⟩),
      free13 T (fun x => ⟨0, hall _ _ _⟩) (fun z => ⟨0, hall _ _ _⟩),
      free23 T (fun y => ⟨0, hall _ _ _⟩) (fun z => ⟨0, hall _ _ _⟩)⟩
  · have hP' : P * Pᴴ = 1 := mul_eq_one_comm.mp hP
    refine ⟨graph12 T P hP hP' fun x => ?_, free13 T (fun x => ⟨cj P hP x, (hiff _ _ _).mpr (coe_cj P hP x)⟩)
      (fun z => ⟨0, (hiff _ _ _).mpr (z0 P)⟩),
      free23 T (fun y => ⟨_, (hiff _ _ _).mpr (cj_cj P hP' y)⟩) (fun z => ⟨0, (hiff _ _ _).mpr (z0 P)⟩)⟩
    obtain ⟨y, z, hyz⟩ := o1 x
    exact ⟨y, z, hyz, (hiff _ _ _).mp hyz⟩
  · have hP' : P * Pᴴ = 1 := mul_eq_one_comm.mp hP
    refine ⟨free12 T (fun x => ⟨cj P hP x, (hiff _ _ _).mpr (coe_cj P hP x)⟩) (fun y => ⟨0, (hiff _ _ _).mpr (z0 P)⟩),
      graph13 T P hP hP' fun x => ?_,
      free23 T (fun y => ⟨0, (hiff _ _ _).mpr (z0 P)⟩) (fun z => ⟨_, (hiff _ _ _).mpr (cj_cj P hP' z)⟩)⟩
    obtain ⟨y, z, hyz⟩ := o1 x
    exact ⟨y, z, hyz, (hiff _ _ _).mp hyz⟩
  · have hP' : P * Pᴴ = 1 := mul_eq_one_comm.mp hP
    refine ⟨free12 T (fun x => ⟨0, (hiff _ _ _).mpr (z0 P)⟩) (fun y => ⟨cj P hP y, (hiff _ _ _).mpr (coe_cj P hP y)⟩),
      free13 T (fun x => ⟨0, (hiff _ _ _).mpr (z0 P)⟩) (fun z => ⟨_, (hiff _ _ _).mpr (cj_cj P hP' z)⟩),
      graph23 T P hP hP' fun y => ?_⟩
    obtain ⟨x, z, hxz⟩ := o2 y
    exact ⟨x, z, hxz, (hiff _ _ _).mp hxz⟩
  · have hP' : P * Pᴴ = 1 := mul_eq_one_comm.mp hP
    have hQ' : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ
    have hR : (Q * Pᴴ)ᴴ * (Q * Pᴴ) = 1 := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul, hP']
    have hR' : Q * Pᴴ * (Q * Pᴴ)ᴴ = 1 := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pᴴ, hP, Matrix.one_mul, hQ']
    refine ⟨graph12 T P hP hP' fun x => ?_, graph13 T Q hQ hQ' fun x => ?_, graph23 T (Q * Pᴴ) hR hR' fun y => ?_⟩
    · obtain ⟨y, z, hyz⟩ := o1 x
      exact ⟨y, z, hyz, ((hiff _ _ _).mp hyz).1⟩
    · obtain ⟨y, z, hyz⟩ := o1 x
      exact ⟨y, z, hyz, ((hiff _ _ _).mp hyz).2⟩
    · obtain ⟨x, z, hxz⟩ := o2 y
      obtain ⟨hy', hz'⟩ := (hiff _ _ _).mp hxz
      refine ⟨x, z, hxz, ?_⟩
      have hx' : (x : Matrix (Fin m₁) (Fin m₁) ℂ) = Pᴴ * y * P := by
        rw [hy']; simp only [← Matrix.mul_assoc]
        rw [hP, Matrix.one_mul, Matrix.mul_assoc, hP, Matrix.mul_one]
      rw [hz', hx', conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]

end pairs

/-- the coordinates of the three lists -/
def eq0 (m₁ m₂ m₃ : ℕ) : Fin m₁ ≃ ListIdx m₁ m₂ m₃ 0 where
  toFun i := ⟨Sum.inl i, rfl⟩
  invFun a := match a with
    | ⟨Sum.inl i, _⟩ => i
    | ⟨Sum.inr (Sum.inl _), h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inr _), h⟩ => absurd h (by simp [listOf])
  left_inv _ := rfl
  right_inv a := match a with
    | ⟨Sum.inl i, _⟩ => rfl
    | ⟨Sum.inr (Sum.inl _), h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inr _), h⟩ => absurd h (by simp [listOf])

/-- the coordinates of the second list -/
def eq1 (m₁ m₂ m₃ : ℕ) : Fin m₂ ≃ ListIdx m₁ m₂ m₃ 1 where
  toFun i := ⟨Sum.inr (Sum.inl i), rfl⟩
  invFun a := match a with
    | ⟨Sum.inl _, h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inl i), _⟩ => i
    | ⟨Sum.inr (Sum.inr _), h⟩ => absurd h (by simp [listOf])
  left_inv _ := rfl
  right_inv a := match a with
    | ⟨Sum.inl _, h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inl i), _⟩ => rfl
    | ⟨Sum.inr (Sum.inr _), h⟩ => absurd h (by simp [listOf])

/-- the coordinates of the third list -/
def eq2 (m₁ m₂ m₃ : ℕ) : Fin m₃ ≃ ListIdx m₁ m₂ m₃ 2 where
  toFun i := ⟨Sum.inr (Sum.inr i), rfl⟩
  invFun a := match a with
    | ⟨Sum.inl _, h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inl _), h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inr i), _⟩ => i
  left_inv _ := rfl
  right_inv a := match a with
    | ⟨Sum.inl _, h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inl _), h⟩ => absurd h (by simp [listOf])
    | ⟨Sum.inr (Sum.inr i), _⟩ => rfl
section data

open QA

variable {m₁ m₂ m₃ : ℕ}

theorem compQ_eq (l : Fin 3) (pt : Idx m₁ m₂ m₃ → ℝ) {m : ℕ} (σ : ListIdx m₁ m₂ m₃ l ≃ Fin m)
    (hj : ∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (σ a : ℕ)) (ω : Fin m → ℂ)
    (hω : ∀ a : ListIdx m₁ m₂ m₃ l, Complex.exp (2 * Real.pi * Complex.I * (pt a.1 : ℂ)) = ω (σ a)) :
    compQ l pt = (compan m (∏ i, (Polynomial.X - Polynomial.C (ω i)))).submatrix σ σ := by
  have hm : Fintype.card (ListIdx m₁ m₂ m₃ l) = m := by rw [Fintype.card_congr σ, Fintype.card_fin]
  have hpol : ∏ b : ListIdx m₁ m₂ m₃ l, (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I *
      (pt b.1 : ℂ)))) = ∏ i, (Polynomial.X - Polynomial.C (ω i)) := by
    rw [← Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (ω i))]
    exact Finset.prod_congr rfl fun b _ => by rw [hω b]
  ext a' a
  simp only [submatrix_apply, compan, compQ, hj, hm, hpol]

/-- the companion pair of list `l`, conjugated to its unitary pair -/
theorem data_of (l : Fin 3) (T : Trio m₁ m₂ m₃) {m : ℕ} (X : ArcList m) (σ : ListIdx m₁ m₂ m₃ l ≃ Fin m)
    (hj : ∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (σ a : ℕ)) (hb : ∀ a : ListIdx m₁ m₂ m₃ l, T.startOf a.1 = X.b (σ a))
    (he : ∀ a : ListIdx m₁ m₂ m₃ l, T.endOf a.1 = X.e (σ a)) :
    ∃ (A : Matrix (ListIdx m₁ m₂ m₃ l) (Fin m) ℂ) (A' : Matrix (Fin m) (ListIdx m₁ m₂ m₃ l) ℂ),
      A' * A = 1 ∧ A * A' = 1 ∧ compQ l T.startOf = A * Dm X.b * A' ∧
        compQ l T.endOf = A * (Dm X.b * Rm X.b X.e) * A' := by
  obtain ⟨S, hS, hB, hE⟩ := companion_model X
  have h1 : S * S⁻¹ = 1 := mul_nonsing_inv S hS
  have h2 : S⁻¹ * S = 1 := nonsing_inv_mul S hS
  refine ⟨S.submatrix σ id, S⁻¹.submatrix id σ, ?_, ?_, ?_, ?_⟩
  · rw [← submatrix_mul _ _ id σ id σ.bijective, h2, submatrix_id_id]
  · rw [← submatrix_mul _ _ σ id σ Function.bijective_id, h1, submatrix_one_equiv]
  · rw [compQ_eq l T.startOf σ hj (fun i => ee (X.b i)) (fun a => by rw [hb a]; rfl)]
    have hc : compan m (∏ i, (Polynomial.X - Polynomial.C (ee (X.b i)))) = S * Dm X.b * S⁻¹ := by
      rw [← hB, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [hc, submatrix_mul _ _ σ id σ Function.bijective_id, submatrix_mul _ _ σ id id Function.bijective_id,
      submatrix_id_id]
  · rw [compQ_eq l T.endOf σ hj (fun i => ee (X.e i)) (fun a => by rw [he a]; rfl)]
    have hc : compan m (∏ i, (Polynomial.X - Polynomial.C (ee (X.e i)))) = S * (Dm X.b * Rm X.b X.e) * S⁻¹ := by
      rw [← hE, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [hc, submatrix_mul _ _ σ id σ Function.bijective_id, submatrix_mul _ _ σ id id Function.bijective_id,
      submatrix_id_id]

theorem pr1_jV (T : Trio m₁ m₂ m₃) : pr i₁ (jU T * jR T) = Dm T.A.b * Rm T.A.b T.A.e := by
  rw [jU, jR, blk3_mul]; rfl
theorem pr2_jV (T : Trio m₁ m₂ m₃) : pr i₂ (jU T * jR T) = Dm T.B.b * Rm T.B.b T.B.e := by
  rw [jU, jR, blk3_mul]; rfl
theorem pr3_jV (T : Trio m₁ m₂ m₃) : pr i₃ (jU T * jR T) = Dm T.C.b * Rm T.C.b T.C.e := by
  rw [jU, jR, blk3_mul]; rfl

end data

/-- **`QuarterGroupInput`, verbatim** -/
theorem quarterGroupInput {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) : QuarterGroupInput QM := by
  intro i j hij k _ _
  have hok := QA.listsOK_of QM
  obtain ⟨d12, d13, d23⟩ := dichs hok
  have n1 : m₁ ≠ 0 := by have := QM.counts.1; omega
  have n2 : m₂ ≠ 0 := by have := QM.counts.2.1; omega
  have n3 : m₃ ≠ 0 := by have := QM.counts.2.2; omega
  obtain ⟨A₁, A₁', a1, a2, a3, a4⟩ := data_of 0 QM.T QM.T.A (eq0 m₁ m₂ m₃).symm
    (fun a => by obtain ⟨i, rfl⟩ := (eq0 m₁ m₂ m₃).surjective a; rw [Equiv.symm_apply_apply]; rfl)
    (fun a => by obtain ⟨i, rfl⟩ := (eq0 m₁ m₂ m₃).surjective a; rw [Equiv.symm_apply_apply]; rfl)
    (fun a => by obtain ⟨i, rfl⟩ := (eq0 m₁ m₂ m₃).surjective a; rw [Equiv.symm_apply_apply]; rfl)
  obtain ⟨A₂, A₂', b1, b2, b3, b4⟩ := data_of 1 QM.T QM.T.B (eq1 m₁ m₂ m₃).symm
    (fun a => by obtain ⟨i, rfl⟩ := (eq1 m₁ m₂ m₃).surjective a; rw [Equiv.symm_apply_apply]; rfl)
    (fun a => by obtain ⟨i, rfl⟩ := (eq1 m₁ m₂ m₃).surjective a; rw [Equiv.symm_apply_apply]; rfl)
    (fun a => by obtain ⟨i, rfl⟩ := (eq1 m₁ m₂ m₃).surjective a; rw [Equiv.symm_apply_apply]; rfl)
  obtain ⟨A₃, A₃', c1, c2, c3, c4⟩ := data_of 2 QM.T QM.T.C (eq2 m₁ m₂ m₃).symm
    (fun a => by obtain ⟨i, rfl⟩ := (eq2 m₁ m₂ m₃).surjective a; rw [Equiv.symm_apply_apply]; rfl)
    (fun a => by obtain ⟨i, rfl⟩ := (eq2 m₁ m₂ m₃).surjective a; rw [Equiv.symm_apply_apply]; rfl)
    (fun a => by obtain ⟨i, rfl⟩ := (eq2 m₁ m₂ m₃).surjective a; rw [Equiv.symm_apply_apply]; rfl)
  rw [← pr1_jV] at a4
  rw [← pr2_jV] at b4
  rw [← pr3_jV] at c4
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact groupHyp_of_dich QM.T (good₁ ) (good₂ ) n1 n2 d12 a1 a2 b1 b2 a3 a4 b3 b4
  · exact groupHyp_of_dich QM.T (good₁ ) (good₃ ) n1 n3 d13 a1 a2 c1 c2 a3 a4 c3 c4
  · exact groupHyp_of_dich QM.T (good₂ ) (good₁ ) n2 n1 (dich_symm QM.T d12) b1 b2 a1 a2 b3 b4 a3 a4
  · exact absurd rfl hij
  · exact groupHyp_of_dich QM.T (good₂ ) (good₃ ) n2 n3 d23 b1 b2 c1 c2 b3 b4 c3 c4
  · exact groupHyp_of_dich QM.T (good₃ ) (good₁ ) n3 n1 (dich_symm QM.T d13) c1 c2 a1 a2 c3 c4 a3 a4
  · exact groupHyp_of_dich QM.T (good₃ ) (good₂ ) n3 n2 (dich_symm QM.T d23) c1 c2 b1 b2 c3 c4 b3 b4
  · exact absurd rfl hij

end AlgBranchQG

end QC

end Circle
