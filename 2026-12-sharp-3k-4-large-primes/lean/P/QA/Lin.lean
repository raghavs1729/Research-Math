import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import P.Circle.Generic
import P.Linalg.Commuting
import P.Linalg.TensorFacts

/-! # QA/Lin — linear algebra of skew forms: the commuting core, the form `Θ`, semicontinuity, points of
maximal rank of a linear family (merged into one file to keep the import depth small: lake doubles the
build log of a module at every import level). -/

-- ===== from Core.lean =====
/-!
# QA/Core — the two consequences of maximal rank, without coordinates

`Circle.Commuting.core` (linalg block) for skew bilinear forms `B₀, B₁` on a finite-dimensional space `V`:
if `rank (B₀ + s B₁) ≤ rank B₀` for all `s` and `h, k ∈ rad B₀`, then `B₁(h, k) = 0`, and
`B₀(y, z) = 0` whenever `B₀ y = B₁ h`, `B₀ z = B₁ k`.
-/

open Matrix Module

noncomputable section

namespace QA

variable {F : Type*} [Field F]

theorem mulVec_sum_single {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι F) (r c : κ → ι) (x : κ → F) (a : κ) :
    (A *ᵥ ∑ b, x b • Pi.single (c b) (1 : F)) (r a) = ((A.submatrix r c) *ᵥ x) a := by
  rw [mulVec_sum, Finset.sum_apply]
  simp only [mulVec_smul, mulVec_single_one, Pi.smul_apply, col_apply, smul_eq_mul]
  simp only [mulVec, dotProduct, submatrix_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm (x b) _

/-- rows `r` carrying a nonsingular block of size the rank determine the image vectors -/
theorem mulVec_eq_zero_of_rows {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι F) (r c : κ → ι) (hJ : (A.submatrix r c).det ≠ 0)
    (hcard : Fintype.card κ = A.rank) (u : ι → F) (hu : ∀ a, (A *ᵥ u) (r a) = 0) : A *ᵥ u = 0 := by
  set ρ : LinearMap.range A.mulVecLin →ₗ[F] (κ → F) :=
    (LinearMap.funLeft F F r).domRestrict (LinearMap.range A.mulVecLin)
  have hsurj : Function.Surjective ρ := by
    intro w
    set x : κ → F := (A.submatrix r c)⁻¹ *ᵥ w
    set x' : ι → F := ∑ b, x b • Pi.single (c b) (1 : F)
    refine ⟨⟨A *ᵥ x', ⟨x', rfl⟩⟩, ?_⟩
    have h1 : (A.submatrix r c) *ᵥ x = w := by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hJ), one_mulVec]
    funext a
    change (A *ᵥ x') (r a) = w a
    rw [← h1]; exact mulVec_sum_single A r c x a
  have hinj : Function.Injective ρ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hsurj
    rw [finrank_range_mulVecLin, ← hcard, Module.finrank_fintype_fun_eq_card]
  have h0 : ρ ⟨A *ᵥ u, ⟨u, rfl⟩⟩ = 0 := by funext a; exact hu a
  have := hinj (h0.trans (map_zero ρ).symm)
  exact congrArg Subtype.val this

/-- matrix form -/
theorem core_matrix [Infinite F] {ι : Type*} [Fintype ι] [DecidableEq ι] (A0 A1 : Matrix ι ι F)
    (hA0 : A0ᵀ = -A0) (hA1 : A1ᵀ = -A1) (hmax : ∀ s : F, (A0 + s • A1).rank ≤ A0.rank) (h k : ι → F)
    (hh : A0 *ᵥ h = 0) (hk : A0 *ᵥ k = 0) :
    h ⬝ᵥ A1 *ᵥ k = 0 ∧ ∀ y z, A0 *ᵥ y = A1 *ᵥ h → A0 *ᵥ z = A1 *ᵥ k → y ⬝ᵥ A0 *ᵥ z = 0 := by
  obtain ⟨r, c, hrc⟩ := Matrix.exists_submatrix_det_ne_zero A0
  obtain ⟨h1, h2⟩ := Circle.Commuting.core A0 A1 hA0 hA1 r c hrc (by simp) hmax h k hh hk
  refine ⟨h1, fun y z hy hz => ?_⟩
  set w := (A0.submatrix r c)⁻¹ *ᵥ fun j => (A1 *ᵥ k) (r j)
  set z' : ι → F := ∑ b, w b • Pi.single (c b) (1 : F)
  have hw : (A0.submatrix r c) *ᵥ w = fun j => (A1 *ᵥ k) (r j) := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hrc), one_mulVec]
  have hz' : A0 *ᵥ (z - z') = 0 := by
    refine mulVec_eq_zero_of_rows A0 r c hrc (by simp) _ fun a => ?_
    rw [mulVec_sub, Pi.sub_apply, hz, sub_eq_zero]
    exact (congrFun hw a).symm.trans (mulVec_sum_single A0 r c w a).symm
  rw [mulVec_sub, sub_eq_zero] at hz'
  rw [hz', dotProduct_mulVec, ← mulVec_transpose, hA0, neg_mulVec, hy, neg_dotProduct]
  rw [neg_eq_zero, ← h2]
  simp only [z', dotProduct_sum, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- rank of a bilinear form through a matrix -/
theorem finrank_range_eq_rank {n : ℕ} (B : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F) :
    finrank F (LinearMap.range B) = (LinearMap.toMatrix₂' F B).rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker B
  have h2 := LinearMap.finrank_range_add_finrank_ker (LinearMap.toMatrix₂' F B)ᵀ.mulVecLin
  rw [finrank_range_mulVecLin, rank_transpose] at h2
  have hk : LinearMap.ker B = LinearMap.ker (LinearMap.toMatrix₂' F B)ᵀ.mulVecLin := by
    ext x
    have key : ∀ y, B x y = ((LinearMap.toMatrix₂' F B)ᵀ *ᵥ x) ⬝ᵥ y := fun y => by
      conv_lhs => rw [← Matrix.toLinearMap₂'_toMatrix' (R := F) B]
      rw [Matrix.toLinearMap₂'_apply', dotProduct_mulVec, mulVec_transpose]
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · intro h
      funext i
      have := key (Pi.single i 1)
      rw [h] at this
      simpa using this.symm
    · intro h; ext y; simp [key, h]
  rw [hk] at h1
  omega

variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **the commuting core, coordinate-free** -/
theorem core_bilin [Infinite F] (B0 B1 : V →ₗ[F] V →ₗ[F] F) (h0 : ∀ x y, B0 x y = -B0 y x)
    (h1 : ∀ x y, B1 x y = -B1 y x)
    (hmax : ∀ s : F, finrank F (LinearMap.range (B0 + s • B1)) ≤ finrank F (LinearMap.range B0))
    (h k : V) (hh : B0 h = 0) (hk : B0 k = 0) :
    B1 h k = 0 ∧ ∀ y z, B0 y = B1 h → B0 z = B1 k → B0 y z = 0 := by
  set n := finrank F V
  set e : (Fin n → F) ≃ₗ[F] V := (Module.finBasis F V).equivFun.symm
  let pb : (V →ₗ[F] V →ₗ[F] F) → ((Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F) := fun B =>
    B.compl₁₂ e.toLinearMap e.toLinearMap
  have hpb : ∀ B x y, pb B x y = B (e x) (e y) := fun B x y => rfl
  have hrk : ∀ B, finrank F (LinearMap.range (pb B)) = finrank F (LinearMap.range B) := by
    intro B
    have a1 := LinearMap.finrank_range_add_finrank_ker B
    have a2 := LinearMap.finrank_range_add_finrank_ker (pb B)
    have a3 : LinearMap.ker (pb B) = (LinearMap.ker B).comap e.toLinearMap := by
      ext x
      simp only [LinearMap.mem_ker, Submodule.mem_comap]
      constructor
      · intro hx; ext y
        have := congrArg (fun f => f (e.symm y)) hx
        simpa [hpb] using this
      · intro hx; ext y
        have hx' : B (e x) = 0 := hx
        simp only [LinearMap.comp_apply]
        rw [hpb, hx']; simp
    have a4 : finrank F ((LinearMap.ker B).comap e.toLinearMap) = finrank F (LinearMap.ker B) := by
      have h1 : (LinearMap.ker B).comap e.toLinearMap = (LinearMap.ker B).map e.symm.toLinearMap := by
        rw [Submodule.map_equiv_eq_comap_symm]; rfl
      rw [h1]
      exact LinearEquiv.finrank_map_eq e.symm _
    rw [a3, a4] at a2
    have a5 : finrank F (Fin n → F) = finrank F V := by simp [n]
    omega
  set M : (V →ₗ[F] V →ₗ[F] F) → Matrix (Fin n) (Fin n) F := fun B => LinearMap.toMatrix₂' F (pb B)
  have hM : ∀ B x y, B (e x) (e y) = x ⬝ᵥ (M B *ᵥ y) := fun B x y => by
    rw [← hpb, ← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']
  have hMe : ∀ B i j, M B i j = B (e (Pi.single i 1)) (e (Pi.single j 1)) := fun B i j => by
    rw [hM]; simp
  have hskew : ∀ B, (∀ x y, B x y = -B y x) → (M B)ᵀ = -M B := fun B hB => by
    ext i j; rw [transpose_apply, Matrix.neg_apply, hMe, hMe, hB]
  have hMadd : ∀ s : F, M B0 + s • M B1 = M (B0 + s • B1) := fun s => by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, hMe, LinearMap.add_apply, LinearMap.smul_apply]
  have hrow : ∀ (B : V →ₗ[F] V →ₗ[F] F), (∀ x y, B x y = -B y x) → ∀ (B' : V →ₗ[F] V →ₗ[F] F),
      (∀ x y, B' x y = -B' y x) → ∀ a b : V, B a = B' b →
      M B *ᵥ e.symm a = M B' *ᵥ e.symm b := by
    intro B hB B' hB' a b hab
    funext i
    have e1 := hM B (Pi.single i 1) (e.symm a)
    have e2 := hM B' (Pi.single i 1) (e.symm b)
    simp only [single_dotProduct, one_mul, LinearEquiv.apply_symm_apply] at e1 e2
    rw [← e1, ← e2, hB, hB', hab]
  have c := core_matrix (M B0) (M B1) (hskew _ h0) (hskew _ h1) (fun s => by
    rw [hMadd, ← finrank_range_eq_rank, ← finrank_range_eq_rank, hrk, hrk]; exact hmax s)
    (e.symm h) (e.symm k)
    (by have := hrow B0 h0 B0 h0 h 0 (by rw [hh, map_zero]); simpa using this)
    (by have := hrow B0 h0 B0 h0 k 0 (by rw [hk, map_zero]); simpa using this)
  refine ⟨?_, fun y z hy hz => ?_⟩
  · have := c.1
    rw [← hM] at this
    simpa using this
  · have := c.2 (e.symm y) (e.symm z) (hrow _ h0 _ h1 _ _ hy) (hrow _ h0 _ h1 _ _ hz)
    rw [← hM] at this
    simpa using this

end QA

-- ===== from Theta.lean =====
/-!
# QA/Theta — ranks of combinations of second forms as ranks of one matrix, linear in the data

Let `𝓛 : X → D → D → F` be linear in `ξ ∈ X` and skew on `D`, `U ≤ W ≤ D`, `H = rad (𝓛_ξ|_U)`,
`K_W = {l ∈ W : 𝓛_ξ(U, l) = 0}`. For pairs of directions `(p_α, q_α)`, `α < N`, the form
`Θ(ξ; p, q)` on `(U × U^N × U) × (W × U^N × U)` is

  `𝓛_ξ(a, l) + Σ_α [𝓛_ξ(y_α, z_α) − 𝓛_{q_α}(y_α, l) + 𝓛_{p_α}(b, z_α)] − 𝓛_ξ(b, w)`.

It is linear in `(ξ, p, q)`, and its right kernel is an extension of
`{l ∈ K_W : 𝖡(H, l) = 0}`, `𝖡(h, l) = Σ_α 𝓛_{p_α}(h, Z_α l)`, `𝓛_ξ(·, Z_α l) = 𝓛_{q_α}(·, l)`, by `H^{N+1}`
(`finrank_kerR`). So `rank Θ = (N + 2) rank 𝓛_ξ + rank 𝖡` when `W = U`. This replaces every use of
"the rank of the second forms is semicontinuous" in quarter/second.md.
-/

open Module

noncomputable section

set_option linter.unusedSectionVars false

namespace QA

variable {F : Type*} [Field F] {X D : Type*} [AddCommGroup X] [Module F X] [AddCommGroup D] [Module F D]

section Def

variable (𝓛 : X →ₗ[F] D →ₗ[F] D →ₗ[F] F) (U W : Submodule F D) {N : ℕ}

/-- left space -/
abbrev LS (U : Submodule F D) (N : ℕ) := U × (Fin N → U) × U
/-- right space -/
abbrev RS (U W : Submodule F D) (N : ℕ) := W × (Fin N → U) × U

variable (N) in
/-- the coordinate maps into `D` -/
def lA : LS U N →ₗ[F] D := U.subtype ∘ₗ LinearMap.fst F _ _
def lY (α : Fin N) : LS U N →ₗ[F] D :=
  U.subtype ∘ₗ LinearMap.proj α ∘ₗ LinearMap.fst F _ _ ∘ₗ LinearMap.snd F _ _
variable (N) in
def lB : LS U N →ₗ[F] D := U.subtype ∘ₗ LinearMap.snd F _ _ ∘ₗ LinearMap.snd F _ _
variable (N) in
def rL : RS U W N →ₗ[F] D := W.subtype ∘ₗ LinearMap.fst F _ _
def rZ (α : Fin N) : RS U W N →ₗ[F] D :=
  U.subtype ∘ₗ LinearMap.proj α ∘ₗ LinearMap.fst F _ _ ∘ₗ LinearMap.snd F _ _
variable (N) in
def rW : RS U W N →ₗ[F] D := U.subtype ∘ₗ LinearMap.snd F _ _ ∘ₗ LinearMap.snd F _ _

/-- the form `Θ` -/
def Theta (ξ : X) (p q : Fin N → X) : LS U N →ₗ[F] RS U W N →ₗ[F] F :=
  (𝓛 ξ).compl₁₂ (lA U N) (rL U W N) +
    ∑ α, ((𝓛 ξ).compl₁₂ (lY U α) (rZ U W α) - (𝓛 (q α)).compl₁₂ (lY U α) (rL U W N) +
      (𝓛 (p α)).compl₁₂ (lB U N) (rZ U W α)) -
    (𝓛 ξ).compl₁₂ (lB U N) (rW U W N)

theorem Theta_apply (ξ : X) (p q : Fin N → X) (x : LS U N) (y : RS U W N) :
    Theta 𝓛 U W ξ p q x y = 𝓛 ξ x.1 y.1 +
      ∑ α, (𝓛 ξ (x.2.1 α) (y.2.1 α) - 𝓛 (q α) (x.2.1 α) y.1 + 𝓛 (p α) x.2.2 (y.2.1 α)) -
      𝓛 ξ x.2.2 y.2.2 := by
  simp only [Theta, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.compl₁₂_apply]
  rfl

theorem Theta_add (ξ ξ' : X) (p p' q q' : Fin N → X) (s : F) :
    Theta 𝓛 U W (ξ + s • ξ') (p + s • p') (q + s • q') =
      Theta 𝓛 U W ξ p q + s • Theta 𝓛 U W ξ' p' q' := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Theta_apply, map_add, map_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-- right kernel -/
def KerR (ξ : X) (p q : Fin N → X) : Submodule F (RS U W N) := LinearMap.ker (Theta 𝓛 U W ξ p q).flip

theorem mem_KerR {ξ : X} {p q : Fin N → X} {y : RS U W N} :
    y ∈ KerR 𝓛 U W ξ p q ↔ (∀ a ∈ U, 𝓛 ξ a y.1 = 0) ∧
      (∀ α, ∀ a ∈ U, 𝓛 ξ a (y.2.1 α) = 𝓛 (q α) a y.1) ∧
      ∀ b ∈ U, ∑ α, 𝓛 (p α) b (y.2.1 α) = 𝓛 ξ b y.2.2 := by
  rw [KerR, LinearMap.mem_ker]
  constructor
  · intro h
    have h' : ∀ x, Theta 𝓛 U W ξ p q x y = 0 := fun x => congrArg (fun f => f x) h
    refine ⟨fun a ha => ?_, fun α a ha => ?_, fun b hb => ?_⟩
    · have := h' (⟨a, ha⟩, 0, 0)
      rw [Theta_apply] at this; simpa using this
    · have := h' (0, Pi.single α ⟨a, ha⟩, 0)
      rw [Theta_apply] at this
      simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, add_zero, zero_add,
        sub_zero] at this
      rw [Finset.sum_eq_single α] at this
      · simpa [sub_eq_zero] using this
      · intro β _ hβ; simp [Pi.single_eq_of_ne hβ]
      · simp
    · have := h' (0, 0, ⟨b, hb⟩)
      rw [Theta_apply] at this
      simpa [sub_eq_zero] using this
  · rintro ⟨h1, h2, h3⟩
    refine LinearMap.ext fun x => ?_
    change Theta 𝓛 U W ξ p q x y = 0
    rw [Theta_apply, h1 _ x.1.2, ← h3 _ x.2.2.2]
    simp only [h2 _ _ (x.2.1 _).2, sub_self, zero_add]

/-- left kernel (sufficient conditions) -/
theorem mem_kerL {ξ : X} {p q : Fin N → X} {x : LS U N}
    (h1 : ∀ l ∈ W, 𝓛 ξ x.1 l = ∑ α, 𝓛 (q α) (x.2.1 α) l)
    (h2 : ∀ α, ∀ z ∈ U, 𝓛 ξ (x.2.1 α) z + 𝓛 (p α) x.2.2 z = 0)
    (h3 : ∀ w ∈ U, 𝓛 ξ x.2.2 w = 0) : Theta 𝓛 U W ξ p q x = 0 := by
  refine LinearMap.ext fun y => ?_
  rw [Theta_apply, h1 _ y.1.2, h3 _ y.2.2.2, LinearMap.zero_apply, sub_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun α _ => ?_
  have := h2 α _ (y.2.1 α).2
  linear_combination this

end Def

/-- row rank = column rank for a bilinear form -/
theorem finrank_range_flip {V V' : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup V'] [Module F V'] [FiniteDimensional F V'] (B : V →ₗ[F] V' →ₗ[F] F) :
    finrank F (LinearMap.range B.flip) = finrank F (LinearMap.range B) := by
  have h0 := LinearMap.dualAnnihilator_ker_eq_range_flip (B := B)
  have h1 := LinearMap.finrank_range_add_finrank_ker B
  have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker B)
  have h5 : finrank F (LinearMap.ker B) + finrank F (LinearMap.range B.flip) = finrank F V := by
    rw [← h0]; exact h4
  omega

section Rank

variable [FiniteDimensional F D] (𝓛 : X →ₗ[F] D →ₗ[F] D →ₗ[F] F) (U W : Submodule F D) {N : ℕ}

/-- `H` : radical of `𝓛_ξ` on `U` -/
def HU (ξ : X) : Submodule F D where
  carrier := {h | h ∈ U ∧ ∀ u ∈ U, 𝓛 ξ u h = 0}
  zero_mem' := ⟨U.zero_mem, fun u _ => by simp⟩
  add_mem' := fun ha hb => ⟨U.add_mem ha.1 hb.1, fun u hu => by
    rw [map_add, ha.2 u hu, hb.2 u hu, add_zero]⟩
  smul_mem' := fun c x hx => ⟨U.smul_mem c hx.1, fun u hu => by rw [map_smul, hx.2 u hu, smul_zero]⟩

/-- `K_W` -/
def KW (ξ : X) : Submodule F D where
  carrier := {h | h ∈ W ∧ ∀ u ∈ U, 𝓛 ξ u h = 0}
  zero_mem' := ⟨W.zero_mem, fun u _ => by simp⟩
  add_mem' := fun ha hb => ⟨W.add_mem ha.1 hb.1, fun u hu => by
    rw [map_add, ha.2 u hu, hb.2 u hu, add_zero]⟩
  smul_mem' := fun c x hx => ⟨W.smul_mem c hx.1, fun u hu => by rw [map_smul, hx.2 u hu, smul_zero]⟩

/-- a functional vanishing on `H` is `𝓛_ξ(·, w)` on `U` -/
theorem exists_rep_abs {ξ : X} (hskew : ∀ a b, 𝓛 ξ a b = -𝓛 ξ b a) (φ : D →ₗ[F] F)
    (hφ : ∀ h ∈ HU 𝓛 U ξ, φ h = 0) : ∃ w ∈ U, ∀ b ∈ U, φ b = 𝓛 ξ b w := by
  set ω : U →ₗ[F] U →ₗ[F] F := (𝓛 ξ).compl₁₂ U.subtype U.subtype
  have hran : LinearMap.range ω = (LinearMap.ker ω).dualAnnihilator := by
    have hflip : ω.flip = -ω := LinearMap.ext fun x => LinearMap.ext fun y => hskew y x
    rw [LinearMap.dualAnnihilator_ker_eq_range_flip, hflip, LinearMap.range_neg]
  have h1 : φ ∘ₗ U.subtype ∈ LinearMap.range ω := by
    rw [hran, Submodule.mem_dualAnnihilator]
    intro h hh
    refine hφ h ⟨h.2, fun u hu => ?_⟩
    have := congrArg (fun f => f ⟨u, hu⟩) (LinearMap.mem_ker.mp hh)
    rw [hskew, show 𝓛 ξ h u = 0 from this, neg_zero]
  obtain ⟨w, hw⟩ := h1
  refine ⟨-w, U.neg_mem w.2, fun b hb => ?_⟩
  have := congrArg (fun f => f ⟨b, hb⟩) hw
  rw [map_neg, ← hskew]
  exact this.symm

variable {𝓛 U W}

/-- the data at a point: `Z_α` solves `𝓛_ξ(·, Z_α l) = 𝓛_{q_α}(·, l)` on `U` for `l ∈ K_W` -/
structure ThetaData (𝓛 : X →ₗ[F] D →ₗ[F] D →ₗ[F] F) (U W : Submodule F D) (ξ : X) (p q : Fin N → X)
    (Z : Fin N → D →ₗ[F] D) : Prop where
  hUW : U ≤ W
  skew : ∀ a b, 𝓛 ξ a b = -𝓛 ξ b a
  killp : ∀ α, ∀ h ∈ HU 𝓛 U ξ, ∀ h' ∈ HU 𝓛 U ξ, 𝓛 (p α) h h' = 0
  memZ : ∀ α, ∀ l ∈ KW 𝓛 U W ξ, Z α l ∈ U
  solZ : ∀ α, ∀ l ∈ KW 𝓛 U W ξ, ∀ a ∈ U, 𝓛 ξ a (Z α l) = 𝓛 (q α) a l

/-- `𝖡(h, l)` -/
def Bform (𝓛 : X →ₗ[F] D →ₗ[F] D →ₗ[F] F) (p : Fin N → X) (Z : Fin N → D →ₗ[F] D) :
    D →ₗ[F] D →ₗ[F] F := ∑ α, (𝓛 (p α)).compl₂ (Z α)

theorem Bform_apply (p : Fin N → X) (Z : Fin N → D →ₗ[F] D) (h l : D) :
    Bform 𝓛 p Z h l = ∑ α, 𝓛 (p α) h (Z α l) := by
  simp only [Bform, LinearMap.sum_apply, LinearMap.compl₂_apply]

variable (𝓛 U W) in
/-- `{l ∈ K_W : 𝖡(H, l) = 0}` -/
def Kbeta (ξ : X) (p : Fin N → X) (Z : Fin N → D →ₗ[F] D) : Submodule F D where
  carrier := {l | l ∈ KW 𝓛 U W ξ ∧ ∀ h ∈ HU 𝓛 U ξ, Bform 𝓛 p Z h l = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun u _ => by simp⟩
  add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, fun u hu => by
    rw [map_add, ha.2 u hu, hb.2 u hu, add_zero]⟩
  smul_mem' := fun c x hx => ⟨Submodule.smul_mem _ c hx.1, fun u hu => by
    rw [map_smul, hx.2 u hu, smul_zero]⟩

variable {ξ : X} {p q : Fin N → X} {Z : Fin N → D →ₗ[F] D}

/-- the right kernel vector over `l` -/
theorem ThetaData.exists_right (h : ThetaData 𝓛 U W ξ p q Z) {l : D}
    (hl : l ∈ Kbeta 𝓛 U W ξ p Z) : ∃ y ∈ KerR 𝓛 U W ξ p q, (y.1 : D) = l ∧
      ∀ α, (y.2.1 α : D) = Z α l := by
  obtain ⟨w, hw, hw'⟩ := exists_rep_abs 𝓛 U h.skew ((Bform 𝓛 p Z).flip l) (fun a ha => hl.2 a ha)
  refine ⟨(⟨l, hl.1.1⟩, fun α => ⟨Z α l, h.memZ α l hl.1⟩, ⟨w, hw⟩), ?_, rfl, fun α => rfl⟩
  rw [mem_KerR]
  refine ⟨fun a ha => hl.1.2 a ha, fun α a ha => h.solZ α l hl.1 a ha, fun b hb => ?_⟩
  rw [← hw' b hb, LinearMap.flip_apply, Bform_apply]

/-- **dimension of the right kernel** -/
theorem ThetaData.finrank_kerR (h : ThetaData 𝓛 U W ξ p q Z) :
    finrank F (KerR 𝓛 U W ξ p q) =
      finrank F (Kbeta 𝓛 U W ξ p Z) + (N + 1) * finrank F (HU 𝓛 U ξ) := by
  set H := HU 𝓛 U ξ
  have hHU : H ≤ U := fun x hx => hx.1
  set R := KerR 𝓛 U W ξ p q
  -- first projection
  have e1 := Circle.finrank_map_add_inf_ker (rL U W N) R
  have r1 : R.map (rL U W N) = Kbeta 𝓛 U W ξ p Z := by
    ext l
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (mem_KerR 𝓛 U W).mp hy
      have hK : (y.1 : D) ∈ KW 𝓛 U W ξ := ⟨y.1.2, h1⟩
      refine ⟨hK, fun a ha => ?_⟩
      change Bform 𝓛 p Z a y.1 = 0
      have h4 : ∀ α, (y.2.1 α : D) - Z α y.1 ∈ H := fun α =>
        ⟨U.sub_mem (y.2.1 α).2 (h.memZ α _ hK), fun u hu => by
          rw [map_sub, h2 α u hu, h.solZ α _ hK u hu, sub_self]⟩
      have h5 : ∀ α, 𝓛 (p α) a (Z α y.1) = 𝓛 (p α) a (y.2.1 α) := fun α => by
        have := h.killp α a ha _ (h4 α)
        rw [map_sub, sub_eq_zero] at this; exact this.symm
      rw [Bform_apply]
      simp only [h5]
      rw [h3 a ha.1, h.skew, ha.2 _ y.2.2.2, neg_zero]
    · intro hl
      obtain ⟨y, hy, hy1, -⟩ := h.exists_right hl
      exact ⟨y, hy, hy1⟩
  -- second projection
  set R2 := R ⊓ LinearMap.ker (rL U W N)
  set ρ : RS U W N →ₗ[F] (Fin N → D) := LinearMap.pi fun α => rZ U W α
  have e2 := Circle.finrank_map_add_inf_ker ρ R2
  have hR2 : ∀ y : RS U W N, y ∈ R2 ↔ (y.1 : D) = 0 ∧ (∀ α, (y.2.1 α : D) ∈ H) ∧
      ∀ b ∈ U, ∑ α, 𝓛 (p α) b (y.2.1 α) = 𝓛 ξ b y.2.2 := by
    intro y
    rw [Submodule.mem_inf, mem_KerR, LinearMap.mem_ker]
    change (_ ∧ (y.1 : D) = 0) ↔ _
    constructor
    · rintro ⟨⟨_, h2, h3⟩, h0⟩
      refine ⟨h0, fun α => ⟨(y.2.1 α).2, fun u hu => ?_⟩, h3⟩
      rw [h2 α u hu, h0, map_zero]
    · rintro ⟨h0, h2, h3⟩
      refine ⟨⟨fun a _ => by rw [h0, map_zero], fun α a ha => ?_, h3⟩, h0⟩
      rw [(h2 α).2 a ha, h0, map_zero]
  have r2 : R2.map ρ = Submodule.pi Set.univ fun _ : Fin N => H := by
    ext z
    rw [Submodule.mem_pi]
    constructor
    · rintro ⟨y, hy, rfl⟩ α _
      exact ((hR2 y).mp hy).2.1 α
    · intro hz
      have hz' : ∀ α, z α ∈ H := fun α => hz α (Set.mem_univ _)
      obtain ⟨w, hw, hw'⟩ := exists_rep_abs 𝓛 U h.skew (∑ α, (𝓛 (p α)).flip (z α)) (fun a ha => by
        rw [LinearMap.sum_apply]
        exact Finset.sum_eq_zero fun α _ => h.killp α a ha _ (hz' α))
      refine ⟨(0, fun α => ⟨z α, hHU (hz' α)⟩, ⟨w, hw⟩), (hR2 _).mpr ⟨rfl, hz', fun b hb => ?_⟩, rfl⟩
      rw [← hw' b hb, LinearMap.sum_apply]; rfl
  -- third projection
  set R3 := R2 ⊓ LinearMap.ker ρ
  have e3 := Circle.finrank_map_add_inf_ker (rW U W N) R3
  have hR3 : ∀ y : RS U W N, y ∈ R3 ↔ (y.1 : D) = 0 ∧ (∀ α, (y.2.1 α : D) = 0) ∧
      (y.2.2 : D) ∈ H := by
    intro y
    rw [Submodule.mem_inf, hR2, LinearMap.mem_ker]
    have hρ : ρ y = 0 ↔ ∀ α, (y.2.1 α : D) = 0 := by
      rw [funext_iff]; rfl
    rw [hρ]
    constructor
    · rintro ⟨⟨h0, _, h3⟩, hz⟩
      refine ⟨h0, hz, y.2.2.2, fun u hu => ?_⟩
      rw [← h3 u hu]; exact Finset.sum_eq_zero fun α _ => by rw [hz α, map_zero]
    · rintro ⟨h0, hz, hw⟩
      refine ⟨⟨h0, fun α => by rw [hz α]; exact H.zero_mem, fun b hb => ?_⟩, hz⟩
      rw [hw.2 b hb]; exact Finset.sum_eq_zero fun α _ => by rw [hz α, map_zero]
  have r3 : R3.map (rW U W N) = H := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ((hR3 y).mp hy).2.2
    · intro hw
      exact ⟨(0, 0, ⟨w, hHU hw⟩), (hR3 _).mpr ⟨rfl, fun α => rfl, hw⟩, rfl⟩
  have r4 : R3 ⊓ LinearMap.ker (rW U W N) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro y ⟨hy, hy'⟩
    obtain ⟨h0, hz, _⟩ := (hR3 y).mp hy
    have h2 : (y.2.2 : D) = 0 := hy'
    refine Prod.ext (Subtype.ext h0) (Prod.ext (funext fun α => Subtype.ext (hz α)) (Subtype.ext h2))
  have r5 : finrank F (Submodule.pi Set.univ fun _ : Fin N => H) = N * finrank F H := by
    have e : (Submodule.pi Set.univ fun _ : Fin N => H) =
        LinearMap.range ((LinearMap.pi fun α => H.subtype ∘ₗ LinearMap.proj α :
          (Fin N → H) →ₗ[F] (Fin N → D))) := by
      ext z
      rw [Submodule.mem_pi, LinearMap.mem_range]
      constructor
      · intro hz; exact ⟨fun α => ⟨z α, hz α (Set.mem_univ _)⟩, rfl⟩
      · rintro ⟨y, rfl⟩ α _; exact (y α).2
    rw [e, LinearMap.finrank_range_of_inj]
    · rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro a b hab
      funext α
      exact Subtype.ext (congrFun hab α)
  rw [r1] at e1
  rw [r2, r5] at e2
  rw [r3, r4, finrank_bot] at e3
  rw [← e1, ← e2, ← e3]
  ring

/-- rank of `Θ` -/
theorem ThetaData.finrank_range (h : ThetaData 𝓛 U W ξ p q Z) :
    finrank F (LinearMap.range (Theta 𝓛 U W ξ p q)) + finrank F (Kbeta 𝓛 U W ξ p Z) +
      (N + 1) * finrank F (HU 𝓛 U ξ) = finrank F W + (N + 1) * finrank F U := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Theta 𝓛 U W ξ p q).flip
  have h2 := h.finrank_kerR
  rw [KerR] at h2
  rw [h2] at h1
  have h3 : finrank F (LinearMap.range (Theta 𝓛 U W ξ p q).flip) =
      finrank F (LinearMap.range (Theta 𝓛 U W ξ p q)) := finrank_range_flip _
  have h5 : finrank F (RS U W N) = finrank F W + (N + 1) * finrank F U := by
    rw [finrank_prod, finrank_prod, finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  rw [h3, h5] at h1
  omega

end Rank

end QA

-- ===== from Semi.lean =====
/-!
# QA/Semi — semicontinuity of rank along lines and under specialization

* `rank_line`: if `rank (f₀ + s f₁) ≤ b` for infinitely many `s`, then for all `s`;
* `core_pair`: if `rank (f₀ + s f₁) ≤ rank f₀` for all `s`, then `f₁(x, y) = 0` for `x` in the left and `y`
  in the right kernel of `f₀`;
* `minors_vanish`: a polynomial matrix in `(σ, ρ)` whose rank at (generic point of `σ`, any `c`) is `< t`
  has vanishing `t`-minors.
-/

open Module Matrix

noncomputable section

namespace QA

variable {F : Type*} [Field F]

theorem exists_minor_of_rank {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ F) : ∃ (r : Fin A.rank → ι) (c : Fin A.rank → κ), (A.submatrix r c).det ≠ 0 :=
  Matrix.exists_submatrix_det_ne_zero A

/-- semicontinuity along a line, matrices -/
theorem rank_line_matrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A B : Matrix ι κ F) (b : ℕ) (hinf : {s : F | (A + s • B).rank ≤ b}.Infinite) (s : F) :
    (A + s • B).rank ≤ b := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, c, hrc⟩ := exists_minor_of_rank (A + s • B)
  set P : Polynomial F := (Matrix.of fun i j => Polynomial.C (A (r i) (c j)) +
    Polynomial.X * Polynomial.C (B (r i) (c j))).det
  have hP : ∀ t : F, P.eval t = ((A + t • B).submatrix r c).det := fun t => by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j; simp only [RingHom.mapMatrix_apply, map_apply, of_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, submatrix_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hP0 : P ≠ 0 := fun h => hrc (by rw [← hP, h, Polynomial.eval_zero])
  classical
  refine hinf ((P.roots.toFinset.finite_toSet).subset fun t ht => ?_)
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot, hP]
  by_contra hne
  have := Matrix.le_rank_of_submatrix_det_ne_zero _ r c hne
  have ht' : (A + t • B).rank ≤ b := ht
  omega

variable {V V' : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup V'] [Module F V'] [FiniteDimensional F V']

/-- linear maps to matrices, additively, with the same rank -/
theorem exists_toMat (V V' : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup V'] [Module F V'] [FiniteDimensional F V'] :
    ∃ Φ : (V →ₗ[F] V' →ₗ[F] F) →ₗ[F] Matrix (Fin (finrank F V)) (Fin (finrank F V')) F,
      ∀ B, (Φ B).rank = finrank F (LinearMap.range B) := by
  set e : (Fin (finrank F V) → F) ≃ₗ[F] V := (Module.finBasis F V).equivFun.symm
  set e' : (Fin (finrank F V') → F) ≃ₗ[F] V' := (Module.finBasis F V').equivFun.symm
  refine ⟨{ toFun := fun B => Matrix.of fun i j => B (e (Pi.single i 1)) (e' (Pi.single j 1))
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, fun B => ?_⟩
  set M : Matrix (Fin (finrank F V)) (Fin (finrank F V')) F :=
    Matrix.of fun i j => B (e (Pi.single i 1)) (e' (Pi.single j 1))
  change M.rank = _
  have hM : ∀ x y, B (e x) (e' y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
    intro x y
    have hx : e x = ∑ i, x i • e (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' x]
      rw [map_sum]; simp only [map_smul]
    have hy : e' y = ∑ j, y j • e' (Pi.single j 1) := by
      conv_lhs => rw [pi_eq_sum_univ' y]
      rw [map_sum]; simp only [map_smul]
    rw [hx, hy]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      dotProduct, mulVec, transpose_apply, M, of_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hk : (LinearMap.ker B).comap e.toLinearMap = LinearMap.ker Mᵀ.mulVecLin := by
    ext x
    simp only [Submodule.mem_comap, LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · intro h
      funext j
      have := hM x (Pi.single j 1)
      rw [show B (e x) = 0 from h] at this
      simpa using this.symm
    · intro h
      refine LinearMap.ext fun y => ?_
      have := hM x (e'.symm y)
      rw [h] at this
      simpa using this
  have h1 : (LinearMap.ker B).comap e.toLinearMap = (LinearMap.ker B).map e.symm.toLinearMap := by
    rw [Submodule.map_equiv_eq_comap_symm]; rfl
  have h2 := LinearEquiv.finrank_map_eq e.symm (LinearMap.ker B)
  have h3 := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  have h4 := LinearMap.finrank_range_add_finrank_ker B
  rw [finrank_range_mulVecLin, rank_transpose, ← hk, h1, h2] at h3
  have h5 : finrank F (Fin (finrank F V) → F) = finrank F V := by simp
  omega

/-- semicontinuity along a line -/
theorem rank_line (f₀ f₁ : V →ₗ[F] V' →ₗ[F] F) (b : ℕ)
    (hinf : {s : F | finrank F (LinearMap.range (f₀ + s • f₁)) ≤ b}.Infinite) (s : F) :
    finrank F (LinearMap.range (f₀ + s • f₁)) ≤ b := by
  obtain ⟨Φ, hΦ⟩ := exists_toMat (F := F) V V'
  rw [← hΦ, map_add, map_smul]
  refine rank_line_matrix _ _ b (hinf.mono fun t ht => ?_) s
  change _ ≤ b
  rw [← map_smul, ← map_add, hΦ]; exact ht

/-- off a finite set the rank does not drop -/
theorem finite_rank_lt (f₀ f₁ : V →ₗ[F] V' →ₗ[F] F) (b : ℕ)
    (h : b ≤ finrank F (LinearMap.range f₀)) :
    {s : F | finrank F (LinearMap.range (f₀ + s • f₁)) < b}.Finite := by
  by_contra hinf
  rcases b with _ | b
  · exact hinf (by simp)
  have := rank_line f₀ f₁ b (Set.Infinite.mono (fun s hs => Nat.lt_succ_iff.mp hs) hinf) 0
  rw [zero_smul, add_zero] at this
  omega

/-- first-order consequence of maximal rank, for a pair of spaces -/
theorem core_pair [Infinite F] (f₀ f₁ : V →ₗ[F] V' →ₗ[F] F)
    (hmax : ∀ s : F, finrank F (LinearMap.range (f₀ + s • f₁)) ≤ finrank F (LinearMap.range f₀))
    {x : V} {y : V'} (hx : f₀ x = 0) (hy : f₀.flip y = 0) : f₁ x y = 0 := by
  let sk : (V →ₗ[F] V' →ₗ[F] F) → ((V × V') →ₗ[F] (V × V') →ₗ[F] F) := fun f =>
    f.compl₁₂ (LinearMap.fst F V V') (LinearMap.snd F V V') -
      f.flip.compl₁₂ (LinearMap.snd F V V') (LinearMap.fst F V V')
  have hsk : ∀ f u w, sk f u w = f u.1 w.2 - f w.1 u.2 := fun f u w => rfl
  have hrk : ∀ f, finrank F (LinearMap.range (sk f)) = 2 * finrank F (LinearMap.range f) := by
    intro f
    have h1 := LinearMap.finrank_range_add_finrank_ker (sk f)
    have h2 := LinearMap.finrank_range_add_finrank_ker f
    have h3 := LinearMap.finrank_range_add_finrank_ker f.flip
    have h4 : LinearMap.ker (sk f) = (LinearMap.ker f).prod (LinearMap.ker f.flip) := by
      ext u
      simp only [LinearMap.mem_ker, Submodule.mem_prod]
      constructor
      · intro h
        refine ⟨LinearMap.ext fun w => ?_, LinearMap.ext fun w => ?_⟩
        · have := congrArg (fun g => g (0, w)) h
          simpa [hsk] using this
        · have := congrArg (fun g => g (w, 0)) h
          simpa [hsk] using this
      · rintro ⟨h, h'⟩
        refine LinearMap.ext fun w => ?_
        have h'' : f w.1 u.2 = 0 := congrArg (fun g => g w.1) h'
        rw [hsk, h, h'']; simp
    have h5 : finrank F ((LinearMap.ker f).prod (LinearMap.ker f.flip)) =
        finrank F (LinearMap.ker f) + finrank F (LinearMap.ker f.flip) := by
      rw [(Submodule.prodEquiv _ _).finrank_eq, finrank_prod]
    rw [h4, h5, finrank_prod] at h1
    rw [finrank_range_flip] at h3
    omega
  have hadd : ∀ s : F, sk f₀ + s • sk f₁ = sk (f₀ + s • f₁) := fun s =>
    LinearMap.ext fun u => LinearMap.ext fun w => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, hsk, smul_eq_mul]; ring
  have c := (core_bilin (sk f₀) (sk f₁) (fun u w => by rw [hsk, hsk]; ring)
    (fun u w => by rw [hsk, hsk]; ring) (fun s => by
      rw [hadd, hrk, hrk]; exact Nat.mul_le_mul_left 2 (hmax s)) (x, 0) (0, y)
    (LinearMap.ext fun w => by rw [hsk, hx]; simp)
    (LinearMap.ext fun w => by
      have : f₀ w.1 y = 0 := congrArg (fun g => g w.1) hy
      rw [hsk, this]; simp)).1
  rw [hsk] at c
  simpa using c

open MvPolynomial in
/-- specialization principle: minors of a polynomial matrix from ranks at (generic `σ`, arbitrary `ρ`) -/
theorem minors_vanish {σ ρ ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ (MvPolynomial (σ ⊕ ρ) ℂ)) (t : ℕ)
    (h : ∀ c : ρ → Circle.GenField σ ℂ,
      (M.map (aeval (Sum.elim (Circle.genPt : σ → Circle.GenField σ ℂ) c))).rank < t)
    (r : Fin t → ι) (c : Fin t → κ) : (M.submatrix r c).det = 0 := by
  set K := Circle.GenField σ ℂ
  by_contra hne
  set P := (M.submatrix r c).det
  -- `P` as a polynomial in `ρ` over `K`
  set ψ : MvPolynomial (σ ⊕ ρ) ℂ →ₐ[ℂ] MvPolynomial ρ K :=
    aeval (Sum.elim (fun i => C (algebraMap (MvPolynomial σ ℂ) K (X i))) X)
  have hψ : Function.Injective ψ := by
    have hcomp : (ψ : MvPolynomial (σ ⊕ ρ) ℂ → MvPolynomial ρ K) =
        (MvPolynomial.map (algebraMap (MvPolynomial σ ℂ) K)) ∘
          (rename Sum.swap |>.toFun |> fun f => (sumAlgEquiv ℂ ρ σ) ∘ f) := by
      have : ψ = ((MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom ℂ (MvPolynomial σ ℂ) K)).comp
          ((sumAlgEquiv ℂ ρ σ).toAlgHom.comp (rename Sum.swap))) := by
        refine MvPolynomial.algHom_ext fun i => ?_
        rcases i with i | i
        · simp [ψ]
        · simp [ψ]
      rw [this]; rfl
    rw [hcomp]
    exact (MvPolynomial.map_injective _ (IsFractionRing.injective _ _)).comp
      ((sumAlgEquiv ℂ ρ σ).injective.comp (rename_injective _ Sum.swap_leftInverse.injective))
  have hψP : ψ P ≠ 0 := fun h => hne (hψ (h.trans (map_zero ψ).symm))
  have hK : Infinite K := Infinite.of_injective _ (algebraMap ℂ K).injective
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ρ → K, eval c₀ (ψ P) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hψP (MvPolynomial.funext fun x => by rw [hall x, map_zero])
  have hev : ∀ Q, eval c₀ (ψ Q) = aeval (Sum.elim (Circle.genPt : σ → K) c₀) Q := by
    intro Q
    have : ((aeval c₀ : MvPolynomial ρ K →ₐ[K] K).restrictScalars ℂ).comp ψ =
        aeval (Sum.elim (Circle.genPt : σ → K) c₀) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      rcases i with i | i
      · simp [ψ]; rfl
      · simp [ψ]
    rw [← this]
    simp [MvPolynomial.aeval_eq_eval]
  rw [hev] at hc₀
  refine absurd (h c₀) (not_lt.mpr ?_)
  refine Matrix.le_rank_of_submatrix_det_ne_zero _ r c ?_
  rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  exact hc₀

end QA

-- ===== from ThetaMat.lean =====
/-!
# QA/ThetaMat — `Θ` as a matrix over any commutative ring

`ThM M₀ P Q` is the matrix of `Θ` (with `W = U`) in coordinates, functorial in the ring (`ThM_map`), and
`rank_ThM`: over a field its rank is the rank of `Θ`, for the forms pulled back by a projection onto `U`.
-/

open Module Matrix

noncomputable section

set_option linter.unusedSectionVars false

namespace QA

section Rank

variable {F : Type*} [Field F] {V V' : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup V'] [Module F V'] [FiniteDimensional F V']

/-- rank of a bilinear form in spanning families -/
theorem rank_of_surj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (B : V →ₗ[F] V' →ₗ[F] F) (f : (ι → F) →ₗ[F] V) (g : (κ → F) →ₗ[F] V')
    (hf : Function.Surjective f) (hg : Function.Surjective g) (M : Matrix ι κ F)
    (hM : ∀ i j, M i j = B (f (Pi.single i 1)) (g (Pi.single j 1))) :
    M.rank = finrank F (LinearMap.range B) := by
  have hB : ∀ x y, B (f x) (g y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
    intro x y
    have hx : f x = ∑ i, x i • f (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' x]
      rw [map_sum]; simp only [map_smul]
    have hy : g y = ∑ j, y j • g (Pi.single j 1) := by
      conv_lhs => rw [pi_eq_sum_univ' y]
      rw [map_sum]; simp only [map_smul]
    rw [hx, hy]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      dotProduct, mulVec, transpose_apply, hM, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hk : (LinearMap.ker B).comap f = LinearMap.ker Mᵀ.mulVecLin := by
    ext x
    simp only [Submodule.mem_comap, LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · intro h
      funext j
      have := hB x (Pi.single j 1)
      rw [h] at this
      simpa using this.symm
    · intro h
      refine LinearMap.ext fun y => ?_
      obtain ⟨y, rfl⟩ := hg y
      rw [hB, h]; simp
  have h1 := Circle.finrank_map_add_inf_ker f ((LinearMap.ker B).comap f)
  rw [Submodule.map_comap_eq_of_surjective hf] at h1
  have h2 : (LinearMap.ker B).comap f ⊓ LinearMap.ker f = LinearMap.ker f :=
    inf_eq_right.mpr fun x hx => by
      rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _
  rw [h2, hk] at h1
  have h3 := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  rw [finrank_range_mulVecLin, rank_transpose] at h3
  have h4 := LinearMap.finrank_range_add_finrank_ker B
  have h5 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at h5
  omega

end Rank

/-- index set of `Θ` -/
abbrev TI (ι : Type*) (N : ℕ) := ι ⊕ (Fin N × ι) ⊕ ι

section Mat

variable {ι : Type*} {N : ℕ}

/-- the matrix of `Θ` -/
def ThM {R : Type*} [CommRing R] (M0 : Matrix ι ι R) (P Q : Fin N → Matrix ι ι R) :
    Matrix (TI ι N) (TI ι N) R := Matrix.of fun x y => match x, y with
  | Sum.inl a, Sum.inl l => M0 a l
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr (Sum.inl y), Sum.inl l => -Q y.1 y.2 l
  | Sum.inr (Sum.inl y), Sum.inr (Sum.inl z) => if y.1 = z.1 then M0 y.2 z.2 else 0
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
  | Sum.inr (Sum.inr _), Sum.inl _ => 0
  | Sum.inr (Sum.inr b), Sum.inr (Sum.inl z) => P z.1 b z.2
  | Sum.inr (Sum.inr b), Sum.inr (Sum.inr w) => -M0 b w

theorem ThM_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M0 : Matrix ι ι R)
    (P Q : Fin N → Matrix ι ι R) :
    (ThM M0 P Q).map f = ThM (M0.map f) (fun α => (P α).map f) fun α => (Q α).map f := by
  ext (a | a | a) (b | b | b) <;> simp only [ThM, map_apply, of_apply, map_zero, map_neg]
  split_ifs <;> simp

theorem ThM_smul {R : Type*} [CommRing R] (c : R) (M0 : Matrix ι ι R) (P Q : Fin N → Matrix ι ι R) :
    ThM (c • M0) (fun α => c • P α) (fun α => c • Q α) = c • ThM M0 P Q := by
  ext (a | a | a) (b | b | b) <;>
    simp only [ThM, Matrix.smul_apply, of_apply, smul_eq_mul, mul_zero, mul_neg]
  split_ifs <;> simp

variable [Fintype ι] [DecidableEq ι] {F X : Type*} [Field F] [AddCommGroup X] [Module F X]

/-- the spanning family of `U × U^N × U` -/
def spanF (U : Submodule F (ι → F)) (π : (ι → F) →ₗ[F] (ι → F)) (hπ : ∀ x, π x ∈ U) (N : ℕ) :
    (TI ι N → F) →ₗ[F] LS U N :=
  let π' : (ι → F) →ₗ[F] U := π.codRestrict U hπ
  (π' ∘ₗ LinearMap.funLeft F F Sum.inl).prod
    ((LinearMap.pi fun α => π' ∘ₗ LinearMap.funLeft F F fun i => Sum.inr (Sum.inl (α, i))).prod
      (π' ∘ₗ LinearMap.funLeft F F fun i => Sum.inr (Sum.inr i)))

theorem spanF_surj (U : Submodule F (ι → F)) (π : (ι → F) →ₗ[F] (ι → F)) (hπ : ∀ x, π x ∈ U)
    (hπU : ∀ x ∈ U, π x = x) (N : ℕ) : Function.Surjective (spanF U π hπ N) := by
  rintro ⟨a, y, b⟩
  refine ⟨Sum.elim a (Sum.elim (fun z => (y z.1 : ι → F) z.2) b), ?_⟩
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (funext fun α => Subtype.ext ?_) (Subtype.ext ?_))
  · exact hπU a a.2
  · exact hπU (y α) (y α).2
  · exact hπU b b.2

/-- **the rank of the matrix is the rank of `Θ`** -/
theorem rank_ThM (𝓛 : X →ₗ[F] (ι → F) →ₗ[F] (ι → F) →ₗ[F] F) (U : Submodule F (ι → F))
    (π : (ι → F) →ₗ[F] (ι → F)) (hπ : ∀ x, π x ∈ U) (hπU : ∀ x ∈ U, π x = x) (ξ : X)
    (p q : Fin N → X) (M0 : Matrix ι ι F) (P Q : Fin N → Matrix ι ι F)
    (h0 : ∀ i j, M0 i j = 𝓛 ξ (π (Pi.single i 1)) (π (Pi.single j 1)))
    (hP : ∀ α i j, P α i j = 𝓛 (p α) (π (Pi.single i 1)) (π (Pi.single j 1)))
    (hQ : ∀ α i j, Q α i j = 𝓛 (q α) (π (Pi.single i 1)) (π (Pi.single j 1))) :
    (ThM M0 P Q).rank = finrank F (LinearMap.range (Theta 𝓛 U U ξ p q)) := by
  refine rank_of_surj _ (spanF U π hπ N) (spanF U π hπ N) (spanF_surj U π hπ hπU N)
    (spanF_surj U π hπ hπU N) _ fun x y => ?_
  have s1 : ∀ x : TI ι N → F, ((spanF U π hπ N x).1 : ι → F) = π (fun i => x (Sum.inl i)) :=
    fun _ => rfl
  have s2 : ∀ (x : TI ι N → F) α, ((spanF U π hπ N x).2.1 α : ι → F) =
      π (fun i => x (Sum.inr (Sum.inl (α, i)))) := fun _ _ => rfl
  have s3 : ∀ x : TI ι N → F, ((spanF U π hπ N x).2.2 : ι → F) =
      π (fun i => x (Sum.inr (Sum.inr i))) := fun _ => rfl
  have z1 : ∀ a : ι, (fun i => (Pi.single (Sum.inl a) 1 : TI ι N → F) (Sum.inl i)) =
      Pi.single a 1 := fun a => by ext i; simp [Pi.single_apply]
  have z2 : ∀ (a : ι) α, (fun i => (Pi.single (Sum.inl a) 1 : TI ι N → F)
      (Sum.inr (Sum.inl (α, i)))) = 0 := fun a α => by ext i; simp
  have z3 : ∀ a : ι, (fun i => (Pi.single (Sum.inl a) 1 : TI ι N → F) (Sum.inr (Sum.inr i))) = 0 :=
    fun a => by ext i; simp
  have y1 : ∀ a : Fin N × ι, (fun i => (Pi.single (Sum.inr (Sum.inl a)) 1 : TI ι N → F)
      (Sum.inl i)) = 0 := fun a => by ext i; simp
  have y2 : ∀ (a : Fin N × ι) α, (fun i => (Pi.single (Sum.inr (Sum.inl a)) 1 : TI ι N → F)
      (Sum.inr (Sum.inl (α, i)))) = if α = a.1 then Pi.single a.2 1 else 0 := fun a α => by
    ext i
    obtain ⟨β, a⟩ := a
    by_cases h : α = β
    · subst h; simp [Pi.single_apply]
    · simp [h]
  have y3 : ∀ a : Fin N × ι, (fun i => (Pi.single (Sum.inr (Sum.inl a)) 1 : TI ι N → F)
      (Sum.inr (Sum.inr i))) = 0 := fun a => by ext i; simp
  have w1 : ∀ a : ι, (fun i => (Pi.single (Sum.inr (Sum.inr a)) 1 : TI ι N → F) (Sum.inl i)) = 0 :=
    fun a => by ext i; simp
  have w2 : ∀ (a : ι) α, (fun i => (Pi.single (Sum.inr (Sum.inr a)) 1 : TI ι N → F)
      (Sum.inr (Sum.inl (α, i)))) = 0 := fun a α => by ext i; simp
  have w3 : ∀ a : ι, (fun i => (Pi.single (Sum.inr (Sum.inr a)) 1 : TI ι N → F)
      (Sum.inr (Sum.inr i))) = Pi.single a 1 := fun a => by ext i; simp [Pi.single_apply]
  rw [Theta_apply]
  simp only [s1, s2, s3]
  rcases x with a | a | a <;> rcases y with b | b | b <;>
    simp only [z1, z2, z3, y1, y2, y3, w1, w2, w3, ThM, of_apply, map_zero, LinearMap.zero_apply,
      sub_zero, add_zero, zero_add, Finset.sum_const_zero, h0, hP, hQ, zero_sub, apply_ite π,
      apply_ite (𝓛 ξ)]
  · rw [Finset.sum_eq_single a.1 (fun α _ hα => by simp [hα]) (by simp)]; simp
  · obtain ⟨α, a⟩ := a
    obtain ⟨β, b⟩ := b
    rw [Finset.sum_eq_single α (fun γ _ hγ => by simp [hγ]) (by simp)]
    by_cases h : α = β
    · subst h; simp
    · simp [h]
  · obtain ⟨β, b⟩ := b
    rw [Finset.sum_eq_single β (fun γ _ hγ => by simp [hγ]) (by simp)]
    simp

end Mat

end QA

-- ===== from MaxFam.lean =====
/-!
# QA/MaxFam — second forms at a point of maximal rank of a linear family of skew forms, and `bMax`

`𝓛 : X → D → D → F` linear in `ξ`, skew; `U ≤ D`; `ξ₀` with `rank 𝓛_ξ|_U ≤ rank 𝓛_{ξ₀}|_U` for all `ξ`.
Then `𝓛_ξ(H, H) = 0`, the operators `Z` exist (`MaxFam.thetaData`), the combinations
`𝖡 = Σ 𝓛_{p_α}(·, Z_α ·)` on `H` are exactly the elements of `secondSpan`, so their ranks
are at most `bMax` (`rank_Bform_le`) and `bMax` is attained (`exists_bMax`).
-/

open Module

noncomputable section

set_option linter.unusedSectionVars false

namespace QA

variable {F : Type*} [Field F] {X D : Type*} [AddCommGroup X] [Module F X] [AddCommGroup D] [Module F D]
  [FiniteDimensional F D]

/-- `𝓛_ξ` on `U × U` -/
def resU (𝓛 : X →ₗ[F] D →ₗ[F] D →ₗ[F] F) (U : Submodule F D) (ξ : X) : U →ₗ[F] U →ₗ[F] F :=
  (𝓛 ξ).compl₁₂ U.subtype U.subtype

/-- `ξ₀` is a point of maximal rank of the skew family on `U`, for parameters in `S` -/
structure MaxFam (𝓛 : X →ₗ[F] D →ₗ[F] D →ₗ[F] F) (U : Submodule F D) (S : Submodule F X) (ξ₀ : X) :
    Prop where
  mem : ξ₀ ∈ S
  skew : ∀ ξ a b, 𝓛 ξ a b = -𝓛 ξ b a
  max : ∀ ξ ∈ S, finrank F (LinearMap.range (resU 𝓛 U ξ)) ≤ finrank F (LinearMap.range (resU 𝓛 U ξ₀))

variable {𝓛 : X →ₗ[F] D →ₗ[F] D →ₗ[F] F} {U : Submodule F D} {S : Submodule F X} {ξ₀ : X}

theorem mem_HU_iff_ker (hs : ∀ ξ a b, 𝓛 ξ a b = -𝓛 ξ b a) (h : U) :
    (h : D) ∈ HU 𝓛 U ξ₀ ↔ resU 𝓛 U ξ₀ h = 0 := by
  constructor
  · intro hh
    refine LinearMap.ext fun u => ?_
    change 𝓛 ξ₀ h u = 0
    rw [hs, hh.2 u u.2, neg_zero]
  · intro hh
    refine ⟨h.2, fun u hu => ?_⟩
    have : 𝓛 ξ₀ h u = 0 := congrArg (fun f => f ⟨u, hu⟩) hh
    rw [hs, this, neg_zero]

theorem finrank_HU (hs : ∀ ξ a b, 𝓛 ξ a b = -𝓛 ξ b a) :
    finrank F (LinearMap.range (resU 𝓛 U ξ₀)) + finrank F (HU 𝓛 U ξ₀) = finrank F U := by
  rw [← LinearMap.finrank_range_add_finrank_ker (resU 𝓛 U ξ₀)]
  congr 1
  have : (LinearMap.ker (resU 𝓛 U ξ₀)).map U.subtype = HU 𝓛 U ξ₀ := by
    ext h
    constructor
    · rintro ⟨u, hu, rfl⟩; exact (mem_HU_iff_ker hs u).mpr hu
    · intro hh; exact ⟨⟨h, hh.1⟩, (mem_HU_iff_ker hs ⟨h, hh.1⟩).mp hh, rfl⟩
  rw [← this]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype U.injective_subtype _)).symm

/-- the operator solving `𝓛_ξ₀(·, Z l) = Φ(·, l)` on `U`, for `l ∈ K'` -/
theorem exists_Z (hs : ∀ a b, 𝓛 ξ₀ a b = -𝓛 ξ₀ b a) (K' : Submodule F D) (Φ : D →ₗ[F] D →ₗ[F] F)
    (hΦ : ∀ h ∈ HU 𝓛 U ξ₀, ∀ l ∈ K', Φ h l = 0) :
    ∃ Z : D →ₗ[F] D, (∀ l, Z l ∈ U) ∧ ∀ l ∈ K', ∀ a ∈ U, 𝓛 ξ₀ a (Z l) = Φ a l := by
  set ω := resU 𝓛 U ξ₀
  have hflip : ω.flip = -ω := LinearMap.ext fun x => LinearMap.ext fun y => hs y x
  have hran : LinearMap.range ω = (LinearMap.ker ω).dualAnnihilator := by
    rw [LinearMap.dualAnnihilator_ker_eq_range_flip, hflip, LinearMap.range_neg]
  set Ψ : K' →ₗ[F] Module.Dual F U := Φ.flip.compl₁₂ K'.subtype U.subtype
  have hΨ : ∀ p : K', Ψ p ∈ LinearMap.range ω := by
    intro p
    rw [hran, Submodule.mem_dualAnnihilator]
    intro h hh
    refine hΦ h ⟨h.2, fun u hu => ?_⟩ p p.2
    have : 𝓛 ξ₀ h u = 0 := congrArg (fun f => f ⟨u, hu⟩) (LinearMap.mem_ker.mp hh)
    rw [hs, this, neg_zero]
  obtain ⟨B, hB⟩ := Module.projective_lifting_property ω.rangeRestrict (Ψ.codRestrict _ hΨ)
    ω.surjective_rangeRestrict
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective K'.subtype (Submodule.ker_subtype K')
  refine ⟨-(U.subtype ∘ₗ B ∘ₗ π), fun p => U.neg_mem (B (π p)).2, fun p hp q hq => ?_⟩
  have hπp : π p = ⟨p, hp⟩ := congrArg (fun f => f ⟨p, hp⟩) hπ
  have h1 := congrArg (fun f => ((f ⟨p, hp⟩ : LinearMap.range ω) : Module.Dual F U) ⟨q, hq⟩) hB
  have h2 : 𝓛 ξ₀ (B ⟨p, hp⟩) q = Φ q p := h1
  rw [LinearMap.neg_apply, map_neg, ← hs]
  simp only [LinearMap.comp_apply, hπp]
  exact h2

theorem KW_self (ξ : X) : KW 𝓛 U U ξ = HU 𝓛 U ξ := rfl

variable [Infinite F]

/-- `𝓛_ξ(H, H) = 0` -/
theorem MaxFam.kill (M : MaxFam 𝓛 U S ξ₀) {ξ : X} (hξ : ξ ∈ S) {h h' : D} (hh : h ∈ HU 𝓛 U ξ₀)
    (hh' : h' ∈ HU 𝓛 U ξ₀) : 𝓛 ξ h h' = 0 := by
  have hadd : ∀ s : F, resU 𝓛 U ξ₀ + s • resU 𝓛 U ξ = resU 𝓛 U (ξ₀ + s • ξ) := fun s =>
    LinearMap.ext fun x => LinearMap.ext fun y => by
      simp only [resU, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply, map_add,
        map_smul]
  exact (core_bilin (resU 𝓛 U ξ₀) (resU 𝓛 U ξ) (fun x y => M.skew ξ₀ x y) (fun x y => M.skew ξ x y)
    (fun s => by rw [hadd]; exact M.max _ (S.add_mem M.mem (S.smul_mem s hξ))) ⟨h, hh.1⟩ ⟨h', hh'.1⟩
    ((mem_HU_iff_ker M.skew ⟨h, hh.1⟩).mp hh) ((mem_HU_iff_ker M.skew ⟨h', hh'.1⟩).mp hh')).1

/-- `Z` exists at a point of maximal rank -/
theorem MaxFam.thetaData (M : MaxFam 𝓛 U S ξ₀) {N : ℕ} (p q : Fin N → X)
    (hp : ∀ α, p α ∈ S) (hq : ∀ α, q α ∈ S) : ∃ Z : Fin N → D →ₗ[F] D, ThetaData 𝓛 U U ξ₀ p q Z := by
  choose Z hZ hZ' using fun α => exists_Z (U := U) (M.skew ξ₀) (HU 𝓛 U ξ₀) (𝓛 (q α))
    (fun h hh l hl => M.kill (hq α) hh hl)
  exact ⟨Z, ⟨le_rfl, M.skew ξ₀, fun α h hh h' hh' => M.kill (hp α) hh hh', fun α l _ => hZ α l,
    fun α l hl a ha => hZ' α l hl a ha⟩⟩

/-- `𝖡` as a form on `ker 𝓛_ξ₀` -/
def BonKer (𝓛 : X →ₗ[F] D →ₗ[F] D →ₗ[F] F) (U : Submodule F D) (ξ₀ : X) {N : ℕ} (p : Fin N → X)
    (Z : Fin N → D →ₗ[F] D) : LinearMap.BilinForm F (LinearMap.ker (resU 𝓛 U ξ₀)) :=
  (Bform 𝓛 p Z).compl₁₂ (U.subtype ∘ₗ (LinearMap.ker (resU 𝓛 U ξ₀)).subtype)
    (U.subtype ∘ₗ (LinearMap.ker (resU 𝓛 U ξ₀)).subtype)

theorem BonKer_apply {N : ℕ} (p : Fin N → X) (Z : Fin N → D →ₗ[F] D)
    (h l : LinearMap.ker (resU 𝓛 U ξ₀)) :
    BonKer 𝓛 U ξ₀ p Z h l = ∑ α, 𝓛 (p α) (h : U) (Z α (l : U)) := by
  simp only [BonKer, LinearMap.compl₁₂_apply, Bform_apply]; rfl

/-- rank of `𝖡` on `H` -/
theorem finrank_BonKer (M : MaxFam 𝓛 U S ξ₀) {N : ℕ} (p : Fin N → X) (Z : Fin N → D →ₗ[F] D) :
    finrank F (LinearMap.range (BonKer 𝓛 U ξ₀ p Z)) + finrank F (Kbeta 𝓛 U U ξ₀ p Z) =
      finrank F (HU 𝓛 U ξ₀) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.flip (BonKer 𝓛 U ξ₀ p Z))
  rw [finrank_range_flip] at h1
  set j : LinearMap.ker (resU 𝓛 U ξ₀) →ₗ[F] D :=
    U.subtype ∘ₗ (LinearMap.ker (resU 𝓛 U ξ₀)).subtype
  have hj : Function.Injective j := U.injective_subtype.comp (Submodule.injective_subtype _)
  have hr : LinearMap.range j = HU 𝓛 U ξ₀ := by
    ext h
    constructor
    · rintro ⟨u, rfl⟩; exact (mem_HU_iff_ker M.skew _).mpr u.2
    · intro hh; exact ⟨⟨⟨h, hh.1⟩, (mem_HU_iff_ker M.skew ⟨h, hh.1⟩).mp hh⟩, rfl⟩
  have h2 : (LinearMap.ker (LinearMap.flip (BonKer 𝓛 U ξ₀ p Z))).map j = Kbeta 𝓛 U U ξ₀ p Z := by
    ext l
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu1 : j u ∈ HU 𝓛 U ξ₀ := hr ▸ ⟨u, rfl⟩
      refine ⟨hu1, fun h hh => ?_⟩
      obtain ⟨h', rfl⟩ : h ∈ LinearMap.range j := hr ▸ hh
      exact congrArg (fun f => f h') (LinearMap.mem_ker.mp hu)
    · rintro ⟨hl, hl'⟩
      obtain ⟨u, rfl⟩ : l ∈ LinearMap.range j := hr ▸ hl
      refine ⟨u, LinearMap.ext fun h => ?_, rfl⟩
      exact hl' (j h) (hr ▸ ⟨h, rfl⟩)
  have h3 := (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective j hj
    (LinearMap.ker (LinearMap.flip (BonKer 𝓛 U ξ₀ p Z)))))
  rw [h2] at h3
  have h4 := LinearMap.finrank_range_of_inj hj
  rw [hr] at h4
  omega

/-- a second form is `𝓛_p(h, Z l)` -/
theorem isSecond_iff (M : MaxFam 𝓛 U S ξ₀) {p q : X} (hp : p ∈ S) {Z : D →ₗ[F] D}
    (hZ : ∀ l ∈ HU 𝓛 U ξ₀, Z l ∈ U ∧ ∀ a ∈ U, 𝓛 ξ₀ a (Z l) = 𝓛 q a l)
    (β : LinearMap.BilinForm F (LinearMap.ker (resU 𝓛 U ξ₀))) :
    Circle.IsSecond (resU 𝓛 U) ξ₀ p q β ↔
      ∀ h l : LinearMap.ker (resU 𝓛 U ξ₀), β h l = 𝓛 p (h : U) (Z (l : U)) := by
  have hH : ∀ h : LinearMap.ker (resU 𝓛 U ξ₀), ((h : U) : D) ∈ HU 𝓛 U ξ₀ := fun h =>
    (mem_HU_iff_ker M.skew _).mpr h.2
  have key : ∀ (h l : LinearMap.ker (resU 𝓛 U ξ₀)) (w w' : U), resU 𝓛 U ξ₀ w = resU 𝓛 U p h →
      resU 𝓛 U ξ₀ w' = resU 𝓛 U q l → 𝓛 p (h : U) (Z (l : U)) = resU 𝓛 U ξ₀ w w' := by
    intro h l w w' hw hw'
    obtain ⟨z1, z2⟩ := hZ _ (hH l)
    have e1 : 𝓛 ξ₀ w (Z (l : U)) = 𝓛 p (h : U) (Z (l : U)) :=
      congrArg (fun f => f ⟨_, z1⟩) hw
    have e2 : 𝓛 ξ₀ w' w = 𝓛 q (l : U) w := congrArg (fun f => f w) hw'
    change _ = 𝓛 ξ₀ w w'
    rw [← e1, z2 w w.2, M.skew ξ₀ w w', e2, M.skew q]
  constructor
  · intro hβ h l
    -- solutions exist
    obtain ⟨z1, z2⟩ := hZ _ (hH l)
    obtain ⟨w, hw, hw'⟩ := exists_rep_abs 𝓛 U (M.skew ξ₀) (𝓛 p (h : U)) (fun a ha =>
      M.kill hp (hH h) ha)
    have a1 : resU 𝓛 U ξ₀ (-⟨w, hw⟩) = resU 𝓛 U p h := LinearMap.ext fun u => by
      change 𝓛 ξ₀ (-w) u = 𝓛 p (h : U) u
      rw [hw' u u.2, map_neg, LinearMap.neg_apply, ← M.skew]
    have a2 : resU 𝓛 U ξ₀ ⟨Z (l : U), z1⟩ = resU 𝓛 U q l := LinearMap.ext fun u => by
      change 𝓛 ξ₀ (Z (l : U)) u = 𝓛 q (l : U) u
      rw [M.skew, z2 u u.2, ← M.skew]
    rw [hβ h l _ _ a1 a2, key h l _ _ a1 a2]
  · intro hβ h l w w' hw hw'
    rw [hβ, key h l w w' hw hw']

/-- combinations of second forms have rank at most `bMax` -/
theorem rank_Bform_le (M : MaxFam 𝓛 U S ξ₀) (Dir : Set (X × X)) {N : ℕ} {p q : Fin N → X}
    {Z : Fin N → D →ₗ[F] D} (hd : ThetaData 𝓛 U U ξ₀ p q Z) (hpq : ∀ α, (p α, q α) ∈ Dir)
    (hp : ∀ α, p α ∈ S) : finrank F (LinearMap.range (BonKer 𝓛 U ξ₀ p Z)) ≤ Circle.bMax (resU 𝓛 U) ξ₀ Dir := by
  refine le_csSup ?_ ⟨BonKer 𝓛 U ξ₀ p Z, ?_, rfl⟩
  · refine ⟨finrank F (LinearMap.ker (resU 𝓛 U ξ₀) →ₗ[F] F), ?_⟩
    rintro n ⟨β, _, rfl⟩
    exact Submodule.finrank_le _
  · have e : BonKer 𝓛 U ξ₀ p Z = ∑ α, BonKer 𝓛 U ξ₀ (fun _ : Fin 1 => p α) (fun _ => Z α) := by
      refine LinearMap.ext fun h => LinearMap.ext fun l => ?_
      simp only [LinearMap.sum_apply, BonKer_apply, Finset.univ_unique, Finset.sum_singleton]
    rw [e]
    refine Submodule.sum_mem _ fun α _ => Submodule.subset_span ⟨(p α, q α), hpq α, ?_⟩
    rw [isSecond_iff M (hp α) (Z := Z α) fun l hl => ⟨hd.memZ α l hl, hd.solZ α l hl⟩]
    intro h l
    simp only [BonKer_apply, Finset.univ_unique, Finset.sum_singleton]

/-- `bMax` is attained by a combination `𝖡` with coefficients absorbed in the `p_α` -/
theorem exists_bMax (M : MaxFam 𝓛 U S ξ₀) (Dir : Set (X × X))
    (hDir : ∀ p q (c : F), (p, q) ∈ Dir → (c • p, q) ∈ Dir)
    (hS : ∀ p q, (p, q) ∈ Dir → p ∈ S ∧ q ∈ S) :
    ∃ (N : ℕ) (p q : Fin N → X) (Z : Fin N → D →ₗ[F] D), (∀ α, (p α, q α) ∈ Dir) ∧
      ThetaData 𝓛 U U ξ₀ p q Z ∧
      finrank F (LinearMap.range (BonKer 𝓛 U ξ₀ p Z)) = Circle.bMax (resU 𝓛 U) ξ₀ Dir := by
  have hne : {n | ∃ β ∈ Circle.secondSpan (resU 𝓛 U) ξ₀ Dir,
      n = finrank F (LinearMap.range β)}.Nonempty := ⟨_, 0, Submodule.zero_mem _, rfl⟩
  have hbd : BddAbove {n | ∃ β ∈ Circle.secondSpan (resU 𝓛 U) ξ₀ Dir,
      n = finrank F (LinearMap.range β)} := by
    refine ⟨finrank F (LinearMap.ker (resU 𝓛 U ξ₀) →ₗ[F] F), ?_⟩
    rintro n ⟨β, _, rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨β, hβ, hβn⟩ := Nat.sSup_mem hne hbd
  obtain ⟨N, c, g, rfl⟩ := Submodule.mem_span_set'.mp hβ
  choose pq hpq hsec using fun α => (g α).2
  obtain ⟨Z, hd⟩ := M.thetaData (fun α => c α • (pq α).1) (fun α => (pq α).2)
    (fun α => S.smul_mem _ (hS _ _ (hpq α)).1) (fun α => (hS _ _ (hpq α)).2)
  refine ⟨N, _, _, Z, fun α => hDir _ _ _ (hpq α), hd, ?_⟩
  change _ = sSup _
  have e : BonKer 𝓛 U ξ₀ (fun α => c α • (pq α).1) Z =
      ∑ α, c α • (g α : LinearMap.BilinForm F (LinearMap.ker (resU 𝓛 U ξ₀))) := by
    refine LinearMap.ext fun h => LinearMap.ext fun l => ?_
    rw [BonKer_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h1 := (isSecond_iff M (hS _ _ (hpq α)).1 (Z := Z α) (p := (pq α).1) (q := (pq α).2)
      (fun l hl => ⟨hd.memZ α l hl, hd.solZ α l hl⟩) _).mp (hsec α) h l
    rw [h1, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
  rw [hβn, e]

/-- the rank of `Θ` at a point of maximal rank -/
theorem rank_Theta_max (M : MaxFam 𝓛 U S ξ₀) {N : ℕ} {p q : Fin N → X}
    {Z : Fin N → D →ₗ[F] D} (hd : ThetaData 𝓛 U U ξ₀ p q Z) :
    finrank F (LinearMap.range (Theta 𝓛 U U ξ₀ p q)) =
      (N + 2) * finrank F (LinearMap.range (resU 𝓛 U ξ₀)) +
        finrank F (LinearMap.range (BonKer 𝓛 U ξ₀ p Z)) := by
  have h1 := hd.finrank_range
  have h2 := finrank_HU (U := U) (ξ₀ := ξ₀) M.skew
  have h3 := finrank_BonKer M p Z
  rw [← h2] at h1
  have h4 : (N + 1) * (finrank F (LinearMap.range (resU 𝓛 U ξ₀)) + finrank F (HU 𝓛 U ξ₀)) =
      (N + 1) * finrank F (LinearMap.range (resU 𝓛 U ξ₀)) + (N + 1) * finrank F (HU 𝓛 U ξ₀) := by ring
  have h5 : (N + 2) * finrank F (LinearMap.range (resU 𝓛 U ξ₀)) =
      (N + 1) * finrank F (LinearMap.range (resU 𝓛 U ξ₀)) +
        finrank F (LinearMap.range (resU 𝓛 U ξ₀)) := by ring
  omega

end QA

namespace QA

variable {F : Type*} [Field F] {X D : Type*} [AddCommGroup X] [Module F X] [AddCommGroup D] [Module F D]
  [FiniteDimensional F D] [Infinite F]
  {𝓛 : X →ₗ[F] D →ₗ[F] D →ₗ[F] F} {U : Submodule F D} {S : Submodule F X} {ξ₀ : X}

theorem ThetaData.mono {W W' : Submodule F D} {N : ℕ} {p q : Fin N → X} {Z : Fin N → D →ₗ[F] D}
    (h : ThetaData 𝓛 U W ξ₀ p q Z) (hU : U ≤ W') (hW : W' ≤ W) : ThetaData 𝓛 U W' ξ₀ p q Z :=
  ⟨hU, h.skew, h.killp, fun α l hl => h.memZ α l ⟨hW hl.1, hl.2⟩,
    fun α l hl => h.solZ α l ⟨hW hl.1, hl.2⟩⟩

theorem HU_le_KW {W : Submodule F D} (hUW : U ≤ W) : HU 𝓛 U ξ₀ ≤ KW 𝓛 U W ξ₀ :=
  fun _ h => ⟨hUW h.1, h.2⟩

/-- `Y`: `𝓛_ξ₀(Y, ·) = 𝓛_x(h, ·)` on `U` -/
theorem MaxFam.exists_Y (M : MaxFam 𝓛 U S ξ₀) {x : X} (hx : x ∈ S) {h : D} (hh : h ∈ HU 𝓛 U ξ₀) :
    ∃ y ∈ U, ∀ a ∈ U, 𝓛 ξ₀ y a = 𝓛 x h a := by
  obtain ⟨w, hw, hw'⟩ := exists_rep_abs 𝓛 U (M.skew ξ₀) (𝓛 x h) (fun a ha => M.kill hx hh ha)
  exact ⟨-w, U.neg_mem hw, fun a ha => by rw [map_neg, LinearMap.neg_apply, ← M.skew, hw' a ha]⟩

theorem MaxFam.core_Y (M : MaxFam 𝓛 U S ξ₀) {x : X} (hx : x ∈ S) {h k : D}
    (hh : h ∈ HU 𝓛 U ξ₀) (hk : k ∈ HU 𝓛 U ξ₀) {y z : D} (hy : y ∈ U) (hz : z ∈ U)
    (hy' : ∀ a ∈ U, 𝓛 ξ₀ y a = 𝓛 x h a) (hz' : ∀ a ∈ U, 𝓛 ξ₀ z a = 𝓛 x k a) : 𝓛 ξ₀ y z = 0 := by
  have hadd : ∀ s : F, resU 𝓛 U ξ₀ + s • resU 𝓛 U x = resU 𝓛 U (ξ₀ + s • x) := fun s =>
    LinearMap.ext fun a => LinearMap.ext fun b => by
      simp only [resU, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply, map_add,
        map_smul]
  exact (core_bilin (resU 𝓛 U ξ₀) (resU 𝓛 U x) (fun a b => M.skew ξ₀ a b) (fun a b => M.skew x a b)
    (fun s => by rw [hadd]; exact M.max _ (S.add_mem M.mem (S.smul_mem s hx))) ⟨h, hh.1⟩ ⟨k, hk.1⟩
    ((mem_HU_iff_ker M.skew ⟨h, hh.1⟩).mp hh) ((mem_HU_iff_ker M.skew ⟨k, hk.1⟩).mp hk)).2
    ⟨y, hy⟩ ⟨z, hz⟩ (LinearMap.ext fun a => hy' a a.2) (LinearMap.ext fun a => hz' a a.2)

/-- **symmetry of the second forms on the radical** -/
theorem MaxFam.symm_pair (M : MaxFam 𝓛 U S ξ₀) {p q : X} (hp : p ∈ S) (hq : q ∈ S) {Z : D →ₗ[F] D}
    (hZ : ∀ l ∈ HU 𝓛 U ξ₀, Z l ∈ U ∧ ∀ a ∈ U, 𝓛 ξ₀ a (Z l) = 𝓛 q a l) {h k : D}
    (hh : h ∈ HU 𝓛 U ξ₀) (hk : k ∈ HU 𝓛 U ξ₀) : 𝓛 p h (Z k) = 𝓛 p k (Z h) := by
  obtain ⟨yph, hyph, hyph'⟩ := M.exists_Y hp hh
  obtain ⟨ypk, hypk, hypk'⟩ := M.exists_Y hp hk
  obtain ⟨yqh, hyqh, hyqh'⟩ := M.exists_Y hq hh
  obtain ⟨yqk, hyqk, hyqk'⟩ := M.exists_Y hq hk
  have c := M.core_Y (S.add_mem hp hq) hh hk (U.add_mem hyph hyqh) (U.add_mem hypk hyqk)
    (fun a ha => by rw [map_add, LinearMap.add_apply, hyph' a ha, hyqh' a ha, map_add,
      LinearMap.add_apply, LinearMap.add_apply])
    (fun a ha => by rw [map_add, LinearMap.add_apply, hypk' a ha, hyqk' a ha, map_add,
      LinearMap.add_apply, LinearMap.add_apply])
  have c1 := M.core_Y hp hh hk hyph hypk hyph' hypk'
  have c2 := M.core_Y hq hh hk hyqh hyqk hyqh' hyqk'
  simp only [map_add, LinearMap.add_apply, c1, c2, zero_add, add_zero] at c
  -- `Z k ≡ yqk`
  have e : ∀ {l y : D}, l ∈ HU 𝓛 U ξ₀ → (∀ a ∈ U, 𝓛 ξ₀ y a = 𝓛 q l a) → ∀ a ∈ U,
      𝓛 ξ₀ a (Z l) = 𝓛 ξ₀ a y := fun {l y} hl hy a ha => by
    rw [(hZ l hl).2 a ha, M.skew q, ← hy a ha, ← M.skew]
  have e1 : 𝓛 p h (Z k) = 𝓛 ξ₀ yph yqk := by
    rw [← hyph' _ (hZ k hk).1, e hk hyqk' _ hyph]
  have e2 : 𝓛 p k (Z h) = 𝓛 ξ₀ ypk yqh := by
    rw [← hypk' _ (hZ h hh).1, e hh hyqh' _ hypk]
  rw [e1, e2, M.skew ξ₀ ypk yqh]
  linear_combination c

/-- symmetry of `𝖡` on the radical -/
theorem MaxFam.symm_Bform (M : MaxFam 𝓛 U S ξ₀) {W : Submodule F D} {N : ℕ} {p q : Fin N → X}
    {Z : Fin N → D →ₗ[F] D} (hd : ThetaData 𝓛 U W ξ₀ p q Z) (hp : ∀ α, p α ∈ S)
    (hq : ∀ α, q α ∈ S) {h k : D} (hh : h ∈ HU 𝓛 U ξ₀) (hk : k ∈ HU 𝓛 U ξ₀) :
    Bform 𝓛 p Z h k = Bform 𝓛 p Z k h := by
  rw [Bform_apply, Bform_apply]
  exact Finset.sum_congr rfl fun α _ => M.symm_pair (hp α) (hq α)
    (fun l hl => ⟨hd.memZ α l (HU_le_KW hd.hUW hl), hd.solZ α l (HU_le_KW hd.hUW hl)⟩) hh hk

end QA
