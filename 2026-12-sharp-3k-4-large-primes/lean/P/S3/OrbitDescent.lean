import P.S3.InKernel
import P.Poly.CyclicNorm
import P.Claim4.FourierFacts

/-!
# S3/OrbitDescent — B3.12, cyclic descent along `z = T^Q` (w2-a6.tex, Proposition `lem:w2-posfields`, "Descent")

Source: "So the generic fibre of `𝓕`, written in the variables `x`, is a subspace `𝓕_η ⊆ W ⊗ ℂ(T)` with
`𝓕_η(qT) = 𝓕_η(T)` … its entries are rational functions `φ` with `φ(qT) = φ(T)`, hence lie in `ℂ(T^Q)` … This gives
`P(z)`."

Here, over `K_T = ℂ(T, x)` (`KT`):
* `σn n`: the field map `T ↦ ζ^n T`, `x ↦ x` (`σ = σn 1`, `σ^Q = id`);
* `fixed_mem_range`: an element of `ℂ(T, x)` fixed by `σ` lies in the image of `ℂ(z, x)` under `z ↦ T^Q`
  (norm of the denominator; a fixed polynomial is a polynomial in `T^Q`, `expand_contract_of_rot_eq`);
* `exists_avg_ne`: Dedekind's independence of the characters `σ^j`, `j < Q`;
* `descent`: a `σ`-stable nonzero `K_T`-subspace of `K_T^D` contains `Y(T^Q, x)` for a nonzero polynomial vector
  `Y(z, x)`; `posPlane_ne_bot_of_stable`: if `GammaSpan k` is `σ`-stable and nonzero, `posPlane k ≠ ⊥`.

The source's pivot-minor argument is replaced by an averaging `Σ_j σ^j(β w)` (Dedekind), which gives a nonzero
`σ`-fixed vector directly; only `posPlane ≠ ⊥` is needed downstream.
-/

open MvPolynomial Circle Finset
open Circle.Trio (KT varT varX)
open CirclePlan.Poly.CyclicNorm (rot_rot rot_one coeff_rot expand_contract_of_rot_eq)

local notation "crot" => CirclePlan.Poly.CyclicNorm.rot

set_option linter.unusedSectionVars false

noncomputable section

namespace S3.Orb

variable {m₁ m₂ m₃ : ℕ} (Q : ℕ) [NeZero Q]

local notation "R" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-! ## the rotation `T ↦ ζ^n T` on polynomials -/

/-- `T ↦ ζ^n T` on `ℂ[T, x]` -/
def rotN (n : ℕ) : Rx →+* Rx :=
  ((optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm.toRingEquiv.toRingHom).comp
    ((Polynomial.compRingHom (Polynomial.C (MvPolynomial.C (zeta Q ^ n)) * Polynomial.X)).comp
      (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).toRingEquiv.toRingHom)

theorem rotN_apply (n : ℕ) (f : Rx) :
    rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n f =
      (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm (crot (MvPolynomial.C (zeta Q ^ n)) (optionEquivLeft ℂ (Idx m₁ m₂ m₃) f)) :=
  rfl

theorem rotN_comp (a b : ℕ) (f : Rx) :
    rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q a (rotN Q b f) = rotN Q (a + b) f := by
  rw [rotN_apply, rotN_apply, rotN_apply, AlgEquiv.apply_symm_apply, rot_rot, ← map_mul, ← pow_add, add_comm]

theorem rotN_zero (f : Rx) : rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q 0 f = f := by
  rw [rotN_apply, pow_zero, map_one, rot_one, AlgEquiv.symm_apply_apply]

theorem rotN_Q (f : Rx) : rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q Q f = f := by
  rw [rotN_apply, zeta_pow_self, map_one, rot_one, AlgEquiv.symm_apply_apply]

theorem rot_injective {c : R} (hc : c ≠ 0) : Function.Injective (crot c) := by
  intro p q h
  refine Polynomial.ext fun k => ?_
  have := congrArg (fun r => r.coeff k) h
  simp only [coeff_rot] at this
  exact mul_left_cancel₀ (pow_ne_zero _ hc) this

theorem rotN_injective (n : ℕ) : Function.Injective (rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n) := by
  intro f g h
  rw [rotN_apply, rotN_apply] at h
  have h1 := (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm.injective h
  have hc : (MvPolynomial.C (zeta Q ^ n) : R) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]; exact pow_ne_zero _ zeta_ne_zero'
  exact (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).injective (rot_injective hc h1)

theorem rotN_X_none (n : ℕ) :
    rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n (X none) = MvPolynomial.C (zeta Q ^ n) * X none := by
  rw [rotN_apply, AlgEquiv.symm_apply_eq, map_mul, optionEquivLeft_X_none, optionEquivLeft_C, CirclePlan.Poly.CyclicNorm.rot]
  simp

theorem rotN_X_some (n : ℕ) (a : Idx m₁ m₂ m₃) :
    rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n (X (some a)) = X (some a) := by
  rw [rotN_apply, AlgEquiv.symm_apply_eq, optionEquivLeft_X_some, CirclePlan.Poly.CyclicNorm.rot]
  simp

theorem rotN_C (n : ℕ) (z : ℂ) :
    rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n (MvPolynomial.C z) = MvPolynomial.C z := by
  rw [rotN_apply, AlgEquiv.symm_apply_eq, optionEquivLeft_C, CirclePlan.Poly.CyclicNorm.rot]
  simp

/-! ## the field maps `σ^n` on `ℂ(T, x)` -/

theorem rotN_alg_injective (n : ℕ) :
    Function.Injective ((algebraMap Rx (KT m₁ m₂ m₃)).comp (rotN Q n)) :=
  (IsFractionRing.injective Rx (KT m₁ m₂ m₃)).comp (rotN_injective Q n)

/-- `σ^n : T ↦ ζ^n T`, `x ↦ x` on `ℂ(T, x)` -/
def σn (n : ℕ) : KT m₁ m₂ m₃ →+* KT m₁ m₂ m₃ := IsFractionRing.lift (rotN_alg_injective Q n)

theorem σn_alg (n : ℕ) (f : Rx) :
    σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n (algebraMap Rx _ f) = algebraMap Rx _ (rotN Q n f) :=
  IsFractionRing.lift_algebraMap _ _

theorem σn_comp (a b : ℕ) (φ : KT m₁ m₂ m₃) : σn Q a (σn Q b φ) = σn Q (a + b) φ := by
  have : (σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q a).comp (σn Q b) = σn Q (a + b) :=
    IsFractionRing.ringHom_ext (A := Rx) fun f => by
      simp only [RingHom.comp_apply, σn_alg, rotN_comp]
  exact congrArg (fun F : KT m₁ m₂ m₃ →+* KT m₁ m₂ m₃ => F φ) this

theorem σn_zero (φ : KT m₁ m₂ m₃) : σn Q 0 φ = φ := by
  have : (σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q 0) = RingHom.id _ :=
    IsFractionRing.ringHom_ext (A := Rx) fun f => by simp only [σn_alg, rotN_zero, RingHom.id_apply]
  rw [this]; rfl

theorem σn_Q (φ : KT m₁ m₂ m₃) : σn Q Q φ = φ := by
  have : (σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q Q) = RingHom.id _ :=
    IsFractionRing.ringHom_ext (A := Rx) fun f => by simp only [σn_alg, rotN_Q, RingHom.id_apply]
  rw [this]; rfl

theorem algebraMap_C (z : ℂ) :
    algebraMap Rx (KT m₁ m₂ m₃) (MvPolynomial.C z) = algebraMap ℂ (KT m₁ m₂ m₃) z :=
  (IsScalarTower.algebraMap_apply ℂ Rx (KT m₁ m₂ m₃) z).symm

theorem σn_const (n : ℕ) (z : ℂ) :
    σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n (algebraMap ℂ _ z) = algebraMap ℂ _ z := by
  rw [← algebraMap_C, σn_alg, rotN_C]

theorem σn_varT (n : ℕ) :
    σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n varT = algebraMap ℂ _ (zeta Q ^ n) * varT := by
  show σn Q n (algebraMap Rx _ (X none)) = _
  rw [σn_alg, rotN_X_none, map_mul, algebraMap_C]; rfl

theorem σn_varX (n : ℕ) (a : Idx m₁ m₂ m₃) :
    σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n (varX a) = varX a := by
  show σn Q n (algebraMap Rx _ (X (some a))) = _
  rw [σn_alg, rotN_X_some]; rfl

/-! ## Dedekind: some average is nonzero -/

theorem σn_injective_index : Function.Injective fun j : Fin Q =>
    ((σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j : KT m₁ m₂ m₃ →+* KT m₁ m₂ m₃) : KT m₁ m₂ m₃ →* KT m₁ m₂ m₃) := by
  intro i j h
  have h1 : σn Q i varT = σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j varT :=
    congrArg (fun F : KT m₁ m₂ m₃ →* KT m₁ m₂ m₃ => F varT) h
  rw [σn_varT, σn_varT] at h1
  have h2 := mul_right_cancel₀ IK.varT_ne_zero h1
  have h3 := (algebraMap ℂ (KT m₁ m₂ m₃)).injective h2
  exact Fin.ext (zeta_isPrimitiveRoot.pow_inj i.2 j.2 h3)

theorem exists_avg_ne {w0 : KT m₁ m₂ m₃} (hw : w0 ≠ 0) :
    ∃ β : KT m₁ m₂ m₃, ∑ j ∈ range Q, σn Q j (β * w0) ≠ 0 := by
  by_contra h
  push_neg at h
  have LI := (linearIndependent_monoidHom (KT m₁ m₂ m₃) (KT m₁ m₂ m₃)).comp _ (σn_injective_index Q)
  have hz := Fintype.linearIndependent_iff.1 LI (fun j => σn Q j w0) (by
    funext β
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.coe_coe,
      Pi.zero_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j => σn Q j w0 * σn Q j β) Q]
    rw [← h β]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_comm])
  have := hz ⟨0, Nat.pos_of_ne_zero (NeZero.ne Q)⟩
  simp only [σn_zero] at this
  exact hw this

/-! ## the fixed field of `σ` -/

theorem fixedPoly {f : Rx} (hf : rotN Q 1 f = f) : ∃ g : Rx, substTQ Q g = f := by
  set F := optionEquivLeft ℂ (Idx m₁ m₂ m₃) f
  have hF : crot (MvPolynomial.C (zeta Q)) F = F := by
    have := congrArg (optionEquivLeft ℂ (Idx m₁ m₂ m₃)) hf
    rwa [rotN_apply, AlgEquiv.apply_symm_apply, pow_one] at this
  have hprim : IsPrimitiveRoot (MvPolynomial.C (zeta Q) : R) Q :=
    zeta_isPrimitiveRoot.map_of_injective (MvPolynomial.C_injective _ _)
  have he := expand_contract_of_rot_eq hprim (Nat.pos_of_ne_zero (NeZero.ne Q)) hF
  refine ⟨(optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm (Polynomial.contract Q F), ?_⟩
  rw [IK.substTQ_eq, AlgEquiv.apply_symm_apply, he, AlgEquiv.symm_apply_apply]

theorem prod_shift {M : Type*} [CommMonoid M] (n : ℕ) (g : ℕ → M) (h : g n = g 0) :
    ∏ j ∈ range n, g (j + 1) = ∏ j ∈ range n, g j := by
  rcases n with _ | n
  · simp
  · rw [prod_range_succ, prod_range_succ', h]

theorem sum_shift {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) (h : g n = g 0) :
    ∑ j ∈ range n, g (j + 1) = ∑ j ∈ range n, g j := by
  rcases n with _ | n
  · simp
  · rw [sum_range_succ, sum_range_succ', h]

theorem rotN_prod_range (d : Rx) :
    rotN Q 1 (∏ j ∈ range Q, rotN Q j d) = ∏ j ∈ range Q, rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j d := by
  rw [map_prod]
  simp only [rotN_comp]
  rw [← prod_shift Q (fun j => rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j d) (by simp only [rotN_Q, rotN_zero])]
  exact prod_congr rfl fun j _ => by rw [add_comm]

/-- **the fixed field**: `σ φ = φ` implies `φ = ψ(T^Q, x)` for some `ψ ∈ ℂ(z, x)` -/
theorem fixed_mem_range {φ : KT m₁ m₂ m₃} (hφ : σn Q 1 φ = φ) : ∃ ψ : Kzx m₁ m₂ m₃, IK.psiQ Q ψ = φ := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := Rx) φ
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hdn : ∀ j, rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j d ≠ 0 := fun j h =>
    hd0 (rotN_injective Q j (by rw [h, map_zero]))
  set Nd := ∏ j ∈ range Q, rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j d
  obtain ⟨k, hk⟩ : ∃ k, Q = k + 1 := ⟨Q - 1, by have := NeZero.ne Q; omega⟩
  set d'' := ∏ j ∈ range k, rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q (j + 1) d
  have hNd : Nd = d'' * d := by
    simp only [Nd, d'', hk, prod_range_succ', rotN_zero]
  have hNd0 : Nd ≠ 0 := prod_ne_zero_iff.2 fun j _ => hdn j
  have halg : ∀ p : Rx, p ≠ 0 → algebraMap Rx (KT m₁ m₂ m₃) p ≠ 0 := fun p hp h =>
    hp ((IsFractionRing.injective Rx (KT m₁ m₂ m₃)) (by rw [h, map_zero]))
  -- `φ · N(d) = n d''`
  have hmul : algebraMap Rx (KT m₁ m₂ m₃) n / algebraMap Rx _ d * algebraMap Rx _ Nd =
      algebraMap Rx _ (n * d'') := by
    rw [hNd, map_mul, map_mul]
    field_simp [halg d hd0]
  -- `n d''` is fixed
  have hfix : rotN Q 1 (n * d'') = n * d'' := by
    have h1 := congrArg (σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q 1) hmul
    rw [map_mul, hφ, σn_alg, σn_alg, rotN_prod_range, hmul] at h1
    exact (IsFractionRing.injective Rx (KT m₁ m₂ m₃) h1).symm
  have hfixN : rotN Q 1 Nd = Nd := rotN_prod_range Q d
  obtain ⟨g₁, hg₁⟩ := fixedPoly Q hfix
  obtain ⟨g₂, hg₂⟩ := fixedPoly Q hfixN
  refine ⟨algebraMap Rx _ g₁ / algebraMap Rx _ g₂, ?_⟩
  rw [map_div₀, IK.psiQ_algebraMap, IK.psiQ_algebraMap, hg₁, hg₂, ← hmul]
  field_simp [halg d hd0, halg _ hNd0]

/-! ## descent of a `σ`-stable subspace -/

theorem substTQ_zero : substTQ Q (0 : Rx) = 0 := map_zero (aeval _)

/-- **cyclic descent**: a nonzero `σ`-stable subspace of `ℂ(T,x)^D` contains `Y(T^Q, x)` for a nonzero polynomial
vector `Y(z, x)` -/
theorem descent (W : Submodule (KT m₁ m₂ m₃) (Idx m₁ m₂ m₃ → KT m₁ m₂ m₃))
    (hW : ∀ w ∈ W, (fun a => σn Q 1 (w a)) ∈ W) (hne : W ≠ ⊥) :
    ∃ Y : Idx m₁ m₂ m₃ → Rx, Y ≠ 0 ∧ (fun a => algebraMap Rx (KT m₁ m₂ m₃) (substTQ Q (Y a))) ∈ W := by
  classical
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hw0
  obtain ⟨β, hβ⟩ := exists_avg_ne Q ha₀
  have hpow : ∀ j, ∀ w ∈ W, (fun a => σn Q j (w a)) ∈ W := by
    intro j
    induction j with
    | zero => intro w hw; simpa only [σn_zero] using hw
    | succ j ih =>
      intro w hw
      have := hW _ (ih w hw)
      simpa only [σn_comp, add_comm 1 j] using this
  set v : Idx m₁ m₂ m₃ → KT m₁ m₂ m₃ := fun a => ∑ j ∈ range Q, σn Q j (β * w a)
  have hvW : v ∈ W := by
    have : v = ∑ j ∈ range Q, (fun a => σn Q j ((β • w) a)) := by
      funext a; simp [v, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => hpow j _ (W.smul_mem β hwW)
  have hvfix : ∀ a, σn Q 1 (v a) = v a := by
    intro a
    simp only [v, map_sum, σn_comp]
    rw [← sum_shift Q (fun j => σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j (β * w a))
      (by simp only [σn_Q, σn_zero])]
    exact sum_congr rfl fun j _ => by rw [add_comm]
  have hv0 : v a₀ ≠ 0 := hβ
  choose ψ hψ using fun a => fixed_mem_range Q (hvfix a)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors Rx) ψ
  choose Y hY using hb
  have hb0 : (b : Rx) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hpb : IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) (b : Rx)) ≠ 0 := by
    rw [IK.psiQ_algebraMap]
    intro h
    apply hb0
    apply IK.substTQ_injective Q
    rw [substTQ_zero]
    exact (IsFractionRing.injective Rx (KT m₁ m₂ m₃)) (h.trans (map_zero _).symm)
  have hYv : ∀ a, algebraMap Rx (KT m₁ m₂ m₃) (substTQ Q (Y a)) =
      IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) (b : Rx)) * v a := by
    intro a
    rw [← IK.psiQ_algebraMap, hY a, Algebra.smul_def, map_mul, hψ]
  refine ⟨Y, fun h => ?_, ?_⟩
  · have := hYv a₀
    rw [h, Pi.zero_apply, substTQ_zero, map_zero] at this
    exact hv0 ((mul_eq_zero.1 this.symm).resolve_left hpb)
  · have : (fun a => algebraMap Rx (KT m₁ m₂ m₃) (substTQ Q (Y a))) =
        IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) (b : Rx)) • v := by
      funext a; rw [hYv a]; rfl
    rw [this]
    exact W.smul_mem _ hvW

/-- **`posPlane ≠ ⊥`** for a `σ`-stable nonzero twisted span -/
theorem posPlane_ne_bot_of_stable (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (closed : Fin 3 → Bool)
    (L dF k : ℕ) (hW : ∀ w ∈ T.GammaSpan Rsp Q closed L dF k, (fun a => σn Q 1 (w a)) ∈ T.GammaSpan Rsp Q closed L dF k)
    (hne : T.GammaSpan Rsp Q closed L dF k ≠ ⊥) : T.posPlane Rsp Q closed L dF k ≠ ⊥ := by
  obtain ⟨Y, hY0, hY⟩ := descent Q _ hW hne
  intro hbot
  have hmem : (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) ∈ T.posPlane Rsp Q closed L dF k :=
    Submodule.subset_span ⟨Y, rfl, hY⟩
  rw [hbot, Submodule.mem_bot] at hmem
  apply hY0
  funext a
  have := congrFun hmem a
  simp only [Pi.zero_apply] at this
  exact (IsFractionRing.injective Rx (Kzx m₁ m₂ m₃)) (this.trans (map_zero _).symm)

end S3.Orb
