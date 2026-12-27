import P.Claim4.GridBridge
import P.Commuting.Core
import P.Poly.GenericRank

/-!
# Rank maximality of the base input and the adapted basis of the grid pencil

The handover of the rank bound (item (a)): the per-direction first-order vanishing `hᵀ 𝖬_y(T) h' = 0` on `ker 𝖬_x(T)`
needs `𝖬_x(T)` of maximal rank in the family `𝖬_x + s 𝖬_y` over `ℂ(T)`; it then follows from the bordered-minor lemma
(`CommutingCore.core`). Here:

* `generically_rank_max`: for a `ℂ`-linear family `c ↦ L c` of polynomial matrices, generically in `c` the rank of
  `L c` over `ℂ(T)` is the largest of all `L c'` (the generic rank is a maximum);
* `rank_pencil_le_of_complex`: if `rank (A₀ + a A₁) ≤ ρ` for all `a ∈ ℂ`, then for all `s ∈ ℂ(T)` (minors are
  polynomials in `s` with infinitely many roots);
* `Trio.gridMatL`: `x ↦ 𝖬_x(T)` as a `ℂ`-linear map, `Trio.gridMatOn_eq_gridMat`;
* **`Trio.exists_adapted_generic`**: for generic coefficients of the base input in `W_0 × W_1 × W_2` (the grid block's
  `inputsOf`) and **all** direction inputs `y j k ∈ W_{lj j}`, the pencil `secBase + δ secDir` over `ℂ(T)` has an adapted
  basis (Adapted.lean), so Lemma leadminor (`Adapted.lead_minor_adapted`) and the kernel identification
  (`Adapted.mulVec_lstar_eq_zero_iff`) apply to it.
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

local notation "Kt" => Trio.RatT

local notation "φ" => algebraMap ℂ[X] Trio.RatT

/-! ### the generic rank is a maximum -/

section genmax

variable {σ ι κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ]

/-- the polynomial matrix of a linear family -/
def famMat (L : (σ → ℂ) →ₗ[ℂ] Matrix ι κ ℂ[X]) : Matrix ι κ (MvPolynomial σ ℂ)[X] :=
  ∑ i, Polynomial.C (MvPolynomial.X i : MvPolynomial σ ℂ) • (L (Pi.single i (1 : ℂ) : σ → ℂ)).map (Polynomial.map (MvPolynomial.C : ℂ →+* MvPolynomial σ ℂ))

/-- specialization of the coefficients -/
abbrev specC (c : σ → ℂ) : (MvPolynomial σ ℂ)[X] →+* ℂ[X] := Polynomial.mapRingHom (MvPolynomial.eval c)

theorem famMat_spec (L : (σ → ℂ) →ₗ[ℂ] Matrix ι κ ℂ[X]) (c : σ → ℂ) :
    (famMat L).map (specC c) = L c := by
  have hL : L c = ∑ i, c i • L (Pi.single i (1 : ℂ) : σ → ℂ) := by
    conv_lhs => rw [show c = (∑ i, c i • (Pi.single i (1 : ℂ) : σ → ℂ) : σ → ℂ) by
      funext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; simp only [map_smul]
  rw [hL]
  have e : (MvPolynomial.eval c).comp (MvPolynomial.C : ℂ →+* MvPolynomial σ ℂ) = RingHom.id ℂ := by
    ext; simp
  refine Matrix.ext fun a b => ?_
  simp only [famMat, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [specC, coe_mapRingHom, Polynomial.map_C, MvPolynomial.eval_X, Polynomial.map_map, e,
    Polynomial.map_id, Polynomial.smul_eq_C_mul]

/-- **the generic rank is a maximum** -/
theorem generically_rank_max (L : (σ → ℂ) →ₗ[ℂ] Matrix ι κ ℂ[X]) :
    Generically fun c => ∀ c', ((L c').map φ).rank ≤ ((L c).map φ).rank := by
  classical
  set 𝔐 := famMat L
  set K' := FractionRing (MvPolynomial σ ℂ)[X]
  have hinj : Function.Injective (algebraMap (MvPolynomial σ ℂ)[X] K') := IsFractionRing.injective _ _
  have hinjT : Function.Injective φ := IsFractionRing.injective _ _
  have hdet : ∀ (c' : σ → ℂ) {k : ℕ} (r' : Fin k → ι) (c₁ : Fin k → κ),
      ((L c').submatrix r' c₁).det = specC c' (𝔐.submatrix r' c₁).det := by
    intro c' k r' c₁
    rw [← famMat_spec L c', RingHom.map_det]; rfl
  have hdetK : ∀ {k : ℕ} (r' : Fin k → ι) (c₁ : Fin k → κ),
      ((𝔐.map (algebraMap _ K')).submatrix r' c₁).det = algebraMap _ K' (𝔐.submatrix r' c₁).det := by
    intro k r' c₁; rw [RingHom.map_det]; rfl
  have hdetT : ∀ (c' : σ → ℂ) {k : ℕ} (r' : Fin k → ι) (c₁ : Fin k → κ),
      (((L c').map φ).submatrix r' c₁).det = φ ((L c').submatrix r' c₁).det := by
    intro c' k r' c₁; rw [RingHom.map_det]; rfl
  obtain ⟨r, c₀, hD⟩ := CirclePlan.Poly.exists_submatrix_det_ne_zero (𝔐.map (algebraMap _ K'))
  have hD' : (𝔐.submatrix r c₀).det ≠ 0 := by
    intro h0; apply hD; rw [hdetK, h0, map_zero]
  obtain ⟨k, hk⟩ : ∃ k, (𝔐.submatrix r c₀).det.coeff k ≠ 0 := by
    by_contra h; push_neg at h; exact hD' (Polynomial.ext fun k => by simp [h k])
  have hupper : ∀ c', ((L c').map φ).rank ≤ (𝔐.map (algebraMap _ K')).rank := by
    intro c'
    obtain ⟨r', c₁, h1⟩ := CirclePlan.Poly.exists_submatrix_det_ne_zero ((L c').map φ)
    apply CirclePlan.Poly.le_rank_of_det_submatrix_ne_zero _ r' c₁
    intro h0
    apply h1
    rw [hdetK] at h0
    have h0' : (𝔐.submatrix r' c₁).det = 0 := hinj (by rw [h0, map_zero])
    rw [hdetT, hdet, h0', map_zero, map_zero]
  refine ⟨(𝔐.submatrix r c₀).det.coeff k, hk, fun c hc c' => (hupper c').trans ?_⟩
  apply CirclePlan.Poly.le_rank_of_det_submatrix_ne_zero _ r c₀
  rw [hdetT, hdet]
  intro h0
  have h0' : specC c (𝔐.submatrix r c₀).det = 0 := hinjT (by rw [h0, map_zero])
  apply hc
  have := congrArg (fun p : ℂ[X] => p.coeff k) h0'
  simpa [specC, Polynomial.coeff_map] using this

end genmax

/-! ### from complex to rational parameters -/

theorem rank_pencil_le_of_complex {ι : Type*} [Fintype ι] [DecidableEq ι] (A₀ A₁ : Matrix ι ι Kt) (ρ : ℕ)
    (h : ∀ a : ℂ, (A₀ + algebraMap ℂ Kt a • A₁).rank ≤ ρ) (s : Kt) : (A₀ + s • A₁).rank ≤ ρ := by
  classical
  by_contra hlt
  push_neg at hlt
  obtain ⟨r, c, hD⟩ := CirclePlan.Poly.exists_submatrix_det_ne_zero (A₀ + s • A₁)
  have hev : ∀ t : Kt, (((A₀.map Polynomial.C + (X : Kt[X]) • A₁.map Polynomial.C).submatrix r c).det).eval t =
      ((A₀ + t • A₁).submatrix r c).det := by
    intro t
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b; simp; ring
  have hP : ((A₀.map Polynomial.C + (X : Kt[X]) • A₁.map Polynomial.C).submatrix r c).det ≠ 0 := by
    intro h0; apply hD; rw [← hev, h0, Polynomial.eval_zero]
  have hinf : (Set.range (algebraMap ℂ Kt)).Infinite :=
    Set.infinite_range_of_injective (algebraMap ℂ Kt).injective
  obtain ⟨t, ⟨a, rfl⟩, ht⟩ := (hinf.diff (Finset.finite_toSet
    (((A₀.map Polynomial.C + (X : Kt[X]) • A₁.map Polynomial.C).submatrix r c).det.roots.toFinset))).nonempty
  have hne := ht
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def, hev] at hne
  have := CirclePlan.Poly.le_rank_of_det_submatrix_ne_zero _ r c hne
  have := h a
  omega

/-! ### the base family -/

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

theorem coefOf_add (f g : ZMod Q → ℂ) (u : ℤ) : coefOf Q (f + g) u = coefOf Q f u + coefOf Q g u := by
  simp [coefOf, add_mul, Finset.sum_add_distrib, mul_add]

theorem coefOf_smul (a : ℂ) (f : ZMod Q → ℂ) (u : ℤ) : coefOf Q (a • f) u = a * coefOf Q f u := by
  simp only [coefOf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem coefOf_zero (u : ℤ) : coefOf Q 0 u = 0 := by simp [coefOf]

theorem arcPoly_add (f g : ZMod Q → ℂ) (a : Idx m₁ m₂ m₃) :
    T.arcPoly Q (f + g) a = T.arcPoly Q f a + T.arcPoly Q g a := by
  simp [arcPoly, coefOf_add, add_mul, Finset.sum_add_distrib]

theorem arcPoly_smul (c : ℂ) (f : ZMod Q → ℂ) (a : Idx m₁ m₂ m₃) :
    T.arcPoly Q (c • f) a = Polynomial.C c * T.arcPoly Q f a := by
  simp [arcPoly, coefOf_smul, Finset.mul_sum, mul_assoc]

theorem arcPoly_zero (a : Idx m₁ m₂ m₃) : T.arcPoly Q 0 a = 0 := by
  simp [arcPoly, coefOf_zero]

/-- **`x ↦ 𝖬_x(T)`** as a `ℂ`-linear map -/
def gridMatL : (Fin 3 → ZMod Q → ℂ) →ₗ[ℂ] Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ[X] where
  toFun x := T.gridMat Q x
  map_add' x x' := by
    rw [gridMat, gridMat, gridMat, ← contr_add_right]
    congr 1
    funext a; simp [inputVec, arcPoly_add]
  map_smul' c x := by
    rw [gridMat, gridMat, RingHom.id_apply, show c • contr (T.gridTensor Q) (T.inputVec Q x fun _ => True) =
      Polynomial.C c • contr (T.gridTensor Q) (T.inputVec Q x fun _ => True) by
        ext; simp [Polynomial.smul_eq_C_mul], ← contr_smul_right]
    congr 1
    funext a; simp [inputVec, arcPoly_smul]

theorem gridMatL_apply (x : Fin 3 → ZMod Q → ℂ) : T.gridMatL Q x = T.gridMat Q x := rfl

/-- `𝖬^{(l)}_y` is `𝖬` of the input `y` on list `l` and `0` elsewhere -/
theorem gridMatOn_eq_gridMat (l : Fin 3) (y : ZMod Q → ℂ) :
    T.gridMatOn Q l y = T.gridMat Q (fun l' => if l' = l then y else 0) := by
  rw [gridMatOn, gridMat]
  congr 1
  funext a
  simp only [inputVec, true_implies, if_true]
  split_ifs with h <;> simp [arcPoly_zero]

theorem gridMat_alt (x : Fin 3 → ZMod Q → ℂ) : (T.gridMat Q x)ᵀ = -T.gridMat Q x :=
  contr_altE_transpose _ _

theorem gridMatOn_alt (l : Fin 3) (y : ZMod Q → ℂ) : (T.gridMatOn Q l y)ᵀ = -T.gridMatOn Q l y :=
  contr_altE_transpose _ _

theorem map_alt {ι : Type*} {M : Matrix ι ι ℂ[X]} (h : Mᵀ = -M) : (M.map φ)ᵀ = -(M.map φ) := by
  rw [← Matrix.transpose_map, h]; ext; simp

end Trio

/-! ### the inputs as a linear map of their coefficients -/

/-- the coefficients of the inputs of the grid block (bases of `W_0, W_1, W_2`) -/
abbrev InVar (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) :=
  Σ l : Fin 3, Fin (finrank ℂ (Wspace Q (X0 l) R))

/-- `inputsOf` as a linear map -/
def inputsL (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) :
    (InVar Q R X0 → ℂ) →ₗ[ℂ] (Fin 3 → ZMod Q → ℂ) where
  toFun c := inputsOf Q R X0 c
  map_add' c c' := by
    funext l; simp only [inputsOf, Pi.add_apply]
    rw [show (fun i => c ⟨l, i⟩ + c' ⟨l, i⟩) = (fun i => c ⟨l, i⟩) + (fun i => c' ⟨l, i⟩) from rfl, map_add]
    rfl
  map_smul' a c := by
    funext l; simp only [inputsOf, Pi.smul_apply, RingHom.id_apply]
    rw [show (fun i => a • c ⟨l, i⟩) = a • (fun i => c ⟨l, i⟩) from rfl, map_smul]
    rfl

theorem inputsL_apply (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (c : InVar Q R X0 → ℂ) :
    inputsL Q R X0 c = inputsOf Q R X0 c := rfl

theorem inputsOf_mem (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (c : InVar Q R X0 → ℂ)
    (l : Fin 3) : inputsOf Q R X0 c l ∈ Wspace Q (X0 l) R := Subtype.mem _

/-- every input in `W_0 × W_1 × W_2` has coefficients -/
theorem exists_inputsOf (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (x : Fin 3 → ZMod Q → ℂ)
    (hx : ∀ l, x l ∈ Wspace Q (X0 l) R) : ∃ c, inputsOf Q R X0 c = x := by
  refine ⟨fun p => (Module.finBasis ℂ (Wspace Q (X0 p.1) R)).equivFun ⟨x p.1, hx p.1⟩ p.2, ?_⟩
  funext l
  simp only [inputsOf]
  rw [show (fun i => (Module.finBasis ℂ (Wspace Q (X0 l) R)).equivFun ⟨x l, hx l⟩ i) =
    (Module.finBasis ℂ (Wspace Q (X0 l) R)).equivFun ⟨x l, hx l⟩ from rfl, LinearEquiv.symm_apply_apply]

/-! ### genericity is preserved by adding variables -/

theorem Generically.comp' {σ τ : Type*} {P : (σ → ℂ) → Prop} (h : Generically P) (f : σ → τ)
    (hf : Function.Injective f) : Generically (fun c : τ → ℂ => P (c ∘ f)) := by
  obtain ⟨p, hp, hP⟩ := h
  refine ⟨MvPolynomial.rename f p, fun h0 => hp ?_, fun c hc => hP _ ?_⟩
  · exact MvPolynomial.rename_injective f hf (by rw [h0, map_zero])
  · rwa [MvPolynomial.eval_rename] at hc

/-! ### the adapted basis -/

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- **first-order vanishing from rank maximality** -/
theorem first_order_of_max {A₀ A₁ : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) Kt} (h0 : A₀ᵀ = -A₀) (h1 : A₁ᵀ = -A₁)
    (hmax : ∀ a : ℂ, (A₀ + algebraMap ℂ Kt a • A₁).rank ≤ A₀.rank) (z z' : Idx m₁ m₂ m₃ → Kt)
    (hz : A₀ *ᵥ z = 0) (hz' : A₀ *ᵥ z' = 0) : z ⬝ᵥ (A₁ *ᵥ z') = 0 := by
  classical
  obtain ⟨r, c, hD⟩ := CirclePlan.Poly.exists_submatrix_det_ne_zero A₀
  exact (CommutingCore.core A₀ A₁ h0 h1 r c hD (Fintype.card_fin _)
    (rank_pencil_le_of_complex A₀ A₁ _ hmax) z z' hz hz').1

/-- the base matrix over `ℂ(T)` -/
abbrev baseK (x : Fin 3 → ZMod Q → ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) Kt := (T.gridMat Q x).map φ

/-- the direction matrix of one input over `ℂ(T)` -/
abbrev dirK (l : Fin 3) (y : ZMod Q → ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) Kt := (T.gridMatOn Q l y).map φ

/-- **the first-order vanishing of `secDir` on `ker secBase`** from the per-direction one -/
theorem sec_first {n₀ : ℕ} (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ)
    (h : ∀ j k (z z' : Idx m₁ m₂ m₃ → Kt), T.baseK Q x *ᵥ z = 0 → T.baseK Q x *ᵥ z' = 0 →
      z ⬝ᵥ (T.dirK Q (lj j) (y j k) *ᵥ z') = 0)
    (Z Z' : Idx m₁ m₂ m₃ × Aux n₀ → Kt) (hZ : T.secBase Q n₀ x *ᵥ Z = 0) (hZ' : T.secBase Q n₀ x *ᵥ Z' = 0) :
    Z ⬝ᵥ (T.secDir Q n₀ lj y *ᵥ Z') = 0 := by
  have hZ1 : (T.baseK Q x ⊗ₖ (1 : Matrix (Aux n₀) (Aux n₀) Kt)) *ᵥ Z = 0 := hZ
  have hZ1' : (T.baseK Q x ⊗ₖ (1 : Matrix (Aux n₀) (Aux n₀) Kt)) *ᵥ Z' = 0 := hZ'
  have e1 := Claim4.kron_slice_ker (T.baseK Q x) Z hZ1
  have e2 := Claim4.kron_slice_ker (T.baseK Q x) Z' hZ1'
  have key : ∀ j k (P : Matrix (Aux n₀) (Aux n₀) Kt),
      Z ⬝ᵥ ((T.dirK Q (lj j) (y j k) ⊗ₖ P) *ᵥ Z') = 0 := by
    intro j k P
    rw [Claim4.dot_kron_mulVec]
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun e' _ => ?_
    rw [h j k _ _ (e1 e) (e2 e'), mul_zero]
  rw [secDir, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.add_mulVec, dotProduct_add]
  exact (congrArg₂ (· + ·) (key j 0 (secP j)) (key j 1 (secQ j))).trans (add_zero 0)

theorem sec_ker (n₀ : ℕ) (x : Fin 3 → ZMod Q → ℂ) (Y : Idx m₁ m₂ m₃ × Aux n₀ → Kt) :
    T.secBase Q n₀ x *ᵥ Y = 0 ↔ (T.secBase Q n₀ x)ᵀ *ᵥ Y = 0 :=
  Claim4.kron_ker_iff _ (map_alt (T.gridMat_alt Q x)) Y

/-- the coefficients of all inputs: the base input and, for each pair `j` and `k`, a direction input -/
abbrev SecVar (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (n₀ : ℕ) :=
  InVar Q R X0 ⊕ (Fin n₀ × Fin 2 × InVar Q R X0)

/-- the base input of coefficients `c` -/
def baseIn (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) {n₀ : ℕ} (c : SecVar Q R X0 n₀ → ℂ) : Fin 3 → ZMod Q → ℂ :=
  inputsOf Q R X0 (c ∘ Sum.inl)

/-- the direction inputs of coefficients `c` (pair `j` on list `lj j`) -/
def dirIn (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) {n₀ : ℕ} (lj : Fin n₀ → Fin 3) (c : SecVar Q R X0 n₀ → ℂ) :
    Fin n₀ → Fin 2 → ZMod Q → ℂ :=
  fun j k => inputsOf Q R X0 (fun i => c (Sum.inr (j, k, i))) (lj j)

/-- generically the base input has maximal rank among all inputs of `W_0 × W_1 × W_2` -/
theorem generically_base_max (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) :
    Generically fun c : InVar Q R X0 → ℂ => ∀ x : Fin 3 → ZMod Q → ℂ, (∀ l, x l ∈ Wspace Q (X0 l) R) →
      (T.baseK Q x).rank ≤ (T.baseK Q (inputsOf Q R X0 c)).rank := by
  refine (generically_rank_max ((T.gridMatL Q).comp (inputsL Q R X0))).mono fun c hc x hx => ?_
  obtain ⟨c', rfl⟩ := exists_inputsOf Q R X0 x hx
  exact hc c'

/-- **the adapted basis of the grid pencil, generically** (all directions in the `W` spaces) -/
theorem exists_adapted_generic (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (n₀ : ℕ) (lj : Fin n₀ → Fin 3) :
    Generically fun c : SecVar Q R X0 n₀ → ℂ =>
      ∀ y : Fin n₀ → Fin 2 → ZMod Q → ℂ, (∀ j k, y j k ∈ Wspace Q (X0 (lj j)) R) →
        Nonempty (Claim4.Adapted (T.secBase Q n₀ (baseIn Q R X0 c)) (T.secDir Q n₀ lj y)) := by
  refine ((T.generically_base_max Q R X0).comp' Sum.inl Sum.inl_injective).mono fun c hc y hy => ?_
  set x := baseIn Q R X0 c
  refine Claim4.exists_adapted _ _ (T.sec_ker Q n₀ x) (T.sec_first Q lj x y fun j k z z' hz hz' => ?_)
  refine first_order_of_max (map_alt (T.gridMat_alt Q x)) (map_alt (T.gridMatOn_alt Q _ _)) (fun a => ?_)
    z z' hz hz'
  set y' : Fin 3 → ZMod Q → ℂ := fun l' => if l' = lj j then y j k else 0
  have hx : ∀ l, x l ∈ Wspace Q (X0 l) R := inputsOf_mem Q R X0 _
  have hy' : ∀ l, (x + a • y') l ∈ Wspace Q (X0 l) R := by
    intro l
    refine add_mem (hx l) (Submodule.smul_mem _ _ ?_)
    simp only [y']
    split_ifs with h
    · subst h; exact hy j k
    · exact Submodule.zero_mem _
  have := hc (x + a • y') hy'
  have e : T.baseK Q (x + a • y') = T.baseK Q x + algebraMap ℂ Kt a • T.dirK Q (lj j) (y j k) := by
    rw [baseK, ← gridMatL_apply, map_add, map_smul, gridMatL_apply, gridMatL_apply, ← gridMatOn_eq_gridMat]
    ext v w
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, Polynomial.smul_eq_C_mul,
      map_mul, smul_eq_mul, dirK]
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  rw [e] at this
  exact this

end Trio

end Circle
