import P.Claim4.SixFinal
import P.Claim4.GLeBProof
import P.Grid.GridDeriv

/-!
# Constant rank at the run roots, part 1: reductions

The hypothesis `hcr` of the extra order of (O2) (`rank_{ℂ(T)} secBase ≤ rank N₁(ζ^s)`) reduces here to the source's
statement about the matrix of the simultaneous test at the data of the inputs:

* `rank_kron_one`: `rank (A ⊗ I_κ) = |κ| · rank A`;
* `rank_G1_root`: at a run root, `N₁`'s scalar part `𝖬¹_x(ξ)` has the rank of `B(v(s), p(s)) = ι_{V} S + ι_P J`
  (`Grid.gridMat_deriv_root`: `ξ 𝖬_x'(ξ) = Q Δ B Δ`, and `𝖬¹(ξ) = 𝖬'(ξ)`);
* `rank_gridMat_le_gen`: `rank_{ℂ(T)} 𝖬_x(T) ≤` the generic rank of `ι_x τ_z` (`𝒯(T) = Δ τ_{T^Q} Δ` up to `T^{Q Kmax}`;
  a specialization of the generic matrix of GLeBProof.lean);
* `hcr_of_btest`: hence `hcr` follows from `rank_gen ι_x τ_z ≤ rank B(v(s), p(s))`.
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

local notation "Kt" => Trio.RatT

local notation "φ" => algebraMap ℂ[X] Trio.RatT

variable {m₁ m₂ m₃ : ℕ}

/-! ### rank of `A ⊗ I` -/

theorem rank_kron_one {F : Type*} [Field F] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι F) : (A ⊗ₖ (1 : Matrix κ κ F)).rank = Fintype.card κ * A.rank := by
  have hk : ∀ Z : ι × κ → F, (A ⊗ₖ (1 : Matrix κ κ F)) *ᵥ Z = 0 ↔ ∀ e, A *ᵥ (fun j => Z (j, e)) = 0 := by
    intro Z
    constructor
    · intro h e; exact Claim4.kron_slice_ker A Z h e
    · intro h; funext ⟨i, e⟩
      rw [Claim4.kron_one_mulVec, h e]; rfl
  let f : LinearMap.ker (A ⊗ₖ (1 : Matrix κ κ F)).mulVecLin ≃ₗ[F] (κ → LinearMap.ker A.mulVecLin) :=
    { toFun := fun Z e => ⟨fun j => Z.1 (j, e), by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact (hk Z.1).1 Z.2 e⟩
      map_add' := fun Z Z' => rfl
      map_smul' := fun t Z => rfl
      invFun := fun g => ⟨fun p => (g p.2).1 p.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        refine (hk _).2 fun e => ?_
        have := (g e).2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
        exact this⟩
      left_inv := fun Z => rfl
      right_inv := fun g => rfl }
  have e := LinearEquiv.finrank_eq f
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at e
  have h1 := LinearMap.finrank_range_add_finrank_ker (A ⊗ₖ (1 : Matrix κ κ F)).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at h1
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at h2
  rw [e] at h1
  have : Fintype.card ι * Fintype.card κ = Fintype.card κ * (A.rank + finrank F (LinearMap.ker A.mulVecLin)) := by
    rw [h2]; ring
  nlinarith

/-! ### the scalar part at a run root -/

theorem eval_divX_eq_deriv {ξ : ℂ} {p : ℂ[X]} (h : p.eval ξ = 0) : (divX ξ p).eval ξ = (derivative p).eval ξ := by
  conv_rhs => rw [← mul_divX h]
  simp [derivative_mul]

theorem rank_G1_root (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c : Fin 3 → ZMod Q → ℂ) (s : ZMod Q)
    (hc : ∀ l u, u ∉ digits MM Q l → c l u = 0) (hcs : ∀ l, transformOf Q (c l) s = 0) :
    ((MM.T.G1 Q (Grid.ell Q s) c).map (eval (Grid.ell Q s))).rank =
      (Grid.Btest MM.T (Grid.Vz MM.T Q c (Grid.ell Q s)) (Grid.Pz MM.T Q c (Grid.ell Q s))).rank := by
  have hξ : (Grid.ell Q s) ^ Q = 1 := by
    rw [Grid.ell, ← pow_mul, mul_comm, pow_mul, (Grid.zeta_prim Q).pow_eq_one, one_pow]
  have hV : Grid.Vz MM.T Q c (Grid.ell Q s) ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
    simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
    intro l
    rw [Grid.listSum_Vz Q MM c hc l s]
    exact hcs l
  set ξ := Grid.ell Q s
  have hξ0 : ξ ≠ 0 := Grid.ell_ne_zero Q s
  set Dg : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := Matrix.diagonal fun v => ξ ^ Grid.liftStart MM.T Q v
  have hDg : IsUnit Dg.det := by
    rw [Matrix.det_diagonal]; exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ hξ0)
  have hQξ : (Q : ℂ) / ξ ≠ 0 := div_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne Q)) hξ0
  have e : (MM.T.G1 Q ξ c).map (eval ξ) = ((Q : ℂ) / ξ) • (Dg * Grid.Btest MM.T (Grid.Vz MM.T Q c ξ)
      (Grid.Pz MM.T Q c ξ) * Dg) := by
    ext v w
    have h0 : eval ξ (Grid.gridMat MM.T Q c v w) = 0 := gridMat_eval_run MM Q c s hc hcs v w
    have hd := Grid.gridMat_deriv_root MM.T Q MM.liftAvoid c hξ0 hξ hV v w
    rw [Matrix.map_apply, Trio.G1, Matrix.map_apply, eval_divX_eq_deriv h0]
    simp only [Matrix.smul_apply, smul_eq_mul, Dg,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Grid.Btest]
    field_simp
    rw [mul_comm, hd]; ring
  rw [e, Claim4.rank_smul_of_isUnit (isUnit_iff_ne_zero.2 hQξ), Matrix.rank_mul_eq_left_of_isUnit_det _ _ hDg,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hDg]

/-! ### specialization of the generic `ι_x τ_z` -/

namespace Trio

variable (T : Trio m₁ m₂ m₃)

section perms
variable (i : Fin m₁) (j : Fin m₂) (k : Fin m₃)
theorem Ks0 : Grid.Ks T (Sum.inl i) (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr k)) = T.K i j k := rfl
theorem Ks1 : Grid.Ks T (Sum.inl i) (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inl j)) = T.K i j k := by
  rw [Ks_swap23]; rfl
theorem Ks2 : Grid.Ks T (Sum.inr (Sum.inl j)) (Sum.inl i) (Sum.inr (Sum.inr k)) = T.K i j k := by
  rw [Ks_swap12]; rfl
theorem Ks3 : Grid.Ks T (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr k)) (Sum.inl i) = T.K i j k := by
  rw [Ks_swap23, Ks_swap12]; rfl
theorem Ks4 : Grid.Ks T (Sum.inr (Sum.inr k)) (Sum.inl i) (Sum.inr (Sum.inl j)) = T.K i j k := by
  rw [Ks_swap12, Ks_swap23]; rfl
theorem Ks5 : Grid.Ks T (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inl j)) (Sum.inl i) = T.K i j k := by
  rw [Ks_swap12, Ks_swap23, Ks_swap12]; rfl
end perms

theorem tauZ_eq_J {F : Type*} [Field F] (z : F) (u v w : Idx m₁ m₂ m₃) :
    T.tauZ z u v w = Jform u v w * z ^ (-(Grid.Ks T u v w)) := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [tauZ, Jform, altExtend, Ks0, Ks1, Ks2, Ks3, Ks4, Ks5]

variable (Q : ℕ) [NeZero Q]

/-- **`𝖬_x(T) = Δ (ι_{x̃} τ_{T^Q}) Δ`** over `ℂ(T)` (at `GridOK` orders) -/
theorem gridMat_map_eq (ok : T.GridOK Q) (x : Fin 3 → ZMod Q → ℂ) :
    (T.gridMat Q x).map φ =
      Matrix.diagonal (fun v => (φ X) ^ T.shiftOf Q v) *
        contract (T.tauZ ((φ X) ^ Q)) (fun u => (φ X) ^ T.shiftOf Q u * φ (T.inputVec Q x (fun _ => True) u)) *
      Matrix.diagonal (fun v => (φ X) ^ T.shiftOf Q v) := by
  have ht : (φ X : Kt) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)).2 Polynomial.X_ne_zero
  ext v w
  simp only [Matrix.map_apply, gridMat, contr, Matrix.diagonal_mul, Matrix.mul_diagonal, contract, map_sum,
    map_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [T.gridTensor_eq Q u v w, tauZ_eq_J]
  by_cases hJ : (Jform u v w : ℂ) = 0
  · have hJ' : (Jform u v w : Kt) = 0 := by
      rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
        simp_all [Jform, altExtend]
    rw [hJ, hJ']; simp
  have hnn := T.tenExp_nonneg Q ok u v w hJ
  have hJK : (Jform u v w : Kt) = algebraMap ℂ Kt (Jform u v w : ℂ) := by
    rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
      simp [Jform, altExtend]
  rw [map_mul, map_pow, hJK, show φ (Polynomial.C (Jform u v w : ℂ)) = algebraMap ℂ Kt (Jform u v w : ℂ) by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]]
  rw [← zpow_natCast, Int.toNat_of_nonneg hnn, tenExp]
  rw [show ((φ X) ^ Q) ^ (-(Grid.Ks T u v w)) = (φ X) ^ (-((Q : ℤ) * Grid.Ks T u v w)) by
    rw [← zpow_natCast, ← _root_.zpow_mul]; ring_nf]
  rw [zpow_sub₀ ht, zpow_add₀ ht, zpow_add₀ ht, _root_.zpow_neg]
  field_simp

/-- the generic rank of `ι_x τ_z` (over `ℂ(z, x)`) bounds the rank at every point of a field `F` -/
theorem rank_tauZ_le_gen {F : Type*} [Field F] [Algebra ℂ F] {z₀ : F} (hz₀ : z₀ ≠ 0) (x₀ : Idx m₁ m₂ m₃ → F) :
    (contract (T.tauZ z₀) x₀).rank ≤ (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).rank := by
  set R₀ := MvPolynomial (Option (Idx m₁ m₂ m₃)) ℂ
  set Mg : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R₀ :=
    contr (T.tauPow (MvPolynomial.X none)) (fun v => MvPolynomial.X (some v))
  set ψ : R₀ →+* F := MvPolynomial.eval₂Hom (algebraMap ℂ F) (fun o => Option.elim o z₀ x₀)
  have hX : ∀ o, ψ (MvPolynomial.X o) = Option.elim o z₀ x₀ := fun o => MvPolynomial.eval₂Hom_X' _ _ _
  have h1 : Mg.map ψ = z₀ ^ T.Kmax • contract (T.tauZ z₀) x₀ := by
    rw [contr_map, ← contract_tauPow T hz₀]
    simp only [map_tauPow, hX]
    rfl
  have h2 : Mg.map (algebraMap R₀ (FractionRing R₀)) =
      (zGen : K1 m₁ m₂ m₃) ^ T.Kmax • contract (T.tauZ zGen) xGen := by
    rw [contr_map, ← contract_tauPow T zGen_ne_zero]
    simp only [map_tauPow]
    rfl
  have := Claim4.rank_map_le_rank_fraction ψ Mg
  rw [h1, h2, Claim4.rank_smul_of_isUnit ((isUnit_iff_ne_zero.2 hz₀).pow _),
    Claim4.rank_smul_of_isUnit ((isUnit_iff_ne_zero.2 zGen_ne_zero).pow _)] at this
  exact this

/-- **`rank_{ℂ(T)} 𝖬_x ≤` the generic rank of `ι_x τ_z`** -/
theorem rank_gridMat_le_gen (ok : T.GridOK Q) (x : Fin 3 → ZMod Q → ℂ) :
    ((T.gridMat Q x).map φ).rank ≤ (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).rank := by
  have ht : (φ X : Kt) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)).2 Polynomial.X_ne_zero
  have hD : IsUnit (Matrix.diagonal (fun v => (φ X) ^ T.shiftOf Q v)).det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ ht)
  rw [T.gridMat_map_eq Q ok x, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hD,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hD]
  exact T.rank_tauZ_le_gen (pow_ne_zero _ ht) _

end Trio

end Circle
