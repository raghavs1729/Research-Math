import P.Claim4.KronFirst
import P.Claim4.SecRoots
import P.Grid.GridMatrix

/-!
# The bridge between the grid block's `gridL` and the section spaces' pencil

The grid block (`Grid/GridMatrix.lean`) defines the grid matrix `𝓛(T, δ)` as
`Circle.Grid.gridL T Q c y` over `ℂ[δ][T]` (outer variable `T`), from digit coefficients
`c l u = coefL Q u (x l)`; this block (Sections.lean) defines the pencil `secBase + δ secDir` over `ℂ(T)` from
the inputs themselves (arc polynomials with `coefOf`). Here:

* `coefL_intCast`: `coefL Q d f = coefOf Q f d` (the two Fourier inversions agree);
* `gridMat_eq_contr` / `gridMat_eq` / `gridMatOn_eq`: at orders with `GridOK`, the grid block's `𝖬_y(T)` is this
  block's `Trio.gridMat` (resp. `Trio.gridMatOn`) for the corresponding coefficients;
* `psiT`: the ring map `ℂ[δ][T] → ℂ(T)[δ]` (exchange the variables, embed `ℂ[T] ⊆ ℂ(T)`), and
  **`gridL_map_psi`**: `psiT (gridL T Q c y) = secBase.map C + δ • secDir.map C` (entrywise), for
  `c = coefs x`, `y = dirCoefs lj y'`;
* `coeffT n`: the `δ^n`-coefficient `ℂ[δ][T] → ℂ[T]` (a `ℂ`-linear map); `coeff_psi`: the `δ^n`-coefficient of
  `psiT p` is the image of `coeffT n p`; `coeffT_mul_dvd`: divisibility by `(T − ξ)^e` passes to `coeffT n`.
-/

open Matrix Polynomial Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-! ### the two Fourier inversions -/

theorem coefL_intCast (Q : ℕ) [NeZero Q] (f : ZMod Q → ℂ) (d : ℤ) :
    Grid.coefL Q (d : ZMod Q) f = coefOf Q f d := by
  simp only [Grid.coefL, LinearMap.coe_mk, AddHom.coe_mk, coefOf, one_div]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  have h := Grid.zeta_pow_val_intCast Q s (-d)
  rw [Int.cast_neg] at h
  rw [h, Grid.ell, ← zpow_natCast, ← _root_.zpow_mul]
  congr 1
  ring

/-- the digit coefficients of the inputs on the lists selected by `onL` -/
def coefsOn (Q : ℕ) [NeZero Q] (x : Fin 3 → ZMod Q → ℂ) (onL : Fin 3 → Prop) [DecidablePred onL] :
    Fin 3 → ZMod Q → ℂ :=
  fun l u => if onL l then Grid.coefL Q u (x l) else 0

/-- the digit coefficients of a base input -/
def coefs (Q : ℕ) [NeZero Q] (x : Fin 3 → ZMod Q → ℂ) : Fin 3 → ZMod Q → ℂ := fun l u => Grid.coefL Q u (x l)

/-- the digit coefficients of the direction inputs (pair `j` on list `lj j`) -/
def dirCoefs (Q : ℕ) [NeZero Q] {n₀ : ℕ} (lj : Fin n₀ → Fin 3) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) :
    Fin n₀ → Fin 2 → Fin 3 → ZMod Q → ℂ :=
  fun j k => coefsOn Q (fun _ => y j k) (· = lj j)

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- `Trio.digs` is the grid block's `repsOf` -/
theorem digs_eq_repsOf (a : Idx m₁ m₂ m₃) : T.digs Q a = Grid.repsOf T Q a := by
  rcases a with i | j | k <;> rfl

/-- the exponent of the tensor in symmetric form -/
def tenExp (u v w : Idx m₁ m₂ m₃) : ℤ :=
  T.shiftOf Q u + T.shiftOf Q v + T.shiftOf Q w - Q * Grid.Ks T u v w

theorem Ks_swap12 (u v w : Idx m₁ m₂ m₃) : Grid.Ks T u v w = Grid.Ks T v u w := by
  simp only [Grid.Ks, add_comm (T.startOf u) (T.startOf v)]

theorem Ks_swap23 (u v w : Idx m₁ m₂ m₃) : Grid.Ks T u v w = Grid.Ks T u w v := by
  simp only [Grid.Ks, add_assoc, add_comm (T.startOf v) (T.startOf w)]

theorem tenExp_swap12 (u v w : Idx m₁ m₂ m₃) : T.tenExp Q u v w = T.tenExp Q v u w := by
  simp only [tenExp, Ks_swap12 T u v w]; ring

theorem tenExp_swap23 (u v w : Idx m₁ m₂ m₃) : T.tenExp Q u v w = T.tenExp Q u w v := by
  simp only [tenExp, Ks_swap23 T u v w]; ring

theorem tenExp_sorted (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    T.tenExp Q (Sum.inl i) (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr k)) =
      T.shiftOf Q (Sum.inl i) + T.shiftOf Q (Sum.inr (Sum.inl j)) + T.shiftOf Q (Sum.inr (Sum.inr k)) -
        Q * T.K i j k := rfl

theorem gridEx_eq (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    T.gridEx Q i j k = (T.tenExp Q (Sum.inl i) (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr k))).toNat := rfl

section perms
variable (i : Fin m₁) (j : Fin m₂) (k : Fin m₃)
theorem tp1 : T.tenExp Q (Sum.inl i) (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inl j)) =
    T.tenExp Q (Sum.inl i) (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr k)) := (tenExp_swap23 T Q _ _ _).symm
theorem tp2 : T.tenExp Q (Sum.inr (Sum.inl j)) (Sum.inl i) (Sum.inr (Sum.inr k)) =
    T.tenExp Q (Sum.inl i) (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr k)) := (tenExp_swap12 T Q _ _ _).symm
theorem tp3 : T.tenExp Q (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr k)) (Sum.inl i) =
    T.tenExp Q (Sum.inl i) (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr k)) := by
  rw [tenExp_swap23, tenExp_swap12]
theorem tp4 : T.tenExp Q (Sum.inr (Sum.inr k)) (Sum.inl i) (Sum.inr (Sum.inl j)) =
    T.tenExp Q (Sum.inl i) (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr k)) := by
  rw [tenExp_swap12, tenExp_swap23]
theorem tp5 : T.tenExp Q (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inl j)) (Sum.inl i) =
    T.tenExp Q (Sum.inl i) (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr k)) := by
  rw [tenExp_swap12, tenExp_swap23, tenExp_swap12]
end perms

/-- **the entries of `𝒯(T)`**: `J(u,v,w) T^{tenExp}` -/
theorem gridTensor_eq (u v w : Idx m₁ m₂ m₃) :
    T.gridTensor Q u v w = Polynomial.C (Jform u v w : ℂ) * X ^ (T.tenExp Q u v w).toNat := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [gridTensor, altE, Jform, altExtend, gridEx_eq, tp1, tp2, tp3, tp4, tp5]

theorem tenExp_nonneg (ok : T.GridOK Q) (u v w : Idx m₁ m₂ m₃) (h : (Jform u v w : ℂ) ≠ 0) :
    0 ≤ T.tenExp Q u v w := by
  have hs : ∀ (i : Fin m₁) (j : Fin m₂) (k : Fin m₃),
      0 ≤ T.tenExp Q (Sum.inl i) (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr k)) := by
    intro i j k
    rw [tenExp_sorted]
    have := ok.hK i j k; omega
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [Jform, altExtend] at h <;> (try simp only [tp1, tp2, tp3, tp4, tp5]) <;> exact hs _ _ _

theorem liftStart_eq (ok : T.GridOK Q) (a : Idx m₁ m₂ m₃) : Grid.liftStart T Q a = T.shiftOf Q a := by
  unfold Grid.liftStart
  rw [← ok.hb a, Int.ceil_intCast]

/-- **the grid block's `𝖬_y(T)` is this block's contraction of `𝒯(T)`** (at `GridOK` orders) -/
theorem gridMat_eq_contr (ok : T.GridOK Q) (x : Fin 3 → ZMod Q → ℂ) (onL : Fin 3 → Prop)
    [DecidablePred onL] :
    Grid.gridMat T Q (coefsOn Q x onL) = contr (T.gridTensor Q) (T.inputVec Q x onL) := by
  ext v w : 1
  simp only [Grid.gridMat, contr, inputVec, arcPoly]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [T.gridTensor_eq Q u v w]
  by_cases hJ : (Jform u v w : ℂ) = 0
  · rw [hJ, Polynomial.C_0, zero_mul, mul_zero]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [zero_mul, Polynomial.C_0, zero_mul]
  have hnn := T.tenExp_nonneg Q ok u v w hJ
  rw [← digs_eq_repsOf]
  split_ifs with hl
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 := T.shift_le_of_mem_digs Q hd
    simp only [coefsOn, if_pos hl, coefL_intCast, Polynomial.C_mul]
    rw [show (Grid.gridExp T Q u v w d).toNat = (d - T.shiftOf Q u).toNat + (T.tenExp Q u v w).toNat by
      have h2 := hnn; unfold tenExp at h2
      rw [Grid.gridExp, liftStart_eq T Q ok, liftStart_eq T Q ok, tenExp]; omega, pow_add]
    ring
  · rw [zero_mul]
    refine Finset.sum_eq_zero fun d _ => ?_
    simp [coefsOn, if_neg hl]

theorem gridMat_eq (ok : T.GridOK Q) (x : Fin 3 → ZMod Q → ℂ) :
    Grid.gridMat T Q (fun l u => Grid.coefL Q u (x l)) = T.gridMat Q x := by
  rw [show (fun l u => Grid.coefL Q u (x l)) = coefsOn Q x (fun _ => True) from by
    funext l u; simp [coefsOn]]
  exact T.gridMat_eq_contr Q ok x _

theorem gridMatOn_eq (ok : T.GridOK Q) (l : Fin 3) (y : ZMod Q → ℂ) :
    Grid.gridMat T Q (coefsOn Q (fun _ => y) (· = l)) = T.gridMatOn Q l y :=
  T.gridMat_eq_contr Q ok _ _

end Trio

/-! ### the auxiliary operators -/

theorem secP_eq_pairP {n₀ : ℕ} (j : Fin n₀) :
    (secP j : Matrix (Aux n₀) (Aux n₀) ℂ) = Grid.pairP j := by
  ext ε ε'
  simp only [secP, Grid.pairP, Grid.flipOp]
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h1, h⟩
    refine ⟨h0, funext fun i => ?_⟩
    by_cases hi : i = j
    · subst hi; simp [h1]
    · rw [Function.update_of_ne hi]; exact (h i hi).symm
  · rintro ⟨h0, rfl⟩
    exact ⟨h0, by simp, fun i hi => by rw [Function.update_of_ne hi]⟩

theorem secQ_eq_pairQ {n₀ : ℕ} (j : Fin n₀) :
    (secQ j : Matrix (Aux n₀) (Aux n₀) ℂ) = Grid.pairQ j := by
  ext ε ε'
  simp only [secQ, transpose_apply, secP, Grid.pairQ, Grid.flipOp]
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h1, h⟩
    refine ⟨h1, funext fun i => ?_⟩
    by_cases hi : i = j
    · subst hi; simp [h0]
    · rw [Function.update_of_ne hi]; exact h i hi
  · rintro ⟨h1, rfl⟩
    exact ⟨by simp, h1, fun i hi => by rw [Function.update_of_ne hi]⟩

theorem secP_map {R : Type*} [CommRing R] (f : ℂ →+* R) {n₀ : ℕ} (j : Fin n₀) :
    (secP j : Matrix (Aux n₀) (Aux n₀) ℂ).map f = secP j := by
  ext ε ε'; simp only [map_apply, secP]; split_ifs <;> simp

theorem secQ_map {R : Type*} [CommRing R] (f : ℂ →+* R) {n₀ : ℕ} (j : Fin n₀) :
    (secQ j : Matrix (Aux n₀) (Aux n₀) ℂ).map f = secQ j := by
  ext ε ε'; simp only [map_apply, secQ, transpose_apply, secP]; split_ifs <;> simp

theorem secP_apply_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n₀ : ℕ} (j : Fin n₀) (ε ε' : Aux n₀) :
    f (secP j ε ε') = secP j ε ε' := by
  simp only [secP]; split_ifs <;> simp

theorem secQ_apply_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n₀ : ℕ} (j : Fin n₀) (ε ε' : Aux n₀) :
    f (secQ j ε ε') = secQ j ε ε' := by
  simp only [secQ, transpose_apply, secP]; split_ifs <;> simp

/-! ### exchanging the variables -/

/-- `ℂ(T)` -/
local notation "Kt" => Trio.RatT

/-- the image of `T` in `ℂ(T)` -/
abbrev tT : Kt := algebraMap ℂ[X] Kt X

/-- **`ψ : ℂ[δ][T] → ℂ(T)[δ]`** -/
def psiT : ℂ[X][X] →+* Kt[X] :=
  eval₂RingHom (mapRingHom (algebraMap ℂ Kt)) (Polynomial.C tT)

theorem algebraMap_comp_C : (algebraMap ℂ[X] Kt).comp Polynomial.C = algebraMap ℂ Kt := by
  ext a
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]

theorem algebraMap_eq_eval₂ (p : ℂ[X]) : algebraMap ℂ[X] Kt p = p.eval₂ (algebraMap ℂ Kt) tT := by
  conv_lhs => rw [← Polynomial.eval₂_C_X (p := p)]
  rw [Polynomial.hom_eval₂, algebraMap_comp_C]

theorem psi_map_C (p : ℂ[X]) : psiT (p.map Polynomial.C) = Polynomial.C (algebraMap ℂ[X] Kt p) := by
  rw [algebraMap_eq_eval₂, psiT, coe_eval₂RingHom, eval₂_map, Polynomial.hom_eval₂]
  congr 1
  ext a : 1
  simp

theorem psi_C_X : psiT (Polynomial.C (X : ℂ[X])) = X := by
  simp [psiT]

theorem psi_cst (a : ℂ) : psiT (Grid.cst a) = Polynomial.C (algebraMap ℂ Kt a) := by
  simp [psiT, Grid.cst]

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

theorem kron_map_psi {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a ℂ[X][X]) (B : Matrix b b ℂ[X][X]) : (A ⊗ₖ B).map psiT = A.map psiT ⊗ₖ B.map psiT := by
  ext i j; simp [kroneckerMap_apply]

/-- **the bridge**: `ψ(𝓛(T, δ)) = secBase + δ secDir` over `ℂ(T)[δ]` -/
theorem gridL_map_psi (ok : T.GridOK Q) {n₀ : ℕ} (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) :
    (Grid.gridL T Q (coefs Q x) (dirCoefs Q lj y)).map psiT =
      (T.secBase Q n₀ x).map Polynomial.C + (X : Kt[X]) • (T.secDir Q n₀ lj y).map Polynomial.C := by
  have h1 : ∀ ε ε' : Aux n₀, psiT ((1 : Matrix (Aux n₀) (Aux n₀) ℂ[X][X]) ε ε') =
      Polynomial.C ((1 : Matrix (Aux n₀) (Aux n₀) Kt) ε ε') := by
    intro ε ε'; rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have hc : ∀ (A : Matrix (Aux n₀) (Aux n₀) ℂ) ε ε', psiT (A.map Grid.cst ε ε') =
      Polynomial.C (A.map (algebraMap ℂ Kt) ε ε') := fun A ε ε' => psi_cst _
  have hx : Grid.gridMat T Q (coefs Q x) = T.gridMat Q x := gridMat_eq T Q ok x
  refine Matrix.ext fun ⟨v, ε⟩ ⟨w, ε'⟩ => ?_
  simp only [Grid.gridL, hx, dirCoefs, psi_cst, Matrix.kronecker, gridMatOn_eq T Q ok, ← secP_eq_pairP,
    ← secQ_eq_pairQ, secBase, secDir, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, kroneckerMap_apply, map_add, map_sum, map_mul, smul_eq_mul, psi_map_C, psi_C_X, h1,
    hc, Polynomial.C_add, Polynomial.C_mul, Finset.mul_sum, secP_apply_map, secQ_apply_map]

end Trio

/-! ### the `δ^n`-coefficients -/

/-- the `δ^n`-coefficient `ℂ[δ][T] → ℂ[T]` (as a function) -/
def coeffTf (n : ℕ) (p : ℂ[X][X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C ((p.coeff k).coeff n) * X ^ k

theorem coeffTf_coeff (n : ℕ) (p : ℂ[X][X]) (k : ℕ) : (coeffTf n p).coeff k = (p.coeff k).coeff n := by
  simp only [coeffTf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hk
    rw [Finset.mem_range, not_lt] at hk
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < k by omega)]

/-- the `δ^n`-coefficient `ℂ[δ][T] → ℂ[T]` -/
def coeffT (n : ℕ) : ℂ[X][X] →ₗ[ℂ] ℂ[X] where
  toFun := coeffTf n
  map_add' p p' := by ext k; simp [coeffTf_coeff]
  map_smul' c p := by ext k; simp [coeffTf_coeff]

theorem coeffT_coeff (n : ℕ) (p : ℂ[X][X]) (k : ℕ) : (coeffT n p).coeff k = (p.coeff k).coeff n :=
  coeffTf_coeff n p k

/-- `coeffT` commutes with multiplication by a polynomial with constant coefficients -/
theorem coeffT_mul_const (n : ℕ) (f : ℂ[X]) (p : ℂ[X][X]) :
    coeffT n (f.map Polynomial.C * p) = f * coeffT n p := by
  ext k
  rw [coeffT_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, coeffT_coeff]

theorem coeffT_dvd (n e : ℕ) (ξ : ℂ) (p : ℂ[X][X])
    (h : (X - Polynomial.C (Polynomial.C ξ)) ^ e ∣ p) : (X - Polynomial.C ξ) ^ e ∣ coeffT n p := by
  obtain ⟨w, rfl⟩ := h
  have : (X - Polynomial.C (Polynomial.C ξ) : ℂ[X][X]) ^ e = ((X - Polynomial.C ξ) ^ e).map Polynomial.C := by
    simp [Polynomial.map_pow, Polynomial.map_sub]
  rw [this, coeffT_mul_const]
  exact dvd_mul_right _ _

/-- the `δ^n`-coefficient of `ψ p` -/
theorem coeff_psi (n : ℕ) (p : ℂ[X][X]) : (psiT p).coeff n = algebraMap ℂ[X] Kt (coeffT n p) := by
  have h1 : (coeffT n p).natDegree < p.natDegree + 1 := by
    refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_)
    rw [coeffT_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, Polynomial.coeff_zero]
  rw [algebraMap_eq_eval₂, Polynomial.eval₂_eq_sum_range' _ h1, psiT, coe_eval₂RingHom,
    Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _), Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Polynomial.C_pow, Polynomial.coeff_mul_C, coe_mapRingHom, Polynomial.coeff_map, coeffT_coeff]

end Circle
