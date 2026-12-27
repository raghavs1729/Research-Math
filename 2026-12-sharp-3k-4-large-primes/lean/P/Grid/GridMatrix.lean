import P.Grid.MinorOrder
import P.Grid.PureTensor
import P.Grid.TripleCore
import P.Circle.B2Statements

/-!
# Grid/GridMatrix — the grid matrix `𝓛(T, δ)` and (O1) of identity (5)

**Definitions made here** (w1-second.tex, "The grid matrix"), for a trio `T`,
a grid order `Q` and digit coefficients `c : Fin 3 → ZMod Q → ℂ` of an input (`c l u = coefL Q u (x l)`):

* `liftStart T Q v = ⌈Q b_v⌉` (`= Q b_v = W`-shift of the paper when `Q` is a multiple of the common
  denominator of the endpoints);
* `gridMat T Q c : Matrix Idx Idx ℂ[X]`, the matrix `𝖬_y(T)` of the contraction of `𝒯(T)` (entries
  `T^{Q(b_i+b_j+b_k−K_{ijk})}`) by the arc polynomials `y_v(T) = Σ_{u ∈ 𝔇_v} c_u T^{u − Q b_v}`:
  entry `(v, w)` is `Σ_{u'} Σ_{d ∈ 𝔇_{u'}} J(u', v, w) c_d T^{d + ⌈Q b_v⌉ + ⌈Q b_w⌉ − Q K(u',v,w)}`
  (the exponent is `≥ 0` under `LiftAvoid`, `gridExp_nonneg`; it is the paper's exponent
  `Q(b_{u'}+b_v+b_w−K) + (d − Q b_{u'})` when `Q b ∈ ℤ`);
* `ι n₀ = Fin n₀ → Fin 2` indexes the basis of `ℂ^ν = (ℂ²)^{⊗ n₀}`, `ν = 2^{n₀}`; `pairP j`, `pairQ j` act
  as `e₁₂`, `e₂₁` on the `j`-th factor;
* `gridL T Q c y : Matrix (Idx × ι n₀) (Idx × ι n₀) ℂ[δ][T]` (outer variable `T`, coefficients in
  `ℂ[δ]`): `𝓛(T, δ) = 𝖬_x(T) ⊗ I + δ Σ_j (𝖬_{y_{j,1}}(T) ⊗ P_j + 𝖬_{y_{j,2}}(T) ⊗ Q_j)` for the base input
  `c` and the direction inputs `y j 0`, `y j 1` of pair `j`.

**(O1)** (`gridL_minor_dvd`): if the direction inputs of pair `j` live on one list `lists j`, then at
every `Q`-th root of unity `ξ` every minor of order `q` of `𝓛(T, δ)` is divisible by `(T − ξ)^{q − 2ν}` in
`ℂ[δ][T]` (hence so is each of its `δ`-coefficients). Proof: at `T = ξ`, for each value `δ₀` of `δ`,
`𝓛(ξ, δ₀) = Δ (Σ_v (ι_{e_v} J) ⊗ X_v) Δ` with `Δ = diag(ξ^{⌈Q b_v⌉})` and list-commuting `X_v`
(`gridL_root`), of rank `≤ 2ν` (`rank_pureTensor_le`); `pow_dvd_minor_of_rank` and `dvd_of_forall_eval`.
-/

open Matrix Polynomial Kronecker

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-! ### the matrix `𝖬_y(T)` -/

/-- the lifted start `⌈Q b_v⌉` -/
def liftStart (v : Idx m₁ m₂ m₃) : ℤ := ⌈(Q : ℝ) * T.startOf v⌉

/-- the exponent of the term `(u, d)` of entry `(v, w)` -/
def gridExp (u v w : Idx m₁ m₂ m₃) (d : ℤ) : ℤ :=
  d + liftStart T Q v + liftStart T Q w - Q * Ks T u v w

/-- **the matrix `𝖬_y(T)`** for digit coefficients `c` -/
def gridMat (c : Fin 3 → ZMod Q → ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ[X] := fun v w =>
  ∑ u, ∑ d ∈ repsOf T Q u,
    Polynomial.C ((Jform u v w : ℂ) * c (listOf u) (d : ZMod Q)) * X ^ (gridExp T Q u v w d).toNat

theorem gridExp_nonneg (hL : T.LiftAvoid) {u v w : Idx m₁ m₂ m₃} (h : (Jform u v w : ℂ) ≠ 0)
    {d : ℤ} (hd : d ∈ repsOf T Q u) : 0 ≤ gridExp T Q u v w d := by
  have h1 := (reps_bounds T Q hd).1
  have h2 := (carry_of_ne T hL h).1
  have hv := Int.le_ceil ((Q : ℝ) * T.startOf v)
  have hw := Int.le_ceil ((Q : ℝ) * T.startOf w)
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ (gridExp T Q u v w d : ℝ) := by
    simp only [gridExp, liftStart]
    push_cast
    nlinarith
  exact_mod_cast this

theorem pow_toNat_eq {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ : ξ ^ Q = 1) {u v w : Idx m₁ m₂ m₃} {d : ℤ}
    (h0 : 0 ≤ gridExp T Q u v w d) :
    ξ ^ (gridExp T Q u v w d).toNat = ξ ^ liftStart T Q v * (ξ ^ d * ξ ^ liftStart T Q w) := by
  rw [← zpow_natCast, Int.toNat_of_nonneg h0, gridExp, zpow_sub₀ hξ0, zpow_add₀ hξ0,
    zpow_add₀ hξ0, _root_.zpow_mul ξ (Q : ℤ) (Ks T u v w), zpow_natCast, hξ, _root_.one_zpow, div_one]
  ring

/-- **`𝖬_y` at a `Q`-th root of unity**: `Δ (ι_{v(ξ)} J) Δ` -/
theorem gridMat_root (hL : T.LiftAvoid) (c : Fin 3 → ZMod Q → ℂ) {ξ : ℂ} (hξ0 : ξ ≠ 0)
    (hξ : ξ ^ Q = 1) (v w : Idx m₁ m₂ m₃) :
    (gridMat T Q c v w).eval ξ =
      ξ ^ liftStart T Q v * (contract Jform (Vz T Q c ξ) v w * ξ ^ liftStart T Q w) := by
  simp only [gridMat, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, contract, Vz,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun d hd => ?_
  by_cases hJ : (Jform u v w : ℂ) = 0
  · rw [hJ]; ring
  rw [pow_toNat_eq T Q hξ0 hξ (gridExp_nonneg T Q hL hJ hd)]
  ring

/-! ### the auxiliary space `(ℂ²)^{⊗ n₀}` -/

/-- basis of `(ℂ²)^{⊗ n₀}` -/
abbrev ι (n₀ : ℕ) := Fin n₀ → Fin 2

/-- the elementary operator on factor `j`: `e_ε ↦ e_{ε[j ↦ a]}` for `ε j = b` (entry `(ε, ε')`) -/
def flipOp {n₀ : ℕ} (j : Fin n₀) (a b : Fin 2) : Matrix (ι n₀) (ι n₀) ℂ :=
  fun ε ε' => if ε j = a ∧ ε' = Function.update ε j b then 1 else 0

/-- `P_j = e₁₂` on factor `j` -/
def pairP {n₀ : ℕ} (j : Fin n₀) : Matrix (ι n₀) (ι n₀) ℂ := flipOp j 0 1

/-- `Q_j = e₂₁` on factor `j` -/
def pairQ {n₀ : ℕ} (j : Fin n₀) : Matrix (ι n₀) (ι n₀) ℂ := flipOp j 1 0

theorem flipOp_mul {n₀ : ℕ} (j j' : Fin n₀) (a b a' b' : Fin 2) (ε ε'' : ι n₀) :
    (flipOp j a b * flipOp j' a' b') ε ε'' =
      if ε j = a ∧ Function.update ε j b j' = a' ∧
        ε'' = Function.update (Function.update ε j b) j' b' then 1 else 0 := by
  simp only [Matrix.mul_apply, flipOp]
  rw [Finset.sum_eq_single (Function.update ε j b)]
  · by_cases h1 : ε j = a <;> by_cases h2 : Function.update ε j b j' = a' <;>
      by_cases h3 : ε'' = Function.update (Function.update ε j b) j' b' <;> simp [h1, h2, h3]
  · intro ε' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem flipOp_comm {n₀ : ℕ} {j j' : Fin n₀} (hjj : j ≠ j') (a b a' b' : Fin 2) :
    flipOp j a b * flipOp j' a' b' = flipOp j' a' b' * flipOp j a b := by
  ext ε ε''
  rw [flipOp_mul, flipOp_mul, Function.update_of_ne (Ne.symm hjj), Function.update_of_ne hjj,
    Function.update_comm hjj]
  by_cases h1 : ε j = a <;> by_cases h2 : ε j' = a' <;> simp [h1, h2]

/-! ### the grid matrix `𝓛(T, δ)` -/

/-- the constants `ℂ → ℂ[δ][T]` -/
abbrev cst : ℂ →+* ℂ[X][X] := (Polynomial.C).comp Polynomial.C

/-- **the grid matrix** `𝓛(T, δ) = 𝖬_x(T) ⊗ I + δ Σ_j (𝖬_{y_{j,1}}(T) ⊗ P_j + 𝖬_{y_{j,2}}(T) ⊗ Q_j)`,
over `ℂ[δ][T]` (outer variable `T`) -/
def gridL {n₀ : ℕ} (c : Fin 3 → ZMod Q → ℂ) (y : Fin n₀ → Fin 2 → Fin 3 → ZMod Q → ℂ) :
    Matrix (Idx m₁ m₂ m₃ × ι n₀) (Idx m₁ m₂ m₃ × ι n₀) ℂ[X][X] :=
  (gridMat T Q c).map (Polynomial.map Polynomial.C) ⊗ₖ 1 +
    ∑ j, Polynomial.C (X : ℂ[X]) •
      ((gridMat T Q (y j 0)).map (Polynomial.map Polynomial.C) ⊗ₖ (pairP j).map cst +
        (gridMat T Q (y j 1)).map (Polynomial.map Polynomial.C) ⊗ₖ (pairQ j).map cst)

/-- the matrices `X_v` at `T = ξ`, `δ = δ₀` -/
def rootX {n₀ : ℕ} (c : Fin 3 → ZMod Q → ℂ) (y : Fin n₀ → Fin 2 → Fin 3 → ZMod Q → ℂ) (ξ δ₀ : ℂ)
    (v : Idx m₁ m₂ m₃) : Matrix (ι n₀) (ι n₀) ℂ :=
  Vz T Q c ξ v • 1 + ∑ j, δ₀ • (Vz T Q (y j 0) ξ v • pairP j + Vz T Q (y j 1) ξ v • pairQ j)

/-- the specialization `δ = δ₀` -/
abbrev specδ (δ₀ : ℂ) : ℂ[X][X] →+* ℂ[X] := Polynomial.mapRingHom (Polynomial.evalRingHom δ₀)

/-- **`𝓛(ξ, δ₀) = Δ (Σ_v (ι_{e_v} J) ⊗ X_v) Δ`** -/
theorem gridL_root (hL : T.LiftAvoid) {n₀ : ℕ} (c : Fin 3 → ZMod Q → ℂ)
    (y : Fin n₀ → Fin 2 → Fin 3 → ZMod Q → ℂ) {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ : ξ ^ Q = 1) (δ₀ : ℂ) :
    ((gridL T Q c y).map (specδ δ₀)).map (Polynomial.eval ξ) =
      diagonal (fun p : Idx m₁ m₂ m₃ × ι n₀ => ξ ^ liftStart T Q p.1) *
        (∑ v, contract (Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (Pi.single v 1) ⊗ₖ
          rootX T Q c y ξ δ₀ v) *
        diagonal (fun p : Idx m₁ m₂ m₃ × ι n₀ => ξ ^ liftStart T Q p.1) := by
  have hsp : ∀ p : ℂ[X], (specδ δ₀) (Polynomial.map Polynomial.C p) = p := by
    intro p
    simp only [specδ, coe_mapRingHom, Polynomial.map_map]
    have : (Polynomial.evalRingHom δ₀).comp (Polynomial.C : ℂ →+* ℂ[X]) = RingHom.id ℂ := by
      ext a; simp
    rw [this, Polynomial.map_id]
  have hcon : ∀ v a b : Idx m₁ m₂ m₃,
      contract (Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (Pi.single v 1) a b =
        Jform v a b := by
    intro v a b
    simp only [contract, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  ext ⟨a, α⟩ ⟨b, β⟩
  simp only [Matrix.map_apply, diagonal_mul, mul_diagonal, gridL, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, map_add, map_sum, map_mul,
    smul_eq_mul, hsp, rootX, hcon]
  simp only [cst, RingHom.coe_comp, Function.comp_apply, specδ, coe_mapRingHom, Polynomial.map_C,
    coe_evalRingHom, eval_C, eval_X, Polynomial.eval_add, Polynomial.eval_mul, eval_finsetSum,
    Matrix.one_apply, apply_ite, map_one, map_zero]
  simp only [gridMat_root T Q hL _ hξ0 hξ, contract, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp only [Finset.sum_add_distrib, eval_one, eval_zero]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · by_cases hab : α = β <;> simp only [hab, if_true, if_false] <;>
      exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### (O1) -/

/-- from all values `δ = δ₀` to `ℂ[δ][T]` -/
theorem dvd_of_forall_specδ (p : ℂ[X][X]) (ξ : ℂ) (k : ℕ)
    (h : ∀ δ₀, (X - Polynomial.C ξ) ^ k ∣ specδ δ₀ p) :
    (X - Polynomial.C (Polynomial.C ξ)) ^ k ∣ p := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, pow_zero]; exact one_dvd _
  set g : ℂ[X][X] := (X - Polynomial.C (Polynomial.C ξ)) ^ k
  have hg : g.Monic := (monic_X_sub_C _).pow k
  have hg1 : g ≠ 1 := by
    intro h1
    have := congrArg natDegree h1
    rw [natDegree_pow, natDegree_X_sub_C, natDegree_one] at this
    omega
  have hspg : ∀ δ₀, specδ δ₀ g = (X - Polynomial.C ξ) ^ k := by
    intro δ₀; simp [g, specδ]
  refine (modByMonic_eq_zero_iff_dvd hg).1 ?_
  set r := p %ₘ g
  have hrdeg : r.natDegree < k := by
    have := natDegree_modByMonic_lt p hg hg1
    simpa [g, natDegree_pow, natDegree_X_sub_C] using this
  have hr0 : ∀ δ₀, specδ δ₀ r = 0 := by
    intro δ₀
    have hd : (X - Polynomial.C ξ) ^ k ∣ specδ δ₀ r := by
      have e : r = p - g * (p /ₘ g) := modByMonic_eq_sub_mul_div p g
      rw [e, map_sub, map_mul, hspg]
      exact dvd_sub (h δ₀) (dvd_mul_right _ _)
    refine eq_zero_of_dvd_of_natDegree_lt hd ?_
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact lt_of_le_of_lt (natDegree_map_le) hrdeg
  ext i : 2
  apply Polynomial.funext
  intro δ₀
  have := congrArg (fun f : ℂ[X] => f.coeff i) (hr0 δ₀)
  simp only [specδ, coe_mapRingHom, coeff_map, coe_evalRingHom, coeff_zero] at this
  simpa using this

theorem Vz_off_list {y : Fin 3 → ZMod Q → ℂ} {l : Fin 3} (hy : ∀ l', l' ≠ l → y l' = fun _ => 0)
    (ξ : ℂ) {v : Idx m₁ m₂ m₃} (hv : listOf v ≠ l) : Vz T Q y ξ v = 0 := by
  simp [Vz, hy (listOf v) hv]

theorem pairComb_comm {n₀ : ℕ} {j j' : Fin n₀} (hjj : j ≠ j') (b b' e e' : ℂ) :
    Commute (b • pairP j + b' • pairQ j) (e • pairP j' + e' • pairQ j') := by
  have h1 : ∀ a1 b1 a2 b2 : Fin 2, Commute (flipOp j a1 b1) (flipOp j' a2 b2) :=
    fun a1 b1 a2 b2 => flipOp_comm hjj a1 b1 a2 b2
  simp only [pairP, pairQ]
  exact Commute.add_left (Commute.add_right ((h1 0 1 0 1).smul_left _ |>.smul_right _)
      ((h1 0 1 1 0).smul_left _ |>.smul_right _))
    (Commute.add_right ((h1 1 0 0 1).smul_left _ |>.smul_right _)
      ((h1 1 0 1 0).smul_left _ |>.smul_right _))

/-- the matrices `X_v` of different lists commute -/
theorem rootX_comm {n₀ : ℕ} (c : Fin 3 → ZMod Q → ℂ) (y : Fin n₀ → Fin 2 → Fin 3 → ZMod Q → ℂ)
    (lists : Fin n₀ → Fin 3) (hy : ∀ j k l, l ≠ lists j → y j k l = fun _ => 0) (ξ δ₀ : ℂ)
    (v w : Idx m₁ m₂ m₃) (hvw : listOf v ≠ listOf w) :
    rootX T Q c y ξ δ₀ v * rootX T Q c y ξ δ₀ w = rootX T Q c y ξ δ₀ w * rootX T Q c y ξ δ₀ v := by
  set Z : Idx m₁ m₂ m₃ → Fin n₀ → Matrix (ι n₀) (ι n₀) ℂ := fun u j =>
    δ₀ • (Vz T Q (y j 0) ξ u • pairP j + Vz T Q (y j 1) ξ u • pairQ j)
  have hZ0 : ∀ u j, listOf u ≠ lists j → Z u j = 0 := by
    intro u j hu
    simp only [Z, Vz_off_list T Q (hy j 0) ξ hu, Vz_off_list T Q (hy j 1) ξ hu, zero_smul,
      add_zero, smul_zero]
  have hZ : ∀ j j', Commute (Z v j) (Z w j') := by
    intro j j'
    by_cases hjj : j = j'
    · subst hjj
      by_cases hv : listOf v = lists j
      · rw [hZ0 w j (fun h => hvw (hv.trans h.symm))]; exact Commute.zero_right _
      · rw [hZ0 v j hv]; exact Commute.zero_left _
    · exact ((pairComb_comm hjj _ _ _ _).smul_left _).smul_right _
  have hX : ∀ u, rootX T Q c y ξ δ₀ u = Vz T Q c ξ u • 1 + ∑ j, Z u j := fun u => rfl
  rw [hX v, hX w]
  refine Commute.eq ?_
  refine Commute.add_left ((Commute.one_left _).smul_left _) ?_
  refine Commute.sum_left _ _ _ fun j _ => Commute.add_right ((Commute.one_right _).smul_right _) ?_
  exact Commute.sum_right _ _ _ fun j' _ => hZ j j'

/-- **(O1)**: at a `Q`-th root of unity `ξ`, every minor of order `q` of the grid matrix `𝓛(T, δ)` is
divisible by `(T − ξ)^{q − 2ν}`, `ν = 2^{n₀}` (w1-second.tex, "Orders at the roots of unity", (O1)) -/
theorem gridL_minor_dvd (hL : T.LiftAvoid) {n₀ : ℕ} (c : Fin 3 → ZMod Q → ℂ)
    (y : Fin n₀ → Fin 2 → Fin 3 → ZMod Q → ℂ) (lists : Fin n₀ → Fin 3)
    (hy : ∀ j k l, l ≠ lists j → y j k l = fun _ => 0) {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ : ξ ^ Q = 1)
    {q : ℕ} (I J : Fin q → Idx m₁ m₂ m₃ × ι n₀) :
    (X - Polynomial.C (Polynomial.C ξ)) ^ (q - 2 * 2 ^ n₀) ∣ ((gridL T Q c y).submatrix I J).det := by
  apply dvd_of_forall_specδ
  intro δ₀
  have e : specδ δ₀ ((gridL T Q c y).submatrix I J).det =
      (((gridL T Q c y).map (specδ δ₀)).submatrix I J).det := by
    rw [RingHom.map_det]; rfl
  rw [e]
  have hrank : (((gridL T Q c y).map (specδ δ₀)).map (Polynomial.eval ξ)).rank ≤ 2 * 2 ^ n₀ := by
    rw [gridL_root T Q hL c y hξ0 hξ δ₀]
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    have := rank_pureTensor_le (K := ℂ) (rootX T Q c y ξ δ₀)
      (fun v w hvw => rootX_comm T Q c y lists hy ξ δ₀ v w hvw)
    simpa [Fintype.card_fun] using this
  exact pow_dvd_minor_of_rank _ ξ _ hrank I J

/-- **(O1) at the grid data**: for a matched minimum (the object produced by the reduction,
`exists_matchedMinimum_holds` of `P/Reduction/Final.lean`), generic grid
inputs `inputsOf c'` as base input, any direction inputs living on one list per pair, and every
`Q`-th root of unity `ζ^n` -/
theorem gridL_minor_dvd_grid (MM : MatchedMinimum m₁ m₂ m₃) (R : ℕ)
    (c' : (Σ l : Fin 3, Fin (Module.finrank ℂ (Wspace Q (digits MM Q l) R))) → ℂ) {n₀ : ℕ} (y : Fin n₀ → Fin 2 → Fin 3 → ZMod Q → ℂ)
    (lists : Fin n₀ → Fin 3) (hy : ∀ j k l, l ≠ lists j → y j k l = fun _ => 0) (n : ℕ)
    {q : ℕ} (I J : Fin q → Idx m₁ m₂ m₃ × ι n₀) :
    (X - Polynomial.C (Polynomial.C (zeta Q ^ n))) ^ (q - 2 * 2 ^ n₀) ∣
      ((gridL MM.T Q (fun l u => coefL Q u (inputsOf Q R (digits MM Q) c' l)) y).submatrix I J).det :=
  gridL_minor_dvd MM.T Q MM.liftAvoid _ y lists hy (pow_ne_zero _ (zeta_ne_zero Q))
    (by rw [← pow_mul, mul_comm, pow_mul, (zeta_prim Q).pow_eq_one, one_pow]) I J

end Circle.Grid
