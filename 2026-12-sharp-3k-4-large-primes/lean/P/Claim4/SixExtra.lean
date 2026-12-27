import P.Claim4.SixBase
import P.Claim4.O2Extra

/-!
# The extra order of (O2) for the grid pencil, and the lower bound with it

At a run root `ξ = ζ^s` (`s ∈ S`) all inputs of `W_l` have list sums zero, so every entry of the grid block's
`𝖬_y(T)` vanishes at `ξ` (`gridMat_eval_run`) and `𝖬_y = (T − ξ) 𝖬¹_y` with `𝖬¹_y = 𝖬_y /ₘ (T − ξ)` (`G1`). The pencil
`secBase + δ secDir` over `ℂ(T)` is `(T − ξ)(N₁ + δ M₁)` with polynomial `N₁ = 𝖬¹_x ⊗ I`, `M₁ = Σ_j (𝖬¹_{y_{j,0}} ⊗ P_j
+ 𝖬¹_{y_{j,1}} ⊗ Q_j)` (`secBase_eq_N1`, `secDir_eq_M1`); `N₁(ξ)` is the matrix of the simultaneous test
`B(v(s), p(s)) ⊗ I` up to congruence and a factor (`Grid.gridMat_deriv_root`). With `O2Extra.minor_dvd_extra`:

* **`minorP_dvd_run_extra`**: if `rank_{ℂ(T)} secBase ≤ rank N₁(ξ)` (**constant rank at the run root**; hypothesis
  `hcr`), there is a nonsingular principal block `c` of `N₁(ξ)` such that `(T − ξ)^{q + β − γ}` divides every `𝒫_{I,J}`,
  `γ = rank ΓB(N₁(ξ), M₁(ξ))` in the block coordinates of `c` (the rank of `Γ` of the simultaneous test at the root);
* **`sec_lower_extra`**: hence, if moreover `γ ≤ G` for every such block (hypothesis `hgam`, the source's
  `rank Γ(0) ≤ gν`), `dim secSpace(y) + dim secSpace(y^swap) ≥ (Q − R)(q − 2ν) + R (q + β − G) + 2∑W* − qQ`.
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

local notation "Kt" => Trio.RatT

local notation "φ" => algebraMap ℂ[X] Trio.RatT

variable {m₁ m₂ m₃ : ℕ}

/-! ### the grid matrix vanishes at the run roots -/

theorem gridMat_eval_run (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c : Fin 3 → ZMod Q → ℂ) (s : ZMod Q)
    (hc : ∀ l u, u ∉ digits MM Q l → c l u = 0) (hcs : ∀ l, transformOf Q (c l) s = 0) (v w : Idx m₁ m₂ m₃) :
    (Grid.gridMat MM.T Q c v w).eval (Grid.ell Q s) = 0 := by
  have hξ : (Grid.ell Q s) ^ Q = 1 := by
    rw [Grid.ell, ← pow_mul, mul_comm, pow_mul, (Grid.zeta_prim Q).pow_eq_one, one_pow]
  rw [Grid.gridMat_root MM.T Q MM.liftAvoid c (Grid.ell_ne_zero Q s) hξ]
  have hz : Grid.Vz MM.T Q c (Grid.ell Q s) ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
    simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
    intro l
    rw [Grid.listSum_Vz Q MM c hc l s]
    exact hcs l
  rw [contract_Jform_of_mem hz]
  simp

/-- division by `T − ξ` -/
abbrev divX (ξ : ℂ) (p : ℂ[X]) : ℂ[X] := p /ₘ (X - Polynomial.C ξ)

theorem mul_divX {ξ : ℂ} {p : ℂ[X]} (h : p.eval ξ = 0) : (X - Polynomial.C ξ) * divX ξ p = p :=
  Polynomial.mul_divByMonic_eq_iff_isRoot.2 h

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- `𝖬¹_y = 𝖬_y /ₘ (T − ξ)` -/
def G1 (ξ : ℂ) (c : Fin 3 → ZMod Q → ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ[X] :=
  (Grid.gridMat T Q c).map (divX ξ)

/-- `N₁ = 𝖬¹_x ⊗ I` -/
def N1 (ξ : ℂ) (n₀ : ℕ) (x : Fin 3 → ZMod Q → ℂ) : Matrix (Idx m₁ m₂ m₃ × Aux n₀) (Idx m₁ m₂ m₃ × Aux n₀) ℂ[X] :=
  (T.G1 Q ξ (coefs Q x)) ⊗ₖ (1 : Matrix (Aux n₀) (Aux n₀) ℂ[X])

/-- `M₁ = Σ_j (𝖬¹_{y_{j,0}} ⊗ P_j + 𝖬¹_{y_{j,1}} ⊗ Q_j)` -/
def M1 (ξ : ℂ) (n₀ : ℕ) (lj : Fin n₀ → Fin 3) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) :
    Matrix (Idx m₁ m₂ m₃ × Aux n₀) (Idx m₁ m₂ m₃ × Aux n₀) ℂ[X] :=
  ∑ j, ((T.G1 Q ξ (dirCoefs Q lj y j 0)) ⊗ₖ (secP j : Matrix (Aux n₀) (Aux n₀) ℂ[X]) +
    (T.G1 Q ξ (dirCoefs Q lj y j 1)) ⊗ₖ (secQ j : Matrix (Aux n₀) (Aux n₀) ℂ[X]))

theorem gridMat_eq_G1 {ξ : ℂ} {c : Fin 3 → ZMod Q → ℂ} (h : ∀ v w, (Grid.gridMat T Q c v w).eval ξ = 0) :
    Grid.gridMat T Q c = (X - Polynomial.C ξ) • T.G1 Q ξ c := by
  ext v w; rw [Matrix.smul_apply, smul_eq_mul, G1, Matrix.map_apply, mul_divX (h v w)]

theorem G1_alt {ξ : ℂ} {c : Fin 3 → ZMod Q → ℂ} (h : ∀ v w, (Grid.gridMat T Q c v w).eval ξ = 0)
    (halt : (Grid.gridMat T Q c)ᵀ = -Grid.gridMat T Q c) : (T.G1 Q ξ c)ᵀ = -T.G1 Q ξ c := by
  rw [T.gridMat_eq_G1 Q h] at halt
  refine Matrix.ext fun v w => ?_
  have := congrFun (congrFun halt v) w
  simp only [transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] at this
  rw [transpose_apply, Matrix.neg_apply]
  exact mul_left_cancel₀ (X_sub_C_ne_zero ξ) (by rw [this]; ring)

theorem secBase_eq_N1 (ok : T.GridOK Q) {ξ : ℂ} (n₀ : ℕ) (x : Fin 3 → ZMod Q → ℂ)
    (h : ∀ v w, (Grid.gridMat T Q (coefs Q x) v w).eval ξ = 0) :
    T.secBase Q n₀ x = ((X - Polynomial.C ξ) • T.N1 Q ξ n₀ x).map φ := by
  have e : T.gridMat Q x = (X - Polynomial.C ξ) • T.G1 Q ξ (coefs Q x) := by
    rw [← gridMat_eq T Q ok]; exact T.gridMat_eq_G1 Q h
  ext ⟨v, ε⟩ ⟨w, ε'⟩
  simp only [secBase, N1, Matrix.kronecker, kroneckerMap_apply, Matrix.map_apply, Matrix.smul_apply, e,
    smul_eq_mul, map_mul, Matrix.one_apply]
  split_ifs <;> simp

theorem secDir_eq_M1 (ok : T.GridOK Q) {ξ : ℂ} (n₀ : ℕ) (lj : Fin n₀ → Fin 3) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ)
    (h : ∀ j k v w, (Grid.gridMat T Q (dirCoefs Q lj y j k) v w).eval ξ = 0) :
    T.secDir Q n₀ lj y = ((X - Polynomial.C ξ) • T.M1 Q ξ n₀ lj y).map φ := by
  have e : ∀ j k, T.gridMatOn Q (lj j) (y j k) = (X - Polynomial.C ξ) • T.G1 Q ξ (dirCoefs Q lj y j k) := by
    intro j k
    rw [← gridMatOn_eq T Q ok]; exact T.gridMat_eq_G1 Q (h j k)
  ext ⟨v, ε⟩ ⟨w, ε'⟩
  simp only [secDir, M1, Matrix.kronecker, kroneckerMap_apply, Matrix.map_apply, Matrix.smul_apply, e,
    smul_eq_mul, map_mul, Matrix.sum_apply, Matrix.add_apply, Finset.mul_sum, map_sum, map_add, mul_add,
    secP_apply_map, secQ_apply_map]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem N1_alt {ξ : ℂ} (n₀ : ℕ) (x : Fin 3 → ZMod Q → ℂ) (ok : T.GridOK Q)
    (h : ∀ v w, (Grid.gridMat T Q (coefs Q x) v w).eval ξ = 0) : (T.N1 Q ξ n₀ x)ᵀ = -T.N1 Q ξ n₀ x := by
  have halt : (Grid.gridMat T Q (coefs Q x))ᵀ = -Grid.gridMat T Q (coefs Q x) := by
    show (Grid.gridMat T Q (fun l u => Grid.coefL Q u (x l)))ᵀ = -Grid.gridMat T Q (fun l u => Grid.coefL Q u (x l))
    rw [gridMat_eq T Q ok]; exact T.gridMat_alt Q x
  rw [N1, ← kroneckerMap_transpose, T.G1_alt Q h halt, transpose_one]
  ext a b; simp [kroneckerMap_apply]

end Trio

/-! ### the extra order for the grid pencil -/

namespace Trio

variable (Q : ℕ) [NeZero Q]

/-- the hypotheses at a run root: all inputs in `W` and `s` in the run -/
theorem run_hyps (MM : MatchedMinimum m₁ m₂ m₃) (R : ℕ) {n₀ : ℕ} (lj : Fin n₀ → Fin 3)
    (x : Fin 3 → ZMod Q → ℂ) (hx : ∀ l, x l ∈ Wspace Q (digits MM Q l) R)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) (hy : ∀ j k, y j k ∈ Wspace Q (digits MM Q (lj j)) R)
    (s : ZMod Q) (hs : s ∈ Srun Q R) :
    (∀ v w, (Grid.gridMat MM.T Q (coefs Q x) v w).eval (Grid.ell Q s) = 0) ∧
      ∀ j k v w, (Grid.gridMat MM.T Q (dirCoefs Q lj y j k) v w).eval (Grid.ell Q s) = 0 := by
  constructor
  · exact gridMat_eval_run MM Q _ s (fun l u hu => (coefs_W MM Q R (x l) l (hx l)).1 u hu)
      (fun l => (coefs_W MM Q R (x l) l (hx l)).2 s hs)
  · intro j k
    refine gridMat_eval_run MM Q _ s (fun l u hu => ?_) (fun l => ?_)
    · simp only [dirCoefs, coefsOn]
      split_ifs with h
      · subst h; exact (coefs_W MM Q R _ _ (hy j k)).1 u hu
      · rfl
    · by_cases h : l = lj j
      · subst h
        have := (coefs_W MM Q R _ _ (hy j k)).2 s hs
        have e : dirCoefs Q lj y j k (lj j) = fun u => Grid.coefL Q u (y j k) := by
          funext u; simp [dirCoefs, coefsOn]
        rw [e]; exact this
      · simp [dirCoefs, coefsOn, h, transformOf]

/-- the rank `γ` of the quadratic coefficient at the root, in the block coordinates of a principal block `c` -/
def gamRoot (T : Trio m₁ m₂ m₃) (ξ : ℂ) {n₀ : ℕ} (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) {m : ℕ} (c : Fin m → Idx m₁ m₂ m₃ × Aux n₀) (hc : Function.Injective c) : ℕ :=
  (Claim4.ΓB (((T.N1 Q ξ n₀ x).submatrix (Claim4.blockEquiv c hc) (Claim4.blockEquiv c hc)).map (eval ξ))
    (((T.M1 Q ξ n₀ lj y).submatrix (Claim4.blockEquiv c hc) (Claim4.blockEquiv c hc)).map (eval ξ))).rank

/-- **(O2), extra order, for the grid pencil** (under constant rank at the run root) -/
theorem minorP_dvd_run_extra (MM : MatchedMinimum m₁ m₂ m₃) (ok : MM.T.GridOK Q) (R : ℕ) {n₀ : ℕ}
    (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ) (hx : ∀ l, x l ∈ Wspace Q (digits MM Q l) R)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) (hy : ∀ j k, y j k ∈ Wspace Q (digits MM Q (lj j)) R)
    (D : Claim4.Adapted (MM.T.secBase Q n₀ x) (MM.T.secDir Q n₀ lj y)) (s : ZMod Q) (hs : s ∈ Srun Q R)
    (hcr : (MM.T.secBase Q n₀ x).rank ≤ ((MM.T.N1 Q (Grid.ell Q s) n₀ x).map (eval (Grid.ell Q s))).rank) :
    ∃ (m : ℕ) (c : Fin m → Idx m₁ m₂ m₃ × Aux n₀) (hc : Function.Injective c),
      (((MM.T.N1 Q (Grid.ell Q s) n₀ x).submatrix c c).map (eval (Grid.ell Q s))).det ≠ 0 ∧
      ∀ I J : Fin (D.r + D.Γ.rank) → Idx m₁ m₂ m₃ × Aux n₀,
        (X - Polynomial.C (Grid.ell Q s)) ^ (D.r + D.Γ.rank + D.Γ.rank -
          gamRoot Q MM.T (Grid.ell Q s) lj x y c hc) ∣ MM.T.minorP Q lj x y D.Γ.rank I J := by
  obtain ⟨h0, h1⟩ := run_hyps Q MM R lj x hx y hy s hs
  set B := (MM.T.N1 Q (Grid.ell Q s) n₀ x).map (eval (Grid.ell Q s))
  have hBalt : Bᵀ = -B := by
    rw [← Matrix.transpose_map, MM.T.N1_alt Q n₀ x ok h0]; ext; simp [B]
  obtain ⟨c, hcdet⟩ := Claim4.exists_principal_block B hBalt
  have hc := Claim4.injective_of_det_ne_zero B c c hcdet
  have eN := MM.T.secBase_eq_N1 Q ok n₀ x h0
  have eM := MM.T.secDir_eq_M1 Q ok n₀ lj y h1
  refine ⟨B.rank, c, hc, hcdet, fun I J => ?_⟩
  have hN₁ := MM.T.N1_alt Q n₀ x ok h0
  exact Claim4.minor_dvd_extra _ _ (Grid.ell Q s) hN₁ D eN eM c hc hcdet hcr rfl _ I J
    (MM.T.minorP_map Q ok lj x y D I J)

/-- the number of run frequencies -/
theorem card_run (R : ℕ) (hRQ : R < Q) :
    (Finset.univ.filter fun n : ZMod Q => n ∈ Srun Q R).card = R := by
  classical
  have hinj : Set.InjOn ZMod.val (Finset.univ.filter fun n : ZMod Q => n ∈ Srun Q R : Set (ZMod Q)) :=
    fun a _ b _ h => ZMod.val_injective Q h
  rw [← Finset.card_image_of_injOn hinj]
  have e : (Finset.univ.filter fun n : ZMod Q => n ∈ Srun Q R).image ZMod.val = Finset.Icc 1 R := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Srun,
      Set.mem_setOf_eq]
    constructor
    · rintro ⟨n, hn, rfl⟩; exact hn
    · intro hv
      refine ⟨(v : ZMod Q), ?_, ?_⟩ <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact hv
  rw [e, Nat.card_Icc]; omega

/-- **the lower bound with the extra order at the run roots** -/
theorem sec_lower_run (MM : MatchedMinimum m₁ m₂ m₃) (ok : MM.T.GridOK Q) (R : ℕ) (hRQ : R < Q) {n₀ : ℕ}
    (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ) (hx : ∀ l, x l ∈ Wspace Q (digits MM Q l) R)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) (hy : ∀ j k, y j k ∈ Wspace Q (digits MM Q (lj j)) R)
    (D : Claim4.Adapted (MM.T.secBase Q n₀ x) (MM.T.secDir Q n₀ lj y)) (G : ℕ)
    (hcr : ∀ s ∈ Srun Q R,
      (MM.T.secBase Q n₀ x).rank ≤ ((MM.T.N1 Q (Grid.ell Q s) n₀ x).map (eval (Grid.ell Q s))).rank)
    (hgam : ∀ s ∈ Srun Q R, ∀ (m : ℕ) (c : Fin m → Idx m₁ m₂ m₃ × Aux n₀) (hc : Function.Injective c),
      (((MM.T.N1 Q (Grid.ell Q s) n₀ x).submatrix c c).map (eval (Grid.ell Q s))).det ≠ 0 →
        gamRoot Q MM.T (Grid.ell Q s) lj x y c hc ≤ G) :
    ((Q - R : ℕ) : ℤ) * ((D.r + D.Γ.rank - 2 * 2 ^ n₀ : ℕ) : ℤ) + (R : ℤ) * ((D.r + D.Γ.rank + D.Γ.rank - G : ℕ) : ℤ) +
        2 * ∑ i : Idx m₁ m₂ m₃ × Aux n₀, (MM.T.degBound Q i.1 : ℤ) - ((D.r + D.Γ.rank : ℕ) : ℤ) * Q ≤
      finrank ℂ (MM.T.secSpace Q n₀ lj x y) + finrank ℂ (MM.T.secSpace Q n₀ lj x (swapDir Q y)) := by
  classical
  set q := D.r + D.Γ.rank
  set ord : ZMod Q → ℕ := fun n => if n ∈ Srun Q R then q + D.Γ.rank - G else q - 2 * 2 ^ n₀
  have hord : ∀ n (I J : Fin q → Idx m₁ m₂ m₃ × Aux n₀),
      (X - Polynomial.C (Grid.ell Q n)) ^ ord n ∣ MM.T.minorP Q lj x y D.Γ.rank I J := by
    intro n I J
    by_cases hn : n ∈ Srun Q R
    · simp only [ord, if_pos hn]
      obtain ⟨m, c, hc, hdet, hdvd⟩ := minorP_dvd_run_extra Q MM ok R lj x hx y hy D n hn (hcr n hn)
      exact (pow_dvd_pow _ (by have := hgam n hn m c hc hdet; omega)).trans (hdvd I J)
    · simp only [ord, if_neg hn]
      exact MM.T.minorP_dvd_root Q MM.liftAvoid lj x y _ I J n
  have main := MM.T.sec_lower Q ok MM.liftAvoid lj x y D ord hord
  have hsum : (∑ n, (ord n : ℤ)) = (R : ℤ) * ((q + D.Γ.rank - G : ℕ) : ℤ) +
      ((Q - R : ℕ) : ℤ) * ((q - 2 * 2 ^ n₀ : ℕ) : ℤ) := by
    simp only [ord, Nat.cast_ite]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_run Q R hRQ]
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod Q)))
      (fun n : ZMod Q => n ∈ Srun Q R)
    rw [Finset.card_univ, ZMod.card, card_run Q R hRQ] at h2
    rw [show (Finset.univ.filter fun n : ZMod Q => ¬ n ∈ Srun Q R).card = Q - R by omega]
  rw [hsum] at main
  linarith

end Trio

end Circle
