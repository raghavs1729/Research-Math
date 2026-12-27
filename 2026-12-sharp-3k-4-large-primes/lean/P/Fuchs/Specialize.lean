import P.Circle.B2Statements
import P.Fuchs.GenRank
import P.Fuchs.RestrictRank
import Mathlib.Algebra.CharP.Algebra

/-!
# Generic ranks versus values at points (for B2.3: `twoR`, `twoK` of `Circle/B2Statements.lean`)

`twoR T` is the rank of `ι_x τ_z` over `ℂ(z, x)` at the generic point, `twoK T` the restricted rank on
`E` of `ι_v S` over `ℂ(x)` at the generic point of `E` (convention U8). The unitary test bounds ranks
at complex points; these lemmas transfer:

* `twoR_le_of_pointwise`: a bound at all `z ∉ {0, 1}` and all `x ∈ ℂ^D` bounds `twoR`;
* `restrictRank_le_twoK`: the restricted rank at any complex point of `E` is at most `twoK`
  (lower semicontinuity of rank);
* `restrictRank_Sneg_eq_Sexp`: on `E` the two `S` conventions (U10) give the same restricted rank;
* `even_twoK`.
-/

open Matrix Module

namespace Fuchs

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- `altExtend` over a commutative ring -/
def altExtend' {R : Type*} [CommRing R] (g : Fin m₁ → Fin m₂ → Fin m₃ → R) :
    Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R
  | Sum.inl i, Sum.inr (Sum.inl j), Sum.inr (Sum.inr k) => g i j k
  | Sum.inl i, Sum.inr (Sum.inr k), Sum.inr (Sum.inl j) => -g i j k
  | Sum.inr (Sum.inl j), Sum.inl i, Sum.inr (Sum.inr k) => -g i j k
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inr k), Sum.inl i => g i j k
  | Sum.inr (Sum.inr k), Sum.inl i, Sum.inr (Sum.inl j) => g i j k
  | Sum.inr (Sum.inr k), Sum.inr (Sum.inl j), Sum.inl i => -g i j k
  | _, _, _ => 0

theorem le_sum3_int {f : Fin m₁ → Fin m₂ → Fin m₃ → ℤ} (hf : ∀ i j k, 0 ≤ f i j k)
    (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : f i j k ≤ ∑ i, ∑ j, ∑ k, f i j k :=
  (Finset.single_le_sum (f := fun k => f i j k) (fun k _ => hf i j k) (Finset.mem_univ k)).trans <|
    (Finset.single_le_sum (f := fun j => ∑ k, f i j k)
      (fun j _ => Finset.sum_nonneg fun k _ => hf i j k) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, f i j k)
      (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hf i j k)
      (Finset.mem_univ i))

theorem map_altExtend {F F' : Type*} [Field F] [Field F'] (f : F →+* F')
    (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (u v w : Idx m₁ m₂ m₃) :
    f (altExtend g u v w) = altExtend (fun i j k => f (g i j k)) u v w := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [altExtend]

theorem map_altExtend' {R F' : Type*} [CommRing R] [Field F'] (f : R →+* F')
    (g : Fin m₁ → Fin m₂ → Fin m₃ → R) (u v w : Idx m₁ m₂ m₃) :
    f (altExtend' g u v w) = altExtend (fun i j k => f (g i j k)) u v w := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [altExtend', altExtend]

theorem mul_altExtend {F : Type*} [Field F] (c : F) (g : Fin m₁ → Fin m₂ → Fin m₃ → F)
    (u v w : Idx m₁ m₂ m₃) :
    c * altExtend g u v w = altExtend (fun i j k => c * g i j k) u v w := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [altExtend]

theorem rank_smul_ne_zero {F : Type*} [Field F] {ι κ : Type*} [Fintype ι] [Fintype κ] {c : F}
    (hc : c ≠ 0) (M : Matrix ι κ F) : (c • M).rank = M.rank :=
  rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero hc)

theorem zpow_mul_zpow_toNat {F : Type*} [Field F] {z : F} (hz : z ≠ 0) {D k : ℤ} (h : k ≤ D) :
    z ^ D * z ^ (-k) = z ^ (D - k).toNat := by
  rw [← zpow_add₀ hz, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]; ring_nf

theorem twoR_le_of_pointwise (T : Trio m₁ m₂ m₃) (r : ℕ)
    (h : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → ∀ x : Idx m₁ m₂ m₃ → ℂ, (contract (T.tauZ z) x).rank ≤ r) :
    twoR T ≤ r := by
  classical
  set D : ℤ := ∑ i, ∑ j, ∑ k, |T.K i j k|
  have hD : ∀ i j k, T.K i j k ≤ D := fun i j k =>
    (le_abs_self _).trans (by
      have := le_sum3_int (f := fun i j k => |T.K i j k|) (fun _ _ _ => abs_nonneg _) i j k
      exact this)
  set Z : MvPolynomial (ZX m₁ m₂ m₃) ℂ := MvPolynomial.X none
  set P : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (MvPolynomial (ZX m₁ m₂ m₃) ℂ) :=
    fun v w => ∑ u, MvPolynomial.X (some u) * altExtend' (fun i j k => Z ^ (D - T.K i j k).toNat) u v w
  set z : Kzx m₁ m₂ m₃ := genPt (none : ZX m₁ m₂ m₃)
  have hz : z ≠ 0 := by
    intro h0
    have : (MvPolynomial.X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = 0 :=
      IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (by
        rw [map_zero]; exact h0)
    exact MvPolynomial.X_ne_zero _ this
  have hgen : P.map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) =
      z ^ D • contract (T.tauZ z) (fun v => genPt (some v)) := by
    ext v w
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [P, map_sum, contract, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, map_altExtend', Trio.tauZ, mul_left_comm, mul_altExtend (z ^ D)]
    congr 1
    congr 1
    funext i j k
    rw [map_pow, zpow_mul_zpow_toNat hz (hD i j k)]
    rfl
  have hpt : ∀ x : ZX m₁ m₂ m₃ → ℂ, x none ≠ 0 →
      P.map (MvPolynomial.eval x) = x none ^ D • contract (T.tauZ (x none)) (fun v => x (some v)) := by
    intro x hx
    ext v w
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [P, map_sum, contract, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, map_altExtend', Trio.tauZ, mul_left_comm, mul_altExtend (x none ^ D)]
    congr 1
    · simp
    congr 1
    funext i j k
    rw [map_pow, zpow_mul_zpow_toNat hx (hD i j k)]
    simp [Z]
  by_contra hlt
  push Not at hlt
  have hle : r + 1 ≤ (P.map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃))).rank := by
    rw [hgen, rank_smul_ne_zero (zpow_ne_zero _ hz)]; exact hlt
  obtain ⟨q, hq, hqx⟩ := exists_eval_rank_ge P hle
  have hZ1 : Z - 1 ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℂ))) h0
    simp [Z] at this
  have hq' : q * Z * (Z - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq (MvPolynomial.X_ne_zero _)) hZ1
  obtain ⟨x, hx⟩ := exists_eval_ne_zero hq'
  simp only [map_mul, map_sub, map_one, Z, MvPolynomial.eval_X] at hx
  have hx0 : x none ≠ 0 := fun h0 => hx (by rw [h0]; ring)
  have hx1 : x none ≠ 1 := fun h0 => hx (by rw [h0]; ring)
  have hqv : MvPolynomial.eval x q ≠ 0 := fun h0 => hx (by rw [h0]; ring)
  have := hqx x hqv
  rw [hpt x hx0, rank_smul_ne_zero (zpow_ne_zero _ hx0)] at this
  have := h _ hx0 hx1 (fun v => x (some v))
  omega

theorem altExtend_swap23' {F : Type*} [Field F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F)
    (u v w : Idx m₁ m₂ m₃) : altExtend g u w v = -altExtend g u v w := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [altExtend]

instance charZero_Kx : CharZero (Kx m₁ m₂ m₃) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (Kx m₁ m₂ m₃)).injective

theorem dot_contract_mulVec {F : Type*} [Field F] (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F)
    (v w y : Idx m₁ m₂ m₃ → F) :
    w ⬝ᵥ (contract τ v *ᵥ y) = ∑ u, ∑ a, ∑ b, τ u a b * v u * w a * y b := by
  calc w ⬝ᵥ (contract τ v *ᵥ y) = ∑ a, ∑ b, ∑ u, τ u a b * v u * w a * y b := by
        simp only [dotProduct, mulVec, contract, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun u _ => by ring
    _ = ∑ a, ∑ u, ∑ b, τ u a b * v u * w a * y b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem Sexp_eq_Sneg_add {F : Type*} [Field F] [Algebra ℝ F] (T : Trio m₁ m₂ m₃) (u v x : Idx m₁ m₂ m₃) :
    T.Sexp (F := F) u v x = T.Sneg u v x + altExtend (fun i j k => algebraMap ℝ F (T.A.b i) +
      algebraMap ℝ F (T.B.b j) + algebraMap ℝ F (T.C.b k)) u v x := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases x with i'' | j'' | k'' <;>
    simp only [Trio.Sexp, Trio.Sneg, altExtend, map_add, map_sub, map_neg] <;> ring

theorem restrictRank_Sneg_eq_Sexp (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → ℂ)
    (hv : v ∈ zeroSum (F := ℂ)) :
    restrictRank (contract (T.Sneg (F := ℂ)) v) zeroSum =
      restrictRank (contract (T.Sexp (F := ℂ)) v) zeroSum := by
  have key : ∀ w y, w ∈ zeroSum (F := ℂ) → y ∈ zeroSum (F := ℂ) →
      w ⬝ᵥ (contract (T.Sneg (F := ℂ)) v *ᵥ y) = w ⬝ᵥ (contract (T.Sexp (F := ℂ)) v *ᵥ y) := by
    intro w y hw hy
    rw [dot_contract_mulVec, dot_contract_mulVec]
    simp only [Sexp_eq_Sneg_add, add_mul, Finset.sum_add_distrib]
    rw [show (∑ u, ∑ a, ∑ b, altExtend (fun i j k => algebraMap ℝ ℂ (T.A.b i) +
      algebraMap ℝ ℂ (T.B.b j) + algebraMap ℝ ℂ (T.C.b k)) u a b * v u * w a * y b) = 0 from
      sum_altExtend_sep_eq_zero _ _ _ hw hy, add_zero]
  have hrad : restrictRad (contract (T.Sneg (F := ℂ)) v) zeroSum =
      restrictRad (contract (T.Sexp (F := ℂ)) v) zeroSum := by
    ext y
    constructor
    · rintro ⟨hy, h⟩; exact ⟨hy, fun w hw => by rw [← key w y hw hy]; exact h w hw⟩
    · rintro ⟨hy, h⟩; exact ⟨hy, fun w hw => by rw [key w y hw hy]; exact h w hw⟩
  unfold restrictRank
  rw [hrad]

/-- `twoK` is even (a restricted rank of an alternating form; leaf (h)). -/
theorem even_twoK (T : Trio m₁ m₂ m₃) : Even (twoK T) := by
  refine even_restrictRank _ fun v w => ?_
  simp only [contract, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Trio.Sexp, altExtend_swap23']
  ring

theorem restrictRank_le_twoK (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → ℂ)
    (hv : v ∈ zeroSum (F := ℂ)) :
    restrictRank (contract (T.Sexp (F := ℂ)) v) zeroSum ≤ twoK T := by
  classical
  set R := MvPolynomial (Idx m₁ m₂ m₃) ℂ
  set PZ : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R := (projZ ℂ).map MvPolynomial.C
  set Xv : Idx m₁ m₂ m₃ → R := fun u => MvPolynomial.X u
  set CS : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R := fun a b =>
    ∑ u, (PZ *ᵥ Xv) u * MvPolynomial.C (T.Sexp (F := ℂ) u a b)
  set Q := PZᵀ * CS * PZ
  have hmapPZ : ∀ {K : Type} [Field K] [CharZero K] (f : R →+* K),
      PZ.map f = (projZ ℂ).map (f.comp MvPolynomial.C) := fun f => by
    ext a b; rfl
  have hprojmap : ∀ {K : Type} [Field K] (g : ℂ →+* K),
      (projZ ℂ).map g = projZ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) K := fun g => by
    ext a b
    simp only [Matrix.map_apply, projZ, map_sub, apply_ite g, map_one, map_zero, map_inv₀,
      map_natCast]
  have hQmap : ∀ {K : Type} [Field K] [CharZero K] (f : R →+* K),
      Q.map f = (projZ K)ᵀ * (CS.map f) * projZ K := fun f => by
    simp only [Q, Matrix.map_mul, Matrix.transpose_map, hmapPZ f, hprojmap]
  have hCSv : ∀ {K : Type} [Field K] [CharZero K] (f : R →+* K) (a b : Idx m₁ m₂ m₃),
      CS.map f a b = ∑ u, (projZ K *ᵥ fun w => f (Xv w)) u * f (MvPolynomial.C (T.Sexp (F := ℂ) u a b)) := by
    intro K _ _ f a b
    rw [Matrix.map_apply]
    simp only [CS, map_sum, map_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    simp only [mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    rw [← hprojmap (f.comp MvPolynomial.C)]
    rfl
  -- the point
  have hpt : (Q.map (MvPolynomial.eval v)).rank =
      restrictRank (contract (T.Sexp (F := ℂ)) v) zeroSum := by
    rw [restrictRank_zeroSum_eq_rank, hQmap]
    have : CS.map (MvPolynomial.eval v) = contract (T.Sexp (F := ℂ)) v := by
      ext a b
      rw [hCSv]
      have hX : (fun w => (MvPolynomial.eval v) (Xv w)) = v := by
        funext w; simp [Xv]
      rw [hX, projZ_mulVec_of_mem v hv]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      exact MvPolynomial.eval_C _
    rw [this]
  -- the generic point
  have hgen : (Q.map (algebraMap R (Kx m₁ m₂ m₃))).rank = twoK T := by
    rw [twoK, restrictRank_zeroSum_eq_rank, hQmap]
    congr 3
    ext a b
    rw [hCSv]
    simp only [contract]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    · rw [projZ_mulVec_apply]
      simp only [genE, Xv, genPt, div_eq_inv_mul]
      rfl
    · rw [show MvPolynomial.C (T.Sexp (F := ℂ) u a b) = algebraMap ℂ R (T.Sexp (F := ℂ) u a b) from rfl,
        ← IsScalarTower.algebraMap_apply ℂ R (Kx m₁ m₂ m₃)]
      rw [show (algebraMap ℂ (Kx m₁ m₂ m₃)) = (algebraMap ℂ (Kx m₁ m₂ m₃) : ℂ →+* _) from rfl,
        Trio.Sexp, Trio.Sexp, map_altExtend]
      congr 1
  rw [← hpt, ← hgen]
  exact rank_eval_le_genRank Q v

end Fuchs
