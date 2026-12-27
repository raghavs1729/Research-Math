import P.S45.TanGraphChartStmt
import P.S45.AlgBranch
import P.S45.TanGraphAlg

/-!
# S45/TanGraphSpec — specialization tools for `ChartGInput`

* `exists_branches`: `AlgBranchThm` for a finite family indexed by any `Fintype` (relations over `K̄` hold at every
  point of `V` for the branch values).
* `altR`, `contractR`, `zpowR`, `tauR`: `τ_z` and its contractions over any commutative ring, with `z` and `z⁻¹` as
  separate elements, and their images under ring maps (`map_tauR`).
* `tauZ_exp_zt`: `τ_{e^t}(e^{tb}a, e^{tb}b, e^{tb}c) = τ(t)(a, b, c)` entrywise; `mulVec_zt`: the contraction in
  full coordinates is the one in exponential coordinates, rescaled.
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-! ## branches for a finite family -/

/-- **`AlgBranchThm` for any finite index type** (one direction: relations hold at the points of `V`) -/
theorem exists_branches {ι : Type} [Fintype ι] (f : ι → 𝕂) {U : Set (ZX m₁ m₂ m₃ → ℂ)} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∃ F : ι → (ZX m₁ m₂ m₃ → ℂ) → ℂ,
      ∀ P : MvPolynomial (ZX m₁ m₂ m₃ ⊕ ι) ℂ,
        aeval (Sum.elim (fun o => algebraMap (Kzx m₁ m₂ m₃) 𝕂 (genPt o)) f) P = 0 →
          ∀ p ∈ V, eval (Sum.elim p fun i => F i p) P = 0 := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨V, hVU, hVo, hVne, F', -, hF'⟩ := algBranchThm m₁ m₂ m₃ _ (f ∘ e.symm) U hU hne
  refine ⟨V, hVU, hVo, hVne, fun i => F' (e i), fun P hP p hp => ?_⟩
  have h1 : aeval (Sum.elim (fun o => algebraMap (Kzx m₁ m₂ m₃) 𝕂 (genPt o)) (f ∘ e.symm))
      (rename (Sum.map id e) P) = 0 := by
    rw [aeval_rename]
    have : (Sum.elim (fun o => algebraMap (Kzx m₁ m₂ m₃) 𝕂 (genPt o)) (f ∘ e.symm)) ∘ Sum.map id e =
        Sum.elim (fun o => algebraMap (Kzx m₁ m₂ m₃) 𝕂 (genPt o)) f := by
      funext o; rcases o with o | i <;> simp
    rw [this]; exact hP
  have h2 := (hF' (rename (Sum.map id e) P)).2 h1 p hp
  rw [eval_rename] at h2
  have : (Sum.elim p fun i => F' i p) ∘ Sum.map id e = Sum.elim p fun i => F' (e i) p := by
    funext o; rcases o with o | i <;> simp
  rw [this] at h2; exact h2

/-! ## the tensor over a commutative ring -/

section Ring

variable {R : Type*} [CommRing R]

/-- the alternating extension over a commutative ring (`altExtend` needs a field) -/
def altR (g : Fin m₁ → Fin m₂ → Fin m₃ → R) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R
  | Sum.inl i, Sum.inr (Sum.inl j), Sum.inr (Sum.inr k) => g i j k
  | Sum.inl i, Sum.inr (Sum.inr k), Sum.inr (Sum.inl j) => -g i j k
  | Sum.inr (Sum.inl j), Sum.inl i, Sum.inr (Sum.inr k) => -g i j k
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inr k), Sum.inl i => g i j k
  | Sum.inr (Sum.inr k), Sum.inl i, Sum.inr (Sum.inl j) => g i j k
  | Sum.inr (Sum.inr k), Sum.inr (Sum.inl j), Sum.inl i => -g i j k
  | _, _, _ => 0

theorem map_altR {F : Type*} [Field F] (φ : R →+* F) (g : Fin m₁ → Fin m₂ → Fin m₃ → R)
    (a b c : Idx m₁ m₂ m₃) : φ (altR g a b c) = altExtend (fun i j k => φ (g i j k)) a b c := by
  rcases a with i | j | k <;> rcases b with i' | j' | k' <;> rcases c with i'' | j'' | k'' <;>
    simp [altR, altExtend]

/-- contraction in the first slot over a commutative ring -/
def contractR (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x : Idx m₁ m₂ m₃ → R) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R :=
  Matrix.of fun v w => ∑ u, x u * τ u v w

/-- `z^k` from `z` and `z⁻¹` -/
def zpowR (z zi : R) (k : ℤ) : R := if 0 ≤ k then z ^ k.toNat else zi ^ (-k).toNat

theorem map_zpowR {F : Type*} [Field F] (φ : R →+* F) {z zi : R} (h : φ z * φ zi = 1) (k : ℤ) :
    φ (zpowR z zi k) = φ z ^ k := by
  have hz : φ z ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hzi : φ zi = (φ z)⁻¹ := eq_inv_of_mul_eq_one_right h
  unfold zpowR
  split_ifs with hk
  · rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg hk]
  · rw [map_pow, hzi, inv_pow, ← zpow_natCast, ← _root_.zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

/-- `τ_z` over a commutative ring -/
def tauR (T : Trio m₁ m₂ m₃) (z zi : R) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R :=
  altR fun i j k => zpowR z zi (-(T.K i j k))

theorem map_tauR {F : Type*} [Field F] (T : Trio m₁ m₂ m₃) (φ : R →+* F) {z zi : R}
    (h : φ z * φ zi = 1) (a b c : Idx m₁ m₂ m₃) : φ (tauR T z zi a b c) = T.tauZ (φ z) a b c := by
  rw [tauR, map_altR, Trio.tauZ]
  simp only [map_zpowR φ h]

theorem map_contractR {F : Type*} [Field F] (T : Trio m₁ m₂ m₃) (φ : R →+* F) {z zi : R}
    (h : φ z * φ zi = 1) (x : Idx m₁ m₂ m₃ → R) :
    (contractR (tauR T z zi) x).map φ = contract (T.tauZ (φ z)) (φ ∘ x) := by
  ext v w
  simp [contractR, contract, map_sum, map_mul, map_tauR T φ h]

end Ring

/-! ## full and exponential coordinates -/

theorem altExtend_mul_scale {F : Type*} [Field F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F)
    (sc : Idx m₁ m₂ m₃ → F) (a b c : Idx m₁ m₂ m₃) :
    altExtend g a b c * (sc a * sc b * sc c) = altExtend (fun i j k => g i j k *
      (sc (Sum.inl i) * sc (Sum.inr (Sum.inl j)) * sc (Sum.inr (Sum.inr k)))) a b c := by
  rcases a with i | j | k <;> rcases b with i' | j' | k' <;> rcases c with i'' | j'' | k'' <;>
    simp only [altExtend] <;> ring

theorem tauZ_exp_entry (T : Trio m₁ m₂ m₃) (t : ℂ) (a b c : Idx m₁ m₂ m₃) :
    T.tauZ (Complex.exp t) a b c * (Complex.exp (t * (T.startOf a : ℂ)) *
      Complex.exp (t * (T.startOf b : ℂ)) * Complex.exp (t * (T.startOf c : ℂ))) = T.tauExp t a b c := by
  rw [Trio.tauZ, altExtend_mul_scale (fun i j k => Complex.exp t ^ (-(T.K i j k)))
    (fun a => Complex.exp (t * (T.startOf a : ℂ))), Trio.tauExp]
  congr 1
  funext i j k
  simp only [Trio.startOf]
  rw [← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem mulVec_zt (T : Trio m₁ m₂ m₃) (t : ℂ) (x v : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) :
    (contract (T.tauZ (Complex.exp t)) (zt T t x) *ᵥ zt T t v) a * Complex.exp (t * (T.startOf a : ℂ)) =
      (T.Lt t x *ᵥ v) a := by
  simp only [mulVec, dotProduct, contract, zt, Trio.Lt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u _ => ?_
  rw [← tauZ_exp_entry T t u a c]; ring

end TG

end S45

end Circle
