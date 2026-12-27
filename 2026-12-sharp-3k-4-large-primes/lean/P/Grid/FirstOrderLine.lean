import P.Poly.GenericRank
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Grid/FirstOrderLine — kernel projections on a moving line, at first order

`first_order_line`: let `B(t) = B₀ + t B₁` have maximal rank at `t = 0`, and suppose that for all but
finitely many `t` the projection `π` (a `3 × n` matrix) of every kernel vector of `B(t)` is parallel to
`N(t)` (a polynomial vector). Then every first-order kernel vector (`B₀ y = 0`,
`B₀ ẏ + B₁ y = 0`) satisfies `πẏ × N(0) + πy × N'(0) = 0`.

Proof: from `z(t) = y + t ẏ` (`B(t) z(t) = t² B₁ ẏ`) and a nonzero maximal minor `S(t)` of `B(t)`
(rows `I`, columns `J`), the polynomial vector `Ỹ = det S · z − t² · J(adj S · (B₁ẏ)_I)` kills the rows
`I`, hence (rank) all rows, for all but finitely many `t`; so `πỸ × N ≡ 0`, and its derivative at `0`
is `det S(0) · (πẏ × N(0) + πy × N'(0)) + det' S(0) · (πy × N(0))`, with `πy × N(0) = 0` from the value
at `0`. This replaces the "rational local sections" of the line argument.
-/

open Polynomial Matrix

noncomputable section

namespace Circle.Grid

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- rows of a matrix of rank `≤ ρ` are combinations of `ρ` rows with a nonzero minor -/
theorem mulVec_eq_zero_of_rows (M : Matrix n n ℂ) {ρ : ℕ} (I J : Fin ρ → n)
    (hdet : (M.submatrix I J).det ≠ 0) (hrank : M.rank ≤ ρ) (v : n → ℂ)
    (hv : ∀ k, (M *ᵥ v) (I k) = 0) : M *ᵥ v = 0 := by
  classical
  have hsub := linearIndependent_rows_of_det_ne_zero hdet
  let f : (n → ℂ) →ₗ[ℂ] (Fin ρ → ℂ) := LinearMap.funLeft ℂ ℂ J
  have hli : LinearIndependent ℂ (fun k => M.row (I k)) :=
    LinearIndependent.of_comp f (by convert hsub using 1; funext k; rfl)
  set W := Submodule.span ℂ (Set.range fun k => M.row (I k))
  have hW : Module.finrank ℂ W = ρ := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hle : W ≤ Submodule.span ℂ (Set.range M.row) :=
    Submodule.span_mono (Set.range_subset_iff.2 fun k => ⟨I k, rfl⟩)
  have heq : W = Submodule.span ℂ (Set.range M.row) := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [Matrix.finrank_span_range_row, hW]; exact hrank
  let ψ : (n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun w => w ⬝ᵥ v
      map_add' := fun a b => add_dotProduct a b v
      map_smul' := fun c a => smul_dotProduct c a v }
  have hWker : W ≤ LinearMap.ker ψ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hv k
  funext i
  have : M.row i ∈ W := by rw [heq]; exact Submodule.subset_span ⟨i, rfl⟩
  exact hWker this

/-- evaluation of a polynomial vector -/
def evV {ι : Type*} (t : ℂ) (v : ι → ℂ[X]) : ι → ℂ := fun i => (v i).eval t

/-- derivative of a polynomial vector -/
def derV {ι : Type*} (v : ι → ℂ[X]) : ι → ℂ[X] := fun i => (v i).derivative

omit [DecidableEq n] in
theorem evV_mulVec {m : Type*} (A : Matrix m n ℂ[X]) (v : n → ℂ[X]) (t : ℂ) :
    evV t (A *ᵥ v) = A.map (eval t) *ᵥ evV t v := by
  funext i; simp [evV, mulVec, dotProduct, eval_finsetSum]

omit [DecidableEq n] in
theorem derV_mulVec_C {m : Type*} (A : Matrix m n ℂ) (v : n → ℂ[X]) :
    derV (A.map C *ᵥ v) = A.map C *ᵥ derV v := by
  funext i; simp [derV, mulVec, dotProduct]

theorem evV_cross (a b : Fin 3 → ℂ[X]) (t : ℂ) : evV t (a ⨯₃ b) = evV t a ⨯₃ evV t b := by
  funext l; fin_cases l <;> simp [evV, cross_apply]

theorem evV_add {ι : Type*} (t : ℂ) (a b : ι → ℂ[X]) : evV t (a + b) = evV t a + evV t b := by
  funext i; simp [evV]

theorem derV_cross (a b : Fin 3 → ℂ[X]) : derV (a ⨯₃ b) = derV a ⨯₃ b + a ⨯₃ derV b := by
  funext l; fin_cases l <;> simp [derV, cross_apply, derivative_mul] <;> ring

/-- embedding of `J`-coordinates -/
def Jemb {ρ : ℕ} (J : Fin ρ → n) (c : Fin ρ → ℂ[X]) : n → ℂ[X] :=
  fun v => ∑ k, if J k = v then c k else 0

theorem mulVec_Jemb {m : Type*} {ρ : ℕ} (A : Matrix m n ℂ[X]) (J : Fin ρ → n) (c : Fin ρ → ℂ[X])
    (i : m) : (A *ᵥ Jemb J c) i = (A.submatrix id J *ᵥ c) i := by
  simp only [mulVec, dotProduct, Jemb, Finset.mul_sum, submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_ite]

theorem first_order_line (B₀ B₁ : Matrix n n ℂ) (Pm : Matrix (Fin 3) n ℂ) (N : Fin 3 → ℂ[X])
    (bad : Finset ℂ) (hmax : ∀ t : ℂ, (B₀ + t • B₁).rank ≤ B₀.rank)
    (hline : ∀ t ∉ bad, ∀ z, (B₀ + t • B₁) *ᵥ z = 0 → (Pm *ᵥ z) ⨯₃ evV t N = 0)
    (y yd : n → ℂ) (hy : B₀ *ᵥ y = 0) (hyd : B₀ *ᵥ yd + B₁ *ᵥ y = 0) :
    (Pm *ᵥ yd) ⨯₃ evV 0 N + (Pm *ᵥ y) ⨯₃ evV 0 (derV N) = 0 := by
  classical
  obtain ⟨I, J, hdet⟩ := CirclePlan.Poly.exists_submatrix_det_ne_zero B₀
  set Bp : Matrix n n ℂ[X] := B₀.map C + (X : ℂ[X]) • B₁.map C
  have hBp : ∀ t, Bp.map (eval t) = B₀ + t • B₁ := by
    intro t; ext i j; simp [Bp]; ring
  set Sp := Bp.submatrix I J
  set δ := Sp.det
  have hδ : ∀ t, δ.eval t = ((B₀ + t • B₁).submatrix I J).det := by
    intro t
    have := RingHom.map_det (evalRingHom t) Sp
    rw [coe_evalRingHom] at this
    rw [this, ← hBp t]; rfl
  have hδ0 : δ.eval 0 ≠ 0 := by rw [hδ]; simpa using hdet
  set zp : n → ℂ[X] := fun v => C (y v) + X * C (yd v)
  set w : Fin B₀.rank → ℂ[X] := fun k => C ((B₁ *ᵥ yd) (I k))
  set Yp : n → ℂ[X] := fun v => δ * zp v - X ^ 2 * Jemb J (adjugate Sp *ᵥ w) v
  -- `B(t) z(t) = t² B₁ ẏ`
  have hBz : ∀ i, (Bp *ᵥ zp) i = X ^ 2 * C ((B₁ *ᵥ yd) i) := by
    intro i
    apply Polynomial.funext
    intro t
    have e := congrFun (evV_mulVec Bp zp t) i
    simp only [evV] at e
    rw [e, hBp]
    have hz : evV t zp = y + t • yd := by funext j; simp [evV, zp]; ring
    rw [hz, Matrix.add_mulVec, mulVec_add, mulVec_add, hy, smul_mulVec, mulVec_smul, mulVec_smul]
    have e1 := congrFun hyd i
    simp only [Pi.add_apply, Pi.zero_apply] at e1
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, eval_mul, eval_pow, eval_X,
      eval_C, Matrix.smul_mulVec]
    linear_combination t * e1
  -- rows `I` vanish identically
  have hrows : ∀ k, (Bp *ᵥ Yp) (I k) = 0 := by
    intro k
    have hlin : Bp *ᵥ Yp = δ • (Bp *ᵥ zp) - (X : ℂ[X]) ^ 2 • (Bp *ᵥ Jemb J (adjugate Sp *ᵥ w)) := by
      have : Yp = δ • zp - (X : ℂ[X]) ^ 2 • Jemb J (adjugate Sp *ᵥ w) := by
        funext v; simp [Yp]
      rw [this, mulVec_sub, mulVec_smul, mulVec_smul]
    rw [hlin, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hBz, mulVec_Jemb]
    have : (Bp.submatrix id J *ᵥ (adjugate Sp *ᵥ w)) (I k) = (Sp *ᵥ (adjugate Sp *ᵥ w)) k := by
      simp [Sp, mulVec, dotProduct]
    rw [this, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply]
    simp only [smul_eq_mul, w]
    ring
  -- hence `B(t) Ỹ(t) = 0` off the roots of `det S`
  have hker : ∀ t, δ.eval t ≠ 0 → (B₀ + t • B₁) *ᵥ evV t Yp = 0 := by
    intro t ht
    apply mulVec_eq_zero_of_rows _ I J (by rw [← hδ]; exact ht) (hmax t)
    intro k
    rw [← hBp, ← evV_mulVec]
    simp [evV, hrows k]
  -- the cross product polynomial vanishes identically
  set Φ : Fin 3 → ℂ[X] := (Pm.map C *ᵥ Yp) ⨯₃ N
  have hmapt : ∀ t : ℂ, (Pm.map C).map (eval t) = Pm := by intro t; ext i j; simp
  have hΦt : ∀ t, evV t Φ = (Pm *ᵥ evV t Yp) ⨯₃ evV t N := by
    intro t
    rw [evV_cross, evV_mulVec, hmapt]
  have hΦ : ∀ l, Φ l = 0 := by
    intro l
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hfin : (↑(bad ∪ (δ.roots.toFinset)) : Set ℂ).Finite := Finset.finite_toSet _
    have hδne : δ ≠ 0 := fun h => hδ0 (by rw [h, eval_zero])
    refine Set.Infinite.mono ?_ (Set.Finite.infinite_compl hfin)
    intro t ht
    simp only [Set.mem_compl_iff, Finset.coe_union, Set.mem_union, Finset.mem_coe,
      Multiset.mem_toFinset, mem_roots hδne, IsRoot.def, not_or] at ht
    have := congrFun (hΦt t) l
    rw [hline t ht.1 _ (hker t ht.2)] at this
    exact this
  -- values at `0`
  have hY0 : evV 0 Yp = δ.eval 0 • y := by
    funext v; simp [evV, Yp, zp]
  have hYd0 : evV 0 (derV Yp) = δ.derivative.eval 0 • y + δ.eval 0 • yd := by
    funext v; simp [evV, derV, Yp, zp, derivative_mul]
  have h0 : evV 0 Φ = 0 := by funext l; simp [evV, hΦ l]
  have hd0 : evV 0 (derV Φ) = 0 := by funext l; simp [evV, derV, hΦ l]
  rw [hΦt, hY0, mulVec_smul, LinearMap.map_smul₂] at h0
  have hyN : (Pm *ᵥ y) ⨯₃ evV 0 N = 0 := by
    have := (smul_eq_zero.1 h0).resolve_left hδ0
    exact this
  rw [derV_cross, derV_mulVec_C, evV_add, evV_cross, evV_cross, evV_mulVec, evV_mulVec, hYd0,
    hY0] at hd0
  simp only [hmapt, mulVec_add, mulVec_smul, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, hyN, smul_zero, zero_add, add_zero] at hd0
  rw [← smul_add] at hd0
  exact (smul_eq_zero.1 hd0).resolve_left hδ0

end Circle.Grid
