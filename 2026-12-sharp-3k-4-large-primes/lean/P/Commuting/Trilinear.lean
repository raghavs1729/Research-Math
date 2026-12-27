import P.Commuting.Core
import P.Commuting.PfFactor
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Commuting operators of an alternating trilinear form (commuting.md l.1–44)

`T` alternating trilinear on a finite-dimensional `D`, `x` with `T x` of maximal rank, `N = ker (T x)`, `C` a
complement of `N` (it stands for the quotient `D / N`). `op` is `h ↦ A_h` on `C`:
`T x (A_h u) v = T h u v`. Proved: `T u h k = 0` for `h, k ∈ N` (`kills_kernel`), the operators commute
(`op_commute`), are self-adjoint for `T x`, and `A_x = 1`.
-/

open Module Matrix

namespace CommutingOps

variable {K D : Type*} [Field K] [AddCommGroup D] [Module K D] [FiniteDimensional K D]

/-- alternating trilinear form -/
structure IsAlt3 (T : D →ₗ[K] D →ₗ[K] D →ₗ[K] K) : Prop where
  h12 : ∀ u v, T u u v = 0
  h23 : ∀ u v, T u v v = 0

omit [FiniteDimensional K D] in
theorem IsAlt3.swap12 {T : D →ₗ[K] D →ₗ[K] D →ₗ[K] K} (hT : IsAlt3 T) (u v w : D) :
    T v u w = -T u v w := by
  have := hT.h12 (u + v) w
  simp only [map_add, LinearMap.add_apply, hT.h12, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left this

omit [FiniteDimensional K D] in
theorem IsAlt3.swap23 {T : D →ₗ[K] D →ₗ[K] D →ₗ[K] K} (hT : IsAlt3 T) (u v w : D) :
    T u w v = -T u v w := by
  have := hT.h23 u (v + w)
  simp only [map_add, LinearMap.add_apply, hT.h23, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left this

theorem altGram_mulVec_repr {ι : Type*} [Fintype ι] (B : D →ₗ[K] D →ₗ[K] K) (b : Basis ι K D) (k : D)
    (i : ι) : (altGram B b *ᵥ b.repr k) i = B (b i) k := by
  conv_rhs => rw [← b.sum_repr k, map_sum]
  simp only [mulVec, dotProduct, altGram, of_apply, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem rank_altGram_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (B : D →ₗ[K] D →ₗ[K] K)
    (b : Basis ι K D) : (altGram B b).rank = finrank K (LinearMap.range B) := by
  have h1 : (altGram B b)ᵀ = LinearMap.toMatrix b b.dualBasis B := by
    ext i j
    simp [altGram, LinearMap.toMatrix_apply]
  rw [← rank_transpose, h1, Matrix.rank_eq_finrank_range_toLin _ b.dualBasis b, Matrix.toLin_toMatrix]

omit [FiniteDimensional K D] in
theorem alt_swap' {B : D →ₗ[K] D →ₗ[K] K} (hB : ∀ u, B u u = 0) (u v : D) : B v u = -B u v := by
  have := hB (u + v)
  simp only [map_add, LinearMap.add_apply, hB, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left this

/-- two alternating forms with `rank (A₀ + s A₁) ≤ rank A₀` for all `s`: `A₁` vanishes on `ker A₀`, and the
second-order term `A₀(w, w')`, `A₀ w = A₁ h`, `A₀ w' = A₁ k`, vanishes -/
theorem core_pencil [CharZero K] {A0 A1 : D →ₗ[K] D →ₗ[K] K} (h0 : ∀ u, A0 u u = 0) (h1 : ∀ u, A1 u u = 0)
    (hmax : ∀ s : K, finrank K (LinearMap.range (A0 + s • A1)) ≤ finrank K (LinearMap.range A0))
    {h k : D} (hh : A0 h = 0) (hk : A0 k = 0) :
    A1 h k = 0 ∧ ∀ w w', A0 w = A1 h → A0 w' = A1 k → A0 w w' = 0 := by
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  set N := LinearMap.ker A0 with hN
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl N
  let bC := finBasis K C
  let bN := finBasis K N
  let b := (bC.prod bN).map (Submodule.prodEquivOfIsCompl C N hC.symm)
  have hbl : ∀ i, b (Sum.inl i) = (bC i : D) := by
    intro i; simp [b, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply]
  have hbr : ∀ i, b (Sum.inr i) = (bN i : D) := by
    intro i; simp [b, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply]
  have hNr : ∀ v n, n ∈ N → A0 v n = 0 := by
    intro v n hn
    rw [alt_swap' h0 n, LinearMap.mem_ker.1 hn, LinearMap.zero_apply, neg_zero]
  have hskew0 : (altGram A0 b)ᵀ = -altGram A0 b := by ext i j; exact alt_swap' h0 _ _
  have hskew1 : (altGram A1 b)ᵀ = -altGram A1 b := by ext i j; exact alt_swap' h1 _ _
  -- expansion of `A0 v w` in the coordinates of `C`
  have hexp : ∀ v w, A0 v w = ∑ i, b.repr w (Sum.inl i) * A0 v (b (Sum.inl i)) := by
    intro v w
    conv_lhs => rw [← b.sum_repr w, map_sum, Fintype.sum_sum_type]
    rw [add_eq_left.2]
    · exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    · exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hNr _ _ (by rw [hbr]; exact (bN i).2), smul_zero]
  have hdet : ((altGram A0 b).submatrix Sum.inl Sum.inl).det ≠ 0 := by
    intro hd0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd0
    apply hv0
    set w : C := ∑ i, v i • bC i
    have hrepr : ∀ i, b.repr (w : D) (Sum.inl i) = v i := by
      intro i
      have : (w : D) = ∑ i, v i • b (Sum.inl i) := by simp [w, hbl]
      rw [this]; simp [Finsupp.single_apply]
    have hw1 : ∀ i, A0 (b (Sum.inl i)) w = 0 := by
      intro i
      rw [hexp]
      have := congrFun hv i
      simp only [mulVec, dotProduct, submatrix_apply, altGram, of_apply, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => by rw [hrepr, mul_comm]
    have h2 : (w : D) ∈ N := by
      rw [LinearMap.mem_ker]
      refine b.ext fun i => ?_
      rcases i with i | i
      · rw [alt_swap' h0 (b (Sum.inl i)), hw1, neg_zero]; rfl
      · rw [hNr _ _ (by rw [hbr]; exact (bN i).2)]; rfl
    have h3 : (w : D) = 0 := (Submodule.disjoint_def.1 hC.disjoint) _ h2 w.2
    funext i
    rw [← hrepr i, h3]; simp
  have hrk : ∀ B : D →ₗ[K] D →ₗ[K] K, (altGram B b).rank = finrank K (LinearMap.range B) := fun B => rank_altGram_basis B b
  have hcard : Fintype.card (Fin (finrank K C)) = (altGram A0 b).rank := by
    rw [hrk, Fintype.card_fin]
    have e1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 := LinearMap.finrank_range_add_finrank_ker A0
    rw [← hN] at h2
    omega
  have hker : ∀ g, A0 g = 0 → altGram A0 b *ᵥ b.repr g = 0 := by
    intro g hg; funext i
    rw [altGram_mulVec_repr, hNr _ _ (LinearMap.mem_ker.2 hg)]; rfl
  have hcore := CommutingCore.core (altGram A0 b) (altGram A1 b) hskew0 hskew1 Sum.inl Sum.inl hdet
    hcard (fun s => by
      have : altGram A0 b + s • altGram A1 b = altGram (A0 + s • A1) b := by
        ext i j; simp [altGram]
      rw [this, hrk, hrk]; exact hmax _) (b.repr h) (b.repr k) (hker h hh) (hker k hk)
  obtain ⟨c1, c2⟩ := hcore
  have hf1 : (altGram A1 b *ᵥ b.repr k : _ → K) = fun i => A1 (b i) k :=
    funext fun i => altGram_mulVec_repr _ b k i
  have hf2 : (altGram A1 b *ᵥ b.repr h : _ → K) = fun i => A1 (b i) h :=
    funext fun i => altGram_mulVec_repr _ b h i
  refine ⟨?_, fun w w' hw hw' => ?_⟩
  · rw [hf1] at c1
    rw [← c1]
    conv_lhs => rw [← b.sum_repr h, map_sum, LinearMap.sum_apply]
    simp [dotProduct]
  · rw [hf1, hf2] at c2
    have hinv : ((altGram A0 b).submatrix Sum.inl Sum.inl)⁻¹ *ᵥ (fun j => A1 (b (Sum.inl j)) k) =
        fun i => b.repr w' (Sum.inl i) := by
      have : (fun j => A1 (b (Sum.inl j)) k) =
          (altGram A0 b).submatrix Sum.inl Sum.inl *ᵥ fun i => b.repr w' (Sum.inl i) := by
        funext j
        rw [alt_swap' h1 k, ← hw', ← alt_swap' h0 w', hexp]
        simp only [mulVec, dotProduct, submatrix_apply, altGram, of_apply]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [this, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
    rw [hinv] at c2
    rw [hexp, ← neg_eq_zero, ← c2, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = A1 (b (Sum.inl j)) h * _
    rw [alt_swap' h1 h (b (Sum.inl j)), ← hw]; ring

/-- the two facts behind the operators: `T u` vanishes on the kernel, and the second-order term vanishes -/
theorem core_abs [CharZero K] {T : D →ₗ[K] D →ₗ[K] D →ₗ[K] K} (hT : IsAlt3 T) {x : D}
    (hmax : ∀ y, finrank K (LinearMap.range (T y)) ≤ finrank K (LinearMap.range (T x)))
    (u : D) {h k : D} (hh : T x h = 0) (hk : T x k = 0) :
    T u h k = 0 ∧ ∀ w w', T x w = T u h → T x w' = T u k → T x w w' = 0 :=
  core_pencil (hT.h23 x) (hT.h23 u) (fun s => by rw [← map_smul, ← map_add]; exact hmax _) hh hk

section op

variable [CharZero K] {T : D →ₗ[K] D →ₗ[K] D →ₗ[K] K} (hT : IsAlt3 T) {x : D}
  (hmax : ∀ y, finrank K (LinearMap.range (T y)) ≤ finrank K (LinearMap.range (T x)))
  {C : Submodule K D} (hC : IsCompl (LinearMap.ker (T x)) C)

/-- the form `T x` on the complement `C` -/
def baseForm (T : D →ₗ[K] D →ₗ[K] D →ₗ[K] K) (x : D) (C : Submodule K D) : LinearMap.BilinForm K C :=
  (T x).domRestrict₁₂ C C

omit [FiniteDimensional K D] [CharZero K] in
theorem baseForm_apply (u v : C) : baseForm T x C u v = T x u v := rfl

include hT hmax in
/-- `Ω_u` vanishes on the kernel -/
theorem kills_kernel (u : D) {h k : D} (hh : T x h = 0) (hk : T x k = 0) : T h k u = 0 := by
  rw [hT.swap23, hT.swap12, (core_abs hT hmax u hh hk).1]; simp

omit [FiniteDimensional K D] [CharZero K] in
include hT hC in
theorem ker_baseForm : LinearMap.ker (baseForm T x C) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro u hu
  have h1 : T x u = 0 := by
    ext v
    obtain ⟨n, hn, c, hc, rfl⟩ := Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top : v ∈ _ ⊔ C)
    have h2 := LinearMap.congr_fun hu ⟨c, hc⟩
    rw [baseForm_apply] at h2
    rw [map_add, h2, hT.swap23, LinearMap.mem_ker.1 hn]; simp
  exact Subtype.ext ((Submodule.disjoint_def.1 hC.disjoint) _ h1 u.2)

/-- `T x` identifies `C` with its dual -/
noncomputable def baseEquiv : C ≃ₗ[K] Dual K C :=
  LinearEquiv.ofInjectiveOfFinrankEq (baseForm T x C) (LinearMap.ker_eq_bot.1 (ker_baseForm hT hC))
    (Subspace.dual_finrank_eq).symm

/-- the operators `h ↦ A_h` on `C`, for `h` in the kernel -/
noncomputable def op : LinearMap.ker (T x) →ₗ[K] End K C where
  toFun h := (baseEquiv hT hC).symm.toLinearMap ∘ₗ (T h).domRestrict₁₂ C C
  map_add' h k := by
    refine LinearMap.ext fun u => ?_
    show (baseEquiv hT hC).symm _ = (baseEquiv hT hC).symm _ + (baseEquiv hT hC).symm _
    rw [← map_add]; congr 1; ext v; simp; rfl
  map_smul' c h := by
    refine LinearMap.ext fun u => ?_
    show (baseEquiv hT hC).symm _ = c • (baseEquiv hT hC).symm _
    rw [← map_smul]; congr 1; ext v; simp; rfl

omit [CharZero K] in
theorem op_spec (h : LinearMap.ker (T x)) (u v : C) : baseForm T x C (op hT hC h u) v = T h u v := by
  have : (baseEquiv hT hC) (op hT hC h u) = (T h).domRestrict₁₂ C C u := by simp [op]
  exact LinearMap.congr_fun this v

omit [CharZero K] in
theorem op_selfAdj (h : LinearMap.ker (T x)) (u v : C) :
    baseForm T x C (op hT hC h u) v = baseForm T x C u (op hT hC h v) := by
  have h1 : baseForm T x C u (op hT hC h v) = -baseForm T x C (op hT hC h v) u := hT.swap23 _ _ _
  rw [h1, op_spec, op_spec, hT.swap23]

include hmax in
/-- `T x (A_h u) = T h u` on all of `D` -/
theorem op_spec' (h : LinearMap.ker (T x)) (u : C) : T x (op hT hC h u) = T h u := by
  ext v
  obtain ⟨n, hn, c, hc, rfl⟩ := Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top : v ∈ _ ⊔ C)
  have h1 := op_spec hT hC h u ⟨c, hc⟩
  rw [baseForm_apply] at h1
  rw [map_add, map_add, h1, hT.swap23, LinearMap.mem_ker.1 hn, hT.swap23 h.1 n,
    kills_kernel hT hmax _ h.2 (LinearMap.mem_ker.1 hn)]
  simp

include hmax in
theorem op_commute (h k : LinearMap.ker (T x)) : Commute (op hT hC h) (op hT hC k) := by
  set ω := baseForm T x C
  have hdiag : ∀ u, ω (op hT hC h u) (op hT hC k u) = 0 := by
    intro u
    have := (core_abs hT hmax u h.2 k.2).2 (-(op hT hC h u : D)) (-(op hT hC k u : D))
      (by rw [map_neg, op_spec' hT hmax hC]; ext v; simp [hT.swap12 u h.1])
      (by rw [map_neg, op_spec' hT hmax hC]; ext v; simp [hT.swap12 u k.1])
    have h2 : T x (op hT hC h u) (op hT hC k u) = 0 := by simpa using this
    exact h2
  have hpol : ∀ u v, ω (op hT hC h u) (op hT hC k v) = -ω (op hT hC h v) (op hT hC k u) := by
    intro u v
    have := hdiag (u + v)
    simp only [map_add, LinearMap.add_apply, hdiag, zero_add, add_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  refine LinearMap.ext fun u => LinearMap.ker_eq_bot.1 (ker_baseForm hT hC) (LinearMap.ext fun v => ?_)
  show ω (op hT hC h (op hT hC k u)) v = ω (op hT hC k (op hT hC h u)) v
  have h1 : ω (op hT hC h (op hT hC k u)) v = ω (op hT hC k u) (op hT hC h v) := op_selfAdj hT hC h _ _
  have h2 : ω (op hT hC k (op hT hC h u)) v = ω (op hT hC h u) (op hT hC k v) := op_selfAdj hT hC k _ _
  rw [h1, h2, hpol u v]
  exact hT.swap23 _ _ _

omit [CharZero K] in
theorem op_self : op hT hC ⟨x, by rw [LinearMap.mem_ker]; ext v; exact hT.h12 x v⟩ = 1 := by
  refine LinearMap.ext fun u => LinearMap.ker_eq_bot.1 (ker_baseForm hT hC) (LinearMap.ext fun v => ?_)
  exact op_spec hT hC _ u v

end op

end CommutingOps
