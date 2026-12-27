import P.Commuting.PfFactor
import P.Commuting.Trilinear
import Mathlib.GroupTheory.CosetCover

/-!
# S45/OpsDet — determinants and weights of the commuting operators of an alternating trilinear form

`T` alternating trilinear on `D`, `x` of maximal rank, `N = ker T x`, `C` a complement, `A_h` the
operators `op` on `C`.
* `exists_minor` — for a spanning family `e` of `D` there are `rank` many indices `a` with
  `det (T h e_{a i} e_{a j}) = det A_h · det (T x e_{a i} e_{a j})` and the last factor nonzero.
* `weight_mem` — if `det A_h = ∏ μ_s(h)^{k_s}` on `N` with linear `μ_s`, `μ_s(x) = 1`, every joint weight
  of `h ↦ A_h` is one of the `μ_s`.
* `quotient_pow` — any endomorphism `B` of `D` representing `T h` agrees with `A_h` modulo `N`.
-/

open Matrix Module Module.End

namespace CommutingOps

variable {K D : Type*} [Field K] [AddCommGroup D] [Module K D] [FiniteDimensional K D] [CharZero K]
  {T : D →ₗ[K] D →ₗ[K] D →ₗ[K] K} (hT : IsAlt3 T) {x : D}
  (hmax : ∀ y, finrank K (LinearMap.range (T y)) ≤ finrank K (LinearMap.range (T x)))
  {C : Submodule K D} (hC : IsCompl (LinearMap.ker (T x)) C)

include hC in
omit [FiniteDimensional K D] [CharZero K] in
theorem exists_proj (v : D) : ∃ c : C, v - c ∈ LinearMap.ker (T x) := by
  obtain ⟨n, hn, c, hc, rfl⟩ := Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top : v ∈ _ ⊔ C)
  exact ⟨⟨c, hc⟩, by simpa using hn⟩

include hT hmax in
theorem kills (h : LinearMap.ker (T x)) (u n : D) (hn : n ∈ LinearMap.ker (T x)) :
    T h u n = 0 ∧ T h n u = 0 := by
  have h1 := kills_kernel hT hmax u h.2 hn
  exact ⟨by rw [hT.swap23, h1, neg_zero], h1⟩

include hmax in
theorem reduce (h : LinearMap.ker (T x)) (u v : D) (c c' : C) (hu : u - c ∈ LinearMap.ker (T x))
    (hv : v - c' ∈ LinearMap.ker (T x)) : T h u v = baseForm T x C (op hT hC h c) c' := by
  rw [op_spec hT hC]
  have h1 := (kills hT hmax h v _ hu).2
  have h2 := (kills hT hmax h c _ hv).1
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
  rw [map_sub, sub_eq_zero] at h2
  rw [h1, h2]

omit [CharZero K] [FiniteDimensional K D] in
theorem det_gram_comp {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : LinearMap.BilinForm K C)
    (B : End K C) (b : Basis ι K C) :
    (altGram (ω ∘ₗ B) b).det = LinearMap.det B * (altGram ω b).det := by
  have hG : altGram (ω ∘ₗ B) b = (LinearMap.toMatrix b b B)ᵀ * altGram ω b := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [altGram, of_apply, LinearMap.comp_apply, transpose_apply, LinearMap.toMatrix_apply]
    conv_lhs => rw [← b.sum_repr (B (b i)), map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]; rfl
  rw [hG, det_mul, det_transpose, LinearMap.det_toMatrix]

include hmax in
theorem exists_minor {I : Type*} [Finite I] (e : I → D) (he : Submodule.span K (Set.range e) = ⊤) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (a : κ → I), Function.Injective a ∧
      Fintype.card κ = finrank K (LinearMap.range (T x)) ∧
      (of fun i j => T x (e (a i)) (e (a j))).det ≠ 0 ∧
      ∀ h : LinearMap.ker (T x), (of fun i j => T h (e (a i)) (e (a j))).det =
        LinearMap.det (op hT hC h) * (of fun i j => T x (e (a i)) (e (a j))).det := by
  classical
  choose c hc using fun i => exists_proj hC (e i)
  have hcs : Submodule.span K (Set.range c) = ⊤ := by
    rw [eq_top_iff]
    rintro w -
    have hp : ∀ v : D, ∃ w ∈ Submodule.span K (Set.range c), v - (w : D) ∈ LinearMap.ker (T x) := by
      intro v
      have hv : v ∈ Submodule.span K (Set.range e) := he ▸ Submodule.mem_top
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨i, rfl⟩ := hv
        exact ⟨c i, Submodule.subset_span ⟨i, rfl⟩, hc i⟩
      | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
      | add u v _ _ hu hv =>
        obtain ⟨u', h1, h2⟩ := hu; obtain ⟨v', h3, h4⟩ := hv
        refine ⟨u' + v', Submodule.add_mem _ h1 h3, ?_⟩
        have := Submodule.add_mem _ h2 h4
        rwa [show u - (u' : D) + (v - v') = u + v - ((u' + v' : C) : D) by push_cast; abel] at this
      | smul r u _ hu =>
        obtain ⟨u', h1, h2⟩ := hu
        refine ⟨r • u', Submodule.smul_mem _ r h1, ?_⟩
        have := Submodule.smul_mem _ r h2
        rwa [smul_sub] at this
    obtain ⟨w', h1, h2⟩ := hp w
    have h3 : (w : D) - w' = 0 :=
      (Submodule.disjoint_def.1 hC.disjoint) _ h2 (Submodule.sub_mem _ w.2 w'.2)
    rwa [Subtype.ext (sub_eq_zero.1 h3)]
  obtain ⟨κ', a', ha', hspan, hli⟩ := exists_linearIndependent' K c
  have : Finite κ' := Finite.of_injective a' ha'
  obtain ⟨n, ⟨en⟩⟩ := Finite.exists_equiv_fin κ'
  let a : Fin n → I := a' ∘ en.symm
  have hli' : LinearIndependent K (c ∘ a) := hli.comp _ en.symm.injective
  have hsp : ⊤ ≤ Submodule.span K (Set.range (c ∘ a)) := by
    have : Set.range (c ∘ a) = Set.range (c ∘ a') := by
      rw [← Function.comp_assoc, en.symm.surjective.range_comp]
    rw [this, hspan, hcs]
  let b : Basis (Fin n) K C := Basis.mk hli' hsp
  have hb : ∀ i, b i = c (a i) := fun i => by simp [b]
  have hx0 : x ∈ LinearMap.ker (T x) := by rw [LinearMap.mem_ker]; ext v; exact hT.h12 x v
  have hop : op hT hC ⟨x, hx0⟩ = 1 := op_self hT hC
  have hg : ∀ h : LinearMap.ker (T x), (of fun i j => T h (e (a i)) (e (a j))) =
      altGram (baseForm T x C ∘ₗ op hT hC h) b := by
    intro h; ext i j
    simp only [altGram, of_apply, hb, LinearMap.comp_apply]
    exact reduce hT hmax hC h _ _ _ _ (hc _) (hc _)
  have hgx : (of fun i j => T x (e (a i)) (e (a j))) = altGram (baseForm T x C) b := by
    have := hg ⟨x, hx0⟩
    rw [hop] at this; exact this
  refine ⟨Fin n, inferInstance, inferInstance, a, ha'.comp en.symm.injective, ?_, ?_, fun h => ?_⟩
  · have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 := LinearMap.finrank_range_add_finrank_ker (T x)
    rw [← finrank_eq_card_basis b]
    omega
  · rw [hgx]
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hv
    have : baseForm T x C (∑ i, v i • b i) = 0 := by
      apply b.ext
      intro j
      have := congrFun hv0 j
      simpa [vecMul, dotProduct, altGram] using this
    rw [← LinearMap.mem_ker, ker_baseForm hT hC, Submodule.mem_bot] at this
    funext i
    exact (Fintype.linearIndependent_iff.1 b.linearIndependent) v this i
  · rw [hg h, hgx, det_gram_comp]

include hmax in
/-- every joint weight occurs among the linear factors of `det A_h` -/
theorem weight_mem [IsAlgClosed K] {n : ℕ} (μ : Fin n → Dual K (LinearMap.ker (T x))) (k : Fin n → ℕ)
    (hx0 : x ∈ LinearMap.ker (T x)) (hμ : ∀ s, μ s ⟨x, hx0⟩ = 1)
    (hdet : ∀ h, LinearMap.det (op hT hC h) = ∏ s, μ s h ^ k s) (χ : JointWeight (op hT hC)) :
    ∃ s, ∀ h, χ.1 h = μ s h := by
  classical
  have hA := op_commute hT hmax hC
  have := finite_jointWeight (op hT hC) hA
  have := Fintype.ofFinite (JointWeight (op hT hC))
  let χ' := JointWeight.toDual (op hT hC) hA χ
  have hx1 : χ' ⟨x, hx0⟩ = 1 := weight_eq_one (op hT hC) (op_self hT hC) χ
  let p : Fin n → Submodule K (LinearMap.ker χ') := fun s =>
    (LinearMap.ker (μ s)).comap (LinearMap.ker χ').subtype
  have hcov : ⋃ s, (p s : Set (LinearMap.ker χ')) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro w
    have h0 : LinearMap.det (op hT hC w.1) = 0 := by
      rw [det_eq_prod _ hA]
      apply Finset.prod_eq_zero (Finset.mem_univ χ)
      have hw : χ.1 w.1 = 0 := w.2
      rw [hw, zero_pow]
      exact fun e => χ.2 (Submodule.finrank_eq_zero.1 e)
    rw [hdet, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact Set.mem_iUnion.2 ⟨s, eq_zero_of_pow_eq_zero hs⟩
  obtain ⟨s, hs⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
  refine ⟨s, fun h => ?_⟩
  have h1 : h - χ' h • ⟨x, hx0⟩ ∈ LinearMap.ker χ' := by
    rw [LinearMap.mem_ker, map_sub, map_smul, hx1, smul_eq_mul, mul_one, sub_self]
  have h2 : (⟨_, h1⟩ : LinearMap.ker χ') ∈ p s := hs ▸ Submodule.mem_top
  have h3 : μ s (h - χ' h • ⟨x, hx0⟩) = 0 := h2
  rw [map_sub, map_smul, hμ, smul_eq_mul, mul_one, sub_eq_zero] at h3
  exact h3.symm

include hmax in
/-- a linear form on whose kernel `det A_h` vanishes is a joint weight -/
theorem weight_of_factor [IsAlgClosed K] (μ : Dual K (LinearMap.ker (T x)))
    (hx0 : x ∈ LinearMap.ker (T x)) (hμ : μ ⟨x, hx0⟩ = 1)
    (hdet : ∀ h, μ h = 0 → LinearMap.det (op hT hC h) = 0) :
    ∃ χ : JointWeight (op hT hC), ∀ h, χ.1 h = μ h := by
  classical
  have hA := op_commute hT hmax hC
  have := finite_jointWeight (op hT hC) hA
  have := Fintype.ofFinite (JointWeight (op hT hC))
  let p : JointWeight (op hT hC) → Submodule K (LinearMap.ker μ) := fun χ =>
    (LinearMap.ker (JointWeight.toDual (op hT hC) hA χ)).comap (LinearMap.ker μ).subtype
  have hcov : ⋃ χ, (p χ : Set (LinearMap.ker μ)) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro w
    have h0 := hdet w.1 w.2
    rw [det_eq_prod _ hA, Finset.prod_eq_zero_iff] at h0
    obtain ⟨χ, -, hχ⟩ := h0
    exact Set.mem_iUnion.2 ⟨χ, eq_zero_of_pow_eq_zero hχ⟩
  obtain ⟨χ, hχ⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
  refine ⟨χ, fun h => ?_⟩
  have h1 : h - μ h • ⟨x, hx0⟩ ∈ LinearMap.ker μ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, hμ, smul_eq_mul, mul_one, sub_self]
  have h2 : (⟨_, h1⟩ : LinearMap.ker μ) ∈ p χ := hχ ▸ Submodule.mem_top
  have h3 : JointWeight.toDual (op hT hC) hA χ (h - μ h • ⟨x, hx0⟩) = 0 := h2
  have h4 : JointWeight.toDual (op hT hC) hA χ ⟨x, hx0⟩ = 1 :=
    weight_eq_one (op hT hC) (op_self hT hC) χ
  rw [map_sub, map_smul, h4, smul_eq_mul, mul_one, sub_eq_zero] at h3
  exact h3

include hmax in
/-- representatives of `T h` on `D` agree with `A_h` modulo `N` -/
theorem quotient_pow (h : LinearMap.ker (T x)) (B : End K D) (hB : ∀ z, T x (B z) = T h z) (c : K)
    (m : ℕ) : (∀ n ∈ LinearMap.ker (T x), ((B - c • LinearMap.id : End K D) ^ m) n ∈ LinearMap.ker (T x)) ∧
      ∀ u : C, ((B - c • LinearMap.id : End K D) ^ m) u - ((((op hT hC h - c • (1 : End K C)) ^ m) u : C) : D) ∈
        LinearMap.ker (T x) := by
  have h1 : ∀ n ∈ LinearMap.ker (T x), (B - c • LinearMap.id : End K D) n ∈ LinearMap.ker (T x) := by
    intro n hn
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ hn)
    rw [LinearMap.mem_ker, hB]
    ext v; exact (kills hT hmax h v n hn).2
  have h1' : ∀ n ∈ LinearMap.ker (T x), ((B - c • LinearMap.id : End K D) ^ m) n ∈ LinearMap.ker (T x) := by
    induction m with
    | zero => intro n hn; simpa using hn
    | succ m ih => intro n hn; rw [pow_succ]; exact ih _ (h1 n hn)
  refine ⟨h1', ?_⟩
  clear h1'
  induction m with
  | zero => intro u; simp
  | succ m ih =>
    intro u
    rw [pow_succ', pow_succ']
    set w := ((B - c • LinearMap.id : End K D) ^ m) (u : D)
    set w' := ((op hT hC h - c • (1 : End K C)) ^ m) u
    have h2 : (B - c • LinearMap.id : End K D) (w - w') ∈ LinearMap.ker (T x) := h1 _ (ih u)
    have h3 : (B - c • LinearMap.id : End K D) (w' : D) - (((op hT hC h - c • (1 : End K C)) w' : C) : D) ∈
        LinearMap.ker (T x) := by
      have : (B - c • LinearMap.id : End K D) (w' : D) - (((op hT hC h - c • (1 : End K C)) w' : C) : D) =
          B w' - ((op hT hC h w' : C) : D) := by
        simp [LinearMap.sub_apply]
      rw [this, LinearMap.mem_ker, map_sub, hB, op_spec' hT hmax hC, sub_self]
    have h4 := Submodule.add_mem _ h2 h3
    rw [map_sub, sub_add_sub_cancel] at h4
    exact h4

end CommutingOps
