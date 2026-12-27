import P.S5.PsiBasic

/-!
# S5/PsiEven — an alternating matrix over a field of characteristic zero has even rank

Hence `twoR T = 2 r` with `r = twoR T / 2`, the first conjunct of `psi_window` (B5.6).
Proof: on a complement `W` of the kernel, the Gram matrix `G` of `ω(x, y) = x·(N y)` in a basis of `W`
is alternating and invertible (a vector of `W` orthogonal to `W` is orthogonal to everything, hence in
the kernel); `det G = det Gᵀ = det(−G) = (−1)^{dim W} det G` forces `dim W = rank N` even.
-/

open Matrix

noncomputable section

namespace Circle.S5

open Circle

variable {K : Type*} [Field K] [CharZero K] {n : Type*} [Fintype n] [DecidableEq n]

theorem dotProduct_mulVec_self_of_alt (N : Matrix n n K) (hd : ∀ i, N i i = 0)
    (hs : ∀ i j, N j i = -N i j) (x : n → K) : x ⬝ᵥ (N *ᵥ x) = 0 := by
  have key : ∀ G : n → n → K, (∀ a b, G a b = -G b a) → ∑ a, ∑ b, G a b = 0 := by
    intro G hG
    have h : ∑ a, ∑ b, G a b = -∑ a, ∑ b, G a b := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => hG b a
    have h2 : (2 : K) * ∑ a, ∑ b, G a b = 0 := by rw [two_mul]; nth_rewrite 2 [h]; ring
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact key (fun a b => x a * (N a b * x b)) fun a b => by rw [hs a b]; ring

theorem dotProduct_mulVec_swap_of_alt (N : Matrix n n K) (hs : ∀ i j, N j i = -N i j)
    (x y : n → K) : y ⬝ᵥ (N *ᵥ x) = -(x ⬝ᵥ (N *ᵥ y)) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hs b a]; ring

/-- **alternating matrices have even rank** (characteristic zero) -/
theorem even_rank_of_alt (N : Matrix n n K) (hd : ∀ i, N i i = 0) (hs : ∀ i j, N j i = -N i j) :
    Even N.rank := by
  classical
  set f := N.mulVecLin
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  have hr : Module.finrank K W = N.rank := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW
    have h2 := LinearMap.finrank_range_add_finrank_ker f
    rw [← Matrix.finrank_range_mulVecLin]
    change _ = Module.finrank K (LinearMap.range f)
    omega
  set d := Module.finrank K W
  let bW := Module.finBasis K W
  let G : Matrix (Fin d) (Fin d) K := of fun i j => (bW i : n → K) ⬝ᵥ (N *ᵥ (bW j : n → K))
  have hGt : Gᵀ = -G := by
    ext i j
    simp only [G, transpose_apply, of_apply, neg_apply]
    exact dotProduct_mulVec_swap_of_alt N hs _ _
  -- `G` is invertible
  have hdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    set w : W := ∑ j, v j • bW j
    have hwc : (w : n → K) = ∑ j, v j • (bW j : n → K) := by
      simp only [w, Submodule.coe_sum, Submodule.coe_smul]
    have hwW : ∀ i, (bW i : n → K) ⬝ᵥ (N *ᵥ (w : n → K)) = 0 := by
      intro i
      have := congrFun hv i
      rw [hwc, mulVec_sum, dotProduct_sum]
      simp only [mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [Pi.zero_apply] at this
      rw [← this]
      simp only [mulVec, dotProduct, G, of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    -- orthogonal to `W`
    have hW' : ∀ y ∈ W, y ⬝ᵥ (N *ᵥ (w : n → K)) = 0 := by
      intro y hy
      have : (⟨y, hy⟩ : W) = ∑ i, (bW.repr ⟨y, hy⟩ i) • bW i := (bW.sum_repr _).symm
      have hy' := congrArg Subtype.val this
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hy'
      rw [hy', sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_dotProduct, hwW i, smul_zero]
    -- orthogonal to the kernel
    have hK : ∀ y ∈ LinearMap.ker f, y ⬝ᵥ (N *ᵥ (w : n → K)) = 0 := by
      intro y hy
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
      rw [dotProduct_mulVec_swap_of_alt N hs, hy, dotProduct_zero, neg_zero]
    -- orthogonal to everything, so in the kernel
    have hall : ∀ y : n → K, y ⬝ᵥ (N *ᵥ (w : n → K)) = 0 := by
      intro y
      have hy : y ∈ W ⊔ LinearMap.ker f := by rw [hW.symm.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
      rw [add_dotProduct, hW' a ha, hK b hb, add_zero]
    have hNw : N *ᵥ (w : n → K) = 0 := by
      funext k
      have := hall (Pi.single k 1)
      rwa [single_dotProduct, one_mul] at this
    have hwK : (w : n → K) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hNw
    have hw0 : (w : n → K) = 0 := by
      have := Submodule.disjoint_def.mp hW.disjoint _ hwK w.2
      exact this
    have hw0' : w = 0 := Subtype.ext hw0
    have := bW.linearIndependent
    rw [Fintype.linearIndependent_iff] at this
    exact hv0 (funext fun j => this v hw0' j)
  -- `det G = (−1)^d det G`
  have hpar : G.det = (-1) ^ d * G.det :=
    calc G.det = Gᵀ.det := (det_transpose G).symm
      _ = (-G).det := by rw [hGt]
      _ = (-1) ^ d * G.det := by rw [det_neg, Fintype.card_fin]
  rw [← hr]
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow, neg_one_mul] at hpar
  have : (2 : K) * G.det = 0 := by rw [two_mul]; nth_rewrite 1 [hpar]; ring
  exact hdet ((mul_eq_zero.mp this).resolve_left two_ne_zero)

/-- the first conjunct of `psi_window`: `twoR = 2 r` -/
theorem twoR_eq_two_mul (T : Trio m₁ m₂ m₃) : twoR T = 2 * (twoR T / 2) := by
  have h := even_rank_of_alt (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃))
    (fun v => genPt (some v))) (contract_altExtend_alt _ _).1 (contract_altExtend_alt _ _).2
  obtain ⟨k, hk⟩ := h
  show _ = 2 * (_ / 2)
  unfold twoR
  omega

/-- **a nonzero principal minor of order `rank`** for an alternating (skew) matrix: index rows forming a
basis of the row space; the principal submatrix on them is invertible. -/
theorem exists_principal_minor_ne_zero (N : Matrix n n K) (hs : ∀ i j, N j i = -N i j) :
    ∃ a : Fin N.rank → n, Function.Injective a ∧ (N.submatrix a a).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K (fun i : n => N i)
  haveI : Finite κ := hli.finite
  haveI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = N.rank := by
    rw [← finrank_span_eq_card hli, hsp]
    exact N.finrank_span_range_row
  let e : Fin N.rank ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ha.comp e.injective, fun h0 => ?_⟩
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  set u : n → K := fun i => ∑ k, N i (a (e k)) * c k
  have h1 : ∀ l, u (a (e l)) = 0 := fun l => by
    have := congrFun hc l
    simpa [mulVec, dotProduct, u] using this
  have h2 : ∀ i, u i = 0 := by
    intro i
    have hmem : N i ∈ Submodule.span K (Set.range ((fun i : n => N i) ∘ a)) := by
      rw [hsp]; exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
    have hrow : ∀ j, N i j = ∑ k, μ k * N (a k) j := fun j => by
      have := congrFun hμ j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at this
      exact this.symm
    simp only [u, hrow, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : ∑ l, N (a k) (a (e l)) * c l = 0 := by
      have := h1 (e.symm k)
      simpa [u] using this
    simp only [mul_assoc]
    rw [← Finset.mul_sum, hk, mul_zero]
  have h3 : ∑ k, c k • (fun i : n => N i) (a (e k)) = 0 := by
    funext j
    have := h2 j
    simp only [u] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hs (a (e k)) j]; ring
  have hli' := hli.comp e e.injective
  rw [Fintype.linearIndependent_iff] at hli'
  exact hc0 (funext fun k => hli' c (by simpa using h3) k)

end Circle.S5
