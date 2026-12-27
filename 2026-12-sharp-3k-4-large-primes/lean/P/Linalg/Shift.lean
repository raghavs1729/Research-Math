import P.Linalg.Components
import P.DiagonalInvariant

/-!
# Linalg/Shift — the product-dimension estimate (8) (B2.13 + B2.14, gradientoverlap.md l.292–323)

`ShiftBoundStmt`: for `U ⊆ F^S`, if `U²` (span of pointwise products) contains no coordinate unit
vector and `d` is injective, then `2 dim U ≤ dim U² + (dim (U² + d·U²) − dim U²)`.

Proof. Columns `a_s ∈ Fⁿ` of a basis of `U`; `U²` is the image of `c ↦ (⟨c, a_s ⊗ a_s⟩)_s`, and its
restriction to a set `C` of coordinates has dimension `dim span {a_s ⊗ a_s : s ∈ C}` (row rank =
column rank). A good partition (`Comp.exists_good`) of the nonzero columns splits `U²` into the
coordinate pieces `Y_Γ` (directness gives `U² = ⨆ Y_Γ` by dimensions). No `Y_Γ` is `d`-invariant
(it would contain a unit vector, leaf (f) `exists_single_mem`), so `dim (U² + dU²) − dim U²` is at
least the number of blocks; and `dim U² = Σ dim VQ Γ ≥ Σ (2 dim VA Γ − 1) ≥ 2 dim U − #blocks`.
-/

open Matrix Module

noncomputable section

namespace Circle

namespace Shift

open Circle.Comp Circle.Merge

variable {F : Type*} [Field F] {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}

/-- pairing a coefficient tensor with the tensor squares of the columns -/
def Psi (a : S → Fin n → F) : (Fin n × Fin n → F) →ₗ[F] (S → F) where
  toFun c := fun s => ∑ ij, c ij * sqv (a s) ij
  map_add' c c' := by ext s; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by ext s; simp [Finset.mul_sum, mul_assoc]

/-- restriction to a set of coordinates -/
def restr (C : Finset S) : (S → F) →ₗ[F] (S → F) where
  toFun f := fun s => if s ∈ C then f s else 0
  map_add' f g := by ext s; by_cases h : s ∈ C <;> simp [h]
  map_smul' r f := by ext s; by_cases h : s ∈ C <;> simp [h]

/-- extension by zero -/
def extZero (C : Finset S) : (C → F) →ₗ[F] (S → F) where
  toFun g := fun s => if h : s ∈ C then g ⟨s, h⟩ else 0
  map_add' f g := by ext s; by_cases h : s ∈ C <;> simp [h]
  map_smul' r f := by ext s; by_cases h : s ∈ C <;> simp [h]

omit [Fintype S] in
theorem extZero_injective (C : Finset S) : Function.Injective (extZero (F := F) C) := by
  intro f g h
  funext t
  have := congrFun h t.1
  simpa [extZero, t.2] using this

theorem finrank_range_restr_Psi (a : S → Fin n → F) (C : Finset S) :
    finrank F (LinearMap.range ((restr C).comp (Psi a))) =
      finrank F (spanOf (F := F) (fun s => sqv (a s)) C) := by
  set G : Matrix C (Fin n × Fin n) F := Matrix.of fun t ij => sqv (a t.1) ij
  have hcomp : (restr C).comp (Psi a) = (extZero C).comp G.mulVecLin := by
    apply LinearMap.ext
    intro c
    ext s
    by_cases h : s ∈ C
    · simp [restr, extZero, Psi, h, G, mulVec, dotProduct, mul_comm]
    · simp [restr, extZero, Psi, h]
  rw [hcomp, LinearMap.range_comp]
  rw [(Submodule.equivMapOfInjective _ (extZero_injective C) _).finrank_eq.symm,
    finrank_range_mulVecLin, ← finrank_span_range_row]
  rw [spanOf, Set.image_eq_range]
  rfl

omit [Fintype S] [DecidableEq S] in
/-- `U²` is the image of `Psi` for the columns of a basis -/
theorem sqSpan_eq_range (U : Submodule F (S → F)) (b : Basis (Fin n) F U) :
    sqSpan U = LinearMap.range (Psi fun s i => (b i : S → F) s) := by
  set a : S → Fin n → F := fun s i => (b i : S → F) s
  have hPsi : ∀ c, Psi a c = ∑ ij : Fin n × Fin n, c ij • ((b ij.1 : S → F) * (b ij.2 : S → F)) := by
    intro c; ext s
    simp [Psi, sqv, a, Finset.sum_apply]
  apply le_antisymm
  · rw [sqSpan, Submodule.span_le]
    rintro _ ⟨f, hf, g, hg, rfl⟩
    refine ⟨fun ij => b.repr ⟨f, hf⟩ ij.1 * b.repr ⟨g, hg⟩ ij.2, ?_⟩
    rw [hPsi]
    have hf' := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    have hg' := congrArg Subtype.val (b.sum_repr ⟨g, hg⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hf' hg'
    conv_rhs => rw [← hf', ← hg']
    rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, mul_smul]
  · rintro _ ⟨c, rfl⟩
    rw [hPsi]
    exact Submodule.sum_mem _ fun ij _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, (b ij.1).2, _, (b ij.2).2, rfl⟩)

/-- vectors supported on `C` -/
def supp (C : Finset S) : Submodule F (S → F) where
  carrier := {f | ∀ s, s ∉ C → f s = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg s hs => by simp [hf s hs, hg s hs]
  smul_mem' := fun c f hf s hs => by simp [hf s hs]

omit [Fintype S] in
theorem finrank_iSup_supp [FiniteDimensional F (S → F)] (Z : Finset S → Submodule F (S → F))
    (J : Finset (Finset S)) (hdisj : ∀ Γ ∈ J, ∀ Γ' ∈ J, Γ ≠ Γ' → Disjoint Γ Γ')
    (hZ : ∀ Γ ∈ J, Z Γ ≤ supp Γ) :
    finrank F (⨆ Γ ∈ J, Z Γ : Submodule F (S → F)) = ∑ Γ ∈ J, finrank F (Z Γ) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert Γ₀ J hΓ₀ ih =>
    have ih' := ih (fun Γ h Γ' h' hne => hdisj Γ (Finset.mem_insert_of_mem h) Γ'
      (Finset.mem_insert_of_mem h') hne) (fun Γ h => hZ Γ (Finset.mem_insert_of_mem h))
    rw [Finset.iSup_insert, Finset.sum_insert hΓ₀, ← ih']
    have hrest : (⨆ Γ ∈ J, Z Γ) ≤ supp (J.biUnion id) := by
      refine iSup₂_le fun Γ hΓ f hf s hs => (hZ Γ (Finset.mem_insert_of_mem hΓ)) hf s ?_
      intro hsΓ; exact hs (Finset.mem_biUnion.2 ⟨Γ, hΓ, hsΓ⟩)
    have hinf : Z Γ₀ ⊓ (⨆ Γ ∈ J, Z Γ) = ⊥ := by
      rw [eq_bot_iff]
      rintro f ⟨h1, h2⟩
      rw [Submodule.mem_bot]
      funext s
      by_cases hs : s ∈ Γ₀
      · apply hrest h2 s
        intro hsJ
        obtain ⟨Γ, hΓ, hsΓ⟩ := Finset.mem_biUnion.1 hsJ
        have hne : Γ₀ ≠ Γ := fun h => hΓ₀ (h ▸ hΓ)
        exact Finset.disjoint_left.1 (hdisj Γ₀ (Finset.mem_insert_self _ _) Γ
          (Finset.mem_insert_of_mem hΓ) hne) hs hsΓ
      · exact hZ Γ₀ (Finset.mem_insert_self _ _) h1 s hs
    have := Submodule.finrank_sup_add_finrank_inf_eq (Z Γ₀) (⨆ Γ ∈ J, Z Γ)
    rw [hinf, finrank_bot] at this
    omega

/-- the diagonal map -/
def diagL (d : S → F) : (S → F) →ₗ[F] (S → F) := LinearMap.pi fun s => d s • LinearMap.proj s

omit [Fintype S] [DecidableEq S] in
theorem diagL_apply (d : S → F) (f : S → F) : diagL d f = fun s => d s * f s := by
  ext s; simp [diagL]

/-- **B2.13 + B2.14** (linear algebra), the estimate (8) -/
theorem shift_bound_proof : ShiftBoundStmt := by
  intro F _ S _ _ U d hd hunit
  classical
  set n := finrank F U
  set b := Module.finBasis F U
  set a : S → Fin n → F := fun s i => (b i : S → F) s
  set T : Finset S := Finset.univ.filter (fun s => a s ≠ 0)
  obtain ⟨Ps, hG⟩ := exists_good a T (fun s hs => (Finset.mem_filter.1 hs).2)
  set Q := sqSpan U
  have hQ : Q = LinearMap.range (Psi a) := sqSpan_eq_range U b
  have hsubT : ∀ Γ ∈ Ps, Γ ⊆ T := fun Γ hΓ t ht => (hG.cover t).2 ⟨Γ, hΓ, ht⟩
  -- elements of `Q` vanish off `T`
  have hvan : ∀ c s, s ∉ T → Psi a c s = 0 := by
    intro c s hs
    have : a s = 0 := by simpa [T] using hs
    simp [Psi, sqv, this]
  have hrT : (restr T).comp (Psi a) = Psi a := by
    apply LinearMap.ext; intro c; ext s
    by_cases hs : s ∈ T
    · simp [restr, hs]
    · simp [restr, hs, hvan c s hs]
  have hdimQ : finrank F Q = finrank F (VQ a T) := by
    rw [hQ, ← hrT, finrank_range_restr_Psi]
  -- the coordinate pieces
  set Y : Finset S → Submodule F (S → F) := fun Γ => Q.map (restr Γ)
  have hdimY : ∀ Γ, finrank F (Y Γ) = finrank F (VQ a Γ) := by
    intro Γ
    show finrank F (Q.map (restr Γ)) = _
    rw [hQ, ← LinearMap.range_comp, finrank_range_restr_Psi]
  have hQle : Q ≤ ⨆ Γ ∈ Ps, Y Γ := by
    intro f hf
    have hfT : ∀ s, s ∉ T → f s = 0 := by
      rw [hQ] at hf; obtain ⟨c, rfl⟩ := hf; exact hvan c
    have hsum : f = ∑ Γ ∈ Ps, restr Γ f := by
      funext s
      rw [Finset.sum_apply]
      by_cases hs : s ∈ T
      · obtain ⟨Γ₀, hΓ₀, hsΓ₀⟩ := (hG.cover s).1 hs
        rw [Finset.sum_eq_single Γ₀]
        · simp [restr, hsΓ₀]
        · intro Γ hΓ hne
          have : s ∉ Γ := fun h => Finset.disjoint_left.1 (hG.disj Γ₀ hΓ₀ Γ hΓ (Ne.symm hne))
            hsΓ₀ h
          simp [restr, this]
        · intro h; exact absurd hΓ₀ h
      · rw [hfT s hs]
        symm
        apply Finset.sum_eq_zero
        intro Γ hΓ
        have : s ∉ Γ := fun h => hs (hsubT Γ hΓ h)
        simp [restr, this]
    rw [hsum]
    exact Submodule.sum_mem _ fun Γ hΓ =>
      (le_iSup₂ (f := fun Γ _ => Y Γ) Γ hΓ) (Submodule.mem_map_of_mem hf)
  have hQeq : Q = ⨆ Γ ∈ Ps, Y Γ := by
    apply Submodule.eq_of_le_of_finrank_le hQle
    calc finrank F (⨆ Γ ∈ Ps, Y Γ : Submodule F _) ≤ ∑ Γ ∈ Ps, finrank F (Y Γ) :=
          finrank_biSup_le _ Ps
      _ = ∑ Γ ∈ Ps, finrank F (VQ a Γ) := Finset.sum_congr rfl fun Γ _ => hdimY Γ
      _ = finrank F Q := by rw [hdimQ, hG.direct]
  have hYQ : ∀ Γ ∈ Ps, Y Γ ≤ Q := fun Γ hΓ => hQeq ▸ le_iSup₂ (f := fun Γ _ => Y Γ) Γ hΓ
  -- each piece grows under the shift
  have hYsupp : ∀ Γ, Y Γ ≤ supp Γ := by
    rintro Γ _ ⟨f, -, rfl⟩ s hs
    simp [restr, hs]
  have hgrow : ∀ Γ ∈ Ps, finrank F (Y Γ) + 1 ≤ finrank F (Y Γ ⊔ (Y Γ).map (diagL d) : Submodule F _) := by
    intro Γ hΓ
    have hne : Y Γ ≠ ⊥ := by
      intro h0
      have h1 := hdimY Γ
      rw [h0, finrank_bot] at h1
      obtain ⟨s, hs⟩ := hG.nonempty Γ hΓ
      have hsT := hsubT Γ hΓ hs
      have hx : sqv (a s) ∈ VQ a Γ := Submodule.subset_span ⟨s, hs, rfl⟩
      have hx0 : sqv (a s) ≠ 0 := sqv_ne_zero (Finset.mem_filter.1 hsT).2
      have : VQ a Γ = ⊥ := Submodule.finrank_eq_zero.1 h1.symm
      exact hx0 (by rw [this] at hx; exact (Submodule.mem_bot F).1 hx)
    have hnotinv : ¬ ∀ w ∈ Y Γ, (fun i => d i * w i) ∈ Y Γ := by
      intro hinv
      obtain ⟨i, hi⟩ := exists_single_mem d hd (Y Γ) hinv hne
      exact hunit i (hYQ Γ hΓ hi)
    push Not at hnotinv
    obtain ⟨w, hw, hdw⟩ := hnotinv
    have h1 := finrank_sup_span_singleton (Y Γ) hdw
    have h2 : Submodule.span F {fun i => d i * w i} ⊔ Y Γ ≤ Y Γ ⊔ (Y Γ).map (diagL d) := by
      refine sup_le ?_ le_sup_left
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_sup_right ⟨w, hw, by rw [diagL_apply]⟩
    have := Submodule.finrank_mono h2
    omega
  -- the shifted space contains the direct sum of the grown pieces
  have hZsupp : ∀ Γ ∈ Ps, Y Γ ⊔ (Y Γ).map (diagL d) ≤ supp Γ := by
    intro Γ _
    refine sup_le (hYsupp Γ) ?_
    rintro _ ⟨f, hf, rfl⟩ s hs
    rw [diagL_apply]
    simp [hYsupp Γ hf s hs]
  have hZle : (⨆ Γ ∈ Ps, (Y Γ ⊔ (Y Γ).map (diagL d))) ≤ Q ⊔ Q.map (diagL d) :=
    iSup₂_le fun Γ hΓ => sup_le_sup (hYQ Γ hΓ) (Submodule.map_mono (hYQ Γ hΓ))
  have hZdim := finrank_iSup_supp (fun Γ => Y Γ ⊔ (Y Γ).map (diagL d)) Ps hG.disj hZsupp
  have hshift : finrank F Q + Ps.card ≤ finrank F (Q ⊔ Q.map (diagL d) : Submodule F _) := by
    have h1 := Submodule.finrank_mono hZle
    rw [hZdim] at h1
    have h2 : ∑ Γ ∈ Ps, (finrank F (Y Γ) + 1) ≤
        ∑ Γ ∈ Ps, finrank F (Y Γ ⊔ (Y Γ).map (diagL d) : Submodule F _) :=
      Finset.sum_le_sum hgrow
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h2
    have h3 : ∑ Γ ∈ Ps, finrank F (Y Γ) = finrank F Q := by
      rw [Finset.sum_congr rfl fun Γ _ => hdimY Γ, hdimQ, hG.direct]
    omega
  -- the bound on each block, summed
  have hbd : ∑ Γ ∈ Ps, 2 * finrank F (VA a Γ) ≤ ∑ Γ ∈ Ps, (finrank F (VQ a Γ) + 1) :=
    Finset.sum_le_sum hG.bound
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← hG.direct, ← hdimQ] at hbd
  have hVA : finrank F (VA a T) ≤ ∑ Γ ∈ Ps, finrank F (VA a Γ) :=
    (Submodule.finrank_mono (spanOf_le_iSup a T Ps fun t ht => (hG.cover t).1 ht)).trans
      (finrank_biSup_le _ Ps)
  -- `dim VA T = dim U`
  have hn : finrank F (VA a T) = n := by
    set A : Matrix (Fin n) S F := Matrix.of fun i s => (b i : S → F) s
    have hli : LinearIndependent F A.row := by
      have := b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
      exact this
    have h1 := hli.rank_matrix
    rw [Fintype.card_fin, ← finrank_span_range_col] at h1
    have hsp : VA a T = Submodule.span F (Set.range A.col) := by
      apply le_antisymm
      · exact Submodule.span_mono (by rintro _ ⟨s, -, rfl⟩; exact ⟨s, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨s, rfl⟩
        by_cases hs : a s = 0
        · show a s ∈ _
          rw [hs]; exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩, rfl⟩
    rw [hsp]; exact h1
  have hDQ : Q.map (LinearMap.pi fun s => d s • LinearMap.proj s) = Q.map (diagL d) := rfl
  rw [hDQ]
  omega

end Shift

end Circle
