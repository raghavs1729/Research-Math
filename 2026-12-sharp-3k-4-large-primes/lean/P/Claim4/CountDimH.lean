import P.Claim4.CountL2a
import P.Claim4.CountRestrict
import P.AltRankEven
import P.Linalg.TensorFacts

/-!
# `count`, step (c): `dim H' = dim H + 1` at the generic point

`Trio.hdim_gen`: at `(genE4, genPt)`, `dim ker M₀ = dim ker (ι_x S|_E) + 1`, from claim (1) (`2r = 2k + 2`), the scalar
test (`2r ≤ rank M₀`), `H ⊆ H'` (response-leaf facts) and parity (both ranks are ranks of alternating forms,
`even_rankOn`): `rank M₀ ∈ [2k+2, 2k+3]` and even, so `rank M₀ = 2k + 2`.
-/

open Module Matrix Claim4 CommutingOps

noncomputable section

namespace Circle.Trio

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

local notation "KE'" => KE m₁ m₂ m₃

theorem simFamily_gen_eq :
    T.simFamily (F := KE') (xE, genPt) = Matrix.toLinearMap₂' KE' T.Mg := by
  rw [Mg, map_add]; rfl

theorem finrank_ker_simFamily_gen :
    finrank KE' (LinearMap.ker (T.simFamily (F := KE') (xE, genPt))) + (T.Mg).rank =
      Fintype.card (Idx m₁ m₂ m₃) := by
  have hk : LinearMap.ker (T.simFamily (F := KE') (xE, genPt)) = LinearMap.ker (T.Mg).mulVecLin := by
    ext w
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact Claim4.mem_ker_iff (T.simFamily (F := KE')) (fun ξ => contract T.Sexp (ξ.1 : Idx m₁ m₂ m₃ → KE') +
      contract Jform ξ.2) (fun ξ => by rw [map_add]; rfl) (ξ₀ := (xE, genPt)) T.Mg_alt w
  rw [hk, ← Matrix.finrank_range_mulVecLin, add_comm, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

theorem even_rank_Mg : Even (T.Mg).rank := by
  have h := even_finrank_sub_finrank_ker (Matrix.toLinearMap₂' KE' T.Mg)
    (fun v => by rw [← simFamily_gen_eq]; exact T.simFamily_alt _ v)
  rw [← simFamily_gen_eq] at h
  have h2 := T.finrank_ker_simFamily_gen
  rw [Module.finrank_fintype_fun_eq_card] at h
  have : Fintype.card (Idx m₁ m₂ m₃) - finrank KE' (LinearMap.ker (T.simFamily (F := KE') (xE, genPt))) =
      (T.Mg).rank := by omega
  rwa [this] at h

theorem dot_alt {F : Type*} [Field F] {M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F} (halt : Mᵀ = -M)
    (a b : Idx m₁ m₂ m₃ → F) : a ⬝ᵥ (M *ᵥ b) = -(b ⬝ᵥ (M *ᵥ a)) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, halt, Matrix.neg_mulVec, neg_dotProduct,
    dotProduct_comm]

/-- `ker (ι_x S|_E)` is `restrictRad` -/
theorem finrank_ker_famE_gen :
    finrank KE' (LinearMap.ker (T.famE (F := KE') xE)) =
      finrank KE' (restrictRad (contract (T.Sexp (F := KE')) genE4) zeroSum) := by
  set M := contract (T.Sexp (F := KE')) genE4
  have halt : Mᵀ = -M := by
    show (contract (T.Sexp (F := KE')) genE4)ᵀ = -contract (T.Sexp (F := KE')) genE4
    rw [Sexp, ← altE_eq, ← contr_eq, contr_altE_transpose]
  have hmap : (LinearMap.ker (T.famE (F := KE') xE)).map (zeroSum : Submodule KE' _).subtype =
      restrictRad M zeroSum := by
    ext y
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨h.2, fun w hw => ?_⟩
      have := LinearMap.congr_fun (LinearMap.mem_ker.1 hh) ⟨w, hw⟩
      rw [famE_apply, tri_apply] at this
      rw [dot_alt halt, neg_eq_zero]
      exact this
    · rintro ⟨hy, hy'⟩
      refine ⟨⟨y, hy⟩, LinearMap.mem_ker.2 (LinearMap.ext fun w => ?_), rfl⟩
      rw [famE_apply, tri_apply, LinearMap.zero_apply]
      have := hy' w w.2
      rw [dot_alt halt, neg_eq_zero] at this
      exact this
  rw [← hmap]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _))

theorem restrictRad_eq_orthogonal (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) KE') :
    restrictRad M zeroSum = (zeroSum : Submodule KE' _) ⊓
      LinearMap.BilinForm.orthogonal (Matrix.toLinearMap₂' KE' M) zeroSum := by
  ext y
  simp only [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff, Matrix.toLinearMap₂'_apply']
  rfl

theorem even_twoK : Even (restrictRank (contract (T.Sexp (F := KE')) genE4) zeroSum) := by
  have h := even_rankOn (Matrix.toLinearMap₂' KE' (contract (T.Sexp (F := KE')) genE4))
    (fun v => by rw [← tri_eq_toLin]; exact tri_altExtend_self₂₃ _ _ v) _ zeroSum rfl
  unfold _root_.rankOn at h
  rw [← restrictRad_eq_orthogonal] at h
  exact h

/-- `H ⊆ H'` -/
theorem finrank_kerE_le (x : ESp KE' m₁ m₂ m₃) (p : Idx m₁ m₂ m₃ → KE') (hleaf : T.LeafAt x) :
    finrank KE' (LinearMap.ker (T.famE x)) ≤ finrank KE' (LinearMap.ker (T.simFamily (x, p))) := by
  obtain ⟨Kx, hEK, hxK, -⟩ := hleaf
  have hHH : ∀ h : LinearMap.ker (T.famE x), T.simFamily (x, p) ((h : ESp KE' m₁ m₂ m₃) : Idx m₁ m₂ m₃ → KE') = 0 := by
    intro h
    refine LinearMap.ext fun z => ?_
    obtain ⟨e, he, k, hk, rfl⟩ := Submodule.mem_sup.1 (hEK ▸ Submodule.mem_top : z ∈ zeroSum ⊔ Kx)
    have h1 : tri T.Sexp (x : Idx m₁ m₂ m₃ → KE') (h : ESp KE' m₁ m₂ m₃) e = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.1 h.2) ⟨e, he⟩
    have h2 : tri T.Sexp (x : Idx m₁ m₂ m₃ → KE') (h : ESp KE' m₁ m₂ m₃) k = 0 :=
      hxK _ (h : ESp KE' m₁ m₂ m₃).2 k hk
    rw [LinearMap.zero_apply, map_add, simFamily_apply, simFamily_apply, h1, h2,
      tri_Jform_zeroSum p (h : ESp KE' m₁ m₂ m₃).2, tri_Jform_zeroSum p (h : ESp KE' m₁ m₂ m₃).2]
    ring
  let ι : LinearMap.ker (T.famE x) →ₗ[KE'] LinearMap.ker (T.simFamily (x, p)) :=
    { toFun := fun h => ⟨((h : ESp KE' m₁ m₂ m₃) : Idx m₁ m₂ m₃ → KE'), LinearMap.mem_ker.2 (hHH h)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := ι) fun h h' e => ?_
  have := congrArg (fun z : LinearMap.ker (T.simFamily (x, p)) => (z : Idx m₁ m₂ m₃ → KE')) e
  exact Subtype.ext (Subtype.ext this)

/-- **`dim H' = dim H + 1`** at the generic point -/
theorem hdim_gen (hc1 : twoR T = twoK T + 2) (hsc : T.ScalarTest) (hleaf : T.LeafFacts)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    finrank KE' (LinearMap.ker (T.simFamily (F := KE') (xE, genPt))) =
      finrank KE' (LinearMap.ker (T.famE (F := KE') xE)) + 1 := by
  have hV := T.finrank_ker_simFamily_gen
  have hH := T.finrank_ker_famE_gen
  have hE := finrank_zeroSum (F := KE') h₁ h₂ h₃
  have hle := T.finrank_kerE_le xE genPt hleaf
  have hev := T.even_rank_Mg
  have hevk := T.even_twoK
  have hsc' : twoR T ≤ (T.Mg).rank := hsc
  have hk : twoK T = restrictRank (contract (T.Sexp (F := KE')) genE4) zeroSum := rfl
  have hrr : finrank KE' (restrictRad (contract (T.Sexp (F := KE')) genE4) zeroSum) ≤
      finrank KE' (zeroSum : Submodule KE' (Idx m₁ m₂ m₃ → KE')) :=
    Submodule.finrank_mono fun y hy => hy.1
  unfold restrictRank at hk hevk
  rw [hc1, hk] at hsc'
  set ρ := (T.Mg).rank
  set k := finrank KE' (zeroSum : Submodule KE' (Idx m₁ m₂ m₃ → KE')) -
    finrank KE' (restrictRad (contract (T.Sexp (F := KE')) genE4) zeroSum)
  have hρ : ρ ≤ k + 3 := by omega
  have hρ2 : ρ = k + 2 := by
    rcases hev with ⟨a, ha⟩
    rcases hevk with ⟨b, hb⟩
    omega
  omega

end Circle.Trio
