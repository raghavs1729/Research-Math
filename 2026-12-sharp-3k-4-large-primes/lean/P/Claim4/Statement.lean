import P.Claim4.SecondForms
import P.Circle.Tensor
import P.Circle.Generic

/-!
# Claim (4): the exact definitions of `b_D`, `b_E`, `g` (UNCLEAR U11; secondsections.md l.10–47)

All three are `Claim4.bMax` of a linear family of alternating forms:
* `bD T z x`: family `ξ ↦ ι_ξ τ_z` on `D = (Idx → F)`, base point `x`, direction pairs in one list space `D_i`;
* `bE T x`: family `v ↦ ι_v S|_{E×E}` on the space `E` itself (not on coordinate blocks of `D`), base point
  `x ∈ E`, pairs in one zero-sum list `E_i`;
* `gNum T x p`: family `(v, w) ↦ ι_v S + ι_w J` on `D`, base point `(x, p)`, pairs in one `E_i × D_i`.

`Claim4Stmt T` is `b_D = b_E` at the generic points (`genPt` over `ℂ(z, x)`, `genE4` over `ℂ(x)`).
This replaces `Circle.claim4` of `B2Statements.lean`, whose `b_E` side computes a different number.
-/

open Module Matrix

noncomputable section

namespace Circle

variable {F : Type*} [Field F] {m₁ m₂ m₃ : ℕ}

/-- the space `E` of zero-sum vectors, as a type -/
abbrev ESp (F : Type*) [Field F] (m₁ m₂ m₃ : ℕ) := ↥(zeroSum : Submodule F (Idx m₁ m₂ m₃ → F))

/-- a three-array as a trilinear map -/
def tri (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F) :
    (Idx m₁ m₂ m₃ → F) →ₗ[F] (Idx m₁ m₂ m₃ → F) →ₗ[F] (Idx m₁ m₂ m₃ → F) →ₗ[F] F where
  toFun ξ := Matrix.toLinearMap₂' F (contract τ ξ)
  map_add' ξ η := by
    rw [← map_add]; congr 1
    ext v w; simp [contract, add_mul, Finset.sum_add_distrib]
  map_smul' c ξ := by
    rw [RingHom.id_apply, ← map_smul]; congr 1
    ext v w
    simp only [Matrix.smul_apply, contract, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem tri_apply (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F) (ξ u v : Idx m₁ m₂ m₃ → F) :
    tri τ ξ u v = u ⬝ᵥ (contract τ ξ *ᵥ v) := Matrix.toLinearMap₂'_apply' _ _ _

/-- the restriction of a trilinear map to a subspace in all three arguments -/
def triOn {V : Type*} [AddCommGroup V] [Module F V] (L : V →ₗ[F] V →ₗ[F] V →ₗ[F] F)
    (W : Submodule F V) : W →ₗ[F] W →ₗ[F] W →ₗ[F] F where
  toFun v := (L v).domRestrict₁₂ W W
  map_add' v w := by
    ext a b; simp only [Submodule.coe_add, map_add, LinearMap.add_apply, LinearMap.domRestrict₁₂_apply]
  map_smul' c v := by
    ext a b
    simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, LinearMap.domRestrict₁₂_apply,
      RingHom.id_apply]

/-- direction pairs in one list space `D_i` -/
def pairsD : Set ((Idx m₁ m₂ m₃ → F) × (Idx m₁ m₂ m₃ → F)) :=
  {pq | ∃ l : Fin 3, pq.1 ∈ onList l ∧ pq.2 ∈ onList l}

/-- direction pairs in one zero-sum list `E_i` -/
def pairsE : Set (ESp F m₁ m₂ m₃ × ESp F m₁ m₂ m₃) :=
  {pq | ∃ l : Fin 3, (pq.1 : Idx m₁ m₂ m₃ → F) ∈ onList l ∧ (pq.2 : Idx m₁ m₂ m₃ → F) ∈ onList l}

/-- direction pairs `((v₁, w₁), (v₂, w₂))` with `vᵢ ∈ E_i`, `wᵢ ∈ D_i` on one list (secondsections.md (2)) -/
def pairsG : Set ((ESp F m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → F)) ×
    (ESp F m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → F))) :=
  {pq | ∃ l : Fin 3, (pq.1.1 : Idx m₁ m₂ m₃ → F) ∈ onList l ∧ pq.1.2 ∈ onList l ∧
    (pq.2.1 : Idx m₁ m₂ m₃ → F) ∈ onList l ∧ pq.2.2 ∈ onList l}

namespace Trio

variable (T : Trio m₁ m₂ m₃)

/-- **`b_D`** at the point `x`, for `τ_z` -/
def bD (z : F) (x : Idx m₁ m₂ m₃ → F) : ℕ := Claim4.bMax (tri (T.tauZ z)) x pairsD

/-- **`b_E`** at `x ∈ E`, for `S|_E` on the space `E` -/
def bE [Algebra ℝ F] (x : ESp F m₁ m₂ m₃) : ℕ :=
  Claim4.bMax (triOn (tri (T.Sexp (F := F))) zeroSum) x pairsE

/-- the family `(v, w) ↦ ι_v S + ι_w J` of the simultaneous-zero test -/
def simFamily [Algebra ℝ F] :
    (ESp F m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → F)) →ₗ[F]
      (Idx m₁ m₂ m₃ → F) →ₗ[F] (Idx m₁ m₂ m₃ → F) →ₗ[F] F :=
  (tri (T.Sexp (F := F))) ∘ₗ zeroSum.subtype ∘ₗ LinearMap.fst F _ _ + (tri Jform) ∘ₗ LinearMap.snd F _ _

/-- **`g`** at `(x, p)` -/
def gNum [Algebra ℝ F] (x : ESp F m₁ m₂ m₃) (p : Idx m₁ m₂ m₃ → F) : ℕ :=
  Claim4.bMax T.simFamily (x, p) pairsG

end Trio

/-- the generic point of `E` (the same definition as `Circle.genE` of `B2Statements.lean`; renamed to avoid the clash): subtract list means -/
def genE4 : Idx m₁ m₂ m₃ → GenField (Idx m₁ m₂ m₃) ℂ := fun v =>
  genPt v - (∑ w ∈ Finset.univ.filter (fun w => listOf w = listOf v), genPt w) /
    ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v)).card : GenField (Idx m₁ m₂ m₃) ℂ)

theorem genE4_mem : (genE4 : Idx m₁ m₂ m₃ → GenField (Idx m₁ m₂ m₃) ℂ) ∈ (zeroSum : Submodule (GenField (Idx m₁ m₂ m₃) ℂ) _) := by
  simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
  intro l
  simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk, genE4]
  rw [Finset.sum_sub_distrib]
  set S := Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l)
  have h1 : ∀ v ∈ S, (∑ w ∈ Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v), genPt w) /
      ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v)).card :
        GenField (Idx m₁ m₂ m₃) ℂ) = (∑ w ∈ S, genPt w) / (S.card : GenField (Idx m₁ m₂ m₃) ℂ) := by
    intro v hv
    rw [(Finset.mem_filter.1 hv).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.1 hS]; simp
  · have hc : (S.card : GenField (Idx m₁ m₂ m₃) ℂ) ≠ 0 := by
      have h0 : algebraMap ℂ (GenField (Idx m₁ m₂ m₃) ℂ) (S.card : ℂ) ≠ 0 :=
        (map_ne_zero_iff (algebraMap ℂ (GenField (Idx m₁ m₂ m₃) ℂ))
          (algebraMap ℂ (GenField (Idx m₁ m₂ m₃) ℂ)).injective).2 (Nat.cast_ne_zero.2 hS)
      simpa using h0
    rw [mul_div_cancel₀ _ hc, sub_self]

/-- **claim (4)**, with the definitions above: `b_D = b_E` at the generic points -/
def Claim4Stmt (T : Trio m₁ m₂ m₃) : Prop :=
  T.bD (genPt (none : Option (Idx m₁ m₂ m₃)) : GenField (Option (Idx m₁ m₂ m₃)) ℂ)
      (fun v => genPt (some v)) =
    T.bE (⟨genE4, genE4_mem⟩ : ESp (GenField (Idx m₁ m₂ m₃) ℂ) m₁ m₂ m₃)

end Circle
