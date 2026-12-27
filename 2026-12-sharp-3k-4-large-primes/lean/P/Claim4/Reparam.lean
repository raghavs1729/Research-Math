import P.Claim4.Alt
import P.Claim4.SecondForms

/-!
# Reparametrizing a family; `g` with `S = τ'(0)` of `τ_z` (first step of `g ≤ b`, secondsections.md l.169–173)

* `Claim4.secondSpan_comp`, `Claim4.bMax_comp`: precomposing the family with a linear map `A` of the parameters
  gives the same second forms (the kernel is the same space), with directions pushed forward by `A`.
* `Trio.Sexp_eq_Sneg_add`: `S_exp = S_neg + J_β` where `J_β(a, b, c) = (β_a + β_b + β_c) J(a, b, c)` and `β_v` is the start of
  arc `v`; for zero-sum `v`, `ι_v S_exp = ι_v S_neg + ι_{β v} J` (`tri_Sexp_zeroSum`).
* `Trio.gNum_eq_gNeg`: `g(x, p)` computed with `S_exp` equals `g(x, p + β x)` computed with `S_neg`, the derivative at
  `z = 1` of `τ_z` (entries `z^{−K}`). Through `(v, w) ↦ (v, w + β v)`, which preserves the direction pairs.
-/

open Module

noncomputable section

namespace Claim4

variable {K X Y D : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup D] [Module K D]

theorem secondSpan_comp (L : X →ₗ[K] D →ₗ[K] D →ₗ[K] K) (A : Y →ₗ[K] X) (ξ₀ : Y) (Dir : Set (Y × Y)) :
    secondSpan (L ∘ₗ A) ξ₀ Dir = secondSpan L (A ξ₀) (Prod.map A A '' Dir) := by
  unfold secondSpan
  congr 1
  ext β
  constructor
  · rintro ⟨q, hq, hβ⟩
    exact ⟨Prod.map A A q, ⟨q, hq, rfl⟩, hβ⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, hβ⟩
    exact ⟨q, hq, hβ⟩

theorem bMax_comp (L : X →ₗ[K] D →ₗ[K] D →ₗ[K] K) (A : Y →ₗ[K] X) (ξ₀ : Y) (Dir : Set (Y × Y)) :
    bMax (L ∘ₗ A) ξ₀ Dir = bMax L (A ξ₀) (Prod.map A A '' Dir) := by
  unfold bMax
  rw [secondSpan_comp]
  rfl

end Claim4

namespace Circle

variable {F : Type*} [Field F] {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (T : Trio m₁ m₂ m₃)

/-- the start of the arc of a coordinate -/
def arcStart4 [Algebra ℝ F] : Idx m₁ m₂ m₃ → F
  | Sum.inl i => algebraMap ℝ F (T.A.b i)
  | Sum.inr (Sum.inl j) => algebraMap ℝ F (T.B.b j)
  | Sum.inr (Sum.inr k) => algebraMap ℝ F (T.C.b k)

theorem Sexp_eq_Sneg_add [Algebra ℝ F] (a b c : Idx m₁ m₂ m₃) :
    T.Sexp (F := F) a b c = T.Sneg a b c + (T.arcStart4 a + T.arcStart4 b + T.arcStart4 c) * Jform a b c := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    simp [Sexp, Sneg, Jform, altExtend, arcStart4, map_add, map_sub] <;> ring

variable [CharZero F] [Algebra ℝ F]

/-- the multiplication by starts, `β` -/
def startMul : (Idx m₁ m₂ m₃ → F) →ₗ[F] (Idx m₁ m₂ m₃ → F) where
  toFun v a := T.arcStart4 a * v a
  map_add' v w := by funext a; simp [mul_add]
  map_smul' c v := by funext a; simp; ring

omit [CharZero F] in
theorem startMul_onList {l : Fin 3} {v : Idx m₁ m₂ m₃ → F} (hv : v ∈ onList l) : T.startMul v ∈ onList l :=
  fun a ha => by simp [startMul, hv a ha]

omit [CharZero F] in
theorem tri_Sexp_zeroSum {v : Idx m₁ m₂ m₃ → F} (hv : v ∈ (zeroSum : Submodule F _)) (a c : Idx m₁ m₂ m₃ → F) :
    tri (T.Sexp (F := F)) v a c = tri (T.Sneg (F := F)) v a c + tri Jform (T.startMul v) a c := by
  have hJ : ∀ a c, tri (Jform (F := F)) v a c = 0 := fun a c => by
    rw [tri_apply, contract_Jform_zeroSum hv, Matrix.zero_mulVec, dotProduct_zero]
  have h1 : ∀ a' c', tri (Jform (F := F)) v (T.startMul a') c' = 0 := fun _ _ => hJ _ _
  have h2 : ∀ a' c', tri (Jform (F := F)) v a' (T.startMul c') = 0 := fun _ _ => hJ _ _
  have e : tri (T.Sexp (F := F)) v a c = tri (T.Sneg (F := F)) v a c + tri Jform (T.startMul v) a c +
      tri Jform v (T.startMul a) c + tri Jform v a (T.startMul c) := by
    simp only [tri_apply', Sexp_eq_Sneg_add, startMul, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [e, h1, h2, add_zero, add_zero]

/-- the simultaneous family for a tensor `σ` -/
def simFam (σ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F) :
    (ESp F m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → F)) →ₗ[F]
      (Idx m₁ m₂ m₃ → F) →ₗ[F] (Idx m₁ m₂ m₃ → F) →ₗ[F] F :=
  (tri σ) ∘ₗ zeroSum.subtype ∘ₗ LinearMap.fst F _ _ + (tri Jform) ∘ₗ LinearMap.snd F _ _

omit [CharZero F] in
theorem simFamily_eq : T.simFamily (F := F) = simFam T.Sexp := rfl

/-- `(v, w) ↦ (v, w + β v)` -/
def shiftMap : (ESp F m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → F)) →ₗ[F] (ESp F m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → F)) :=
  LinearMap.prod (LinearMap.fst F _ _) (LinearMap.snd F _ _ + T.startMul ∘ₗ zeroSum.subtype ∘ₗ LinearMap.fst F _ _)

omit [CharZero F] in
theorem shiftMap_apply (v : ESp F m₁ m₂ m₃) (w : Idx m₁ m₂ m₃ → F) :
    T.shiftMap (v, w) = (v, w + T.startMul (v : Idx m₁ m₂ m₃ → F)) := rfl

omit [CharZero F] in
theorem simFam_Sexp : simFam (T.Sexp (F := F)) = simFam T.Sneg ∘ₗ T.shiftMap := by
  refine LinearMap.ext fun ξ => LinearMap.ext fun a => LinearMap.ext fun c => ?_
  change tri (T.Sexp (F := F)) (ξ.1 : Idx m₁ m₂ m₃ → F) a c + tri Jform ξ.2 a c =
    tri (T.Sneg (F := F)) (ξ.1 : Idx m₁ m₂ m₃ → F) a c +
      tri Jform (ξ.2 + T.startMul (ξ.1 : Idx m₁ m₂ m₃ → F)) a c
  rw [T.tri_Sexp_zeroSum ξ.1.2, map_add, LinearMap.add_apply, LinearMap.add_apply]
  ring

omit [CharZero F] in
theorem shiftMap_image : Prod.map T.shiftMap T.shiftMap '' pairsG = (pairsG : Set ((ESp F m₁ m₂ m₃ ×
    (Idx m₁ m₂ m₃ → F)) × (ESp F m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → F)))) := by
  ext ⟨⟨v, w⟩, ⟨v', w'⟩⟩
  constructor
  · rintro ⟨⟨⟨a, b⟩, ⟨a', b'⟩⟩, ⟨l, ha, hb, ha', hb'⟩, he⟩
    simp only [Prod.map, shiftMap_apply, Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
    exact ⟨l, ha, Submodule.add_mem _ hb (T.startMul_onList ha), ha',
      Submodule.add_mem _ hb' (T.startMul_onList ha')⟩
  · rintro ⟨l, hv, hw, hv', hw'⟩
    refine ⟨⟨⟨v, w - T.startMul v⟩, ⟨v', w' - T.startMul v'⟩⟩,
      ⟨l, hv, Submodule.sub_mem _ hw (T.startMul_onList hv), hv',
        Submodule.sub_mem _ hw' (T.startMul_onList hv')⟩, ?_⟩
    simp only [Prod.map, shiftMap_apply, sub_add_cancel]

/-- `g` with `S_neg` -/
def gNeg (x : ESp F m₁ m₂ m₃) (p : Idx m₁ m₂ m₃ → F) : ℕ := Claim4.bMax (simFam T.Sneg) (x, p) pairsG

omit [CharZero F] in
/-- **`g` in terms of `τ'(1)`**: `g_exp(x, p) = g_neg(x, p + β x)` -/
theorem gNum_eq_gNeg (x : ESp F m₁ m₂ m₃) (p : Idx m₁ m₂ m₃ → F) :
    T.gNum x p = T.gNeg x (p + T.startMul (x : Idx m₁ m₂ m₃ → F)) := by
  unfold gNum gNeg
  rw [simFamily_eq, simFam_Sexp, Claim4.bMax_comp, shiftMap_image]
  rfl

end Trio

end Circle
