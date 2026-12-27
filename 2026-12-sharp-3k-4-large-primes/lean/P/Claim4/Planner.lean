import P.Claim4.Final
import P.Circle.B2Statements

/-!
# `Claim4Stmt` is `bDs = bEs` (audit finding 3)

`Claim4.bMax` (linear family, this block) and `Circle.bMax` (`Circle/Second.lean`, plain-function
family) have the same text. Both equal `GG M P`, which depends only on the base form `M = L ξ₀` and on the set `P`
of pairs of direction forms (`bMax_eq_GG`, `planner_bMax_eq_GG`). `GG` is invariant under a linear isomorphism of the
ambient space (`GG_equiv`); `b_D` family lives on `↥⊤`, this block's on `D`.

* `Trio.bGen_eq_bDs : T.bGen = bDs T`, `Trio.bEGen_eq_bEs : T.bEGen = bEs T`;
* `claim4Stmt_iff : Claim4Stmt T ↔ bDs T = bEs T`.
-/

open Module

noncomputable section

namespace Claim4

variable {K D : Type*} [Field K] [AddCommGroup D] [Module K D]

/-- second form for a base form `M` and direction forms `φ, ψ` -/
def IsSec (M φ ψ : D →ₗ[K] D →ₗ[K] K) (β : LinearMap.BilinForm K (LinearMap.ker M)) : Prop :=
  ∀ (h l : LinearMap.ker M) (w w' : D), M w = φ h → M w' = ψ l → β h l = M w w'

/-- the largest rank of a combination of second forms for direction pairs in `P` -/
def GG (M : D →ₗ[K] D →ₗ[K] K) (P : Set ((D →ₗ[K] D →ₗ[K] K) × (D →ₗ[K] D →ₗ[K] K))) : ℕ :=
  sSup {n | ∃ β ∈ Submodule.span K {β | ∃ q ∈ P, IsSec M q.1 q.2 β}, n = finrank K (LinearMap.range β)}

theorem bMax_eq_GG {X : Type*} [AddCommGroup X] [Module K X] (L : X →ₗ[K] D →ₗ[K] D →ₗ[K] K) (ξ₀ : X)
    (Dir : Set (X × X)) : bMax L ξ₀ Dir = GG (L ξ₀) ((fun p => (L p.1, L p.2)) '' Dir) := by
  have hs : {β | ∃ p ∈ Dir, IsSecond L ξ₀ p.1 p.2 β} =
      {β | ∃ q ∈ (fun p => (L p.1, L p.2)) '' Dir, IsSec (L ξ₀) q.1 q.2 β} := by
    ext β; constructor
    · rintro ⟨p, hp, hβ⟩; exact ⟨_, ⟨p, hp, rfl⟩, hβ⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, hβ⟩; exact ⟨p, hp, hβ⟩
  unfold bMax secondSpan GG
  rw [hs]

theorem planner_bMax_eq_GG {X : Type*} (L : X → D →ₗ[K] D →ₗ[K] K) (ξ₀ : X) (Dir : Set (X × X)) :
    Circle.bMax L ξ₀ Dir = GG (L ξ₀) ((fun p => (L p.1, L p.2)) '' Dir) := by
  have hs : {β | ∃ p ∈ Dir, Circle.IsSecond L ξ₀ p.1 p.2 β} =
      {β | ∃ q ∈ (fun p => (L p.1, L p.2)) '' Dir, IsSec (L ξ₀) q.1 q.2 β} := by
    ext β; constructor
    · rintro ⟨p, hp, hβ⟩; exact ⟨_, ⟨p, hp, rfl⟩, hβ⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, hβ⟩; exact ⟨p, hp, hβ⟩
  unfold Circle.bMax Circle.secondSpan GG
  rw [hs]

theorem GG_congr {M M' : D →ₗ[K] D →ₗ[K] K} {P P'} (hM : M = M') (hP : P = P') : GG M P = GG M' P' := by
  subst hM hP; rfl

variable {D' : Type*} [AddCommGroup D'] [Module K D']

/-- transport of a bilinear map along `e` -/
def tr (e : D ≃ₗ[K] D') (φ : D →ₗ[K] D →ₗ[K] K) : D' →ₗ[K] D' →ₗ[K] K :=
  φ.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap

theorem tr_apply (e : D ≃ₗ[K] D') (φ : D →ₗ[K] D →ₗ[K] K) (a b : D') : tr e φ a b = φ (e.symm a) (e.symm b) :=
  rfl

/-- the kernels correspond -/
def kerEquiv (e : D ≃ₗ[K] D') (M : D →ₗ[K] D →ₗ[K] K) : LinearMap.ker M ≃ₗ[K] LinearMap.ker (tr e M) where
  toFun h := ⟨e h, LinearMap.ext fun b => by
    rw [tr_apply, e.symm_apply_apply, LinearMap.mem_ker.1 h.2]; rfl⟩
  invFun h := ⟨e.symm h, LinearMap.ext fun b => by
    have := LinearMap.congr_fun (LinearMap.mem_ker.1 h.2) (e b)
    rwa [tr_apply, e.symm_apply_apply] at this⟩
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' _ _ := Subtype.ext (map_smul e _ _)
  left_inv h := Subtype.ext (e.symm_apply_apply _)
  right_inv h := Subtype.ext (e.apply_symm_apply _)

/-- precomposition of bilinear forms, as a linear map -/
def precomp {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (f : W →ₗ[K] V) :
    LinearMap.BilinForm K V →ₗ[K] LinearMap.BilinForm K W where
  toFun β := β.compl₁₂ f f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_range_precomp {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] (f : W ≃ₗ[K] V) (β : LinearMap.BilinForm K V) :
    finrank K (LinearMap.range (precomp f.toLinearMap β)) = finrank K (LinearMap.range β) := by
  have hfac : precomp f.toLinearMap β = f.toLinearMap.dualMap ∘ₗ β ∘ₗ f.toLinearMap :=
    LinearMap.ext fun a => LinearMap.ext fun b => rfl
  rw [hfac, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range f)]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (LinearMap.dualMap_injective_of_surjective f.surjective) _)).symm

theorem isSec_tr (e : D ≃ₗ[K] D') {M φ ψ : D →ₗ[K] D →ₗ[K] K} {β} (hβ : IsSec M φ ψ β) :
    IsSec (tr e M) (tr e φ) (tr e ψ) (precomp (kerEquiv e M).symm.toLinearMap β) := by
  intro h' l' w' w'' hw' hw''
  have key : ∀ (χ : D →ₗ[K] D →ₗ[K] K) (h' : LinearMap.ker (tr e M)) (w' : D'),
      tr e M w' = tr e χ h' → M (e.symm w') = χ ((kerEquiv e M).symm h') := by
    intro χ h' w' hw
    refine LinearMap.ext fun b => ?_
    have := LinearMap.congr_fun hw (e b)
    rwa [tr_apply, tr_apply, e.symm_apply_apply] at this
  exact hβ _ _ _ _ (key φ h' w' hw') (key ψ l' w'' hw'')

theorem isSec_tr_symm (e : D ≃ₗ[K] D') {M φ ψ : D →ₗ[K] D →ₗ[K] K} {γ}
    (hγ : IsSec (tr e M) (tr e φ) (tr e ψ) γ) : IsSec M φ ψ (precomp (kerEquiv e M).toLinearMap γ) := by
  intro h l w w₂ hw hw₂
  have key : ∀ (χ : D →ₗ[K] D →ₗ[K] K) (h : LinearMap.ker M) (w : D),
      M w = χ h → tr e M (e w) = tr e χ (kerEquiv e M h) := by
    intro χ h w hw
    refine LinearMap.ext fun b => ?_
    rw [tr_apply, tr_apply, e.symm_apply_apply]
    exact LinearMap.congr_fun hw _ |>.trans (by rw [show ((kerEquiv e M h : D') ) = e h from rfl,
      e.symm_apply_apply])
  have := hγ _ _ _ _ (key φ h w hw) (key ψ l w₂ hw₂)
  rw [tr_apply, e.symm_apply_apply, e.symm_apply_apply] at this
  exact this

/-- **`GG` is invariant under a linear isomorphism of the ambient space** -/
theorem GG_equiv [FiniteDimensional K D] [FiniteDimensional K D'] (e : D ≃ₗ[K] D')
    (M : D →ₗ[K] D →ₗ[K] K) (P : Set ((D →ₗ[K] D →ₗ[K] K) × (D →ₗ[K] D →ₗ[K] K))) :
    GG (tr e M) ((fun q => (tr e q.1, tr e q.2)) '' P) = GG M P := by
  set ek := kerEquiv e M
  set S := {β | ∃ q ∈ P, IsSec M q.1 q.2 β}
  set S' := {β | ∃ q ∈ (fun q => (tr e q.1, tr e q.2)) '' P, IsSec (tr e M) q.1 q.2 β}
  have h1 : Submodule.span K S ≤ (Submodule.span K S').comap (precomp ek.symm.toLinearMap) := by
    rw [Submodule.span_le]
    rintro β ⟨q, hq, hβ⟩
    exact Submodule.subset_span ⟨_, ⟨q, hq, rfl⟩, isSec_tr e hβ⟩
  have h2 : Submodule.span K S' ≤ (Submodule.span K S).comap (precomp ek.toLinearMap) := by
    rw [Submodule.span_le]
    rintro γ ⟨_, ⟨q, hq, rfl⟩, hγ⟩
    exact Submodule.subset_span ⟨q, hq, isSec_tr_symm e hγ⟩
  unfold GG
  congr 1
  ext n
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨_, h2 hγ, ?_⟩
    exact (finrank_range_precomp ek γ).symm
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨_, h1 hβ, ?_⟩
    exact (finrank_range_precomp ek.symm β).symm

end Claim4

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

theorem genE4_eq_genE : (genE4 : Idx m₁ m₂ m₃ → GenField (Idx m₁ m₂ m₃) ℂ) = genE := rfl

namespace Trio

variable (T : Trio m₁ m₂ m₃)

/-- this block's `b_E` is `bEs` -/
theorem bEGen_eq_bEs : T.bEGen = bEs T := by
  unfold bEGen bE bEs
  rw [Claim4.bMax_eq_GG, Claim4.planner_bMax_eq_GG]
  refine Claim4.GG_congr (LinearMap.ext fun a => LinearMap.ext fun b => rfl) ?_
  ext ⟨φ, ψ⟩
  constructor
  · rintro ⟨p, ⟨l, h1, h2⟩, he⟩
    refine ⟨((p.1 : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃), (p.2 : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃)),
      ⟨l, ⟨h1, p.1.2⟩, ⟨h2, p.2.2⟩⟩, ?_⟩
    rw [← he]
    exact Prod.ext (LinearMap.ext fun a => LinearMap.ext fun b => rfl)
      (LinearMap.ext fun a => LinearMap.ext fun b => rfl)
  · rintro ⟨p, ⟨l, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩, he⟩
    refine ⟨(⟨p.1, h1'⟩, ⟨p.2, h2'⟩), ⟨l, h1, h2⟩, ?_⟩
    rw [← he]
    exact Prod.ext (LinearMap.ext fun a => LinearMap.ext fun b => rfl)
      (LinearMap.ext fun a => LinearMap.ext fun b => rfl)

/-- this block's `b_D` is `bDs` -/
theorem bGen_eq_bDs : T.bGen = bDs T := by
  set F := GenField (Option (Idx m₁ m₂ m₃)) ℂ
  set e : (Idx m₁ m₂ m₃ → F) ≃ₗ[F] (⊤ : Submodule F (Idx m₁ m₂ m₃ → F)) := Submodule.topEquiv.symm
  unfold bGen bD bDs
  rw [Claim4.bMax_eq_GG, Claim4.planner_bMax_eq_GG, ← Claim4.GG_equiv e]
  refine Claim4.GG_congr (LinearMap.ext fun a => LinearMap.ext fun b => rfl) ?_
  ext ⟨φ, ψ⟩
  constructor
  · rintro ⟨_, ⟨p, ⟨l, h1, h2⟩, rfl⟩, he⟩
    refine ⟨p, ⟨l, ⟨h1, Submodule.mem_top⟩, ⟨h2, Submodule.mem_top⟩⟩, ?_⟩
    rw [← he]
    exact Prod.ext (LinearMap.ext fun a => LinearMap.ext fun b => rfl)
      (LinearMap.ext fun a => LinearMap.ext fun b => rfl)
  · rintro ⟨p, ⟨l, ⟨h1, -⟩, ⟨h2, -⟩⟩, he⟩
    refine ⟨_, ⟨p, ⟨l, h1, h2⟩, rfl⟩, ?_⟩
    rw [← he]
    exact Prod.ext (LinearMap.ext fun a => LinearMap.ext fun b => rfl)
      (LinearMap.ext fun a => LinearMap.ext fun b => rfl)

end Trio

/-- **this block's claim (4) is `bDs = bEs`** -/
theorem claim4Stmt_iff (T : Trio m₁ m₂ m₃) : Claim4Stmt T ↔ bDs T = bEs T := by
  rw [← T.bGen_eq_bDs, ← T.bEGen_eq_bEs]
  rfl

end Circle

namespace Circle

/-- **claim (4) in form**, from the refined data -/
theorem bDs_eq_bEs_of_data {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (ha : 1 / 4 < T.A.mass) (I : Claim4Data T) :
    bDs T = bEs T :=
  (claim4Stmt_iff T).1 (claim4_of_data T ha I)

end Circle
