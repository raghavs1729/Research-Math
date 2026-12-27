import P.S45.PtCPoint
import P.S45.Pt3Abs
import P.S45.Pt3Rank

/-!
# S45/Pt3Pt — the pointwise joint spaces as abstract joint spaces

`pow_mem_ker_of_rep`: in the abstract setting the condition `(B − c)^N d ∈ ker T x` does not depend on the
representing operator `B` of `h`. `ptKer`, `PtRep`, `ptJoint` (`PtCPoint`) are `ker (T3pt z x)`, the abstract
representation condition and `absJoint (T3pt z) x` (`ptJoint_eq`).
-/

open Matrix Module

noncomputable section

namespace CommutingOps

variable {K D : Type*} [Field K] [AddCommGroup D] [Module K D] [FiniteDimensional K D] [CharZero K]
  {T : D →ₗ[K] D →ₗ[K] D →ₗ[K] K} (hT : IsAlt3 T) {x : D}
  (hmax : ∀ y, finrank K (LinearMap.range (T y)) ≤ finrank K (LinearMap.range (T x)))

include hT hmax in
/-- the joint condition for one representing operator gives it for all -/
theorem pow_mem_ker_of_rep (h : D) (hh : h ∈ LinearMap.ker (T x)) (B B' : End K D)
    (hB : ∀ z, T x (B z) = T h z) (hB' : ∀ z, T x (B' z) = T h z) (c : K) (N : ℕ) (d : D)
    (hd : ((B - c • LinearMap.id : End K D) ^ N) d ∈ LinearMap.ker (T x)) :
    ((B' - c • LinearMap.id : End K D) ^ N) d ∈ LinearMap.ker (T x) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T x))
  obtain ⟨u, hu⟩ := exists_proj hC d
  have q := quotient_pow hT hmax hC ⟨h, hh⟩ B hB c N
  have q' := quotient_pow hT hmax hC ⟨h, hh⟩ B' hB' c N
  have h1 : ((B - c • LinearMap.id : End K D) ^ N) (u : D) ∈ LinearMap.ker (T x) := by
    have := Submodule.sub_mem _ hd (q.1 _ hu)
    rwa [← map_sub, sub_sub_cancel] at this
  have h2 : ((((op hT hC ⟨h, hh⟩ - c • (1 : End K C)) ^ N) u : C) : D) ∈ LinearMap.ker (T x) := by
    have := Submodule.sub_mem _ h1 (q.2 u)
    rwa [sub_sub_cancel] at this
  have h3 : ((B' - c • LinearMap.id : End K D) ^ N) (u : D) ∈ LinearMap.ker (T x) := by
    have := Submodule.add_mem _ (q'.2 u) h2
    rwa [sub_add_cancel] at this
  have := Submodule.add_mem _ (q'.1 _ hu) h3
  rwa [← map_add, sub_add_cancel] at this

end CommutingOps

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

theorem ptKer_eq (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) : ptKer T z x = LinearMap.ker (T3pt T z x) := by
  ext h; rw [mem_ker_T3pt]; rfl

theorem ptRep_iff (z : ℂ) (x h : Idx m₁ m₂ m₃ → ℂ) (A : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) :
    PtRep T z x h A ↔ ∀ u, T3pt T z x (A u) = T3pt T z h u := by
  constructor
  · intro H u
    refine LinearMap.ext fun p => ?_
    rw [T3pt_eq_tauPt, T3pt_eq_tauPt]; exact H u p
  · intro H u p
    rw [← T3pt_eq_tauPt, ← T3pt_eq_tauPt, H u]

theorem ptJoint_eq (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) (μ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ) :
    ptJoint T z x μ = CommutingOps.absJoint (T3pt T z) x (Fintype.card (Idx m₁ m₂ m₃)) μ := by
  ext d
  rw [mem_ptJoint, CommutingOps.mem_absJoint]
  constructor
  · intro H h hh B hB
    rw [← ptKer_eq] at hh ⊢
    exact H h hh B ((ptRep_iff T z x h B).2 hB)
  · intro H h hh A hA
    rw [ptKer_eq] at hh ⊢
    exact H h hh A ((ptRep_iff T z x h A).1 hA)

end S45

end Circle
