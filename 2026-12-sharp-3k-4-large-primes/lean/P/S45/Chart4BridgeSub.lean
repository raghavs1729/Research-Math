import P.S45.Chart4BridgeN

/-!
# S45/Chart4BridgeSub — the chart input (Sub) over `K̄` from its pointwise form

`PtSub V Kp`: for every holomorphic family `ν_q` (`q ∈ V`) of normal forms (`PtNormal` at `q` for `Kp q`), at every
`p ∈ V` the differentials of `ν₁, ν₂, ν₃` (in the `x`-coordinates of the point) have independent images
(`lem:w2-dual`, "Submersion"; `Submersive` for `ν`, read at a point).

`distSub_of_spec`: if the entries of `N.ν` lie in the subalgebra of a specialization, their branches are holomorphic
on `V` with `x`-derivatives equal to the values of `Dx b (N.ν i a)` (derivative compatibility, `BranchDeriv`), their
values form normal forms at every point, and `PtSub` holds, then `DistSub N Dx` holds over `K̄`.
Proof: `DistSub` says `ker J ⊆ ker Ψ` for the matrix `J` of all `Dx b (ν_i a)` and its block-diagonal part `Ψ`;
since `ker Ψ ⊆ ker J` always, this is `rank Ψ ≤ rank J`, which holds at a point where both ranks are attained
(`Spec.exists_rank_val_eq`) because `PtSub` holds there.
-/

open Matrix MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

/-- the branch of an element of `R` as a function (zero off `V`) -/
def Spec.fn {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) (r : Kbar m₁ m₂ m₃) (hr : r ∈ specAlg f) :
    (ZX m₁ m₂ m₃ → ℂ) → ℂ := fun q => by classical exact if hq : q ∈ Sp.V then Sp.val hq r hr else 0

/-- the `x_b`-derivative at a point -/
def pdx (b : Idx m₁ m₂ m₃) (φ : (ZX m₁ m₂ m₃ → ℂ) → ℂ) (p : ZX m₁ m₂ m₃ → ℂ) : ℂ :=
  fderiv ℂ φ p (Pi.single (some b) 1)

/-- **the pointwise form of (Sub)** on an open set `V` for subspaces `Kp q` -/
def PtSub (T : Trio m₁ m₂ m₃) (e : Fin 3 → Idx m₁ m₂ m₃) (V : Set (ZX m₁ m₂ m₃ → ℂ))
    (Kp : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) : Prop :=
  ∀ (νf : (ZX m₁ m₂ m₃ → ℂ) → Fin 3 → Idx m₁ m₂ m₃ → ℂ),
    (∀ i a, DifferentiableOn ℂ (fun q => νf q i a) V) →
    (∀ q ∈ V, ∃ ρ, PtNormal T e (q none) (fun a => q (some a)) (Kp q) ρ (νf q)) →
    ∀ p ∈ V, ∀ w : Fin 3 → Idx m₁ m₂ m₃ → ℂ,
      (∀ b, ∑ i, ∑ a, pdx b (fun q => νf q i a) p * w i a = 0) →
      ∀ i b, ∑ a, pdx b (fun q => νf q i a) p * w i a = 0

/-- kernels and ranks: `ker A ⊆ ker B` from `ker B ⊆ ker A` and `rank A ≥ rank B` -/
theorem ker_le_of_rank {F : Type*} [Field F] {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (A : Matrix m n F) (B : Matrix p n F)
    (hBA : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) (hr : B.rank ≤ A.rank) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
  have hA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Matrix.finrank_range_mulVecLin] at hA hB
  have hfin : Module.finrank F (LinearMap.ker A.mulVecLin) ≤ Module.finrank F (LinearMap.ker B.mulVecLin) := by
    omega
  exact (Submodule.eq_of_le_of_finrank_le hBA hfin).symm.le

set_option maxHeartbeats 800000 in
/-- **(Sub) over `K̄` from `PtSub` at the points of a specialization** -/
theorem distSub_of_spec {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀)
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
    {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) (Kp : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))
    (hν : ∀ i a, N.ν i a ∈ specAlg f) (hdν : ∀ b i a, Dx b (N.ν i a) ∈ specAlg f)
    (hfn : ∀ i a, DifferentiableOn ℂ (Sp.fn (N.ν i a) (hν i a)) Sp.V)
    (hD : ∀ p (hp : p ∈ Sp.V) b i a, pdx b (Sp.fn (N.ν i a) (hν i a)) p = Sp.val hp (Dx b (N.ν i a)) (hdν b i a))
    (hN : ∀ q (hq : q ∈ Sp.V), ∃ ρ, PtNormal T N.e (q none) (fun a => q (some a)) (Kp q) ρ
      (fun i a => Sp.val hq (N.ν i a) (hν i a)))
    (hPt : PtSub T N.e Sp.V Kp) : DistSub N Dx := by
  classical
  -- the matrices `J` (all derivatives) and `Ψ` (block diagonal part)
  set J : Matrix (Idx m₁ m₂ m₃) (Fin 3 × Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) := fun b ia => Dx b (N.ν ia.1 ia.2)
  set Ψ : Matrix (Fin 3 × Idx m₁ m₂ m₃) (Fin 3 × Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) :=
    fun ib ia => if ib.1 = ia.1 then Dx ib.2 (N.ν ia.1 ia.2) else 0
  have hJm : ∀ b ia, J b ia ∈ specAlg f := fun b ia => hdν _ _ _
  have hΨm : ∀ ib ia, Ψ ib ia ∈ specAlg f := fun ib ia => by
    simp only [Ψ]; split_ifs
    exacts [hdν _ _ _, zero_mem _]
  -- the general kernel facts
  have hmulJ : ∀ (w : Fin 3 × Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) b,
      (J *ᵥ w) b = ∑ i, ∑ a, Dx b (N.ν i a) * w (i, a) := fun w b => by
    simp only [mulVec, dotProduct, J, Fintype.sum_prod_type]
  have hmulΨ : ∀ (w : Fin 3 × Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) i b,
      (Ψ *ᵥ w) (i, b) = ∑ a, Dx b (N.ν i a) * w (i, a) := fun w i b => by
    simp only [mulVec, dotProduct, Ψ, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single i (fun x _ hx => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm hx))
      (by simp)]
    simp
  have hΨJ : LinearMap.ker Ψ.mulVecLin ≤ LinearMap.ker J.mulVecLin := by
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
    funext b
    rw [hmulJ, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [← hmulΨ, hw, Pi.zero_apply]
  -- a point where both ranks are attained
  obtain ⟨p, hp, hrJ, hrΨ⟩ := Sp.exists_rank_val_eq J hJm Ψ hΨm
  -- at `p`: `rank Ψ(p) ≤ rank J(p)` from `PtSub`
  have hpt : (Sp.valM hp Ψ hΨm).rank ≤ (Sp.valM hp J hJm).rank := by
    set νf : (ZX m₁ m₂ m₃ → ℂ) → Fin 3 → Idx m₁ m₂ m₃ → ℂ := fun q i a => Sp.fn (N.ν i a) (hν i a) q
    have hνf : ∀ q (hq : q ∈ Sp.V), νf q = fun i a => Sp.val hq (N.ν i a) (hν i a) := fun q hq => by
      funext i a; simp only [νf, Spec.fn, hq, dif_pos]
    have H := hPt νf (fun i a => hfn i a) (fun q hq => by rw [hνf q hq]; exact hN q hq) p hp
    have hpdx : ∀ b i a, pdx b (fun q => νf q i a) p = Sp.val hp (Dx b (N.ν i a)) (hdν b i a) :=
      fun b i a => hD p hp b i a
    have hker : LinearMap.ker (Sp.valM hp J hJm).mulVecLin ≤ LinearMap.ker (Sp.valM hp Ψ hΨm).mulVecLin := by
      intro w hw
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
      have h1 : ∀ b, ∑ i, ∑ a, pdx b (fun q => νf q i a) p * w (i, a) = 0 := fun b => by
        have := congrFun hw b
        simp only [mulVec, dotProduct, Spec.valM, J, Fintype.sum_prod_type, Pi.zero_apply] at this
        simpa only [hpdx] using this
      funext ib
      obtain ⟨i, b⟩ := ib
      have := H (fun i a => w (i, a)) h1 i b
      simp only [mulVec, dotProduct, Spec.valM, Fintype.sum_prod_type, Pi.zero_apply]
      rw [← this, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Sp.val_congr hp (show Ψ (i, b) (i, a) = Dx b (N.ν i a) from if_pos rfl) _ (hdν b i a), hpdx]
      · intro i' _ hii
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [Sp.val_congr hp (show Ψ (i, b) (i', a) = 0 from if_neg (Ne.symm hii)) _ (zero_mem _), Sp.val_zero,
          zero_mul]
      · simp
    have h1 := LinearMap.finrank_range_add_finrank_ker (Sp.valM hp J hJm).mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker (Sp.valM hp Ψ hΨm).mulVecLin
    rw [Matrix.finrank_range_mulVecLin] at h1 h2
    have := Submodule.finrank_mono hker
    omega
  have hle := ker_le_of_rank J Ψ hΨJ (by rw [← hrJ, ← hrΨ]; exact hpt)
  intro w hw i b
  have hwJ : (fun ia : Fin 3 × Idx m₁ m₂ m₃ => w ia.1 ia.2) ∈ LinearMap.ker J.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext b'
    rw [hmulJ, Pi.zero_apply]
    exact hw b'
  have := congrFun (hle hwJ) (i, b)
  rw [Matrix.mulVecLin_apply, hmulΨ] at this
  exact this

end S45

end Circle
