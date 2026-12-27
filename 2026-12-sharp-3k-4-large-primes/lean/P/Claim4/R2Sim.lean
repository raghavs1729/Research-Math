import P.Claim4.R1Data
import P.Claim4.ConstRank2

/-!
# (R2): combinations of second forms of the simultaneous test at a complex point are bounded by `g`

`Trio.sim_point_le`: at a complex point `(V, P)` (`V ∈ E`) where `B(V, P) = ι_V S + ι_P J` has a nonsingular block of
size the generic rank of the simultaneous test, for directions `(V_{j,k}, P_{j,k}) ∈ E_{lj j} × D_{lj j}` and
coefficients `σ_j`, `rank gMat(B(V,P), σ, B(V_{j,0},P_{j,0}), −B(V_{j,1},P_{j,1})) ≤ g`.

Proof (as GLeBProof's `generic_step`, for the family `(v, w) ↦ ι_v S + ι_w J`): the universal matrix `GU` over
`ℂ[x, directions]` (base `(π x, x)`, `π` the projection onto `E`); the complex point is a specialization of it
(`x₀ = V + P − π P`); its rank over the fraction field is attained by a minor that survives a specialization of the
direction variables in `ℂ(x)` with `x ↦` the generic point, where `GU` becomes a combination of second forms of the
family at `(genE4, genPt)` with directions in `pairsG`, of rank `≤ g` (`rank_gMat_le_bMax`, `isMax_simFamily`).
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- a nonzero polynomial survives a specialization of the first variables in `GenField σ₂ ℂ`, the second ones going
to the generic point -/
theorem exists_spec_ne_zero_gen {σ₁ σ₂ : Type*} {f : MvPolynomial (σ₁ ⊕ σ₂) ℂ} (hf : f ≠ 0) :
    ∃ c₀ : σ₁ → GenField σ₂ ℂ,
      MvPolynomial.eval₂Hom (algebraMap ℂ (GenField σ₂ ℂ)) (Sum.elim c₀ fun o => genPt o) f ≠ 0 := by
  set R₀ := MvPolynomial σ₂ ℂ
  set Θ : MvPolynomial (σ₁ ⊕ σ₂) ℂ →+* MvPolynomial σ₁ (GenField σ₂ ℂ) :=
    (MvPolynomial.map (algebraMap R₀ (GenField σ₂ ℂ))).comp (MvPolynomial.sumRingEquiv ℂ σ₁ σ₂).toRingHom
  have hΘ : Function.Injective Θ :=
    (MvPolynomial.map_injective _ (IsFractionRing.injective R₀ (GenField σ₂ ℂ))).comp
      (MvPolynomial.sumRingEquiv ℂ σ₁ σ₂).injective
  obtain ⟨x, hx⟩ := MvPolynomial.exists_eval_ne_zero' ((map_ne_zero_iff Θ hΘ).2 hf)
  refine ⟨x, ?_⟩
  have e : (MvPolynomial.eval x).comp Θ =
      MvPolynomial.eval₂Hom (algebraMap ℂ (GenField σ₂ ℂ)) (Sum.elim x fun o => genPt o) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show MvPolynomial.eval x (MvPolynomial.map (algebraMap R₀ (GenField σ₂ ℂ))
        (MvPolynomial.sumRingEquiv ℂ σ₁ σ₂ (MvPolynomial.C a))) = _
      rw [MvPolynomial.sumRingEquiv_C, MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.eval₂Hom_C,
        IsScalarTower.algebraMap_apply ℂ R₀ (GenField σ₂ ℂ), MvPolynomial.algebraMap_eq]
    · rintro (d | o)
      · show MvPolynomial.eval x (MvPolynomial.map (algebraMap R₀ (GenField σ₂ ℂ))
          (MvPolynomial.sumRingEquiv ℂ σ₁ σ₂ (MvPolynomial.X (Sum.inl d)))) = _
        rw [MvPolynomial.sumRingEquiv_X_inl, MvPolynomial.map_X, MvPolynomial.eval_X,
          MvPolynomial.eval₂Hom_X', Sum.elim_inl]
      · show MvPolynomial.eval x (MvPolynomial.map (algebraMap R₀ (GenField σ₂ ℂ))
          (MvPolynomial.sumRingEquiv ℂ σ₁ σ₂ (MvPolynomial.X (Sum.inr o)))) = _
        rw [MvPolynomial.sumRingEquiv_X_inr, MvPolynomial.map_C, MvPolynomial.eval_C,
          MvPolynomial.eval₂Hom_X', Sum.elim_inr]
        rfl
  rw [← e]
  exact hx

namespace Trio

variable (T : Trio m₁ m₂ m₃)

/-- the direction variables of the simultaneous test: `(pair, side, E-part?, coordinate)` -/
abbrev SVar (m₁ m₂ m₃ N : ℕ) := Fin N × Fin 2 × Bool × Idx m₁ m₂ m₃

/-- the universal ring `ℂ[directions, x]` -/
abbrev RS (m₁ m₂ m₃ N : ℕ) := MvPolynomial (SVar m₁ m₂ m₃ N ⊕ Idx m₁ m₂ m₃) ℂ

variable {N : ℕ}

/-- the projection onto `E` over a ring with `ℚ ⊆ ℂ` coefficients -/
def projEP {A : Type*} [CommRing A] [Algebra ℂ A] (y : Idx m₁ m₂ m₃ → A) : Idx m₁ m₂ m₃ → A := fun v =>
  y v - (∑ w ∈ Finset.univ.filter (fun w => listOf w = listOf v), y w) *
    algebraMap ℂ A (1 / ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v)).card : ℂ))

/-- restriction to a list -/
def restr {A : Type*} [Zero A] (l : Fin 3) (y : Idx m₁ m₂ m₃ → A) : Idx m₁ m₂ m₃ → A :=
  fun v => if listOf v = l then y v else 0

/-- `ι_e S + ι_p J` over the universal ring -/
def BP (e p : Idx m₁ m₂ m₃ → RS m₁ m₂ m₃ N) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (RS m₁ m₂ m₃ N) :=
  contr (fun u v w => MvPolynomial.C (T.Sexp (F := ℂ) u v w)) e +
    contr (fun u v w => MvPolynomial.C (Jform u v w : ℂ)) p

/-- the universal base -/
def baseS : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (RS m₁ m₂ m₃ N) :=
  T.BP (projEP fun v => MvPolynomial.X (Sum.inr v)) fun v => MvPolynomial.X (Sum.inr v)

/-- the universal directions -/
def dirS (lj : Fin N → Fin 3) (j : Fin N) (k : Fin 2) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (RS m₁ m₂ m₃ N) :=
  T.BP (projEP (restr (lj j) fun v => MvPolynomial.X (Sum.inl (j, k, false, v))))
    (restr (lj j) fun v => MvPolynomial.X (Sum.inl (j, k, true, v)))

/-- **the universal combination** -/
def GU (lj : Fin N → Fin 3) (σ : Fin N → ℂ) {ρ : ℕ} (r c : Fin ρ → Idx m₁ m₂ m₃) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (RS m₁ m₂ m₃ N) :=
  Claim4.gMat (T.baseS (N := N)) r c (fun j => MvPolynomial.C (σ j)) (fun j => T.dirS lj j 0)
    (fun j => -T.dirS lj j 1)

theorem projEP_map {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
    (y : Idx m₁ m₂ m₃ → A) : (fun v => f (projEP y v)) = projEP (fun v => f (y v)) := by
  funext v; simp [projEP, map_sum]

theorem restr_map {A B : Type*} [Zero A] [Zero B] (f : A → B) (hf : f 0 = 0) (l : Fin 3) (y : Idx m₁ m₂ m₃ → A) :
    (fun v => f (restr l y v)) = restr l (fun v => f (y v)) := by
  funext v; simp only [restr]; split_ifs <;> simp [hf]

theorem projEP_eq_projE4 {F : Type*} [Field F] [Algebra ℂ F] (y : Idx m₁ m₂ m₃ → F) : projEP y = projE4 y := by
  funext v; simp [projEP, projE_apply, div_eq_mul_inv]

theorem projE4_restr_onList {F : Type*} [Field F] (l : Fin 3) (y : Idx m₁ m₂ m₃ → F) :
    projE4 (restr l y) ∈ onList l := by
  intro v hv
  simp only [projE_apply, restr, if_neg hv]
  rw [show (∑ w ∈ sameList v, if listOf w = l then y w else 0) = 0 from
    Finset.sum_eq_zero fun w hw => by
      rw [(Finset.mem_filter.1 hw).2]; exact if_neg hv]
  simp

theorem restr_onList {A : Type*} [AddCommGroup A] [Module ℂ A] (l : Fin 3) (y : Idx m₁ m₂ m₃ → ℂ) :
    restr l y ∈ (onList l : Submodule ℂ _) := fun v hv => if_neg hv

theorem restr_of_onList {F : Type*} [Field F] {l : Fin 3} {y : Idx m₁ m₂ m₃ → F} (hy : y ∈ onList l) :
    restr l y = y := by
  funext v; simp only [restr]; split_ifs with h
  · rfl
  · exact (hy v h).symm

end Trio

end Circle
