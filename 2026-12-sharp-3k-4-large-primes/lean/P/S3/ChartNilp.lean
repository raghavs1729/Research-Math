import Mathlib

/-!
# A commutator commuting with both factors is nilpotent (finite dimension, over `ℂ`)

Used for the nilpotency in B3.7 (3) (w2-a6.tex Lemma `w2-central`(d), last sentence).
Proof by generalized eigenspaces: on `W = V_μ(B)`, `μ ≠ 0`, both factors act (they commute with `B`), so
`tr(B|_W) = 0`, while `B|_W − μ` is nilpotent, so `tr(B|_W) = μ · dim W`.
-/

open Module

namespace S3

theorem commutator_nilpotent {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (X Y : Module.End ℂ V) (hX : Commute X (X * Y - Y * X)) (hY : Commute Y (X * Y - Y * X)) :
    IsNilpotent (X * Y - Y * X) := by
  set B := X * Y - Y * X with hBdef
  have hbot : ∀ μ : ℂ, μ ≠ 0 → B.maxGenEigenspace μ = ⊥ := by
    intro μ hμ
    by_contra hne
    have hXW := Module.End.mapsTo_maxGenEigenspace_of_comm hX.symm μ
    have hYW := Module.End.mapsTo_maxGenEigenspace_of_comm hY.symm μ
    have hBW := Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl B) μ
    have h1 : LinearMap.trace ℂ _ (B.restrict hBW) = 0 := by
      have e : B.restrict hBW = X.restrict hXW * Y.restrict hYW - Y.restrict hYW * X.restrict hXW := by
        ext w
        change B (w : V) = X (Y (w : V)) - Y (X (w : V))
        simp only [hBdef, LinearMap.sub_apply, Module.End.mul_apply]
      rw [e, map_sub, LinearMap.trace_mul_comm, sub_self]
    have hN := Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap B μ
    have e2 : (B - algebraMap ℂ (Module.End ℂ V) μ).restrict
        (Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes B μ) μ) =
        B.restrict hBW - algebraMap ℂ _ μ := by
      ext w
      change (B - algebraMap ℂ (Module.End ℂ V) μ) (w : V) = B (w : V) - μ • (w : V)
      rw [LinearMap.sub_apply, Module.algebraMap_end_apply]
    rw [e2] at hN
    have h2 := LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent (f := (1 : Module.End ℂ _)) μ
      (Commute.one_left _) hN
    rw [show (1 : Module.End ℂ _) ∘ₗ B.restrict hBW = B.restrict hBW from LinearMap.id_comp _, h1,
      LinearMap.trace_one] at h2
    have hfr : (finrank ℂ (B.maxGenEigenspace μ) : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact fun h => hne (Submodule.finrank_eq_zero.mp h)
    exact mul_ne_zero hμ hfr h2.symm
  have htop : B.maxGenEigenspace 0 = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top B]
    refine iSup_le fun μ => ?_
    by_cases hμ : μ = 0
    · rw [hμ]
    · rw [hbot μ hμ]; exact bot_le
  refine ⟨finrank ℂ V, ?_⟩
  ext v
  have hv : v ∈ B.maxGenEigenspace 0 := htop ▸ Submodule.mem_top
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat] at hv
  simpa using hv

/-- the same modulo an invariant subspace -/
theorem commutator_nilpotent_mod {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (K : Submodule ℂ V) (X Y : Module.End ℂ V) (hXK : ∀ k ∈ K, X k ∈ K) (hYK : ∀ k ∈ K, Y k ∈ K)
    (hX : ∀ z, (X * (X * Y - Y * X) - (X * Y - Y * X) * X) z ∈ K)
    (hY : ∀ z, (Y * (X * Y - Y * X) - (X * Y - Y * X) * Y) z ∈ K) :
    ∃ n : ℕ, ∀ z, ((X * Y - Y * X) ^ n) z ∈ K := by
  have hX' : K ≤ K.comap X := fun k hk => hXK k hk
  have hY' : K ≤ K.comap Y := fun k hk => hYK k hk
  set X' := K.mapQ K X hX'
  set Y' := K.mapQ K Y hY'
  have hB : ∀ z, Submodule.Quotient.mk (p := K) ((X * Y - Y * X) z) = (X' * Y' - Y' * X') (Submodule.Quotient.mk z) := by
    intro z; simp [X', Y']
  have hc : ∀ (Z : Module.End ℂ V) (Z' : Module.End ℂ (V ⧸ K)), (∀ z, Submodule.Quotient.mk (p := K) (Z z) = Z' (Submodule.Quotient.mk z)) →
      (∀ z, (Z * (X * Y - Y * X) - (X * Y - Y * X) * Z) z ∈ K) → Commute Z' (X' * Y' - Y' * X') := by
    intro Z Z' hZ hZK
    refine LinearMap.ext fun q => ?_
    induction q using Submodule.Quotient.induction_on with
    | H z =>
      have := hZK z
      rw [← Submodule.Quotient.mk_eq_zero, LinearMap.sub_apply, Submodule.Quotient.mk_sub, sub_eq_zero] at this
      simp only [Module.End.mul_apply] at this ⊢
      rw [← hB, ← hZ, ← hZ, ← hB]
      exact this
  have hn := commutator_nilpotent X' Y' (hc X X' (fun z => by simp [X']) hX) (hc Y Y' (fun z => by simp [Y']) hY)
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, fun z => ?_⟩
  have hpow : ∀ m z, Submodule.Quotient.mk (p := K) (((X * Y - Y * X) ^ m) z) =
      ((X' * Y' - Y' * X') ^ m) (Submodule.Quotient.mk z) := by
    intro m
    induction m with
    | zero => intro z; simp
    | succ m ih => intro z; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hB]
  rw [← Submodule.Quotient.mk_eq_zero, hpow, hn]; rfl

end S3
