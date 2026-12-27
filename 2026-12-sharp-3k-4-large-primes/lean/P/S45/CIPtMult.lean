import P.S45.JointDecomp
import P.S45.Galois
import P.S3.Orbit15Galois

/-!
# S45/CIPtMult — the generic joint spaces have dimension at most `dim H + 2 d_t`

`finrank_joint_le`: over `K̄`, `dim K_t ≤ dim H + 2 d_t` for every eigenform `t` (`w2-a6.tex` l.921–925:
`EigenData.factor` gives the joint multiplicities). Proof: for a separating `h₁ ∈ H` the operator `A_{h₁}` on a
complement `C` of `H` has characteristic polynomial `∏_s (X − λ_s(h₁))^{2 d_s}` (`JointDecomp.det_op` at
`h₁ − c x`, `A_x = 1`), so its generalized eigenspace for `λ_t(h₁)` has dimension `2 d_t`; and `K_t` lies in
`H ⊕` that eigenspace (`OpsDet.quotient_pow` with the representing operator `A_{h₁} ∘ π`).
-/

open Module Matrix CommutingOps Polynomial

noncomputable section

namespace Circle

namespace S45

namespace PtMul

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- the characteristic polynomial from the determinants of `A − μ` (over an infinite field) -/
theorem charpoly_of_det' {F : Type*} [Field F] [Infinite F] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (A : Matrix ι ι F) (c : Fin n → F) (d : Fin n → ℕ)
    (h : ∀ μ : F, (A - μ • (1 : Matrix ι ι F)).det = ∏ t, (c t - μ) ^ (2 * d t)) :
    A.charpoly = ∏ t, (X - C (c t)) ^ (2 * d t) := by
  have hq : (∏ t, (X - C (c t)) ^ (2 * d t) : F[X]).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun t _ => (Polynomial.monic_X_sub_C _).pow _
  have h1 : A.charpoly = C ((-1) ^ Fintype.card ι) * ∏ t, (X - C (c t)) ^ (2 * d t) := by
    refine Polynomial.funext fun μ => ?_
    rw [Matrix.eval_charpoly, eval_mul, eval_C, eval_prod]
    have e1 : Matrix.scalar ι μ - A = -(A - μ • (1 : Matrix ι ι F)) := by
      rw [neg_sub]; congr 1
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [e1, Matrix.det_neg, h]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [eval_pow, eval_sub, eval_X, eval_C, ← (even_two_mul (d t)).neg_pow, neg_sub]
  have h2 := congrArg Polynomial.leadingCoeff h1
  rw [(Matrix.charpoly_monic A).leadingCoeff, leadingCoeff_mul, leadingCoeff_C, hq.leadingCoeff,
    mul_one] at h2
  rw [h1, ← h2, map_one, one_mul]

/-- the same for an endomorphism of a finite-dimensional space -/
theorem charpoly_of_detL {F V : Type*} [Field F] [Infinite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n : ℕ} (f : Module.End F V) (c : Fin n → F) (d : Fin n → ℕ)
    (h : ∀ μ : F, LinearMap.det (f - μ • (1 : Module.End F V)) = ∏ t, (c t - μ) ^ (2 * d t)) :
    f.charpoly = ∏ t, (X - C (c t)) ^ (2 * d t) := by
  classical
  set b := Module.finBasis F V
  rw [← LinearMap.charpoly_toMatrix f b]
  refine charpoly_of_det' _ c d fun μ => ?_
  rw [← h μ, ← LinearMap.det_toMatrix b, map_sub, map_smul, LinearMap.toMatrix_one]

theorem infinite_K : Infinite 𝕂 :=
  Infinite.of_injective (fun n : ℕ => (n : 𝕂)) Nat.cast_injective

/-- **the generic multiplicity bound** -/
theorem finrank_joint_le (ED : EigenData T) (t : Fin ED.n) :
    finrank 𝕂 (jointSpace 𝕂 T (ED.lam t)) ≤ finrank 𝕂 (kerF 𝕂 T) + 2 * ED.d t := by
  classical
  have : Infinite 𝕂 := infinite_K
  set Tx := T3 T 𝕂 (xF 𝕂 T) with hTx
  obtain ⟨Cm, hC⟩ := Submodule.exists_isCompl (LinearMap.ker Tx)
  have hT := T3_isAlt3 T 𝕂
  have hmax := T3_maximal T 𝕂
  obtain ⟨h₀, h₀H, hsep⟩ := S3.O15.exists_sep ED
  set h₁ : LinearMap.ker Tx := ⟨toBar h₀, (mem_ker_T3 T 𝕂 _).2 (toBar_mem h₀H)⟩ with hh₁
  set xk : LinearMap.ker Tx := ⟨xF 𝕂 T, by rw [LinearMap.mem_ker]; exact LinearMap.ext fun v => hT.h12 _ v⟩ with hxk
  have hop1 : op hT hC xk = 1 := op_self hT hC
  set f := op hT hC h₁ with hf
  have hlam1 : ∀ s, ED.lam s (xF 𝕂 T) = 1 := fun s => by rw [xF_eq]; exact ED.at_x s
  have hdet : ∀ c : 𝕂, LinearMap.det (f - c • (1 : Module.End 𝕂 Cm)) =
      ∏ s, (ED.lam s (toBar h₀) - c) ^ (2 * ED.d s) := by
    intro c
    have h := det_op ED hT hC (h₁ - c • xk)
    rw [map_sub, map_smul, hop1] at h
    rw [h]
    refine Finset.prod_congr rfl fun s _ => ?_
    have e : ((h₁ - c • xk : LinearMap.ker Tx) : Idx m₁ m₂ m₃ → 𝕂) = toBar h₀ - c • xF 𝕂 T := rfl
    rw [e, map_sub, map_smul, hlam1, smul_eq_mul, mul_one]
  have hchar : f.charpoly = ∏ s, (X - C (ED.lam s (toBar h₀))) ^ (2 * ED.d s) :=
    charpoly_of_detL f _ _ hdet
  have hinj : Function.Injective fun s => ED.lam s (toBar h₀) := fun s s' e => by
    by_contra hne; exact hsep s s' hne e
  have hmult : finrank 𝕂 (f.maxGenEigenspace (ED.lam t (toBar h₀))) = 2 * ED.d t := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, hchar]
    exact S3.O15.rootMult_prod _ hinj (fun s => 2 * ED.d s) t
  -- the representing operator `A_{h₁} ∘ π`
  set π := Cm.projectionOnto (LinearMap.ker Tx) hC.symm with hπ
  have hsub : ∀ u, u - (π u : Idx m₁ m₂ m₃ → 𝕂) ∈ LinearMap.ker Tx := fun u => by
    rw [hπ, Submodule.coe_projectionOnto_apply]; exact Submodule.sub_projection_mem _ _
  set B : Module.End 𝕂 (Idx m₁ m₂ m₃ → 𝕂) := Cm.subtype ∘ₗ f ∘ₗ π with hB
  have hBrep : ∀ z, Tx (B z) = T3 T 𝕂 (toBar h₀) z := by
    intro z
    have h1 : Tx (B z) = T3 T 𝕂 (toBar h₀) (π z) := op_spec' hT hmax hC h₁ (π z)
    rw [h1]
    have h2 : T3 T 𝕂 (toBar h₀) (z - π z) = 0 := by
      exact LinearMap.ext fun u => kills_kernel hT hmax u h₁.2 (hsub z)
    rw [map_sub, sub_eq_zero] at h2
    exact h2.symm
  have hRep : RepresentsF 𝕂 T (toBar h₀) B := fun z p => by
    rw [← T3_eq_tauF, ← T3_eq_tauF]
    show Tx (B z) p = _
    rw [hBrep]
  -- `K_t ⊆ H ⊕ (generalized eigenspace)`
  set c := ED.lam t (toBar h₀) with hc
  have hle : jointSpace 𝕂 T (ED.lam t) ≤
      LinearMap.ker Tx ⊔ (f.maxGenEigenspace c).map Cm.subtype := by
    intro d hd
    have h1 := hd (toBar h₀) (toBar_mem h₀H) B hRep
    rw [← mem_ker_T3] at h1
    obtain ⟨hq1, hq2⟩ := quotient_pow hT hmax hC h₁ B hBrep c (Fintype.card (Idx m₁ m₂ m₃))
    set N := Fintype.card (Idx m₁ m₂ m₃)
    have h2 : ((B - c • LinearMap.id : Module.End 𝕂 (Idx m₁ m₂ m₃ → 𝕂)) ^ N) (π d : Idx m₁ m₂ m₃ → 𝕂) ∈
        LinearMap.ker Tx := by
      have e : (π d : Idx m₁ m₂ m₃ → 𝕂) = d - (d - π d) := by abel
      rw [e, map_sub]
      exact Submodule.sub_mem _ h1 (hq1 _ (hsub d))
    have h3 := hq2 (π d)
    have h4 : ((((f - c • (1 : Module.End 𝕂 Cm)) ^ N) (π d) : Cm) : Idx m₁ m₂ m₃ → 𝕂) ∈
        LinearMap.ker Tx := by
      have := Submodule.sub_mem _ h2 h3
      rwa [sub_sub_cancel] at this
    have h5 : ((f - c • (1 : Module.End 𝕂 Cm)) ^ N) (π d) = 0 := by
      have hdis := hC.disjoint
      rw [Submodule.disjoint_def] at hdis
      exact Subtype.ext (hdis _ h4 (Subtype.property _))
    have h6 : π d ∈ f.maxGenEigenspace c := (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨N, h5⟩
    have e : d = (d - π d) + (π d : Idx m₁ m₂ m₃ → 𝕂) := by abel
    rw [e]
    exact Submodule.add_mem_sup (hsub d) ⟨π d, h6, rfl⟩
  have hkerF : LinearMap.ker Tx = kerF 𝕂 T := by
    ext h; exact mem_ker_T3 T 𝕂 h
  calc finrank 𝕂 (jointSpace 𝕂 T (ED.lam t))
      ≤ finrank 𝕂 ↥(LinearMap.ker Tx ⊔ (f.maxGenEigenspace c).map Cm.subtype) := Submodule.finrank_mono hle
    _ ≤ finrank 𝕂 (LinearMap.ker Tx) + finrank 𝕂 ((f.maxGenEigenspace c).map Cm.subtype) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ = finrank 𝕂 (kerF 𝕂 T) + 2 * ED.d t := by
        rw [hkerF, Submodule.finrank_map_subtype_eq, hmult]

end PtMul

end S45

end Circle
