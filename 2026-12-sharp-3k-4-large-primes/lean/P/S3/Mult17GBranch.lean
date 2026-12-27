import P.S3.Mult17GRoot

/-!
# S3/Mult17GBranch — D1: branch values exist at every point off a nonzero polynomial (`branchValExists`)

the plan, part D1. The coefficients `α_{s,a} = λ_s(e_a) ∈ K̄` are algebraic over `R = ℂ[z, x]`; for a nonzero
`c ∈ R` the `β = c α` are integral over `R` (`Algebra.IsAlgebraic.exists_integral_multiples`), so `B = R[β] ⊆ K̄` is
integral over `R`. At a point `p` with `c(p) ≠ 0`, the maximal ideal `ker(eval_p)` of `R` lies under a maximal ideal
`Q` of `B` (going up); `B/Q` is integral, hence algebraic, over `ℂ = R/ker(eval_p)`, so it embeds into `ℂ`
(`IsAlgClosed.lift`). The composite `ψ : B → ℂ` extends `eval_p`; `Lam = ψ(β)/c(p)` satisfies every relation over
`K̄` (`exists_scaled`: a relation in `(z, x, α)` becomes, after multiplying by `c^N`, a relation in `(z, x, β)` with
values in `B`).
-/

open Polynomial Circle

noncomputable section

namespace S3.M17

open S3.G16

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- **clearing the denominator `c` of the second group of variables** -/
theorem exists_scaled {σ ι : Type*} (c : MvPolynomial σ ℂ) (P : MvPolynomial (σ ⊕ ι) ℂ) :
    ∃ (N : ℕ) (P' : MvPolynomial (σ ⊕ ι) ℂ), ∀ (S : Type) [CommRing S] [Algebra ℂ S] (u : σ → S) (a b : ι → S),
      (∀ i, MvPolynomial.aeval u c * a i = b i) →
        MvPolynomial.aeval (Sum.elim u b) P' = MvPolynomial.aeval u c ^ N * MvPolynomial.aeval (Sum.elim u a) P := by
  have hc : ∀ (S : Type) [CommRing S] [Algebra ℂ S] (u : σ → S) (b : ι → S),
      MvPolynomial.aeval (Sum.elim u b) (MvPolynomial.rename Sum.inl c) = MvPolynomial.aeval u c := by
    intro S _ _ u b
    rw [MvPolynomial.aeval_rename]; rfl
  induction P using MvPolynomial.induction_on with
  | C x => exact ⟨0, MvPolynomial.C x, fun S _ _ u a b _ => by simp⟩
  | add P₁ P₂ h₁ h₂ =>
    obtain ⟨N₁, Q₁, hQ₁⟩ := h₁
    obtain ⟨N₂, Q₂, hQ₂⟩ := h₂
    refine ⟨N₁ + N₂, MvPolynomial.rename Sum.inl c ^ N₂ * Q₁ + MvPolynomial.rename Sum.inl c ^ N₁ * Q₂,
      fun S _ _ u a b hab => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hc, hQ₁ S u a b hab, hQ₂ S u a b hab, map_add]
    ring
  | mul_X P o h =>
    obtain ⟨N, Q, hQ⟩ := h
    rcases o with o | i
    · refine ⟨N, Q * MvPolynomial.X (Sum.inl o), fun S _ _ u a b hab => ?_⟩
      rw [map_mul, map_mul, hQ S u a b hab, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp only [Sum.elim_inl]; ring
    · refine ⟨N + 1, Q * MvPolynomial.X (Sum.inr i), fun S _ _ u a b hab => ?_⟩
      rw [map_mul, map_mul, hQ S u a b hab, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp only [Sum.elim_inr, ← hab i]; ring

theorem aeval_X_algebraMap {σ : Type*} {S : Type*} [CommRing S] [Algebra (MvPolynomial σ ℂ) S] [Algebra ℂ S]
    [IsScalarTower ℂ (MvPolynomial σ ℂ) S] (c : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun o => algebraMap (MvPolynomial σ ℂ) S (MvPolynomial.X o)) c =
      algebraMap (MvPolynomial σ ℂ) S c := by
  induction c using MvPolynomial.induction_on with
  | C x =>
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply ℂ (MvPolynomial σ ℂ) S, MvPolynomial.algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f o hf => rw [map_mul, map_mul, hf, MvPolynomial.aeval_X]

set_option maxHeartbeats 1000000 in
/-- **D1: branch values exist off a nonzero polynomial** -/
theorem branchValExists {T : Trio m₁ m₂ m₃} (ED : EigenData T) : BranchValExists ED := by
  classical
  set ι := Fin ED.n × Idx m₁ m₂ m₃
  set α : ι → Kb := fun sa => ED.lam sa.1 (fun b => if sa.2 = b then 1 else 0)
  have h1 : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K (nonZeroDivisors R)
  have h2 : Algebra.IsAlgebraic R Kb := Algebra.IsAlgebraic.trans R K Kb
  obtain ⟨c, hc0, hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples R (Finset.univ.image α)
  set β : ι → Kb := fun i => c • α i
  have hβint : ∀ i, IsIntegral R (β i) := fun i => hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  set B : Subalgebra R Kb := Algebra.adjoin R (Set.range β)
  have hBint : Algebra.IsIntegral R B := Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact hβint i)
  have hinjRKb : Function.Injective (algebraMap R Kb) := by
    rw [IsScalarTower.algebraMap_eq R K Kb]
    exact (algebraMap K Kb).injective.comp (IsFractionRing.injective R K)
  have hinjRB : Function.Injective (algebraMap R B) := fun x y e => hinjRKb (by
    have := congrArg (fun z : B => (z : Kb)) e
    simpa using this)
  refine ⟨c, hc0, fun p hp => ?_⟩
  set m : Ideal R := RingHom.ker (MvPolynomial.eval p : R →+* ℂ)
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun z => ⟨MvPolynomial.C z, by simp⟩
  have hker : RingHom.ker (algebraMap R B) ≤ m := by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 hinjRB]; exact bot_le
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m hker
  haveI := hQmax
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  -- `R → B/Q` factors through `eval_p`
  have hkey : ∀ r : R, algebraMap R (B ⧸ Q) r = algebraMap ℂ (B ⧸ Q) (MvPolynomial.eval p r) := by
    intro r
    rw [IsScalarTower.algebraMap_apply ℂ R (B ⧸ Q), ← sub_eq_zero, ← map_sub,
      ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
    have hm' : r - algebraMap ℂ R (MvPolynomial.eval p r) ∈ m := by
      rw [RingHom.mem_ker, map_sub, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, sub_self]
    rw [← hQ] at hm'
    exact hm'
  -- `B/Q` is integral over `ℂ`
  have hFint : Algebra.IsIntegral ℂ (B ⧸ Q) := by
    constructor
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨f, hfm, hf⟩ := (Algebra.IsIntegral.isIntegral x : IsIntegral R x)
    refine ⟨f.map (MvPolynomial.eval p), hfm.map _, ?_⟩
    rw [eval₂_map]
    have e : (algebraMap ℂ (B ⧸ Q)).comp (MvPolynomial.eval p) = (Ideal.Quotient.mk Q).comp (algebraMap R B) :=
      RingHom.ext fun r => by rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.mk_algebraMap, hkey]
    rw [e, ← hom_eval₂, hf, map_zero]
  haveI : Algebra.IsAlgebraic ℂ (B ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  haveI : Module.IsTorsionFree ℂ (B ⧸ Q) := Module.IsTorsionFree.of_smul_eq_zero fun r z h => by
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.1 h).imp (fun h => (algebraMap ℂ (B ⧸ Q)).injective (by rw [h, map_zero])) id
  set φ : (B ⧸ Q) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  set ψ : B →ₐ[ℂ] ℂ := φ.comp (Ideal.Quotient.mkₐ ℂ Q)
  have hψR : ∀ r : R, ψ (algebraMap R B r) = MvPolynomial.eval p r := fun r => by
    show φ (Ideal.Quotient.mk Q (algebraMap R B r)) = _
    rw [Ideal.Quotient.mk_algebraMap, hkey, AlgHom.commutes]
    rfl
  set βB : ι → B := fun i => ⟨β i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hcp : MvPolynomial.eval p c ≠ 0 := hp
  refine ⟨fun s a => ψ (βB (s, a)) / MvPolynomial.eval p c, fun P hP => ?_⟩
  obtain ⟨N, P', hP'⟩ := exists_scaled c P
  set uB : ZX m₁ m₂ m₃ → B := fun o => algebraMap R B (MvPolynomial.X o)
  -- in `K̄`
  have hK : MvPolynomial.aeval (Sum.elim (fun o => (uB o : Kb)) β) P' = 0 := by
    have hcK : MvPolynomial.aeval (fun o => (uB o : Kb)) c = algebraMap R Kb c := by
      have : (fun o => (uB o : Kb)) = fun o => algebraMap R Kb (MvPolynomial.X o) := rfl
      rw [this, aeval_X_algebraMap]
    rw [hP' Kb _ α β (fun i => by rw [hcK, ← Algebra.smul_def])]
    have heig : Sum.elim (fun o => (uB o : Kb)) α = eigVals ED := by
      funext o
      rcases o with o | sa
      · show algebraMap R Kb (MvPolynomial.X o) = algebraMap K Kb (genPt o)
        rw [IsScalarTower.algebraMap_apply R K Kb]; rfl
      · rfl
    rw [heig, hP, mul_zero]
  -- in `B`
  have hB : MvPolynomial.aeval (Sum.elim uB βB) P' = 0 := by
    apply Subtype.ext
    have := MvPolynomial.comp_aeval (Sum.elim uB βB) (B.val.restrictScalars ℂ)
    have h3 := congrArg (fun f => f P') this
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Subalgebra.coe_val] at h3
    rw [Subalgebra.coe_zero, h3, ← hK]
    refine congrArg (fun f => MvPolynomial.aeval f P') ?_
    funext o; rcases o with o | i <;> rfl
  -- at `p`
  have hψ := MvPolynomial.comp_aeval (Sum.elim uB βB) ψ
  have h4 := congrArg (fun f => f P') hψ
  simp only [AlgHom.comp_apply, hB, map_zero] at h4
  have hpts : (fun i => ψ (Sum.elim uB βB i)) = Sum.elim p (fun i => ψ (βB i)) := by
    funext o; rcases o with o | i
    · show ψ (algebraMap R B (MvPolynomial.X o)) = p o
      rw [hψR, MvPolynomial.eval_X]
    · rfl
  rw [hpts] at h4
  have hfin := hP' ℂ p (fun i => ψ (βB i) / MvPolynomial.eval p c) (fun i => ψ (βB i)) (fun i => by
    show MvPolynomial.eval p c * _ = _; field_simp)
  rw [← h4, eq_comm, mul_eq_zero] at hfin
  rcases hfin with h | h
  · exact absurd (pow_eq_zero_iff'.1 h).1 hcp
  · show MvPolynomial.aeval _ P = 0
    convert h using 2

/-- **clause (i) of `GraphPointwise` (`PtEigenRoot`) from `GraphPt` alone** (D1 + D3) -/
theorem ptEigenRoot_of_graphPt' {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hGP : _root_.S3.GPt.GraphPt MM S3 ED sℓ)
    {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart MM.T S3.Rsp G) (hsepG : ChartSep G)
    {U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))} {w Lv : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}
    (hU : ChartPts MM.T G U w Lv) : PtEigenRoot MM.T ED sℓ U w Lv :=
  ptEigenRoot_of_graphPt hd hGP (branchValExists ED) hG hsepG hU

end S3.M17
