import P.S3.Graph16Lift
import P.S3.Graph16Spec
import P.S3.Graph16Stmt

/-!
# S3/Graph16PtFac — the eigenform factorization at a point, for branch values

At a point `p` of `ℂ^{ZX}` with `z(p) ≠ 0`, for values `Lam` of the eigenform coefficients compatible with all
relations over `K̄` (`BranchVal`) and a principal `J` with `|J| = rank ω` and `det ω(p)_J ≠ 0`:
for every `h ∈ ker ω(p)` and `μ ∈ ℂ`,
`det (ι_{μ x(p) − h} τ_{z(p)})_J = det ω(p)_J · ∏_s (μ − Lam_s(h))^{2 d_s}` (`pt_factor`),
from `EigenData.factor` through the specialization framework `Graph16Spec` (`SpecAt`), with a kernel basis by
Schur vectors (`yK`). Also `rank ω(p) = |J|` (`rank_pt`).
-/

open Matrix MvPolynomial Circle

noncomputable section

namespace S3.G16

open PV

variable {m₁ m₂ m₃ : ℕ}

theorem tauZ_skew {F : Type*} [Field F] (T : Trio m₁ m₂ m₃) (z : F) (u a b : Idx m₁ m₂ m₃) :
    T.tauZ z u b a = -T.tauZ z u a b := by
  rcases u with u | u | u <;> rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp [Trio.tauZ, altExtend]

theorem contract_tauZ_skew {F : Type*} [Field F] (T : Trio m₁ m₂ m₃) (z : F) (y : Idx m₁ m₂ m₃ → F)
    (a b : Idx m₁ m₂ m₃) : contract (T.tauZ z) y b a = -contract (T.tauZ z) y a b := by
  simp only [contract, tauZ_skew T z _ a b, mul_neg, Finset.sum_neg_distrib]

/-! ## generic closure facts for `SpecAt` -/

section gen

variable {K : Type*} [Field K] [Algebra ℂ K] {σ : Type*} {e : σ → K} {p : σ → ℂ}

theorem SpecAt.adjugate {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n K} {Mv : Matrix n n ℂ}
    (h : ∀ a b, SpecAt e p (M a b) (Mv a b)) (i j : n) : SpecAt e p (M.adjugate i j) (Mv.adjugate i j) := by
  rw [adjugate_apply, adjugate_apply]
  refine SpecAt.det fun a b => ?_
  simp only [updateRow_apply, Pi.single_apply]
  split_ifs
  · exact SpecAt.one
  · exact SpecAt.zero
  · exact h a b

theorem SpecAt.schur {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K} {Mv : Matrix ι ι ℂ}
    (h : ∀ a b, SpecAt e p (M a b) (Mv a b)) (J : Finset ι) (b : {a // a ∉ J}) (a : ι) :
    SpecAt e p (yK M J b a) (yK Mv J b a) := by
  unfold yK
  split_ifs
  · refine SpecAt.neg ?_
    simp only [Matrix.mul_apply]
    exact SpecAt.sum _ fun k _ => (SpecAt.adjugate (fun a b => h _ _) _ _).mul (h _ _)
  · exact SpecAt.det fun a b => h _ _
  · exact SpecAt.zero

end gen

/-! ## the eigenform coefficients -/

section eig

variable {T : Trio m₁ m₂ m₃} (ED : EigenData T)

/-- the point of `ZX ⊕ (n × Idx)` given by `p` and `Lam` -/
def ptL (p : ZX m₁ m₂ m₃ → ℂ) (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) :
    ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃) → ℂ :=
  Sum.elim p fun sa => Lam sa.1 sa.2

theorem compat_of_branch {p : ZX m₁ m₂ m₃ → ℂ} {Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ}
    (h : BranchVal ED p Lam) : Compat (eigVals ED) (ptL ED p Lam) := h

/-- `ω(p)` -/
def omegaPt (T : Trio m₁ m₂ m₃) (p : ZX m₁ m₂ m₃ → ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  contract (T.tauZ (p none)) fun a => p (some a)

variable {ED} {p : ZX m₁ m₂ m₃ → ℂ} {Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ}

theorem spec_z : SpecAt (eigVals ED) (ptL ED p Lam) (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt none))
    (p none) := SpecAt.gen (Sum.inl none)

theorem spec_x (a : Idx m₁ m₂ m₃) : SpecAt (eigVals ED) (ptL ED p Lam)
    (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt (some a))) (p (some a)) := SpecAt.gen (Sum.inl (some a))

theorem spec_lam (s : Fin ED.n) (a : Idx m₁ m₂ m₃) : SpecAt (eigVals ED) (ptL ED p Lam)
    (ED.lam s (fun b => if a = b then 1 else 0)) (Lam s a) := SpecAt.gen (Sum.inr (s, a))

theorem spec_tauZ (hc : Compat (eigVals ED) (ptL ED p Lam)) (hz : p none ≠ 0) (u a b : Idx m₁ m₂ m₃) :
    SpecAt (eigVals ED) (ptL ED p Lam)
      (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (T.tauZ (genPt none) u a b)) (T.tauZ (p none) u a b) := by
  rw [tauZ_map]
  have hzp := (spec_z (ED := ED) (p := p) (Lam := Lam)).zpow hc hz
  rcases u with u | u | u <;> rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp only [Trio.tauZ, altExtend] <;>
    first | exact SpecAt.zero | exact hzp _ | exact (hzp _).neg

theorem spec_contract (hc : Compat (eigVals ED) (ptL ED p Lam)) (hz : p none ≠ 0)
    {h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} {hp : Idx m₁ m₂ m₃ → ℂ}
    (hh : ∀ a, SpecAt (eigVals ED) (ptL ED p Lam) (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (h a)) (hp a))
    (a b : Idx m₁ m₂ m₃) :
    SpecAt (eigVals ED) (ptL ED p Lam)
      (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (contract (T.tauZ (genPt none)) h a b))
      (contract (T.tauZ (p none)) hp a b) := by
  simp only [contract, map_sum, map_mul]
  exact SpecAt.sum _ fun u _ => (hh u).mul (spec_tauZ hc hz u a b)

theorem spec_omega (hc : Compat (eigVals ED) (ptL ED p Lam)) (hz : p none ≠ 0) (a b : Idx m₁ m₂ m₃) :
    SpecAt (eigVals ED) (ptL ED p Lam) (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (omegaGen T a b))
      (omegaPt T p a b) :=
  spec_contract hc hz (fun a => spec_x a) a b

theorem spec_lamh (h : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) {hp : Idx m₁ m₂ m₃ → ℂ}
    (hh : ∀ a, SpecAt (eigVals ED) (ptL ED p Lam) (h a) (hp a)) (s : Fin ED.n) :
    SpecAt (eigVals ED) (ptL ED p Lam) (ED.lam s h) (∑ a, hp a * Lam s a) := by
  rw [LinearMap.pi_apply_eq_sum_univ (ED.lam s) h]
  exact SpecAt.sum _ fun a _ => by rw [smul_eq_mul]; exact (hh a).mul (spec_lam s a)

/-- the submatrix determinant of `ω`, mapped to `K̄`, specializes -/
theorem spec_det_omega (hc : Compat (eigVals ED) (ptL ED p Lam)) (hz : p none ≠ 0) (J : Finset (Idx m₁ m₂ m₃)) :
    SpecAt (eigVals ED) (ptL ED p Lam)
      (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) ((omegaGen T).submatrix (Subtype.val : J → _) Subtype.val).det)
      ((omegaPt T p).submatrix (Subtype.val : J → _) Subtype.val).det := by
  rw [RingHom.map_det]
  exact SpecAt.det fun a b => spec_omega hc hz a.1 b.1

theorem det_omega_ne (hc : Compat (eigVals ED) (ptL ED p Lam)) (hz : p none ≠ 0) {J : Finset (Idx m₁ m₂ m₃)}
    (hJ : ((omegaPt T p).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0) :
    ((omegaGen T).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0 := by
  intro h0
  have h1 := spec_det_omega (ED := ED) (Lam := Lam) hc hz J
  rw [h0, map_zero] at h1
  exact hJ (h1.unique hc SpecAt.zero)

/-- **the rank of `ω(p)` is `|J|`** -/
theorem rank_pt (hc : Compat (eigVals ED) (ptL ED p Lam)) (hz : p none ≠ 0) {J : Finset (Idx m₁ m₂ m₃)}
    (hJc : J.card = (omegaGen T).rank)
    (hJ : ((omegaPt T p).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0) :
    (omegaPt T p).rank = J.card := by
  classical
  apply le_antisymm
  · obtain ⟨J', hJ', hd'⟩ := exists_principal_det_ne_zero (omegaPt T p)
      (fun a b => contract_tauZ_skew T (p none) _ a b)
    rw [← hJ', hJc]
    have h1 := det_omega_ne (ED := ED) (Lam := Lam) hc hz hd'
    have h2 := rank_submatrix_le (omegaGen T) (Subtype.val : J' → Idx m₁ m₂ m₃) (Subtype.val : J' → Idx m₁ m₂ m₃)
    rw [rank_of_det_ne_zero h1, Fintype.card_coe] at h2
    exact h2
  · have h2 := rank_submatrix_le (omegaPt T p) (Subtype.val : J → Idx m₁ m₂ m₃) (Subtype.val : J → Idx m₁ m₂ m₃)
    rw [rank_of_det_ne_zero hJ, Fintype.card_coe] at h2
    exact h2

set_option maxHeartbeats 1000000 in
/-- **the factorization at a point** -/
theorem pt_factor (hc : Compat (eigVals ED) (ptL ED p Lam)) (hz : p none ≠ 0) {J : Finset (Idx m₁ m₂ m₃)}
    (hJc : J.card = (omegaGen T).rank)
    (hJ : ((omegaPt T p).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0)
    (h : Idx m₁ m₂ m₃ → ℂ) (hh : omegaPt T p *ᵥ h = 0) (μ : ℂ) :
    ((contract (T.tauZ (p none)) (fun a => μ * p (some a) - h a)).submatrix (Subtype.val : J → _)
        Subtype.val).det =
      ((omegaPt T p).submatrix (Subtype.val : J → _) Subtype.val).det *
        ∏ s, (μ - ∑ a, h a * Lam s a) ^ (2 * ED.d s) := by
  classical
  set ω := omegaGen T
  set dG := (ω.submatrix (Subtype.val : J → _) Subtype.val).det
  set dP := ((omegaPt T p).submatrix (Subtype.val : J → _) Subtype.val).det
  have hdG : dG ≠ 0 := det_omega_ne hc hz hJ
  have hrG : ω.rank = J.card := hJc.symm
  have hrP : (omegaPt T p).rank = J.card := rank_pt hc hz hJc hJ
  -- the generic kernel vector
  set H : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ :=
    dG⁻¹ • ∑ b : {a // a ∉ J}, algebraMap ℂ (Kzx m₁ m₂ m₃) (h b) • yK ω J b with hH
  have hHmem : H ∈ Hgen T := by
    show ω *ᵥ H = 0
    rw [hH, mulVec_smul, mulVec_sum]
    simp only [mulVec_smul, schur_kernel ω J hrG hdG, smul_zero, Finset.sum_const_zero]
  have hspan := schur_span (omegaPt T p) J hJ hrP h hh
  have hHv : ∀ a, SpecAt (eigVals ED) (ptL ED p Lam) (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (H a)) (h a) := by
    intro a
    have e1 : h a = dP⁻¹ * ∑ b : {a // a ∉ J}, h b * yK (omegaPt T p) J b a := by
      have := congrFun hspan a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [this, inv_mul_cancel_left₀ hJ]
    rw [e1]
    simp only [hH, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_mul, map_inv₀, map_sum]
    refine ((spec_det_omega hc hz J).inv hc hJ).mul (SpecAt.sum _ fun b _ => ?_)
    rw [← IsScalarTower.algebraMap_apply]
    refine (SpecAt.const (h b)).mul ?_
    rw [yK_map]
    exact SpecAt.schur (fun a b => spec_omega hc hz a b) J b a
  -- apply the factorization to `μ x − H`
  set X : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun v => genPt (some v)
  have hX : X ∈ Hgen T := S45.x_mem_Hgen' T
  set W := algebraMap ℂ (Kzx m₁ m₂ m₃) μ • X - H
  have hW : W ∈ Hgen T := (Hgen T).sub_mem ((Hgen T).smul_mem _ hX) hHmem
  have hf := ED.factor J hJc W hW
  have hWv : ∀ a, SpecAt (eigVals ED) (ptL ED p Lam) (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (W a))
      (μ * p (some a) - h a) := fun a => by
    simp only [W, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, X]
    rw [← IsScalarTower.algebraMap_apply]
    exact ((SpecAt.const μ).mul (spec_x a)).sub (hHv a)
  have hL : SpecAt (eigVals ED) (ptL ED p Lam)
      (Matrix.of fun a b : J => algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)
        (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) W a.1 b.1)).det
      ((contract (T.tauZ (p none)) (fun a => μ * p (some a) - h a)).submatrix (Subtype.val : J → _)
        Subtype.val).det :=
    SpecAt.det fun a b => spec_contract hc hz hWv a.1 b.1
  have hlamW : ∀ s, ED.lam s (toBar W) = algebraMap ℂ (Kbar m₁ m₂ m₃) μ - ED.lam s (toBar H) := by
    intro s
    have : toBar W = algebraMap ℂ (Kbar m₁ m₂ m₃) μ • toBar X - toBar H := by
      funext a
      simp only [toBar, W, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul]
      rw [← IsScalarTower.algebraMap_apply]
    rw [this, map_sub, map_smul, ED.at_x s, smul_eq_mul, mul_one]
  have hR : SpecAt (eigVals ED) (ptL ED p Lam)
      ((Matrix.of fun a b : J => algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (ω a.1 b.1)).det *
        ∏ s, ED.lam s (toBar W) ^ (2 * ED.d s))
      (dP * ∏ s, (μ - ∑ a, h a * Lam s a) ^ (2 * ED.d s)) := by
    have hd : SpecAt (eigVals ED) (ptL ED p Lam)
        (Matrix.of fun a b : J => algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (ω a.1 b.1)).det dP :=
      SpecAt.det (M := Matrix.of fun a b : J => algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (ω a.1 b.1))
        (Mv := (omegaPt T p).submatrix (Subtype.val : J → _) Subtype.val) fun a b => spec_omega hc hz a.1 b.1
    refine hd.mul (SpecAt.prod _ fun s _ => ?_)
    rw [hlamW]
    exact ((SpecAt.const μ).sub (spec_lamh (toBar H) hHv s)).pow _
  rw [hf] at hL
  exact hL.unique hc hR

/-- **the root argument at a point**: if `τ(ℓ(h) x − h)_J` is singular for every `h ∈ ker ω(p)`, and one
`h* ∈ ker ω(p)` separates `ℓ` from every `Lam_s`, `s ∉ S`, then `ℓ = Lam_{s₀}` on `ker ω(p)` for some `s₀ ∈ S` -/
theorem pt_root (hc : Compat (eigVals ED) (ptL ED p Lam)) (hz : p none ≠ 0) {J : Finset (Idx m₁ m₂ m₃)}
    (hJc : J.card = (omegaGen T).rank)
    (hJ : ((omegaPt T p).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0)
    (ℓ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)
    (hdeg : ∀ h, omegaPt T p *ᵥ h = 0 →
      ((contract (T.tauZ (p none)) (fun a => ℓ h * p (some a) - h a)).submatrix (Subtype.val : J → _)
        Subtype.val).det = 0)
    (S : Set (Fin ED.n))
    (hstar : ∃ hs, omegaPt T p *ᵥ hs = 0 ∧ ∀ s ∉ S, ℓ hs ≠ ∑ a, hs a * Lam s a) :
    ∃ s₀ ∈ S, ∀ h, omegaPt T p *ᵥ h = 0 → ∑ a, h a * Lam s₀ a = ℓ h := by
  classical
  set P := LinearMap.ker (omegaPt T p).mulVecLin
  set f : Fin ED.n → Module.Dual ℂ (Idx m₁ m₂ m₃ → ℂ) := fun s =>
    ℓ - ∑ a, Lam s a • LinearMap.proj a
  have hf : ∀ s h, f s h = ℓ h - ∑ a, h a * Lam s a := fun s h => by
    simp only [f, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, mul_comm]
  by_cases hex : ∃ s, ∀ x ∈ P, f s x = 0
  · obtain ⟨s, hs⟩ := hex
    have hsS : s ∈ S := by
      by_contra hn
      obtain ⟨h', hh', hne⟩ := hstar
      have := hs h' hh'
      rw [hf, sub_eq_zero] at this
      exact hne s hn this
    refine ⟨s, hsS, fun h hh => ?_⟩
    have := hs h hh
    rw [hf, sub_eq_zero] at this
    exact this.symm
  · push Not at hex
    obtain ⟨x, hxP, hx⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists P f hex
    have hxk : omegaPt T p *ᵥ x = 0 := hxP
    have h1 := pt_factor hc hz hJc hJ x hxk (ℓ x)
    rw [hdeg x hxk] at h1
    have h2 : ∏ s, (ℓ x - ∑ a, x a * Lam s a) ^ (2 * ED.d s) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun s _ => pow_ne_zero _ (by rw [← hf]; exact hx s)
    exact absurd h1.symm (mul_ne_zero hJ h2)

end eig

end S3.G16
