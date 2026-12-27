import P.S3.Graph16Nu

/-!
# S3/Graph16Wit — the polar section at a point

Values at `q` (with `1 + s ≠ 0`) of: the entries of `ω(1+s, x)` (`spec_A`), `ι(det ω_J)` (`spec_detι`), the coordinates
`a_b` and the coefficients `ψ_k` of the scaled orbit product (`spec_psi`). The values `ys` of the polar section lie in
`ker ω(p)` (`ys_ker`), and for every branch value `Lam` at `p`,
`∏_{s ∈ R} (X − s Lam_s(ys)) = Σ_k ψ_k(q) X^k` (`orbit_at_q`).
-/

open Matrix MvPolynomial Circle Filter Topology

noncomputable section

namespace S3.G16

open PV PI

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "RZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

theorem SpecAt.tauZ {L : Type*} [Field L] [Algebra ℂ L] {σ : Type*} {e : σ → L} {p : σ → ℂ}
    (hc : Compat e p) {z : L} {zv : ℂ} (hz : SpecAt e p z zv) (hzv : zv ≠ 0) (T : Trio m₁ m₂ m₃)
    (u a b : Idx m₁ m₂ m₃) : SpecAt e p (T.tauZ z u a b) (T.tauZ zv u a b) := by
  have hzp := hz.zpow hc hzv
  rcases u with u | u | u <;> rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp only [Trio.tauZ, altExtend] <;>
    first | exact SpecAt.zero | exact hzp _ | exact (hzp _).neg

theorem polarPt_none (q : SV m₁ m₂ m₃ → ℂ) : polarPt q none = 1 + q none := by
  simp [polarPt, polarSubE]

theorem spec_zsE (q : SV m₁ m₂ m₃ → ℂ) : SpecAt eSV q (zsE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (polarPt q none) := by
  have := SpecAt.of_poly (e := (eSV : SV m₁ m₂ m₃ → Kst m₁ m₂ m₃)) (p := q)
    (polarSubE (X none : RZ))
  rwa [aeval_eSV] at this

theorem spec_xsE (q : SV m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) :
    SpecAt eSV q (xsE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) a) (polarPt q (some a)) := by
  have := SpecAt.of_poly (e := (eSV : SV m₁ m₂ m₃ → Kst m₁ m₂ m₃)) (p := q)
    (polarSubE (X (some a) : RZ))
  rwa [aeval_eSV] at this

theorem spec_A (T : Trio m₁ m₂ m₃) {q : SV m₁ m₂ m₃ → ℂ} (hq : 1 + q none ≠ 0) (a b : Idx m₁ m₂ m₃) :
    SpecAt eSV q (contract (T.tauZ zsE) xsE a b) (omegaPt T (polarPt q) a b) := by
  have hz : polarPt q none ≠ 0 := by rw [polarPt_none]; exact hq
  simp only [contract, omegaPt]
  exact SpecAt.sum _ fun u _ => (spec_xsE q u).mul ((spec_zsE q).tauZ (compat_SV q) hz T u a b)

/-- the polar section is killed by `ω(1+s, x)` over `ℂ(s,v,t)` -/
theorem A_mulVec_Y (T : Trio m₁ m₂ m₃) {Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} (hW : (fun a => φ (Y' a)) ∈ Wsp T) :
    Matrix.of (contract (T.tauZ zsE) xsE) *ᵥ Y' = 0 := by
  have h := wsp_ker T hW
  funext a
  apply (φ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).injective
  rw [Pi.zero_apply, map_zero]
  have e := RingHom.map_mulVec (φ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (Matrix.of (contract (T.tauZ zsE) xsE)) Y' a
  rw [e, ← omega_map_ι, Matrix.map_map]
  have : (⇑φ ∘ ⇑ι : K → Ω m₁ m₂ m₃) = ⇑(κz (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := by
    funext c; rw [Function.comp_apply, κz_apply]
  rw [this]
  exact congrFun h a

/-- **the values of the polar section lie in `ker ω(p)`** -/
theorem ys_ker (T : Trio m₁ m₂ m₃) {Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} (hW : (fun a => φ (Y' a)) ∈ Wsp T)
    {q : SV m₁ m₂ m₃ → ℂ} (hq : 1 + q none ≠ 0) {ys : Idx m₁ m₂ m₃ → ℂ}
    (hys : ∀ a, SpecAt eSV q (Y' a) (ys a)) : omegaPt T (polarPt q) *ᵥ ys = 0 := by
  funext a
  have h0 := congrFun (A_mulVec_Y T hW) a
  have hs : SpecAt eSV q ((Matrix.of (contract (T.tauZ zsE) xsE) *ᵥ Y') a) ((omegaPt T (polarPt q) *ᵥ ys) a) := by
    simp only [mulVec, dotProduct, Matrix.of_apply]
    exact SpecAt.sum _ fun b _ => (spec_A T hq a b).mul (hys b)
  rw [h0] at hs
  exact (hs.unique (compat_SV q) SpecAt.zero)

/-- the value of `ι(det ω_J)` -/
theorem spec_detι (T : Trio m₁ m₂ m₃) {q : SV m₁ m₂ m₃ → ℂ} (hq : 1 + q none ≠ 0) (J : Finset (Idx m₁ m₂ m₃)) :
    SpecAt eSV q (ι ((omegaGen T).submatrix (Subtype.val : J → _) Subtype.val).det)
      ((omegaPt T (polarPt q)).submatrix (Subtype.val : J → _) Subtype.val).det := by
  rw [RingHom.map_det]
  refine SpecAt.det fun a b => ?_
  have : (ι.mapMatrix ((omegaGen T).submatrix (Subtype.val : J → _) Subtype.val)) a b =
      contract (T.tauZ zsE) xsE a.1 b.1 := by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun (omega_map_ι T) a.1) b.1
  rw [this]; exact spec_A T hq a.1 b.1

set_option maxHeartbeats 2000000 in
/-- **the scaled orbit product at `q`, for every branch value** -/
theorem orbit_at_q {T : Trio m₁ m₂ m₃} (ED : EigenData T) {J : Finset (Idx m₁ m₂ m₃)}
    (hJc : J.card = (omegaGen T).rank) {Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} (hW : (fun a => φ (Y' a)) ∈ Wsp T)
    {q : SV m₁ m₂ m₃ → ℂ} (hq : 1 + q none ≠ 0) {ys : Idx m₁ m₂ m₃ → ℂ}
    (hys : ∀ a, SpecAt eSV q (Y' a) (ys a)) {Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ}
    (hL : BranchVal ED (polarPt q) Lam)
    (hJp : ((omegaPt T (polarPt q)).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0)
    (R : Finset (Fin ED.n)) (Φ : MvPolynomial (Option {a // a ∉ J}) K)
    (hΦ : Φ.map (algebraMap K Kb) = orbitPoly ED R (schurB T J))
    (N D : (Option {a // a ∉ J} →₀ ℕ) → RZ)
    (hND : ∀ m, Φ.coeff m = algebraMap RZ K (N m) / algebraMap RZ K (D m))
    (hDp : ∀ m ∈ Φ.support, eval (polarPt q) (D m) ≠ 0) (X : ℂ) :
    ∏ s ∈ R, (X - q none * ∑ a, ys a * Lam s a) =
      ∑ m ∈ Φ.support, eval (polarPt q) (N m) / eval (polarPt q) (D m) * X ^ (m none) *
        ∏ b : {a // a ∉ J}, (q none * (ys b.1 /
          ((omegaPt T (polarPt q)).submatrix (Subtype.val : J → _) Subtype.val).det)) ^ (m (some b)) := by
  classical
  set p := polarPt q
  set dP := ((omegaPt T p).submatrix (Subtype.val : J → _) Subtype.val).det
  have hz : p none ≠ 0 := by show polarPt q none ≠ 0; rw [polarPt_none]; exact hq
  have hc := compat_of_branch ED hL
  set βp : {a // a ∉ J} → Idx m₁ m₂ m₃ → ℂ := fun b => yK (omegaPt T p) J b
  have hβ : ∀ b a, SpecAt (eigVals ED) (ptL ED p Lam) (algebraMap K Kb (schurB T J b a)) (βp b a) := by
    intro b a
    show SpecAt _ _ (algebraMap K Kb (yK (omegaGen T) J b a)) (yK (omegaPt T p) J b a)
    rw [yK_map]
    exact SpecAt.schur (fun a b => spec_omega hc hz a b) J b a
  set y : Option {a // a ∉ J} → ℂ := fun i => Option.elim i X fun b => q none * (ys b.1 / dP)
  have h := orbit_pt hc R (schurB T J) βp hβ Φ hΦ N D hND hDp y
  -- the right side
  have hker := ys_ker T hW hq hys
  have hrP := rank_pt hc hz hJc hJp
  have hspan := schur_span (omegaPt T p) J hJp hrP ys hker
  have hysum : ∀ a, ys a = ∑ b : {a // a ∉ J}, ys b.1 / dP * βp b a := by
    intro a
    have := congrFun hspan a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [show ys a = dP⁻¹ * (dP * ys a) by field_simp, ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [βp]; ring
  have hR : ∀ s, (∑ j, y (some j) * ∑ a, βp j a * Lam s a) = q none * ∑ a, ys a * Lam s a := by
    intro s
    simp only [y, Option.elim]
    conv_rhs => rw [show (∑ a, ys a * Lam s a) = ∑ a, (∑ b : {a // a ∉ J}, ys b.1 / dP * βp b a) * Lam s a from
      Finset.sum_congr rfl fun a _ => by rw [← hysum a]]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  simp only [hR] at h
  rw [show y none = X from rfl] at h
  rw [← h]
  -- the left side
  have hsupp : ∀ m ∈ (specPoly Φ N D p).support, m ∈ Φ.support := by
    intro m hm
    by_contra hn
    rw [mem_support_iff, coeff_specPoly] at hm
    simp [hn] at hm
  rw [eval_eq, Finset.sum_subset hsupp (fun m _ hn => by rw [notMem_support_iff.1 hn, zero_mul])]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [coeff_specPoly]
  simp only [hm, ite_true]
  rw [Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
      rw [Finsupp.notMem_support_iff.1 hi, pow_zero]), Fintype.prod_option]
  simp only [y, Option.elim]
  ring

end S3.G16
