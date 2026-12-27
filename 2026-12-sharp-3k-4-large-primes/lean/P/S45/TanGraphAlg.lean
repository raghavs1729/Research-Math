import P.S45.TanGraphBridge
import P.S45.JointDecomp
import P.S45.Galois

/-!
# S45/TanGraphAlg — algebraic inputs of `ChartGInput` over `K̄`

* `jointDecomp_pos`: the joint spaces of the eigenforms with `d_s ≥ 1` span `D` (B4.2 minimal output, with the
  weights restricted to `d_s ≥ 1`: `weight_mem` applied to the subfamily; the factors with `d_s = 0` are `1`).
* `exists_pos_basis`: a basis of `K̄^D` made of vectors of these joint spaces (`U` with a right inverse).
* `rep_matrix`: a representing operator `A` of `h` satisfies `Aᵀ ω = Ω_h` (matrices of `τ_z(x, ·, ·)`,
  `τ_z(h, ·, ·)`).
* `gsp_poly_basis`: `G = Gsp ED Δ` is spanned by polynomial vectors `P_k` with a nonzero maximal minor `μ`.
* `sg_of_span`, `gpt_of_sg`: at a point, membership in the span of the `P_k(x)` and the Cramer condition `SG`.
-/

open MvPolynomial Matrix Module CommutingOps

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "Kz" => Kzx m₁ m₂ m₃

section Decomp

variable {T : Trio m₁ m₂ m₃}

/-- **joint decomposition over the eigenforms with `d ≥ 1`** -/
theorem jointDecomp_pos (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (ED : EigenData T) :
    (⨆ (s : Fin ED.n) (_ : 1 ≤ ED.d s), jointSpace 𝕂 T (ED.lam s)) = ⊤ := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))
  have hT := T3_isAlt3 T 𝕂
  have hmax := T3_maximal T 𝕂
  have hx0 : xF 𝕂 T ∈ LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) := by
    rw [LinearMap.mem_ker]; refine LinearMap.ext fun v => ?_; rw [hT.h12]; rfl
  let S := {s : Fin ED.n // 1 ≤ ED.d s}
  let e := Fintype.equivFin S
  let μ : Fin (Fintype.card S) → Dual 𝕂 (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T))) := fun i =>
    (ED.lam (e.symm i).1).domRestrict (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))
  let k : Fin (Fintype.card S) → ℕ := fun i => 2 * ED.d (e.symm i).1
  have hdet : ∀ h, LinearMap.det (op hT hC h) = ∏ i, μ i h ^ k i := by
    intro h
    rw [det_op ED hT hC h]
    have h1 : ∏ s, ED.lam s h ^ (2 * ED.d s) =
        ∏ s ∈ Finset.univ.filter (fun s => 1 ≤ ED.d s), ED.lam s h ^ (2 * ED.d s) := by
      refine (Finset.prod_filter_of_ne fun s _ hs => ?_).symm
      by_contra h0
      have : ED.d s = 0 := by omega
      rw [this, mul_zero, pow_zero] at hs; exact hs rfl
    rw [h1, Finset.prod_subtype (Finset.univ.filter (fun s => 1 ≤ ED.d s)) (p := fun s => 1 ≤ ED.d s)
      (fun s => by simp)]
    exact (Equiv.prod_comp e.symm (fun s : S => ED.lam s.1 h ^ (2 * ED.d s.1))).symm
  have hwt := weight_mem hT hmax hC μ k hx0 (fun i => ED.at_x _) hdet
  have hN : ∀ s, LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) ≤ jointSpace 𝕂 T (ED.lam s) := fun s n hn =>
    ker_le_joint ED s ((mem_ker_T3 T 𝕂 n).1 hn)
  have hJ : ∀ (χ : JointWeight (op hT hC)) (u : C), u ∈ CommutingOps.jointSpace (op hT hC) χ.1 →
      (u : Idx m₁ m₂ m₃ → 𝕂) ∈ ⨆ (s : Fin ED.n) (_ : 1 ≤ ED.d s), jointSpace 𝕂 T (ED.lam s) := by
    intro χ u hu
    obtain ⟨i, hi⟩ := hwt χ
    exact Submodule.mem_iSup_of_mem (e.symm i).1 (Submodule.mem_iSup_of_mem (e.symm i).2
      (joint_le ED hT hC χ.1 (e.symm i).1 hi u hu))
  have hint := isInternal_jointSpace (op hT hC) (op_commute hT hmax hC)
  have hCle : C ≤ ⨆ (s : Fin ED.n) (_ : 1 ≤ ED.d s), jointSpace 𝕂 T (ED.lam s) := by
    intro u hu
    have h1 : (⟨u, hu⟩ : C) ∈ ⨆ χ : JointWeight (op hT hC),
        CommutingOps.jointSpace (op hT hC) χ.1 := by
      rw [hint.submodule_iSup_eq_top]; trivial
    have h2 : (⨆ χ : JointWeight (op hT hC), CommutingOps.jointSpace (op hT hC) χ.1) ≤
        (⨆ (s : Fin ED.n) (_ : 1 ≤ ED.d s), jointSpace 𝕂 T (ED.lam s)).comap C.subtype :=
      iSup_le fun χ v hv => hJ χ v hv
    exact h2 h1
  have hne : Nonempty S := by
    by_contra hemp
    have hbot : ∀ χ : JointWeight (op hT hC), False := fun χ => hemp ⟨e.symm (hwt χ).choose⟩
    have h1 : (⊤ : Submodule 𝕂 C) = ⊥ := by
      rw [← hint.submodule_iSup_eq_top]
      exact le_bot_iff.1 (iSup_le fun χ => (hbot χ).elim)
    have h2 : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) = ⊤ := by
      rw [← hC.sup_eq_top, eq_comm, sup_eq_left]
      intro u hu
      have h3 : (⟨u, hu⟩ : C) ∈ (⊥ : Submodule 𝕂 C) := h1 ▸ Submodule.mem_top
      have h4 : u = 0 := congrArg Subtype.val ((Submodule.mem_bot 𝕂).1 h3)
      rw [h4]; exact Submodule.zero_mem _
    apply T3_ne_zero T h₁ h₂ h₃
    refine LinearMap.ext fun y => ?_
    have h3 := hmax y
    rw [LinearMap.ker_eq_top.1 h2, LinearMap.range_zero, finrank_bot, Nat.le_zero,
      Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h3
    rw [h3]; rfl
  obtain ⟨⟨s, hs⟩⟩ := hne
  rw [eq_top_iff, ← hC.sup_eq_top]
  refine sup_le ((hN s).trans ?_) hCle
  exact le_iSup₂_of_le (f := fun s (_ : 1 ≤ ED.d s) => jointSpace 𝕂 T (ED.lam s)) s hs le_rfl

/-- **a basis of `K̄^D` inside the joint spaces of the eigenforms with `d ≥ 1`** -/
theorem exists_pos_basis (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (ED : EigenData T) :
    ∃ (U Uinv : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) 𝕂) (sidx : Idx m₁ m₂ m₃ → Fin ED.n),
      U * Uinv = 1 ∧ ∀ a, 1 ≤ ED.d (sidx a) ∧ (fun b => U b a) ∈ jointSpace 𝕂 T (ED.lam (sidx a)) := by
  classical
  set St : Set (Idx m₁ m₂ m₃ → 𝕂) :=
    ⋃ (s : Fin ED.n) (_ : 1 ≤ ED.d s), (jointSpace 𝕂 T (ED.lam s) : Set (Idx m₁ m₂ m₃ → 𝕂)) with hSt
  have hspan : Submodule.span 𝕂 St = ⊤ := by
    rw [hSt, Submodule.span_iUnion₂]
    simp only [Submodule.span_eq]
    exact jointDecomp_pos h₁ h₂ h₃ ED
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent 𝕂 St
  rw [hspan] at hbspan
  have hfin : Set.Finite b := hbli.setFinite
  haveI : Fintype b := hfin.fintype
  have hcard : Fintype.card b = Fintype.card (Idx m₁ m₂ m₃) := by
    have h1 := finrank_span_eq_card hbli
    rw [Subtype.range_coe, hbspan, finrank_top, finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  let eb : Idx m₁ m₂ m₃ ≃ b := Fintype.equivOfCardEq hcard.symm
  set U : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) 𝕂 := Matrix.of fun i a => (eb a : Idx m₁ m₂ m₃ → 𝕂) i
  have hli : LinearIndependent 𝕂 U.col := by
    have : U.col = fun a => ((eb a : b) : Idx m₁ m₂ m₃ → 𝕂) := by
      funext a i; rfl
    rw [this]
    exact hbli.comp eb eb.injective
  obtain ⟨Uinv, hUinv⟩ := (linearIndependent_col_iff_isUnit.1 hli).exists_right_inv
  have hmem : ∀ a, ∃ s, 1 ≤ ED.d s ∧ (fun i => U i a) ∈ jointSpace 𝕂 T (ED.lam s) := by
    intro a
    have := hbS (eb a).2
    rw [hSt, Set.mem_iUnion₂] at this
    obtain ⟨s, hs, h⟩ := this
    exact ⟨s, hs, h⟩
  choose sidx hsidx using hmem
  exact ⟨U, Uinv, sidx, hUinv, hsidx⟩

end Decomp

section Rep

variable {T : Trio m₁ m₂ m₃}

/-- **representing operators in matrix form**: `Aᵀ ω = Ω_h` -/
theorem rep_matrix {h : Idx m₁ m₂ m₃ → 𝕂} {A : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] (Idx m₁ m₂ m₃ → 𝕂)}
    (hA : RepresentsF 𝕂 T h A) :
    (LinearMap.toMatrix' A)ᵀ * contract (T.tauZ (zF 𝕂 T)) (xF 𝕂 T) =
      contract (T.tauZ (zF 𝕂 T)) h := by
  ext v w
  have h1 := hA (Pi.single v 1) (Pi.single w 1)
  rw [← T3_eq_tauF, ← T3_eq_tauF, T3_apply, T3_apply] at h1
  have e1 : ∀ (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) 𝕂) (u : Idx m₁ m₂ m₃ → 𝕂),
      u ⬝ᵥ (M *ᵥ Pi.single w 1) = ∑ j, u j * M j w := by
    intro M u
    simp only [dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e1, e1] at h1
  have e2 : ∑ j, (Pi.single v (1 : 𝕂) : Idx m₁ m₂ m₃ → 𝕂) j *
      contract (T.tauZ (zF 𝕂 T)) h j w = contract (T.tauZ (zF 𝕂 T)) h v w := by
    simp [Pi.single_apply]
  rw [e2] at h1
  rw [← h1, Matrix.mul_apply]
  simp only [transpose_apply, LinearMap.toMatrix'_apply]

/-- the contraction of an alternating tensor is antisymmetric -/
theorem contract_tauZ_transpose {F : Type*} [Field F] (T : Trio m₁ m₂ m₃) (z : F)
    (a : Idx m₁ m₂ m₃ → F) : (contract (T.tauZ z) a)ᵀ = -contract (T.tauZ z) a :=
  contract_transpose _ a

end Rep

section Basis

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}

/-- **`G` is spanned by polynomial vectors with a nonzero maximal minor** -/
theorem gsp_poly_basis (hcl : GalClosed ED Δ) :
    ∃ (m : ℕ) (P : Fin m → Idx m₁ m₂ m₃ → Rx) (J : Fin m → Idx m₁ m₂ m₃),
      Gsp ED Δ = Submodule.span 𝕂 (Set.range fun k => toBar fun a => algebraMap Rx Kz (P k a)) ∧
      (of fun j k => P k (J j)).det ≠ 0 := by
  classical
  obtain ⟨m, hs, J, hG, -, hdet⟩ := gsp_sat_basis hcl (1 : Valuation 𝕂 Γq)
  have hrep : ∀ ka : Fin m × Idx m₁ m₂ m₃, ∃ nd : Rx × Rx, nd.2 ≠ 0 ∧
      algebraMap Rx Kz nd.1 = hs ka.1 ka.2 * algebraMap Rx Kz nd.2 := by
    intro ka
    obtain ⟨n, d, hd, h⟩ := IsFractionRing.div_surjective (A := Rx) (hs ka.1 ka.2)
    refine ⟨(n, d), nonZeroDivisors.ne_zero hd, ?_⟩
    rw [← h, div_mul_cancel₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective Rx Kz)).2 (nonZeroDivisors.ne_zero hd)
  choose nd hnd1 hnd2 using hrep
  set q₀ : Rx := ∏ ka, (nd ka).2 with hq₀
  have hq₀0 : q₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun ka _ => hnd1 ka
  set P : Fin m → Idx m₁ m₂ m₃ → Rx := fun k a =>
    (nd (k, a)).1 * ∏ ka ∈ Finset.univ.erase (k, a), (nd ka).2 with hP
  have hPq : ∀ k a, algebraMap Rx Kz (P k a) = hs k a * algebraMap Rx Kz q₀ := by
    intro k a
    simp only [hP, hq₀, map_mul, map_prod, hnd2]
    rw [← Finset.mul_prod_erase Finset.univ (fun ka => algebraMap Rx Kz (nd ka).2)
      (Finset.mem_univ (k, a))]
    ring
  have hPbar : ∀ k, toBar (fun a => algebraMap Rx Kz (P k a)) = polyBar q₀ • toBar (hs k) := by
    intro k; funext a
    simp only [toBar, hPq, map_mul, Pi.smul_apply, smul_eq_mul, polyBar]; ring
  have hq₀bar : polyBar q₀ ≠ 0 := by
    intro h; exact hq₀0 (polyBar_injective (h.trans (by simp [polyBar])))
  refine ⟨m, P, J, ?_, ?_⟩
  · rw [hG]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      show toBar (hs k) ∈ _
      have : toBar (hs k) = (polyBar q₀)⁻¹ • toBar (fun a => algebraMap Rx Kz (P k a)) := by
        rw [hPbar, smul_smul, inv_mul_cancel₀ hq₀bar, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      show toBar (fun a => algebraMap Rx Kz (P k a)) ∈ _
      rw [hPbar]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro h0
    have hpb : polyBar (of fun j k => P k (J j)).det =
        ((of fun j k => P k (J j)).map polyBar).det :=
      RingHom.map_det ((algebraMap Kz 𝕂).comp (algebraMap Rx Kz)) _
    have hmap : (of fun j k => P k (J j)).map polyBar =
        polyBar q₀ • of fun j k => toBar (hs k) (J j) := by
      ext j k
      have := congrFun (hPbar k) (J j)
      simpa [toBar, polyBar] using this
    rw [h0, hmap, det_smul] at hpb
    have hv : (1 : Valuation 𝕂 Γq) (of fun j k => toBar (hs k) (J j)).det = 1 := hdet
    have hne : (of fun j k => toBar (hs k) (J j)).det ≠ 0 := by
      intro hz; rw [hz, map_zero] at hv; exact zero_ne_one hv
    have : polyBar (0 : Rx) = 0 := by simp [polyBar]
    rw [this] at hpb
    exact mul_ne_zero (pow_ne_zero _ hq₀bar) hne hpb.symm

/-- membership in the span of the `P_k(x)` gives the Cramer condition -/
theorem sg_of_span {m : ℕ} (P : Fin m → Idx m₁ m₂ m₃ → Rx) (J : Fin m → Idx m₁ m₂ m₃)
    (x : ZX m₁ m₂ m₃ → ℂ) {w : Idx m₁ m₂ m₃ → ℂ}
    (hw : ∃ κ : Fin m → ℂ, w = ∑ k, κ k • fun a => eval x (P k a)) : SG P J x w := by
  obtain ⟨κ, rfl⟩ := hw
  set N := of fun j k => eval x (P k (J j))
  have hJ : (fun j => (∑ k, κ k • fun a => eval x (P k a)) (J j)) = N *ᵥ κ := by
    funext j; simp [N, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  intro a
  rw [hJ, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- the Cramer condition at a point with `μ(x) ≠ 0` gives the value of a rational section of `G` -/
theorem gpt_of_sg {m : ℕ} (P : Fin m → Idx m₁ m₂ m₃ → Rx) (J : Fin m → Idx m₁ m₂ m₃)
    (hP : ∀ k, toBar (fun a => algebraMap Rx Kz (P k a)) ∈ Gsp ED Δ)
    (x : ZX m₁ m₂ m₃ → ℂ) {w : Idx m₁ m₂ m₃ → ℂ} (hS : SG P J x w)
    (hμ : (of fun j k => eval x (P k (J j))).det ≠ 0) : w ∈ Gpt ED Δ x := by
  classical
  set N := of fun j k => eval x (P k (J j))
  set κ : Fin m → ℂ := fun k => (N.det)⁻¹ * (adjugate N *ᵥ fun j => w (J j)) k
  refine ⟨fun a => ∑ k, MvPolynomial.C (κ k) * P k a, 1, by simp, ?_, ?_⟩
  · have : (toBar fun a => algebraMap Rx Kz (∑ k, MvPolynomial.C (κ k) * P k a) /
        algebraMap Rx Kz 1) = ∑ k, (algebraMap ℂ 𝕂 (κ k)) • toBar fun a => algebraMap Rx Kz (P k a) := by
      funext a
      simp only [toBar, map_one, div_one, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hP k)
  · funext a
    simp only [map_one, div_one, map_sum, map_mul, MvPolynomial.eval_C]
    have h := hS a
    have : w a = (N.det)⁻¹ * (N.det * w a) := by field_simp
    rw [this, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [κ]; ring

end Basis

end TG

end S45

end Circle
