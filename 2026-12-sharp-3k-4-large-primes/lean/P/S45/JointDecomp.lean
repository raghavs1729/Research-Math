import P.S45.GenericOps
import P.S45.OpsDet

/-!
# S45/JointDecomp — B4.2, minimal output: `D` is the sum of the joint generalized spaces

`jointDecomp_proof` is `jointDecomp`. Steps: the determinant of `A_h` on `D/H` equals
`∏ λ_s(h)^{2 d_s}` for `h` rational over `ℂ(z,x)` (`EigenData.factor` on a nonzero principal minor), hence
for every `h ∈ kerF` (both sides are polynomials in the coordinates of `h`); so every joint weight is one of
the `λ_s` (`weight_mem`), and `D/H` is the sum of the joint generalized eigenspaces of its weights.
Only `0 < m_i` is used of the matched minimum.
-/

open Matrix Module CommutingOps

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

local notation "𝕂" => Kbar m₁ m₂ m₃

theorem xF_eq : xF 𝕂 T = toBar (fun v => genPt (some v)) := rfl

theorem T3_ne_zero (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) : T3 T 𝕂 ≠ 0 := by
  classical
  intro h
  have h1 := T3_single T 𝕂 (Pi.single (Sum.inl ⟨0, h₁⟩) 1) (Sum.inr (Sum.inl ⟨0, h₂⟩))
    (Sum.inr (Sum.inr ⟨0, h₃⟩))
  rw [h] at h1
  simp only [LinearMap.zero_apply, contract] at h1
  rw [Finset.sum_eq_single (Sum.inl ⟨0, h₁⟩) (fun b _ hb => by simp [hb]) (by simp)] at h1
  simp only [Pi.single_eq_same, one_mul, Trio.tauZ, altExtend] at h1
  exact zpow_ne_zero _ (zF_ne_zero T 𝕂) h1.symm

variable {T}
variable (ED : EigenData T)

/-- `det A_h = ∏ λ_s(h)^{2 d_s}` on `kerF` -/
theorem det_op (hT : IsAlt3 (T3 T 𝕂)) {C : Submodule 𝕂 (Idx m₁ m₂ m₃ → 𝕂)}
    (hC : IsCompl (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T))) C) (h : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T))) :
    LinearMap.det (CommutingOps.op hT hC h) = ∏ s, ED.lam s h ^ (2 * ED.d s) := by
  classical
  have hspan : Submodule.span 𝕂 (Set.range fun i : Idx m₁ m₂ m₃ =>
      (Pi.single i 1 : Idx m₁ m₂ m₃ → 𝕂)) = ⊤ := by
    have h0 := (Pi.basisFun 𝕂 (Idx m₁ m₂ m₃)).span_eq
    rwa [show (⇑(Pi.basisFun 𝕂 (Idx m₁ m₂ m₃)) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → 𝕂) =
      fun i => Pi.single i 1 from funext fun i => Pi.basisFun_apply 𝕂 _ i] at h0
  have hmin := exists_minor hT (T3_maximal T 𝕂) hC _ hspan
  obtain ⟨κ, hκ, hκd, a, ha, hcard, hdet0, hdet⟩ := hmin
  simp only [T3_single] at hdet0 hdet
  set M0 : Matrix κ κ 𝕂 := of fun i j => contract (T.tauZ (zF 𝕂 T)) (xF 𝕂 T) (a i) (a j)
  -- the rational case
  have hrat : ∀ h ∈ Hgen T, (of fun i j : κ =>
      contract (T.tauZ (zF 𝕂 T)) (toBar h) (a i) (a j)).det =
        M0.det * ∏ s, ED.lam s (toBar h) ^ (2 * ED.d s) := by
    intro h hh
    have hJ : (Finset.univ.image a).card = (omegaGen T).rank := by
      rw [Finset.card_image_of_injective _ ha, Finset.card_univ, hcard, finrank_range_T3,
        omega_eq_map, rank_map_field]
    have h1 := ED.factor _ hJ h hh
    let q : κ ≃ (Finset.univ.image a : Finset (Idx m₁ m₂ m₃)) :=
      Equiv.ofBijective (fun i => ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩)
        ⟨fun i j hij => ha (congrArg Subtype.val hij), fun ⟨v, hv⟩ => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
          exact ⟨i, rfl⟩⟩
    rw [← det_submatrix_equiv_self q, ← det_submatrix_equiv_self q] at h1
    have e1 : (of fun i j : κ => contract (T.tauZ (zF 𝕂 T)) (toBar h) (a i) (a j)) =
        (of fun u v : (Finset.univ.image a : Finset (Idx m₁ m₂ m₃)) =>
          algebraMap _ 𝕂 (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h u.1 v.1)).submatrix q q := by
      ext i j; exact contract_toF T 𝕂 h _ _
    have e2 : M0 = (of fun u v : (Finset.univ.image a : Finset (Idx m₁ m₂ m₃)) =>
          algebraMap _ 𝕂 (omegaGen T u.1 v.1)).submatrix q q := by
      ext i j
      show contract (T.tauZ (zF 𝕂 T)) (xF 𝕂 T) (a i) (a j) = _
      rw [omega_eq_map]; rfl
    rw [e1, e2]; exact h1
  -- density
  obtain ⟨p, V, hV, hker⟩ := exists_kernel_param T 𝕂
  let vb : Fin p → Idx m₁ m₂ m₃ → 𝕂 := fun k v => algebraMap _ 𝕂 (V v k)
  have hsum : ∀ c : Fin p → 𝕂, V.map (algebraMap (Kzx m₁ m₂ m₃) 𝕂) *ᵥ c = ∑ k, c k • vb k := by
    intro c; funext v
    simp [mulVec, dotProduct, vb, mul_comm]
  let P1 : MvPolynomial (Fin p) 𝕂 := (of fun i j : κ => ∑ k, MvPolynomial.X k *
    MvPolynomial.C (contract (T.tauZ (zF 𝕂 T)) (vb k) (a i) (a j))).det
  let P2 : MvPolynomial (Fin p) 𝕂 := MvPolynomial.C M0.det *
    ∏ s, (∑ k, MvPolynomial.X k * MvPolynomial.C (ED.lam s (vb k))) ^ (2 * ED.d s)
  have e1 : ∀ c, MvPolynomial.eval c P1 =
      (of fun i j : κ => contract (T.tauZ (zF 𝕂 T)) (∑ k, c k • vb k) (a i) (a j)).det := by
    intro c
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, of_apply, map_sum, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    rw [← T3_single, map_sum]
    simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, T3_single, smul_eq_mul]
  have e2 : ∀ c, MvPolynomial.eval c P2 =
      M0.det * ∏ s, ED.lam s (∑ k, c k • vb k) ^ (2 * ED.d s) := by
    intro c
    simp only [P2, map_mul, map_prod, map_pow, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C,
      map_smul, smul_eq_mul]
  have : Infinite (Kzx m₁ m₂ m₃) :=
    Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃))
  have hP : P1 = P2 := by
    refine MvPolynomial.funext_set (fun _ => Set.range (algebraMap (Kzx m₁ m₂ m₃) 𝕂))
      (fun _ => Set.infinite_range_of_injective (algebraMap (Kzx m₁ m₂ m₃) 𝕂).injective) fun c hc => ?_
    choose c0 hc0 using fun k => hc k (Set.mem_univ k)
    rw [e1, e2]
    have : ∑ k, c k • vb k = toBar (V *ᵥ c0) := by
      rw [← hsum]; funext v
      simp [toBar, mulVec, dotProduct, ← hc0, map_sum]
    rw [this]
    exact hrat _ (hV c0)
  obtain ⟨c, hc⟩ := (hker h).1 ((mem_ker_T3 T 𝕂 _).1 h.2)
  have h1 := congrArg (MvPolynomial.eval c) hP
  rw [e1, e2, ← hsum, ← hc, hdet h, mul_comm] at h1
  exact mul_left_cancel₀ hdet0 h1

theorem repF {h : Idx m₁ m₂ m₃ → 𝕂} {A : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] (Idx m₁ m₂ m₃ → 𝕂)}
    (hA : RepresentsF 𝕂 T h A) (z : Idx m₁ m₂ m₃ → 𝕂) : T3 T 𝕂 (xF 𝕂 T) (A z) = T3 T 𝕂 h z := by
  refine LinearMap.ext fun v => ?_
  rw [T3_eq_tauF, T3_eq_tauF]; exact hA z _

/-- the kernel lies in every joint space -/
theorem ker_le_joint (s : Fin ED.n) : kerF 𝕂 T ≤ jointSpace 𝕂 T (ED.lam s) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))
  intro n hn h hh A hA
  exact (mem_ker_T3 T 𝕂 _).1 ((quotient_pow (T3_isAlt3 T 𝕂) (T3_maximal T 𝕂) hC
    ⟨h, (mem_ker_T3 T 𝕂 h).2 hh⟩ A (repF hA) (ED.lam s h) _).1 n ((mem_ker_T3 T 𝕂 n).2 hn))

/-- a joint space of `C` lies in the joint space of its weight -/
theorem joint_le (hT : IsAlt3 (T3 T 𝕂)) {C : Submodule 𝕂 (Idx m₁ m₂ m₃ → 𝕂)}
    (hC : IsCompl (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T))) C)
    (χ : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) → 𝕂) (s : Fin ED.n)
    (hs : ∀ h : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)), χ h = ED.lam s h) (u : C)
    (hu : u ∈ CommutingOps.jointSpace (op hT hC) χ) :
    (u : Idx m₁ m₂ m₃ → 𝕂) ∈ jointSpace 𝕂 T (ED.lam s) := by
  intro h hh A hA
  let h' : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) := ⟨h, (mem_ker_T3 T 𝕂 h).2 hh⟩
  have h1 := (quotient_pow hT (T3_maximal T 𝕂) hC h' A (repF hA) (ED.lam s h)
    (Fintype.card (Idx m₁ m₂ m₃))).2 u
  have h2 := pow_apply_jointSpace (op hT hC) hu h'
  have h3 : χ h' = ED.lam s h := hs h'
  rw [h3] at h2
  have hle : finrank 𝕂 C ≤ Fintype.card (Idx m₁ m₂ m₃) := by
    have := Submodule.finrank_le C
    rwa [finrank_fintype_fun_eq_card] at this
  rw [← Nat.sub_add_cancel hle, pow_add _ _ (finrank 𝕂 C), pow_add _ _ (finrank 𝕂 C)] at h1
  rw [← Nat.sub_add_cancel hle, pow_add]
  rw [mul_apply_eq_comp (((op hT hC h' - _) ^ _)), h2, map_zero, Submodule.coe_zero, sub_zero] at h1
  exact (mem_ker_T3 T 𝕂 _).1 h1

/-- **B4.2**, minimal output -/
theorem jointDecomp_of (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    ⨆ s, jointSpace 𝕂 T (ED.lam s) = ⊤ := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))
  have hT := T3_isAlt3 T 𝕂
  have hmax := T3_maximal T 𝕂
  have hx0 : xF 𝕂 T ∈ LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) := by
    rw [LinearMap.mem_ker]; refine LinearMap.ext fun v => ?_; rw [hT.h12]; rfl
  have hwt := weight_mem hT hmax hC
    (fun s => (ED.lam s).domRestrict (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))) (fun s => 2 * ED.d s) hx0
    (fun s => ED.at_x s) (det_op ED hT hC)
  have hN : ∀ s, LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) ≤ jointSpace 𝕂 T (ED.lam s) := fun s n hn =>
    ker_le_joint ED s ((mem_ker_T3 T 𝕂 n).1 hn)
  have hJ : ∀ (χ : JointWeight (op hT hC)) (u : C), u ∈ CommutingOps.jointSpace (op hT hC) χ.1 →
      (u : Idx m₁ m₂ m₃ → 𝕂) ∈ ⨆ s, jointSpace 𝕂 T (ED.lam s) := fun χ u hu => by
    obtain ⟨s, hs⟩ := hwt χ
    exact Submodule.mem_iSup_of_mem s (joint_le ED hT hC χ.1 s hs u hu)
  have hint := isInternal_jointSpace (op hT hC) (op_commute hT hmax hC)
  have hCle : C ≤ ⨆ s, jointSpace 𝕂 T (ED.lam s) := by
    intro u hu
    have h1 : (⟨u, hu⟩ : C) ∈ ⨆ χ : JointWeight (op hT hC),
        CommutingOps.jointSpace (op hT hC) χ.1 := by
      rw [hint.submodule_iSup_eq_top]; trivial
    have h2 : (⨆ χ : JointWeight (op hT hC), CommutingOps.jointSpace (op hT hC) χ.1) ≤
        (⨆ s, jointSpace 𝕂 T (ED.lam s)).comap C.subtype := iSup_le fun χ v hv => hJ χ v hv
    exact h2 h1
  -- there is at least one weight
  have hne : Nonempty (Fin ED.n) := by
    by_contra hemp
    have hbot : ∀ χ : JointWeight (op hT hC), False := fun χ => hemp ⟨(hwt χ).choose⟩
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
  obtain ⟨s⟩ := hne
  rw [eq_top_iff, ← hC.sup_eq_top]
  exact sup_le ((hN s).trans (le_iSup (fun s => jointSpace 𝕂 T (ED.lam s)) s)) hCle

/-- **B4.2** (the statement of `jointDecomp`, without its unused hypothesis `S3Data`) -/
theorem jointDecomp_proof (MM : MatchedMinimum m₁ m₂ m₃) (ED : EigenData MM.T) :
    ⨆ s, jointSpace 𝕂 MM.T (ED.lam s) = ⊤ :=
  jointDecomp_of ED MM.minimal.1 MM.minimal.2.1 MM.minimal.2.2.1

end S45

end Circle
