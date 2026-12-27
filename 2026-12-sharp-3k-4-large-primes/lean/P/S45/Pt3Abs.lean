import P.S45.OpsDet

/-!
# S45/Pt3Abs — abstract joint spaces of an alternating trilinear form

Joint spaces defined through all representing operators on `D`; they contain the kernel, are
independent modulo the kernel, and a dimension count for families of subspaces containing a
common subspace.
-/

open Module Module.End

namespace CommutingOps

variable {K D : Type*} [Field K] [AddCommGroup D] [Module K D] [FiniteDimensional K D] [CharZero K]
  {T : D →ₗ[K] D →ₗ[K] D →ₗ[K] K} (hT : IsAlt3 T) {x : D}
  (hmax : ∀ y, finrank K (LinearMap.range (T y)) ≤ finrank K (LinearMap.range (T x)))

/-- abstract joint space of a function `μ` (all representing operators, power `N`) -/
def absJoint (T : D →ₗ[K] D →ₗ[K] D →ₗ[K] K) (x : D) (N : ℕ) (μ : D → K) : Submodule K D where
  carrier := {d | ∀ h ∈ LinearMap.ker (T x), ∀ B : End K D, (∀ z, T x (B z) = T h z) →
    ((B - μ h • LinearMap.id : End K D) ^ N) d ∈ LinearMap.ker (T x)}
  zero_mem' := fun h _ B _ => by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' := fun ha hb h hh B hB => by
    rw [map_add]; exact Submodule.add_mem _ (ha h hh B hB) (hb h hh B hB)
  smul_mem' := fun c _ ha h hh B hB => by
    rw [map_smul]; exact Submodule.smul_mem _ c (ha h hh B hB)

omit [FiniteDimensional K D] [CharZero K] in
theorem mem_absJoint {N : ℕ} {μ : D → K} {d : D} : d ∈ absJoint T x N μ ↔
    ∀ h ∈ LinearMap.ker (T x), ∀ B : End K D, (∀ z, T x (B z) = T h z) →
      ((B - μ h • LinearMap.id : End K D) ^ N) d ∈ LinearMap.ker (T x) := Iff.rfl

include hT hmax in
/-- every element of the kernel has a representing operator -/
theorem exists_rep (h : D) (hh : h ∈ LinearMap.ker (T x)) :
    ∃ B : End K D, ∀ z, T x (B z) = T h z := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T x))
  let P : D →ₗ[K] C := Submodule.projectionOnto C _ hC.symm
  refine ⟨C.subtype ∘ₗ op hT hC ⟨h, hh⟩ ∘ₗ P, fun z => ?_⟩
  have hz : z - (P z : D) ∈ LinearMap.ker (T x) := by
    rw [← Submodule.projectionOnto_apply_eq_zero_iff hC.symm, map_sub,
      Submodule.projectionOnto_apply_left, sub_self]
  show T x (op hT hC ⟨h, hh⟩ (P z) : D) = T h z
  rw [op_spec' hT hmax hC]
  ext v
  have h1 := (kills hT hmax ⟨h, hh⟩ v _ hz).2
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
  exact h1.symm

include hT hmax in
theorem ker_le_absJoint (N : ℕ) (μ : D → K) : LinearMap.ker (T x) ≤ absJoint T x N μ := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T x))
  intro n hn h hh B hB
  exact (quotient_pow hT hmax hC ⟨h, hh⟩ B hB (μ h) N).1 n hn

omit [CharZero K] in
theorem finrank_finset_sup_le {τ : Type*} (J : τ → Submodule K D) (s : Finset τ) :
    finrank K (s.sup J : Submodule K D) ≤ ∑ t ∈ s, finrank K (J t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

include hT hmax in
/-- the joint spaces of functions pairwise different on the kernel are independent modulo the kernel -/
theorem sum_finrank_absJoint_le {τ : Type*} [Fintype τ] (N : ℕ) (μ : τ → D → K)
    (hdist : ∀ t t', (∀ h ∈ LinearMap.ker (T x), μ t h = μ t' h) → t = t') :
    ∑ t, finrank K (absJoint T x N (μ t)) + finrank K (LinearMap.ker (T x)) ≤
      finrank K D + Fintype.card τ * finrank K (LinearMap.ker (T x)) := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T x))
  let χ : τ → LinearMap.ker (T x) → K := fun t h => μ t h
  let W : τ → Submodule K C := fun t => jointSpace (op hT hC) (χ t)
  have hχ : Function.Injective χ := by
    intro t t' e
    exact hdist t t' fun h hh => congrFun e ⟨h, hh⟩
  have hind : iSupIndep W :=
    (iSupIndep_jointSpace (op hT hC) (op_commute hT hmax hC)).comp hχ
  have hsumW : ∑ t, finrank K (W t) ≤ finrank K C := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hind.dfinsupp_lsum_injective
    have h2 := Module.finrank_directSum K (fun t => W t)
    exact h2 ▸ h1
  have hJ : ∀ t, finrank K (absJoint T x N (μ t)) ≤
      finrank K (LinearMap.ker (T x)) + finrank K (W t) := by
    intro t
    have hle : absJoint T x N (μ t) ≤ LinearMap.ker (T x) ⊔ (W t).map C.subtype := by
      intro d hd
      obtain ⟨n, hn, c, hc, rfl⟩ :=
        Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top : d ∈ _ ⊔ C)
      refine Submodule.add_mem _ (Submodule.mem_sup_left hn) (Submodule.mem_sup_right ?_)
      have hcJ : c ∈ absJoint T x N (μ t) := by
        have := Submodule.sub_mem _ hd (ker_le_absJoint hT hmax N (μ t) hn)
        simpa using this
      refine ⟨⟨c, hc⟩, ?_, rfl⟩
      show (⟨c, hc⟩ : C) ∈ jointSpace (op hT hC) (χ t)
      rw [jointSpace, Submodule.mem_iInf]
      intro h
      obtain ⟨B, hB⟩ := exists_rep hT hmax h.1 h.2
      have h1 := (quotient_pow hT hmax hC h B hB (μ t h) N).2 ⟨c, hc⟩
      have h2 := hcJ h.1 h.2 B hB
      have h3 : ((((op hT hC h - μ t h • (1 : End K C)) ^ N) ⟨c, hc⟩ : C) : D) ∈
          LinearMap.ker (T x) := by
        have := Submodule.sub_mem _ h2 h1
        simpa using this
      have h4 : ((op hT hC h - μ t h • (1 : End K C)) ^ N) ⟨c, hc⟩ = 0 := by
        have := hC.disjoint.le_bot (Submodule.mem_inf.2 ⟨h3, Submodule.coe_mem _⟩)
        exact Subtype.ext ((Submodule.mem_bot K).1 this)
      rw [mem_maxGenEigenspace]
      exact ⟨N, h4⟩
    calc finrank K (absJoint T x N (μ t))
        ≤ finrank K (LinearMap.ker (T x) ⊔ (W t).map C.subtype : Submodule K D) :=
          Submodule.finrank_mono hle
      _ ≤ finrank K (LinearMap.ker (T x)) + finrank K ((W t).map C.subtype) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ finrank K (LinearMap.ker (T x)) + finrank K (W t) :=
          Nat.add_le_add_left (Submodule.finrank_map_le _ _) _
  have hD : finrank K (LinearMap.ker (T x)) + finrank K C = finrank K D :=
    Submodule.finrank_add_eq_of_isCompl hC
  have hs : ∑ t, finrank K (absJoint T x N (μ t)) ≤
      Fintype.card τ * finrank K (LinearMap.ker (T x)) + ∑ t, finrank K (W t) := by
    refine (Finset.sum_le_sum fun t _ => hJ t).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

omit [CharZero K] in
/-- subspaces containing `H` whose supremum is everything -/
theorem sum_finrank_ge_of_iSup {τ : Type*} [Fintype τ] (H : Submodule K D) (J : τ → Submodule K D)
    (hH : ∀ t, H ≤ J t) (htop : ⨆ t, J t = ⊤) :
    finrank K D + Fintype.card τ * finrank K H ≤ ∑ t, finrank K (J t) + finrank K H := by
  classical
  have h1 : ∀ t, finrank K ((J t).map H.mkQ) + finrank K H = finrank K (J t) := by
    intro t
    have := LinearMap.finrank_range_add_finrank_ker (H.mkQ ∘ₗ (J t).subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe (hH t)).finrank_eq] at this
    exact this
  have h2 : finrank K (D ⧸ H) ≤ ∑ t, finrank K ((J t).map H.mkQ) := by
    have h3 : (Finset.univ.sup fun t => (J t).map H.mkQ) = ⊤ := by
      rw [Finset.sup_univ_eq_iSup, ← Submodule.map_iSup, htop, Submodule.map_top,
        Submodule.range_mkQ]
    have h4 := finrank_finset_sup_le (fun t => (J t).map H.mkQ) Finset.univ
    rw [h3, finrank_top] at h4
    exact h4
  have h5 : finrank K (D ⧸ H) + finrank K H = finrank K D := Submodule.finrank_quotient_add_finrank H
  have h6 : ∑ t, finrank K (J t) =
      ∑ t, finrank K ((J t).map H.mkQ) + Fintype.card τ * finrank K H := by
    rw [← Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  omega

end CommutingOps
