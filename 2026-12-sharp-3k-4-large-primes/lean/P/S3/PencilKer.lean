import P.S3.Principal

open Matrix

noncomputable section

namespace S3

theorem skew_dot_self {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ)
    (hB : ∀ a b, B b a = -B a b) (x : ι → ℂ) : x ⬝ᵥ B *ᵥ x = 0 := by
  have key : ∀ f : ι → ι → ℂ, (∀ i j, f j i = -f i j) → ∑ i, ∑ j, f i j = 0 := by
    intro f hf
    have h : ∑ i, ∑ j, f i j = -∑ i, ∑ j, f i j := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hf i j
    exact self_eq_neg.mp h
  have h := key (fun i j => x i * (B i j * x j)) (by intro i j; simp only [hB i j]; ring)
  rw [← h]
  simp only [dotProduct, mulVec, Finset.mul_sum]

theorem ker_eq_zero_of_vanish_off {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (I : Finset ι) (hdet : (blkA I A).det ≠ 0) (v : ι → ℂ) (hv : A *ᵥ v = 0)
    (h0 : ∀ c, c ∉ I → v c = 0) : v = 0 := by
  have hblk : blkA I A *ᵥ (fun i : I => v i.1) = 0 := by
    funext i
    have := congrFun hv i.1
    simp only [mulVec, dotProduct, Pi.zero_apply] at this ⊢
    rw [← this]
    simp only [blkA, submatrix_apply]
    rw [Finset.sum_coe_sort I (fun j => A i.1 j * v j)]
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
    rw [h0 c hc, mul_zero]
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hblk
  funext c
  by_cases hc : c ∈ I
  · exact congrFun hz ⟨c, hc⟩
  · exact h0 c hc

/-- kernel pair on a nonsingular principal block -/
theorem exists_kernel_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (hA : ∀ a b, A b a = -A a b) (hB : ∀ a b, B b a = -B a b)
    (u₁ u₂ : ι → ℂ) (h1 : A *ᵥ u₁ = 0) (h2 : A *ᵥ u₂ = 0) (hne : u₁ ⬝ᵥ B *ᵥ u₂ ≠ 0) :
    ∃ (I : Finset ι) (a b : ι) (ua ub : ι → ℂ), I.card = A.rank ∧ (blkA I A).det ≠ 0 ∧
      a ∉ I ∧ b ∉ I ∧ a ≠ b ∧ A *ᵥ ua = 0 ∧ A *ᵥ ub = 0 ∧ ua a = 1 ∧ ub b = 1 ∧
      (∀ c, c ∉ I → c ≠ a → ua c = 0) ∧ (∀ c, c ∉ I → c ≠ b → ub c = 0) ∧
      ua ⬝ᵥ B *ᵥ ub ≠ 0 := by
  classical
  obtain ⟨I, hI, hdet⟩ := exists_principal_det_ne_zero A hA
  have hinj := ker_eq_zero_of_vanish_off A I hdet
  let π : LinearMap.ker A.mulVecLin →ₗ[ℂ] ({a // a ∉ I} → ℂ) :=
    (LinearMap.funLeft ℂ ℂ (Subtype.val : {a // a ∉ I} → ι)) ∘ₗ Submodule.subtype _
  have hπinj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : A *ᵥ v.1 = 0 := v.2
    have : v.1 = 0 := hinj v.1 hv' fun c hc => congrFun hv ⟨c, hc⟩
    exact Subtype.ext this
  have hfin : Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
      Module.finrank ℂ ({a // a ∉ I} → ℂ) := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hr : Module.finrank ℂ (LinearMap.range A.mulVecLin) = I.card := (finrank_range_mulVecLin A).trans hI.symm
    rw [hr, Module.finrank_pi] at h
    rw [Module.finrank_pi, Fintype.card_subtype_compl, Fintype.card_coe]
    omega
  have hπsurj : Function.Surjective π :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hπinj
  choose U hU using fun a : {a // a ∉ I} => hπsurj (Pi.single a 1)
  have hUker : ∀ a, A *ᵥ (U a).1 = 0 := fun a => (U a).2
  have hUval : ∀ (a c : {a // a ∉ I}), (U a).1 c.1 = if c = a then 1 else 0 := by
    intro a c
    have := congrFun (hU a) c
    rw [Pi.single_apply] at this
    exact this
  have hexp : ∀ u : ι → ℂ, A *ᵥ u = 0 → u = ∑ a : {a // a ∉ I}, u a.1 • (U a).1 := by
    intro u hu
    have : u - ∑ a : {a // a ∉ I}, u a.1 • (U a).1 = 0 := by
      apply hinj
      · rw [mulVec_sub, hu, mulVec_sum]
        simp [mulVec_smul, hUker]
      · intro c hc
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp only [hUval _ ⟨c, hc⟩, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, sub_self]
    exact sub_eq_zero.mp this
  have hex : ∃ a b : {a // a ∉ I}, (U a).1 ⬝ᵥ B *ᵥ (U b).1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    rw [hexp u₂ h2, mulVec_sum, dotProduct_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [mulVec_smul, dotProduct_smul, hexp u₁ h1, sum_dotProduct]
    rw [Finset.sum_eq_zero, smul_zero]
    intro a _
    rw [smul_dotProduct, hcon, smul_zero]
  obtain ⟨a, b, hab⟩ := hex
  refine ⟨I, a.1, b.1, (U a).1, (U b).1, hI, hdet, a.2, b.2, ?_, hUker a, hUker b, ?_, ?_,
    ?_, ?_, hab⟩
  · intro h
    have : a = b := Subtype.ext h
    subst this
    exact hab (skew_dot_self B hB _)
  · simpa using hUval a a
  · simpa using hUval b b
  · intro c hc hca
    rw [hUval a ⟨c, hc⟩]
    have hn : (⟨c, hc⟩ : {a // a ∉ I}) ≠ a := fun h => hca (congrArg Subtype.val h)
    simp only [hn, ite_false]
  · intro c hc hcb
    rw [hUval b ⟨c, hc⟩]
    have hn : (⟨c, hc⟩ : {a // a ∉ I}) ≠ b := fun h => hcb (congrArg Subtype.val h)
    simp only [hn, ite_false]

end S3
