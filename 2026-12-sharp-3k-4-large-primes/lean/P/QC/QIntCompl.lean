import P.QC.QIntDegDefs
import P.QC.QIntGal

/-!
# QC/QIntCompl — (D1) `InactiveComplement`

Galois descent of the common kernel of the inactive forms. `y_1..y_c ∈ H` lift a basis of `H/𝒰`. The kernel
`N ⊆ K̄^c` of `b ↦ (Σ_j b_j λ_s(y_j))_{s ∉ Δ}` is stable under `Gal(K̄/K)` acting coordinatewise (`conj_perm`
permutes the inactive forms), so if nonzero it contains a nonzero rational point `a ∈ K^c` (`exists_rational`,
induction on the support); then `Σ a_j y_j ∈ 𝒰`, a contradiction. So the matrix `(λ_s(y_j))` has independent
columns, and some `c` rows have a nonzero determinant (`LibBundle.exists_minor_ne_zero`).
-/

open Circle

noncomputable section

namespace Circle.QInt

open QC2

open Classical in
/-- a nonzero subspace of `L^ι` stable under coordinatewise `Aut(L/K)`, with fixed field `K`, contains a nonzero
rational point -/
theorem exists_rational {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*} [Fintype ι]
    (hfix : ∀ x : L, (∀ τ : L ≃ₐ[K] L, τ x = x) → x ∈ Set.range (algebraMap K L))
    (N : Submodule L (ι → L)) (hN : ∀ τ : L ≃ₐ[K] L, ∀ b ∈ N, (fun i => τ (b i)) ∈ N) :
    ∀ n : ℕ, ∀ b ∈ N, b ≠ 0 → (Finset.univ.filter fun i => b i ≠ 0).card ≤ n →
      ∃ a : ι → K, (fun i => algebraMap K L (a i)) ∈ N ∧ a ≠ 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro b _ hb0 hc
    exfalso
    apply hb0
    funext i
    by_contra hi
    have : i ∈ Finset.univ.filter fun i => b i ≠ 0 := by simpa using hi
    have h0 := Finset.card_eq_zero.1 (Nat.le_zero.1 hc)
    rw [h0] at this
    simp at this
  | succ n ih =>
    intro b hb hb0 hc
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra h
      exact hb0 (funext fun k => not_not.1 fun hk => h ⟨k, hk⟩)
    set b' : ι → L := (b i)⁻¹ • b with hb'
    have hb'N : b' ∈ N := N.smul_mem _ hb
    have hb'i : b' i = 1 := by simp [hb', hi]
    have hb'0 : ∀ k, b k = 0 → b' k = 0 := fun k hk => by simp [hb', hk]
    by_cases h : ∀ τ : L ≃ₐ[K] L, ∀ j, τ (b' j) = b' j
    · have : ∀ j, ∃ a : K, algebraMap K L a = b' j := fun j => hfix (b' j) fun τ => h τ j
      choose a ha using this
      refine ⟨a, ?_, ?_⟩
      · have : (fun i => algebraMap K L (a i)) = b' := funext ha
        rw [this]; exact hb'N
      · intro h0
        have := ha i
        rw [h0, hb'i] at this
        simp at this
    · simp only [not_forall] at h
      obtain ⟨τ, j, hj⟩ := h
      set d : ι → L := (fun k => τ (b' k)) - b' with hd
      have hdN : d ∈ N := N.sub_mem (hN τ b' hb'N) hb'N
      have hd0 : d ≠ 0 := by
        intro h0
        have := congrFun h0 j
        simp only [hd, Pi.sub_apply, Pi.zero_apply] at this
        exact hj (sub_eq_zero.1 this)
      refine ih d hdN hd0 ?_
      have hsub : (Finset.univ.filter fun k => d k ≠ 0) ⊆ (Finset.univ.filter fun k => b k ≠ 0).erase i := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hk ⊢
        refine ⟨?_, ?_⟩
        · rintro rfl
          apply hk
          simp [hd, hb'i]
        · intro hbk
          apply hk
          simp [hd, hb'0 k hbk]
      have hlt : ((Finset.univ.filter fun k => b k ≠ 0).erase i).card <
          (Finset.univ.filter fun k => b k ≠ 0).card :=
        Finset.card_erase_lt_of_mem (by simpa using hi)
      have := Finset.card_le_card hsub
      omega

/-- **(D1)** -/
theorem inactiveComplement : InactiveComplement := by
  classical
  intro m₁ m₂ m₃ T ED hd i₀
  have distinctH : ∀ t t', (∀ h ∈ Hgen T, ED.lam t (toBar h) = ED.lam t' (toBar h)) → t = t' := by
    intro t t' heq
    by_contra hne
    obtain ⟨h, hh, hne'⟩ := ED.distinct t t' hne
    exact hne' (heq h hh)
  choose π hπ using fun σ => conj_perm ED hd σ
  have πinj : ∀ σ, Function.Injective (π σ) := by
    intro σ s s' he
    refine distinctH s s' fun h hh => σ.injective ?_
    rw [hπ σ s h hh, hπ σ s' h hh, he]
  have πbij : ∀ σ, Function.Bijective (π σ) := fun σ => Finite.injective_iff_bijective.1 (πinj σ)
  have πΔ : ∀ σ s, s ∈ galOrbit ED i₀ ↔ π σ s ∈ galOrbit ED i₀ := by
    intro σ s
    rw [mem_galOrbit, mem_galOrbit]
    constructor
    · rintro ⟨τ, hτ⟩
      refine ⟨τ.trans σ, fun h hh => ?_⟩
      rw [← hπ σ s h hh, hτ h hh, AlgEquiv.trans_apply]
    · rintro ⟨τ, hτ⟩
      refine ⟨τ.trans σ.symm, fun h hh => ?_⟩
      rw [AlgEquiv.trans_apply, ← hτ h hh, ← hπ σ s h hh, AlgEquiv.symm_apply_apply]
  -- `toBar` is semilinear
  have toBar_lin : ∀ (c : ℕ) (a : Fin c → Kzx m₁ m₂ m₃) (y : Fin c → Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃),
      toBar (∑ j, a j • y j) = ∑ j, algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (a j) • toBar (y j) := by
    intro c a y
    funext α
    simp [toBar, Finset.sum_apply, Algebra.smul_def]
  -- the complement
  set U' : Submodule (Kzx m₁ m₂ m₃) (Hgen T) :=
    (quarterU ED (galOrbit ED i₀)).comap (Hgen T).subtype with hU'
  set c : ℕ := Module.finrank (Kzx m₁ m₂ m₃) (Hgen T ⧸ U') with hc
  have bq : Module.Basis (Fin c) (Kzx m₁ m₂ m₃) (Hgen T ⧸ U') := Module.finBasis _ _
  have hlift : ∀ j, ∃ y : Hgen T, U'.mkQ y = bq j := fun j => U'.mkQ_surjective _
  choose y hy using hlift
  -- the matrix of the inactive forms
  set M : Matrix {s : Fin ED.n // s ∉ galOrbit ED i₀} (Fin c) (Kbar m₁ m₂ m₃) :=
    Matrix.of fun s j => ED.lam s.1 (toBar (y j).1) with hMdef
  have hMv : ∀ (l : Fin c → Kbar m₁ m₂ m₃) (s : {s : Fin ED.n // s ∉ galOrbit ED i₀}),
      (M.mulVec l) s = ∑ j, ED.lam s.1 (toBar (y j).1) * l j := by
    intro l s
    simp [Matrix.mulVec, dotProduct, hMdef]
  have hM : ∀ l, M.mulVec l = 0 → l = 0 := by
    intro l hl
    by_contra hl0
    have hstab : ∀ τ : Kbar m₁ m₂ m₃ ≃ₐ[Kzx m₁ m₂ m₃] Kbar m₁ m₂ m₃,
        ∀ b ∈ LinearMap.ker M.mulVecLin, (fun i => τ (b i)) ∈ LinearMap.ker M.mulVecLin := by
      intro τ b hb
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb ⊢
      funext s
      obtain ⟨s0, hs0⟩ := (πbij τ).2 s.1
      have hs0Δ : s0 ∉ galOrbit ED i₀ := by
        rw [πΔ τ s0, hs0]; exact s.2
      have h1 := congrFun hb ⟨s0, hs0Δ⟩
      rw [hMv] at h1
      have h2 := congrArg τ h1
      simp only [Pi.zero_apply, map_sum, map_mul, map_zero] at h2
      rw [hMv, Pi.zero_apply, ← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hπ τ s0 (y j).1 (y j).2, hs0]
    obtain ⟨a, haN, ha0⟩ := exists_rational
      (fun x hx => (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 hx)
      (LinearMap.ker M.mulVecLin) hstab _ l (by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hl)
      hl0 le_rfl
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at haN
    apply ha0
    have hv : (∑ j, a j • y j : Hgen T) ∈ U' := by
      show (Hgen T).subtype (∑ j, a j • y j) ∈ quarterU ED (galOrbit ED i₀)
      refine Submodule.subset_span ⟨(∑ j, a j • y j : Hgen T).2, fun s hs => ?_⟩
      have h1 := congrFun haN ⟨s, hs⟩
      rw [hMv] at h1
      have h3 : ((Hgen T).subtype (∑ j, a j • y j) : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) =
          ∑ j, a j • (y j).1 := by
        simp
      rw [h3, toBar_lin, map_sum]
      rw [Pi.zero_apply] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have h4 : ∑ j, a j • bq j = 0 := by
      have := (Submodule.Quotient.mk_eq_zero U').2 hv
      rw [← this, ← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hy]
    funext j
    exact Fintype.linearIndependent_iff.1 bq.linearIndependent a h4 j
  obtain ⟨σ', -, hdet⟩ := LibBundle.exists_minor_ne_zero M hM
  refine ⟨c, fun j => (y j).1, fun i => (σ' i).1, fun j => (y j).2, fun i => (σ' i).2, ?_, ?_⟩
  · exact hdet
  · intro h hh
    refine ⟨fun j => bq.repr (U'.mkQ ⟨h, hh⟩) j, ?_⟩
    have h5 : (⟨h, hh⟩ : Hgen T) - ∑ j, bq.repr (U'.mkQ ⟨h, hh⟩) j • y j ∈ U' := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum, sub_eq_zero]
      conv_lhs => rw [← bq.sum_repr (U'.mkQ ⟨h, hh⟩)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hy]
    have h6 : (Hgen T).subtype ((⟨h, hh⟩ : Hgen T) - ∑ j, bq.repr (U'.mkQ ⟨h, hh⟩) j • y j) ∈
        quarterU ED (galOrbit ED i₀) := h5
    simpa using h6

end Circle.QInt

#print axioms Circle.QInt.inactiveComplement
