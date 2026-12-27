import P.QC.QIntDefs

/-!
# QC/QIntPivot — (I5a) `PivotBasis`: integral reduced echelon basis of a subspace
-/

namespace Circle.QInt

theorem pivotBasis_aux {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) {n : Type} [Fintype n] [DecidableEq n] :
    ∀ (d : ℕ) (U : Submodule K (n → K)), Module.finrank K U ≤ d →
    ∃ (r : ℕ) (Y : Fin r → n → K) (a : Fin r → n), (∀ j, Y j ∈ U) ∧ (∀ j i, w (Y j i) ≤ 1) ∧
      (∀ i j, Y j (a i) = if i = j then 1 else 0) ∧ ∀ u ∈ U, u = ∑ j, u (a j) • Y j := by
  intro d
  induction d with
  | zero =>
    intro U hU
    have hU0 : U = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hU)
    refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun i => i.elim0, ?_⟩
    intro u hu
    rw [hU0, Submodule.mem_bot] at hu
    simp [hu]
  | succ d ih =>
    intro U hU
    by_cases hbot : U = ⊥
    · exact ih U (by rw [hbot]; simp)
    obtain ⟨y, hyU, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hne : (Finset.univ : Finset n).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hy0; funext i; have := Finset.mem_univ i; rw [h] at this; simp at this
    obtain ⟨a₁, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => w (y i)) hne
    have hya : y a₁ ≠ 0 := by
      intro h
      apply hy0; funext i
      have := hmax i (Finset.mem_univ i)
      rw [h, map_zero] at this
      simpa using this
    set Y₁ : n → K := (y a₁)⁻¹ • y with hY₁
    have hY₁U : Y₁ ∈ U := U.smul_mem _ hyU
    have hY₁a : Y₁ a₁ = 1 := by simp [hY₁, hya]
    have hY₁int : ∀ i, w (Y₁ i) ≤ 1 := by
      intro i
      simp only [hY₁, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
      have hw : w (y a₁) ≠ 0 := by simpa using hya
      rw [inv_mul_le_iff₀ (pos_iff_ne_zero.mpr hw), mul_one]
      exact hmax i (Finset.mem_univ i)
    let U' : Submodule K (n → K) := U ⊓ LinearMap.ker (LinearMap.proj a₁ : (n → K) →ₗ[K] K)
    have hU'lt : Module.finrank K U' < Module.finrank K U := by
      apply Submodule.finrank_lt_finrank_of_lt
      refine lt_of_le_of_ne inf_le_left ?_
      intro h
      have h1 : Y₁ ∈ U' := h ▸ hY₁U
      have h2 := h1.2
      simp [hY₁a] at h2
    obtain ⟨r, Y', a', hY'U, hY'int, hY'piv, hexp⟩ := ih U' (by omega)
    have hY'a₁ : ∀ j, Y' j a₁ = 0 := fun j => by simpa using (hY'U j).2
    have ha'ne : ∀ i, a' i ≠ a₁ := by
      intro i h
      have := hY'piv i i
      rw [h, hY'a₁] at this; simp at this
    set Y₀ : n → K := Y₁ - ∑ i, Y₁ (a' i) • Y' i with hY₀
    have hY₀U : Y₀ ∈ U := U.sub_mem hY₁U (U.sum_mem fun i _ => U.smul_mem _ (hY'U i).1)
    have hY₀a : Y₀ a₁ = 1 := by
      simp [hY₀, hY'a₁, hY₁a]
    have hY₀a' : ∀ i, Y₀ (a' i) = 0 := by
      intro i
      simp [hY₀, hY'piv]
    have hY₀int : ∀ i, w (Y₀ i) ≤ 1 := by
      intro i
      rw [hY₀, Pi.sub_apply, Finset.sum_apply]
      refine le_trans (Valuation.map_sub _ _ _) (max_le (hY₁int i) ?_)
      apply Valuation.map_sum_le
      intro j _
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      exact mul_le_one (hY₁int _) (hY'int j i)
    refine ⟨r + 1, Fin.cons Y₀ Y', Fin.cons a₁ a', ?_, ?_, ?_, ?_⟩
    · intro j; refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hY₀U
      · simpa using (hY'U j).1
    · intro j; refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hY₀int
      · simpa using hY'int j
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [hY₀a]
      · simp [hY'a₁, (Fin.succ_ne_zero j).symm]
      · simp [hY₀a', Fin.succ_ne_zero]
      · simp [hY'piv, Fin.succ_inj]
    · intro u hu
      have hv : u - u a₁ • Y₀ ∈ U' := ⟨U.sub_mem hu (U.smul_mem _ hY₀U), by simp [hY₀a]⟩
      have h1 := hexp _ hv
      have h2 : ∀ j, (u - u a₁ • Y₀) (a' j) = u (a' j) := by intro j; simp [hY₀a']
      simp only [h2] at h1
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← h1]; abel

/-- **(I5a)** -/
theorem pivotBasis : PivotBasis := by
  intro K _ Γ _ w n _ _ U
  exact pivotBasis_aux w _ U le_rfl

end Circle.QInt

#print axioms Circle.QInt.pivotBasis
