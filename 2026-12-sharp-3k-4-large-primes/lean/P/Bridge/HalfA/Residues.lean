import P.Bridge.HalfA.Lim

-- ===== GcdResidues =====

/-!
# The deficits through the cut generate the residues (LIMITFORMS l.51, "The gcd of g and all the actual
deficits of all three sides through N must eventually be one by HIGHSPARSE")

From `HighSparseStmt`: along `Uf`, `g` and the deficits in `[0, N]` generate `ℤ`. Passing to fixed
occurring residues: a set `R ⊆ [0, g)` with `1 ∈ ⟨g, R⟩`, each `ρ ∈ R` realized on a fixed side by deficits
`u_n ∈ [0, N_n]`, `u_n ≡ ρ (mod g)`.
-/

namespace BridgePlan.HalfA

open Finset Filter

theorem uf_choose' {α : Type*} [Fintype α] {Q : α → ℕ → Prop} (h : ∀ᶠ n in Uf, ∃ x, Q x n) :
    ∃ x, ∀ᶠ n in Uf, Q x n := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ᶠ n in Uf, ∀ x, ¬ Q x n := Filter.eventually_all.2 hcon
  obtain ⟨n, h1, h2⟩ := (h.and hall).exists
  obtain ⟨x, hx⟩ := h1
  exact h2 x hx

theorem exists_div_of_not_one (S : Set ℤ) {g : ℤ} (hg : g ≠ 0) (hgS : g ∈ S)
    (h1 : (1 : ℤ) ∉ AddSubgroup.closure S) : ∃ d : ℕ, 2 ≤ d ∧ ∀ v ∈ S, (d : ℤ) ∣ v := by
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq (AddSubgroup.closure S)).1 inferInstance
  have hmem : ∀ v ∈ S, a ∣ v := by
    intro v hv
    have : v ∈ AddSubgroup.zmultiples a := ha ▸ AddSubgroup.subset_closure hv
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 this
    exact ⟨k, by rw [← hk, smul_eq_mul, mul_comm]⟩
  refine ⟨a.natAbs, ?_, fun v hv => Int.natAbs_dvd.2 (hmem v hv)⟩
  have ha0 : a ≠ 0 := by rintro rfl; exact hg (zero_dvd_iff.1 (hmem g hgS))
  by_contra hlt; push Not at hlt
  have : a.natAbs = 1 := by have := Int.natAbs_pos.2 ha0; omega
  rcases Int.natAbs_eq_iff.1 this with h | h
  · apply h1; rw [← ha, h]; exact AddSubgroup.mem_zmultiples _
  · apply h1; rw [← ha, h]
    exact (AddSubgroup.zmultiples _).neg_mem_iff.1 (by simp)

/-- **Generating residues from HIGHSPARSE.** -/
theorem gcd_residues (hHS : HighSparseStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n))
    (hS : HalfSetting F c) (hqC : ∃ C : ℝ, ∀ᶠ n in Uf, ((c n).q : ℝ) ≤ C * (c n).maxE) (N : ℕ → ℕ)
    (hNp : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (N n : ℝ) ≤ ε * F.p n)
    (hNW : ∀ M : ℝ, ∀ᶠ n in Uf, M * (c n).W ≤ N n)
    (hcnt : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf,
      ((∑ i, ((c n).defic i (N n / 2 + 1) (N n)).card : ℕ) : ℝ) ≤ ε * (c n).W)
    {g : ℤ} (hg : 1 ≤ g) :
    ∃ R : Finset ℤ, (∀ ρ ∈ R, 0 ≤ ρ ∧ ρ < g) ∧ (1 : ℤ) ∈ AddSubgroup.closure (insert g (R : Set ℤ)) ∧
      ∀ ρ ∈ R, ∃ (i : Fin 3) (u : ℕ → ℤ), (∀ᶠ n in Uf, u n ∈ (c n).defic i 0 (N n)) ∧
        ∀ᶠ n in Uf, g ∣ u n - ρ := by
  classical
  set D : ℕ → Finset ℤ := fun n => univ.biUnion (fun i => (c n).defic i 0 (N n))
  have hgood : ∀ᶠ n in Uf, (1 : ℤ) ∈ AddSubgroup.closure (insert g ((D n : Finset ℤ) : Set ℤ)) := by
    by_contra hcon
    have hbad : ∀ᶠ n in Uf, (1 : ℤ) ∉ AddSubgroup.closure (insert g ((D n : Finset ℤ) : Set ℤ)) :=
      Ultrafilter.eventually_not.2 hcon
    have hex : ∀ n, ∃ d : ℕ, ((1 : ℤ) ∉ AddSubgroup.closure (insert g ((D n : Finset ℤ) : Set ℤ)) →
        2 ≤ d ∧ ∀ v ∈ insert g ((D n : Finset ℤ) : Set ℤ), (d : ℤ) ∣ v) := by
      intro n
      by_cases h : (1 : ℤ) ∈ AddSubgroup.closure (insert g ((D n : Finset ℤ) : Set ℤ))
      · exact ⟨2, fun h' => absurd h h'⟩
      · obtain ⟨d, hd⟩ := exists_div_of_not_one _ (by omega) (Set.mem_insert _ _) h
        exact ⟨d, fun _ => hd⟩
    choose d hd using hex
    refine hHS F c hS hqC N d hNp hNW ?_ ?_ hcnt
    · filter_upwards [hbad] with n hn; exact (hd n hn).1
    · filter_upwards [hbad] with n hn i v hv
      refine (hd n hn).2 v (Set.mem_insert_of_mem _ ?_)
      simp only [D, coe_biUnion, coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, mem_coe]
      exact ⟨i, hv⟩
  -- the residue sets, constant along `Uf`
  set Rn : ℕ → Finset ℤ := fun n => (D n).image (fun v => v % g)
  have hRsub : ∀ n, Rn n ∈ (Ico 0 g).powerset := by
    intro n; rw [mem_powerset]; intro x hx
    obtain ⟨v, -, rfl⟩ := mem_image.1 hx
    exact mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  obtain ⟨⟨R, hRmem⟩, hR⟩ := uf_choose' (α := (Ico 0 g).powerset) (Q := fun x n => Rn n = x.1)
    (Eventually.of_forall fun n => ⟨⟨Rn n, hRsub n⟩, rfl⟩)
  simp only at hR
  refine ⟨R, fun ρ hρ => ?_, ?_, fun ρ hρ => ?_⟩
  · have := mem_Ico.1 (mem_powerset.1 hRmem hρ); exact this
  · obtain ⟨n, h1, h2⟩ := (hgood.and hR).exists
    refine (AddSubgroup.closure_le _).2 ?_ h1
    intro v hv
    rcases hv with rfl | hv
    · exact AddSubgroup.subset_closure (Set.mem_insert _ _)
    · have hvR : v % g ∈ R := by rw [← h2]; exact mem_image.2 ⟨v, hv, rfl⟩
      have e := Int.emod_add_mul_ediv v g
      rw [← e]
      refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure (Set.mem_insert_of_mem _ hvR)) ?_
      have : g * (v / g) = (v / g) • g := by rw [smul_eq_mul, mul_comm]
      rw [this]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_insert _ _)) _
  · -- a side realizing `ρ`
    have hex : ∀ᶠ n in Uf, ∃ i : Fin 3, ∃ v ∈ (c n).defic i 0 (N n), v % g = ρ := by
      filter_upwards [hR] with n hn
      have : ρ ∈ Rn n := by rw [hn]; exact hρ
      obtain ⟨v, hv, hvρ⟩ := mem_image.1 this
      simp only [D, mem_biUnion, mem_univ, true_and] at hv
      obtain ⟨i, hi⟩ := hv
      exact ⟨i, v, hi, hvρ⟩
    obtain ⟨i, hi⟩ := uf_choose' hex
    have hu : ∀ n, ∃ u : ℤ, (∃ v ∈ (c n).defic i 0 (N n), v % g = ρ) → u ∈ (c n).defic i 0 (N n) ∧ u % g = ρ := by
      intro n
      by_cases h : ∃ v ∈ (c n).defic i 0 (N n), v % g = ρ
      · obtain ⟨v, hv, hvρ⟩ := h; exact ⟨v, fun _ => ⟨hv, hvρ⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose u hu using hu
    refine ⟨i, u, hi.mono fun n hn => (hu n hn).1, hi.mono fun n hn => ?_⟩
    have h2 := (hu n hn).2
    have e := Int.emod_add_mul_ediv (u n) g
    exact ⟨u n / g, by rw [← h2]; linarith⟩

end BridgePlan.HalfA
