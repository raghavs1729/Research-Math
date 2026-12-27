import P.Poly.HenselFactor

/-!
# Hensel lifting of coprime factorizations over `K[[t]]` (the theorem)

`CirclePlan.Poly.Hensel.exists_lift`: if `F ∈ K[[t]][X]` is monic and `F(0, X) = ḡ h̄` with `ḡ, h̄`
monic and coprime in `K[X]`, then `F = G H` with `G, H` monic, `G(0, X) = ḡ`, `H(0, X) = h̄`.

The slices `G_k, H_k` are defined by recursion: `G_0 = ḡ`, `H_0 = h̄`, and for `k ≥ 1`
`ḡ H_k + h̄ G_k = F_k − Σ_{0<i<k} G_i H_{k−i}`, solved with `deg G_k < deg ḡ`, `deg H_k < deg h̄`
(`exists_solve`).
-/

open Polynomial

namespace CirclePlan.Poly.Hensel

variable {K : Type*} [Field K]

section Lift

variable (F : (PowerSeries K)[X]) {g₀ h₀ : K[X]} (hg : g₀.Monic) (hh : h₀.Monic)
  (hgh : IsCoprime g₀ h₀)

/-- the solver, total -/
noncomputable def sol (R : K[X]) : K[X] × K[X] :=
  if hR : R.degree < (g₀.natDegree + h₀.natDegree : ℕ) then
    ((exists_solve hg hh hgh R hR).choose, (exists_solve hg hh hgh R hR).choose_spec.choose)
  else (0, 0)

theorem sol_spec {R : K[X]} (hR : R.degree < (g₀.natDegree + h₀.natDegree : ℕ)) :
    g₀ * (sol hg hh hgh R).2 + h₀ * (sol hg hh hgh R).1 = R ∧
      (sol hg hh hgh R).1.degree < g₀.natDegree ∧ (sol hg hh hgh R).2.degree < h₀.natDegree := by
  simp only [sol, dif_pos hR]
  exact (exists_solve hg hh hgh R hR).choose_spec.choose_spec

/-- the slices of the factors -/
noncomputable def seq : ℕ → K[X] × K[X]
  | 0 => (g₀, h₀)
  | k + 1 => sol hg hh hgh (slice F (k + 1) -
      ∑ i ∈ (Finset.range k).attach, (seq (i.1 + 1)).1 * (seq (k - i.1)).2)
termination_by k => k
decreasing_by
  all_goals have := Finset.mem_range.mp i.2
  all_goals omega

theorem seq_zero : seq F hg hh hgh 0 = (g₀, h₀) := by rw [seq]

theorem seq_succ (k : ℕ) : seq F hg hh hgh (k + 1) = sol hg hh hgh (slice F (k + 1) -
    ∑ i ∈ Finset.range k, (seq F hg hh hgh (i + 1)).1 * (seq F hg hh hgh (k - i)).2) := by
  rw [seq, Finset.sum_attach (Finset.range k)
    (fun i => (seq F hg hh hgh (i + 1)).1 * (seq F hg hh hgh (k - i)).2)]

end Lift

theorem degree_slice_lt {F : (PowerSeries K)[X]} (hF : F.Monic) {k : ℕ} (hk : 1 ≤ k) :
    (slice F k).degree < F.natDegree := by
  rw [degree_lt_iff_coeff_zero]
  intro d hd
  rw [coeff_slice]
  rcases eq_or_lt_of_le hd with h | h
  · rw [← h, hF.coeff_natDegree, PowerSeries.coeff_one, if_neg (by omega)]
  · rw [coeff_eq_zero_of_natDegree_lt h, map_zero]

theorem natDegree_slice_zero {F : (PowerSeries K)[X]} (hF : F.Monic) :
    (slice F 0).natDegree = F.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro d hd
    rw [coeff_slice, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hd), map_zero]
  · rw [coeff_slice, hF.coeff_natDegree, PowerSeries.coeff_one, if_pos rfl]
    exact one_ne_zero

/-- **Hensel's lemma for coprime factorizations over `K[[t]]`.** -/
theorem exists_lift (F : (PowerSeries K)[X]) (hF : F.Monic) {g₀ h₀ : K[X]} (hg : g₀.Monic)
    (hh : h₀.Monic) (hgh : IsCoprime g₀ h₀) (h0F : slice F 0 = g₀ * h₀) :
    ∃ G H : (PowerSeries K)[X], G.Monic ∧ H.Monic ∧ F = G * H ∧ slice G 0 = g₀ ∧
      slice H 0 = h₀ := by
  classical
  set r := g₀.natDegree
  set m := h₀.natDegree
  have hn : F.natDegree = r + m := by
    rw [← natDegree_slice_zero hF, h0F, hg.natDegree_mul hh]
  set S := seq F hg hh hgh
  -- degree bounds and the slice equations, by strong induction
  have key : ∀ k, 1 ≤ k → (S k).1.degree < r ∧ (S k).2.degree < m ∧
      g₀ * (S k).2 + h₀ * (S k).1 =
        slice F k - ∑ i ∈ Finset.range (k - 1), (S (i + 1)).1 * (S (k - 1 - i)).2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hR : (slice F (k + 1) -
        ∑ i ∈ Finset.range k, (S (i + 1)).1 * (S (k - i)).2).degree < (r + m : ℕ) := by
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
      · rw [← hn]; exact degree_slice_lt hF (by omega)
      · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro i hi
        have hi' := Finset.mem_range.mp hi
        obtain ⟨h1, -, -⟩ := ih (i + 1) (by omega) (by omega)
        obtain ⟨-, h2, -⟩ := ih (k - i) (by omega) (by omega)
        refine lt_of_le_of_lt (degree_mul_le _ _) ?_
        by_cases ha : (S (i + 1)).1 = 0
        · rw [ha, degree_zero, WithBot.bot_add]; exact WithBot.bot_lt_coe _
        by_cases hb : (S (k - i)).2 = 0
        · rw [hb, degree_zero, WithBot.add_bot]; exact WithBot.bot_lt_coe _
        rw [degree_eq_natDegree ha, degree_eq_natDegree hb] at *
        norm_cast at *
        omega
    have := sol_spec hg hh hgh hR
    simp only [S] at this ⊢
    rw [Nat.add_sub_cancel, seq_succ F hg hh hgh k]
    exact ⟨this.2.1, this.2.2, this.1⟩
  have hdegG : ∀ k, (S k).1.natDegree ≤ r := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [S, seq_zero, r]
    · exact natDegree_le_of_degree_le (le_of_lt (key k hk).1)
  have hdegH : ∀ k, (S k).2.natDegree ≤ m := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [S, seq_zero, m]
    · exact natDegree_le_of_degree_le (le_of_lt (key k hk).2.1)
  set G := ofSlices (fun k => (S k).1) r
  set H := ofSlices (fun k => (S k).2) m
  have hGs : ∀ k, slice G k = (S k).1 := slice_ofSlices _ r hdegG
  have hHs : ∀ k, slice H k = (S k).2 := slice_ofSlices _ m hdegH
  have hS0 : S 0 = (g₀, h₀) := seq_zero F hg hh hgh
  -- monicity from the slices
  have hmonic : ∀ (P : (PowerSeries K)[X]) (N : ℕ) (u : K[X]), u.Monic → u.natDegree = N →
      slice P 0 = u → (∀ k, 1 ≤ k → (slice P k).degree < N) →
      (∀ k, (slice P k).natDegree ≤ N) → P.Monic := by
    intro P N u hu huN hP0 hPk hPdeg
    have hcoeffN : P.coeff N = 1 := by
      ext k
      rw [← coeff_slice, PowerSeries.coeff_one]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [hP0, if_pos rfl, ← huN]; exact hu.coeff_natDegree
      · rw [if_neg (by omega)]
        exact coeff_eq_zero_of_degree_lt (hPk k hk)
    have hle : P.natDegree ≤ N := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro d hd
      ext k
      rw [← coeff_slice, map_zero]
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hPdeg k) (by exact_mod_cast hd))
    exact monic_of_natDegree_le_of_coeff_eq_one N hle hcoeffN
  refine ⟨G, H, ?_, ?_, ?_, by rw [hGs, hS0], by rw [hHs, hS0]⟩
  · exact hmonic G r g₀ hg rfl (by rw [hGs, hS0]) (fun k hk => by rw [hGs]; exact (key k hk).1)
      (fun k => by rw [hGs]; exact hdegG k)
  · exact hmonic H m h₀ hh rfl (by rw [hHs, hS0]) (fun k hk => by rw [hHs]; exact (key k hk).2.1)
      (fun k => by rw [hHs]; exact hdegH k)
  · apply ext_slice
    intro k
    rw [slice_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [hGs, hHs]
    rcases k with _ | k
    · simp [hS0, h0F]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have := (key (k + 1) (by omega)).2.2
      simp only [Nat.add_sub_cancel, hS0] at this ⊢
      rw [Nat.sub_self]
      have hsum : ∑ i ∈ Finset.range k, (S (i + 1)).1 * (S (k + 1 - (i + 1))).2 =
          ∑ i ∈ Finset.range k, (S (i + 1)).1 * (S (k - i)).2 :=
        Finset.sum_congr rfl fun i hi => by
          rw [show k + 1 - (i + 1) = k - i by omega]
      rw [hsum]
      simp only [Nat.sub_zero, hS0] at *
      linear_combination -this

end CirclePlan.Poly.Hensel
