import P.Bases.Minors

/-!
# Existence of column-reduced bases (kernelvariation.md l.177–186)

"Among bases choose one minimizing `∑ c_j` ... The vectors of coefficients of `T^{W_v+c_j}` in position `v`
of column `j` are independent ... Otherwise in a dependence choose a participating column of largest `c_j`
and subtract a combination of the others increased by the powers of `T` aligning their degrees,
reducing that `c_j` and preserving a basis."

Formal version: among pairs `(U, c)` with `U` unimodular and `Y U` bounded by `c`, take one with
`∑ c_j` least (bounded below because the columns of `Y U` are nonzero); a dependence `∑ g_j L_j = 0` of
the leading columns gives the column change `V` replacing column `j₀` (largest `c_j` with `g_j ≠ 0`) by
`∑ g_j T^{c_{j₀} - c_j} (Y U)_j`, with `det V = g_{j₀}`, lowering `c_{j₀}` by one.
-/

open Polynomial Matrix

namespace PolyBasis

variable {F : Type*} [Field F]

theorem exists_reduced {s h : ℕ} (Y : Matrix (Fin s) (Fin h) F[X]) (W : Fin s → ℤ)
    (hY : LinearIndependent F[X] Y.col) :
    ∃ (U : Matrix (Fin h) (Fin h) F[X]) (c : Fin h → ℤ), IsUnit U.det ∧ IsReduced (Y * U) W c := by
  classical
  set B : ℤ := ∑ v, |W v|
  have hWB : ∀ v, -W v ≤ B := fun v =>
    (neg_le_abs (W v)).trans (Finset.single_le_sum (fun i _ => abs_nonneg (W i)) (Finset.mem_univ v))
  have hind : ∀ U : Matrix (Fin h) (Fin h) F[X], IsUnit U.det → LinearIndependent F[X] (Y * U).col := by
    intro U hU
    rw [Fintype.linearIndependent_iff] at hY ⊢
    intro g hg
    have h1 : Y *ᵥ (U *ᵥ g) = 0 := by
      rw [mulVec_mulVec]
      funext v
      have := congrFun hg v
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col_apply, mul_comm] using this
    have h2 : U *ᵥ g = 0 := by
      funext i
      refine hY (U *ᵥ g) ?_ i
      funext v
      have := congrFun h1 v
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col_apply, mul_comm] using this
    have h3 : g = 0 := by
      have := congrArg (fun x => U⁻¹ *ᵥ x) h2
      simp only [mulVec_mulVec, mulVec_zero] at this
      rwa [Matrix.nonsing_inv_mul _ hU, one_mulVec] at this
    exact fun i => congrFun h3 i
  have hlow : ∀ (U : Matrix (Fin h) (Fin h) F[X]) (c : Fin h → ℤ), IsUnit U.det →
      Bounded (Y * U) W c → ∀ j, -B ≤ c j := by
    intro U c hU hb j
    obtain ⟨v, hv⟩ : ∃ v, (Y * U) v j ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact (hind U hU).ne_zero j (funext hcon)
    by_contra hlt
    simp only [not_le] at hlt
    exact (leadingCoeff_ne_zero.2 hv) (hb v j _ (by
      have : W v ≤ B := (le_abs_self (W v)).trans
        (Finset.single_le_sum (fun i _ => abs_nonneg (W i)) (Finset.mem_univ v))
      omega))
  let P : ℕ → Prop := fun n => ∃ (U : Matrix (Fin h) (Fin h) F[X]) (c : Fin h → ℤ),
    IsUnit U.det ∧ Bounded (Y * U) W c ∧ ∑ j, c j + h * B ≤ n
  have hex : ∃ n, P n := by
    let c0 : Fin h → ℤ := fun j => ∑ v, ((Y v j).natDegree : ℤ) + B
    refine ⟨(∑ j, c0 j + h * B).toNat, 1, c0, by simp, ?_, Int.self_le_toNat _⟩
    intro v j n hn
    rw [Matrix.mul_one]
    apply coeff_eq_zero_of_natDegree_lt
    have h1 : ((Y v j).natDegree : ℤ) ≤ ∑ v, ((Y v j).natDegree : ℤ) :=
      Finset.single_le_sum (f := fun v => ((Y v j).natDegree : ℤ)) (fun _ _ => by positivity)
        (Finset.mem_univ v)
    have := hWB v
    simp only [c0] at hn
    omega
  obtain ⟨U, c, hU, hb, hn⟩ := Nat.find_spec hex
  refine ⟨U, c, hU, hb, ?_⟩
  by_contra hdep
  rw [Fintype.linearIndependent_iff] at hdep
  simp only [not_forall] at hdep
  obtain ⟨g, hg, j1, hj1⟩ := hdep
  obtain ⟨j0, hj0mem, hj0max⟩ := Finset.exists_max_image (Finset.univ.filter fun j => g j ≠ 0) c
    ⟨j1, by simp [hj1]⟩
  have hg0 : g j0 ≠ 0 := (Finset.mem_filter.1 hj0mem).2
  set Z := Y * U
  let w : Fin h → F[X] := fun k => C (g k) * X ^ (c j0 - c k).toNat
  let V : Matrix (Fin h) (Fin h) F[X] := (1 : Matrix (Fin h) (Fin h) F[X]).updateCol j0 w
  let c' : Fin h → ℤ := Function.update c j0 (c j0 - 1)
  have hV : IsUnit V.det := by
    have := det_updateCol_sum (1 : Matrix (Fin h) (Fin h) F[X]) j0 w
    have e : (fun k => ∑ i, w i • (1 : Matrix (Fin h) (Fin h) F[X]) k i) = w := by
      funext k; simp [Matrix.one_apply]
    rw [e, det_one, smul_eq_mul, mul_one] at this
    rw [show V.det = w j0 from this]
    simp only [w, sub_self, Int.toNat_zero, pow_zero, mul_one]
    exact isUnit_C.2 (Ne.isUnit hg0)
  -- each term of the new column
  have hterm : ∀ v k, DegLE (Z v k * w k) (W v + c j0) ∧
      icoeff (Z v k * w k) (W v + c j0) = lead Z W c v k * g k := by
    intro v k
    by_cases hgk : g k = 0
    · simp only [w, hgk, map_zero, zero_mul, mul_zero]
      exact ⟨fun n _ => coeff_zero n, by simp [icoeff]⟩
    · have hle : c k ≤ c j0 := hj0max k (by simp [hgk])
      have hw : DegLE (w k) (c j0 - c k) := by
        intro n hn
        simp only [w, coeff_C_mul_X_pow]
        rw [if_neg]; omega
      have hwtop : icoeff (w k) (c j0 - c k) = g k := by
        simp only [icoeff, if_pos (sub_nonneg.2 hle), w, coeff_C_mul_X_pow, if_true]
      have := (bounded_entry hb v k).icoeff_mul hw
      have hd := (bounded_entry hb v k).mul hw
      rw [show W v + c k + (c j0 - c k) = W v + c j0 by ring] at this hd
      refine ⟨hd, ?_⟩
      rw [this, hwtop]; rfl
  have hb' : Bounded (Z * V) W c' := by
    intro v j n hn
    by_cases hj : j = j0
    · subst hj
      have hcol : (Z * V) v j = ∑ k, Z v k * w k := by
        simp [Matrix.mul_apply, V, Matrix.updateCol_apply]
      simp only [c', Function.update_self] at hn
      rw [hcol]
      have hsum := DegLE.sum Finset.univ (fun k => Z v k * w k) fun k _ => (hterm v k).1
      by_cases hn' : W v + c j < n
      · exact hsum n hn'
      · have heq : (n : ℤ) = W v + c j := by omega
        have htop : icoeff (∑ k, Z v k * w k) (W v + c j) = 0 := by
          rw [icoeff_sum]
          simp only [fun k => (hterm v k).2]
          have := congrFun hg v
          simpa [Finset.sum_apply, Matrix.col_apply, mul_comm] using this
        rw [← heq] at htop
        simpa [icoeff] using htop
    · have hcol : (Z * V) v j = Z v j := by
        simp [Matrix.mul_apply, V, Matrix.updateCol_apply, hj, Matrix.one_apply]
      rw [hcol]
      exact hb v j n (by simpa [c', Function.update_of_ne hj] using hn)
  have hsum' : ∑ j, c' j = ∑ j, c j - 1 := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ j0), ← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
      Finset.sdiff_singleton_eq_erase]
    ring
  have hlow' := hlow (U * V) c' (by rw [det_mul]; exact hU.mul hV)
    (by rwa [← Matrix.mul_assoc])
  have hsumlow : -(h * B) ≤ ∑ j, c' j := by
    have := Finset.sum_le_sum (s := Finset.univ) fun j _ => hlow' j
    simpa using this
  have hn0 : 1 ≤ Nat.find hex := by omega
  have hP : P (Nat.find hex - 1) :=
    ⟨U * V, c', by rw [det_mul]; exact hU.mul hV, by rwa [← Matrix.mul_assoc], by push_cast [hn0]; omega⟩
  exact Nat.find_min hex (by omega) hP

end PolyBasis
