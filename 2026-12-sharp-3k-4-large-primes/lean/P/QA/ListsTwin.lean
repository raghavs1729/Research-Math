import P.QA.JointMono
import P.QA.Unitary
import P.QA.Blocks
import P.Poly.M12Final

/-!
# QA/ListsTwin — `thm:w3-onelist` for arc lists, and twins are translates

* `list_su`: the closure of the monodromy of one list of mass `1/4` with `m ≥ 3` arcs and no translation period
  contains `SU(m)` (M12, `CirclePlan.Poly.specialUnitaryGroup_subset_closure`);
* `block_scalar` ((b) of `thm:w3-blocks`), `translate_of_twin` ((c)): twins are translates;
* `listsOK_of`, `not_twins`: the standing hypotheses at a quarter model.
-/

open Matrix Circle CirclePlan.Poly Fuchs Pointwise

namespace QA

variable {m m₁ m₂ m₃ : ℕ}

/-- (b) of `thm:w3-blocks` -/
theorem block_scalar (hm : 0 < m) {P gA gB : Matrix (Fin m) (Fin m) ℂ} (hP : Pᴴ * P = 1)
    (hA : gAᴴ * gA = 1) (hB : gBᴴ * gB = 1)
    (h : ∀ X ∈ suSet m, gB * (P * X * Pᴴ) * gBᴴ = P * (gA * X * gAᴴ) * Pᴴ) :
    ∃ c : ℂ, P * gA = c • (gB * P) := by
  have hP' : P * Pᴴ = 1 := mul_eq_one_comm.mp hP
  have hA' : gA * gAᴴ = 1 := mul_eq_one_comm.mp hA
  set M := gAᴴ * Pᴴ * gB * P
  have hMu : M ∈ unitaryGroup (Fin m) ℂ := by
    have uP : P ∈ unitaryGroup (Fin m) ℂ := mem_unitaryGroup_iff'.mpr hP
    have uA : gA ∈ unitaryGroup (Fin m) ℂ := mem_unitaryGroup_iff'.mpr hA
    have uB : gB ∈ unitaryGroup (Fin m) ℂ := mem_unitaryGroup_iff'.mpr hB
    exact mul_mem (mul_mem (mul_mem (Unitary.star_mem uA) (Unitary.star_mem uP)) uB) uP
  have hcomm : ∀ X ∈ suSet m, Commute X M := by
    intro X hX
    have h1 : gB * P * X = P * gA * X * gAᴴ * Pᴴ * gB * P := by
      calc gB * P * X = (gB * (P * X * Pᴴ) * gBᴴ) * gB * P := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc gBᴴ gB, hB, Matrix.one_mul, hP, Matrix.mul_one]
        _ = _ := by rw [h X hX]; simp only [Matrix.mul_assoc]
    show X * M = M * X
    calc X * M = gAᴴ * (Pᴴ * P) * gA * X * gAᴴ * Pᴴ * gB * P := by
          rw [hP, Matrix.mul_one, hA, Matrix.one_mul]; simp only [M, Matrix.mul_assoc]
      _ = gAᴴ * Pᴴ * (P * gA * X * gAᴴ * Pᴴ * gB * P) := by simp only [Matrix.mul_assoc]
      _ = M * X := by rw [← h1]; simp only [M, Matrix.mul_assoc]
  obtain ⟨c, ⟨hc1, hc⟩ | h0⟩ := blocks_b hMu hcomm
  · have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc1
    have h2 : gB * P = c • (P * gA) := by
      calc gB * P = P * (gA * gAᴴ) * Pᴴ * gB * P := by rw [hA', Matrix.mul_one, hP', Matrix.one_mul]
        _ = P * gA * M := by simp only [M, Matrix.mul_assoc]
        _ = _ := by rw [hc, Matrix.mul_smul, Matrix.mul_one]
    exact ⟨c⁻¹, by rw [h2, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  · omega

/-- a family of phases invariant under a rotation is invariant with all its members reached -/
theorem perm_of_invariant {x : Fin m → ℝ} (hinj : Function.Injective fun i => ee (x i)) {t : ℝ}
    (h : ∀ i, ∃ j, ee t * ee (x i) = ee (x j)) :
    (∀ i, ∃ j, ∃ k : ℤ, x i + t = x j + k) ∧ ∀ j, ∃ i, ∃ k : ℤ, x i + t = x j + k := by
  have key : ∀ i j, ee t * ee (x i) = ee (x j) → ∃ k : ℤ, x i + t = x j + k := by
    intro i j hij
    rw [← ee_add, add_comm] at hij
    exact (ee_eq_ee_iff _ _).mp hij
  choose f hf using h
  have hfi : Function.Injective f := by
    intro i i' hii
    have := (hf i).trans ((congrArg (fun j => ee (x j)) hii).trans (hf i').symm)
    exact hinj (mul_left_cancel₀ (ee_ne_zero t) this)
  refine ⟨fun i => ⟨f i, key i _ (hf i)⟩, fun j => ?_⟩
  obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.mp hfi) j
  exact ⟨i, key i _ (hf i)⟩

/-- **`thm:w3-onelist` for an arc list** (M12): its hypothesis on the spectra is the statement that starts and ends are
not both invariant under a translation by `1/r` -/
theorem list_su (X : ArcList m) (hm : 3 ≤ m) (hmass : X.mass = 1 / 4)
    (haper : ∀ t : 𝕋, t +ᵥ X.toSet = X.toSet → t = 0)  : ListSU X := by
  have hI := interlacing X
  have hm0 : 0 < m := by omega
  have hmass' : Fuchs.mass X.b X.e = 1 / 4 := hmass
  rw [ListSU, Rm_eq_refl hmass']
  refine specialUnitaryGroup_subset_closure hm (fun i => ee (X.b i)) (fun i => ?_) hI.ee_injective
    (sv X.b X.e) (sum_norm_sv hI hm0) (fun i => ?_) fun r hr h => ?_
  · exact norm_ee _
  · simp only [sv, ne_eq, Complex.ofReal_eq_zero, Real.sqrt_eq_zero', not_le]
    exact hI.weight_pos i
  · obtain ⟨hU, hV⟩ := h
    have er : Complex.exp (2 * Real.pi * Complex.I / r) = ee (1 / r) := by
      rw [ee]; congr 1; push_cast; ring
    rw [er] at hU hV
    have sU : ∀ z, z ∈ spectrum ℂ (diagonal fun i => ee (X.b i)) ↔ ∃ i, ee (X.b i) = z := by
      intro z
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_diagonal, Polynomial.IsRoot,
        Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero]
      exact exists_congr fun _ => eq_comm
    have sV : ∀ z, z ∈ spectrum ℂ ((diagonal fun i => ee (X.b i)) * reflQuarter (sv X.b X.e)) ↔
        ∃ i, ee (X.e i) = z := by
      intro z
      have hc : ((diagonal fun i => ee (X.b i)) * reflQuarter (sv X.b X.e)).charpoly =
          ∏ j, (Polynomial.X - Polynomial.C (ee (X.e j))) := by
        rw [← Rm_eq_refl hmass']; exact charpoly_model hI
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc, Polynomial.IsRoot, Polynomial.eval_prod,
        Finset.prod_eq_zero_iff]
      simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero]
      exact exists_congr fun _ => eq_comm
    have hb := perm_of_invariant hI.ee_injective (t := 1 / r) fun i => by
      obtain ⟨j, hj⟩ := (sU _).mp (hU _ ((sU _).mpr ⟨i, rfl⟩)); exact ⟨j, hj.symm⟩
    have heinj : Function.Injective fun i => ee (X.e i) := fun i j h => ee_e_injective X (by
      rw [betaQ_eq, betaQ_eq]; exact h)
    have he := perm_of_invariant heinj (t := 1 / r) fun i => by
      obtain ⟨j, hj⟩ := (sV _).mp (hV _ ((sV _).mpr ⟨i, rfl⟩)); exact ⟨j, hj.symm⟩
    have h0 := haper _ (toSet_eq_vadd X X (1 / r) hb.1 hb.2 he.1 he.2).symm
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    rw [zsmul_eq_mul, mul_one] at hk
    have h1 : (0 : ℝ) < k := by rw [hk]; positivity
    have h2 : (k : ℝ) < 1 := by rw [hk, div_lt_one hr0]; linarith
    have h3 : 0 < k := by exact_mod_cast h1
    have h4 : k < 1 := by exact_mod_cast h2
    omega

/-- (c) of `thm:w3-blocks`: twins are translates -/
theorem translate_of_twin (hm : 3 ≤ m) (X Y : ArcList m) (hX : X.mass = 1 / 4) (hY : Y.mass = 1 / 4)
    (hT : Twin X Y) :
    ∃ t : 𝕋, Y.toSet = t +ᵥ X.toSet := by
  obtain ⟨P, hP, hU, hV⟩ := hT
  have uD : ∀ Z : ArcList m, (Dm Z.b)ᴴ * Dm Z.b = 1 := fun Z =>
    mem_unitaryGroup_iff'.mp (diagonal_mem_unitaryGroup Z.b)
  have uV : ∀ Z : ArcList m, (Dm Z.b * Rm Z.b Z.e)ᴴ * (Dm Z.b * Rm Z.b Z.e) = 1 := fun Z =>
    mem_unitaryGroup_iff'.mp (model_mem_unitaryGroup (interlacing Z))
  obtain ⟨c₁, h1⟩ := block_scalar (by omega) hP (uD X) (uD Y) hU
  obtain ⟨c₂, h2⟩ := block_scalar (by omega) hP (uV X) (uV Y) hV
  refine (tied_translate_proof hm X Y hX hY P ?_ c₁ c₂ h1 (by rw [Vq_eq, Vq_eq]; exact h2)).2
  have := congrArg Matrix.det hP
  rw [det_mul, det_one] at this
  exact IsUnit.of_mul_eq_one_right _ this


variable {m₁ m₂ m₃ : ℕ}

theorem listsOK_of (QM : QuarterModel m₁ m₂ m₃) : ListsOK QM.T :=
  ⟨QM.counts, QM.massA, QM.massB, QM.massC, list_su _ QM.counts.1 QM.massA (QM.aperiodic 0),
    list_su _ QM.counts.2.1 QM.massB (QM.aperiodic 1), list_su _ QM.counts.2.2 QM.massC (QM.aperiodic 2)⟩

theorem not_twins (QM : QuarterModel m₁ m₂ m₃) (h1 : m₁ = 3) (h2 : m₂ = 3) (h3 : m₃ = 3) :
    ¬ (Twin QM.T.A QM.T.B ∧ Twin QM.T.A QM.T.C) := by
  subst h1 h2 h3
  rintro ⟨hB, hC⟩
  exact QM.notTriple rfl rfl rfl ⟨translate_of_twin le_rfl _ _ QM.massA QM.massB hB,
    translate_of_twin le_rfl _ _ QM.massA QM.massC hC⟩

end QA
