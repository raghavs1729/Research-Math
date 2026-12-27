import P.S45.Chart4BridgeLog

/-!
# S45/Pt2Spec — restriction of a specialization to an open subset; finite closed covers

* `Spec.restrict`: a specialization restricted to a nonempty open subset `W ⊆ V` is a specialization (same
  branches). The nontrivial direction of `rel` (a relation holding on `W` holds in `K̄`) uses the constant term of
  a polynomial relation of `evK f P` over `ℂ[z, x]` (no connectedness of `V` is needed).
* `Spec.restrict_val`, `Spec.restrict_Kpt`, `Spec.restrict_KptF`: values and the spaces `Kpt` are unchanged.
* `exists_open_of_finite_closed_cover`: a nonempty open set covered by finitely many relatively closed sets
  contains a nonempty open subset of one of them.
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- polynomials in the coordinates, evaluated at the generic point in `K̄` -/
theorem evK_rename {k : ℕ} (f : Fin k → Kbar m₁ m₂ m₃) (a : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    evK f (rename Sum.inl a) =
      algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) a) := by
  rw [evK, aeval_rename]
  have h := MvPolynomial.aeval_unique
    ((IsScalarTower.toAlgHom ℂ (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).comp
      (IsScalarTower.toAlgHom ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)))
  have h2 := congrArg (fun φ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] Kbar m₁ m₂ m₃ => φ a) h
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at h2
  rw [h2]
  congr 1

set_option linter.deprecated false in
/-- a nonzero element of `K̄` satisfies a polynomial relation over `ℂ[z, x]` with nonzero constant term -/
theorem exists_rel_coeff_zero_ne (r : Kbar m₁ m₂ m₃) (hr : r ≠ 0) :
    ∃ Q : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ), Q.coeff 0 ≠ 0 ∧
      ∑ i ∈ Finset.range (Q.natDegree + 1),
        algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)
          (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (Q.coeff i)) * r ^ i = 0 := by
  have hint : IsIntegral (Kzx m₁ m₂ m₃) r := Algebra.IsIntegral.isIntegral r
  set m := minpoly (Kzx m₁ m₂ m₃) r with hm
  have hm0 : m.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hr
  set M := nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ)
  obtain ⟨b, hb, hspec⟩ := IsLocalization.integerNormalization_spec M m
  set Q := IsLocalization.integerNormalization M m with hQ
  have hb0 : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) b ≠ 0 := by
    intro h
    exact (nonZeroDivisors.ne_zero hb) ((IsFractionRing.injective _ (Kzx m₁ m₂ m₃)) (by rw [h, map_zero]))
  have hc : ∀ i, algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (Q.coeff i) =
      algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) b * m.coeff i := fun i => by
    have := congrArg (fun q : Polynomial (Kzx m₁ m₂ m₃) => q.coeff i) hspec
    simp only [Polynomial.coeff_map] at this
    rw [this, Polynomial.coeff_smul, Algebra.smul_def]
  refine ⟨Q, fun h0 => ?_, ?_⟩
  · have := hc 0
    rw [h0, map_zero] at this
    exact mul_ne_zero hb0 hm0 this.symm
  · have hev : Polynomial.aeval r m = 0 := minpoly.aeval _ r
    have hdeg : Q.natDegree ≤ m.natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
      have := hc i
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, mul_zero] at this
      exact (IsFractionRing.injective _ (Kzx m₁ m₂ m₃)) (by rw [this, map_zero])
    have hsum : ∑ i ∈ Finset.range (Q.natDegree + 1),
        algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)
          (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (Q.coeff i)) * r ^ i =
        ∑ i ∈ Finset.range (m.natDegree + 1),
        algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)
          (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (Q.coeff i)) * r ^ i := by
      refine Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_
      · rw [Finset.mem_range] at hi ⊢; omega
      · rw [Finset.mem_range, not_lt] at hi
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, map_zero, zero_mul]
    rw [hsum]
    rw [Polynomial.aeval_eq_sum_range] at hev
    have : ∑ i ∈ Finset.range (m.natDegree + 1),
        algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)
          (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (Q.coeff i)) * r ^ i =
        algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) b) *
          ∑ i ∈ Finset.range (m.natDegree + 1), m.coeff i • r ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc i, map_mul, Algebra.smul_def, mul_assoc]
    rw [this, hev, mul_zero]

namespace Spec

variable {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f)

/-- **a relation holding on a nonempty open subset of `V` holds in `K̄`** -/
theorem rel_of_open {W : Set (ZX m₁ m₂ m₃ → ℂ)} (hW : IsOpen W) (hne : W.Nonempty) (hWV : W ⊆ Sp.V)
    (P : MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin k) ℂ)
    (h : ∀ p ∈ W, MvPolynomial.eval (Sum.elim p fun i => Sp.F i p) P = 0) : evK f P = 0 := by
  by_contra hr
  obtain ⟨Q, hQ0, hQ⟩ := exists_rel_coeff_zero_ne (evK f P) hr
  set P' : MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin k) ℂ :=
    ∑ i ∈ Finset.range (Q.natDegree + 1), rename Sum.inl (Q.coeff i) * P ^ i with hP'
  have hP'0 : evK f P' = 0 := by
    rw [hP', map_sum, ← hQ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, evK_rename]
  have hall := (Sp.rel P').2 hP'0
  refine hQ0 (AlgBranch.eq_zero_of_open hW hne fun p hp => ?_)
  have h1 := hall p (hWV hp)
  rw [hP', map_sum, Finset.sum_range_succ', pow_zero, mul_one] at h1
  have h2 : ∑ i ∈ Finset.range Q.natDegree,
      MvPolynomial.eval (Sum.elim p fun i => Sp.F i p) (rename Sum.inl (Q.coeff (i + 1)) * P ^ (i + 1)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [map_mul, map_pow, h p hp, pow_succ, mul_zero, mul_zero]
  rw [h2, zero_add, eval_rename] at h1
  exact h1

/-- **restriction of a specialization to a nonempty open subset** -/
def restrict {W : Set (ZX m₁ m₂ m₃ → ℂ)} (hW : IsOpen W) (hne : W.Nonempty) (hWV : W ⊆ Sp.V) : Spec f where
  V := W
  isOpen := hW
  nonempty := hne
  F := Sp.F
  diff i := (Sp.diff i).mono hWV
  rel P := ⟨Sp.rel_of_open hW hne hWV P, fun h p hp => (Sp.rel P).2 h p (hWV hp)⟩

variable {W : Set (ZX m₁ m₂ m₃ → ℂ)} (hW : IsOpen W) (hne : W.Nonempty) (hWV : W ⊆ Sp.V)

@[simp] theorem restrict_V : (Sp.restrict hW hne hWV).V = W := rfl

theorem restrict_val {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ W) (r : Kbar m₁ m₂ m₃) (hr : r ∈ specAlg f) :
    (Sp.restrict hW hne hWV).val (show p ∈ (Sp.restrict hW hne hWV).V from hp) r hr = Sp.val (hWV hp) r hr := by
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hr
  rw [Spec.val_evK, Spec.val_evK]
  rfl

theorem restrict_Kpt {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb : ∀ j a, b j a ∈ specAlg f)
    {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ W) :
    (Sp.restrict hW hne hWV).Kpt b hb (show p ∈ (Sp.restrict hW hne hWV).V from hp) = Sp.Kpt b hb (hWV hp) := by
  rfl

theorem restrict_KptF {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb : ∀ j a, b j a ∈ specAlg f)
    {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ W) :
    (Sp.restrict hW hne hWV).KptF b hb p = Sp.KptF b hb p := by
  rw [Spec.KptF_eq _ b hb (show p ∈ (Sp.restrict hW hne hWV).V from hp), Sp.KptF_eq b hb (hWV hp)]
  exact Sp.restrict_Kpt hW hne hWV b hb hp

include hW hne in
/-- a nonzero element of `R` is nonzero at some point of every nonempty open subset of `V` -/
theorem exists_val_ne (r : Kbar m₁ m₂ m₃) (hr : r ∈ specAlg f) (hr0 : r ≠ 0) :
    ∃ p, ∃ hp : p ∈ W, Sp.val (hWV hp) r hr ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine hr0 ((Sp.restrict hW hne hWV).eq_zero_of_val r hr fun p hp => ?_)
  rw [Sp.restrict_val hW hne hWV hp]
  exact hcon p hp

end Spec

/-- a nonempty open set covered by finitely many relatively closed sets contains a nonempty open subset of one
of them -/
theorem exists_open_of_finite_closed_cover {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    (A : ι → Set X) (C : ι → Set X) (hC : ∀ i, IsClosed (C i)) :
    ∀ V : Set X, IsOpen V → V.Nonempty → (∀ i, ∀ q ∈ V, q ∈ A i ↔ q ∈ C i) → (V ⊆ ⋃ i ∈ s, A i) →
      ∃ i ∈ s, ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ W ⊆ A i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro V _ hne _ hcov
    obtain ⟨p, hp⟩ := hne
    simpa using hcov hp
  | insert i s _ ih =>
    intro V hV hne hAC hcov
    by_cases hsub : V ⊆ A i
    · exact ⟨i, Finset.mem_insert_self _ _, V, hV, hne, subset_rfl, hsub⟩
    · obtain ⟨p, hpV, hpA⟩ := Set.not_subset.1 hsub
      have hpC : p ∉ C i := fun h => hpA ((hAC i p hpV).2 h)
      obtain ⟨j, hj, W, hW, hWne, hWV, hWA⟩ := ih (V ∩ (C i)ᶜ) (hV.inter (hC i).isOpen_compl) ⟨p, hpV, hpC⟩
        (fun j q hq => hAC j q hq.1)
        (fun q hq => by
          have := hcov hq.1
          simp only [Set.mem_iUnion, Finset.mem_insert] at this ⊢
          obtain ⟨j, hj | hj, hqj⟩ := this
          · subst hj
            exact absurd ((hAC j q hq.1).1 hqj) hq.2
          · exact ⟨j, hj, hqj⟩)
      exact ⟨j, Finset.mem_insert_of_mem hj, W, hW, hWne, hWV.trans Set.inter_subset_left, hWA⟩

end S45

end Circle
