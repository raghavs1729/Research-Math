import Mathlib
import P.QD.QSectAlg

/-!
# QD/QSectWin — proof of `WindowSectionStmt` (S1 of `QSectAlg.lean`)

A family of `r ≥ 1` Laurent vectors whose Plücker vector has degree `≥ 0` for the windows `[B_a, E_a]`
has a nonzero Laurent combination with coordinate `a` supported in `[B_a, E_a]`.

Proof: one reduction lemma (`reduce`), parametrised by a sign `ε = ±1`, used twice: with `ε = -1` it
reduces the family at `0` (weights `-B`), with `ε = 1` it reduces at `∞` (weights `E`) while keeping the
exponents `≥ B`.  The rows carry levels `d j` (`ε k ≤ d j + E a` on the support of `u j a`); when the
matrix of coefficients at the extreme exponents is singular, one row is replaced by a combination with
strictly smaller level; when it is non-singular, a Plücker coordinate has a nonzero coefficient at the
extreme exponent `ε (∑ d + ∑_I E)`.
-/

open LaurentPolynomial

noncomputable section

namespace Circle.QSect

open Circle.QC

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {r : ℕ}

/-! ### coefficients -/

theorem coeff_C_mul (c : K) (f : K[T;T⁻¹]) (k : ℤ) : (C c * f).coeff k = c * f.coeff k := by
  rw [← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]; simp

theorem coeff_T_mul (n : ℤ) (f : K[T;T⁻¹]) (k : ℤ) : (T n * f).coeff k = f.coeff (k - n) := by
  rw [T_mul, coeff_mul_T]

theorem coeff_CT_mul (c : K) (n : ℤ) (f : K[T;T⁻¹]) (k : ℤ) :
    (C c * T n * f).coeff k = c * f.coeff (k - n) := by
  rw [mul_assoc, coeff_C_mul, coeff_T_mul]

theorem coeff_comb {κ : Type*} (s : Finset κ) (c : κ → K) (m : κ → ℤ) (f : κ → K[T;T⁻¹]) (k : ℤ) :
    (∑ j ∈ s, C (c j) * T (m j) * f j).coeff k = ∑ j ∈ s, c j * (f j).coeff (k - m j) := by
  rw [AddMonoidAlgebra.coeff_sum, _root_.sum_apply]
  exact Finset.sum_congr rfl fun j _ => coeff_CT_mul _ _ _ _

theorem lo_le_of_coeff_ne {f : K[T;T⁻¹]} {k : ℤ} (h : f.coeff k ≠ 0) : lo f ≤ k := by
  have hk : k ∈ f.coeff.support := Finsupp.mem_support_iff.2 h
  have hs : f.coeff.support.Nonempty := ⟨k, hk⟩
  simp only [lo, dite_eq_left hs]
  exact Finset.min'_le _ _ hk

theorem le_hi_of_coeff_ne {f : K[T;T⁻¹]} {k : ℤ} (h : f.coeff k ≠ 0) : k ≤ hi f := by
  have hk : k ∈ f.coeff.support := Finsupp.mem_support_iff.2 h
  have hs : f.coeff.support.Nonempty := ⟨k, hk⟩
  simp only [hi, dite_eq_left hs]
  exact Finset.le_max' _ _ hk

theorem ne_zero_of_coeff_ne {f : K[T;T⁻¹]} {k : ℤ} (h : f.coeff k ≠ 0) : f ≠ 0 := by
  rintro rfl; exact h rfl

theorem exists_coeff_ne {f : K[T;T⁻¹]} (h : f ≠ 0) : ∃ k, f.coeff k ≠ 0 := by
  by_contra h'
  push Not at h'
  exact h (LaurentPolynomial.ext fun a => by rw [h' a]; rfl)

theorem T_sum {κ : Type*} (s : Finset κ) (d : κ → ℤ) :
    ∏ j ∈ s, (T (d j) : K[T;T⁻¹]) = T (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, T_add, ih]

/-! ### extreme coefficients: `Top ε f n c` says `ε k ≤ n` on the support of `f` and the coefficient
at `ε n` is `c` -/

def Top (ε : ℤ) (f : K[T;T⁻¹]) (n : ℤ) (c : K) : Prop :=
  (∀ k, n < ε * k → f.coeff k = 0) ∧ f.coeff (ε * n) = c

theorem Top.mul {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {f g : K[T;T⁻¹]} {m n : ℤ} {c c' : K}
    (hf : Top ε f m c) (hg : Top ε g n c') : Top ε (f * g) (m + n) (c * c') := by
  have e2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  constructor
  · intro x hx
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    by_cases hh : m < ε * h
    · rw [hf.1 h hh, zero_mul]
    · rw [hg.1 (-h + x) (by rw [mul_add, mul_neg]; linarith), mul_zero]
  · rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    rw [Finset.sum_eq_single (ε * m)]
    · have : -(ε * m) + ε * (m + n) = ε * n := by ring
      rw [this, hf.2, hg.2]
    · intro h _ hne
      by_cases hh : m < ε * h
      · rw [hf.1 h hh, zero_mul]
      · have hlt : ε * h < m := by
          refine lt_of_le_of_ne (not_lt.1 hh) fun heq => hne ?_
          linear_combination ε * heq - h * e2
        have e3 : ε * (-h + ε * (m + n)) = -(ε * h) + (m + n) := by
          linear_combination (m + n) * e2
        rw [hg.1 (-h + ε * (m + n)) (by rw [e3]; linarith), mul_zero]
    · intro hnm
      rw [Finsupp.notMem_support_iff.1 hnm, zero_mul]

theorem Top.C_mul {ε : ℤ} {f : K[T;T⁻¹]} {n : ℤ} {c : K} (a : K) (hf : Top ε f n c) :
    Top ε (C a * f) n (a * c) :=
  ⟨fun k hk => by rw [coeff_C_mul, hf.1 k hk, mul_zero], by rw [coeff_C_mul, hf.2]⟩

theorem Top.one {ε : ℤ} : Top ε (1 : K[T;T⁻¹]) 0 1 := by
  constructor
  · intro k hk
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    rw [← map_one (C : K →+* K[T;T⁻¹]), C_apply, ite_eq_right hk0]
  · rw [← map_one (C : K →+* K[T;T⁻¹]), C_apply, ite_eq_left (mul_zero ε)]

theorem Top.sum {ε : ℤ} {κ : Type*} (s : Finset κ) (f : κ → K[T;T⁻¹]) (n : ℤ) (c : κ → K)
    (h : ∀ i ∈ s, Top ε (f i) n (c i)) : Top ε (∑ i ∈ s, f i) n (∑ i ∈ s, c i) := by
  constructor
  · intro k hk
    rw [AddMonoidAlgebra.coeff_sum, _root_.sum_apply]
    exact Finset.sum_eq_zero fun i hi => (h i hi).1 k hk
  · rw [AddMonoidAlgebra.coeff_sum, _root_.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (h i hi).2

theorem Top.prod {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {κ : Type*} (s : Finset κ) (f : κ → K[T;T⁻¹])
    (n : κ → ℤ) (c : κ → K) (h : ∀ i ∈ s, Top ε (f i) (n i) (c i)) :
    Top ε (∏ i ∈ s, f i) (∑ i ∈ s, n i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Top.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact Top.mul hε (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Plücker coordinates -/

/-- the enumeration of `I` used by `pl` -/
def τ (I : {I : Finset ι // I.card = r}) : Fin r ≃ I.1 :=
  (finCongr I.2.symm).trans I.1.equivFin.symm

theorem pl_eq {R : Type*} [CommRing R] (w : Fin r → ι → R) (I : {I : Finset ι // I.card = r}) :
    pl w I = (Matrix.of fun j k : Fin r => w j (τ I k)).det := rfl

omit [Fintype ι] in
theorem sum_τ (I : {I : Finset ι // I.card = r}) (E : ι → ℤ) :
    ∑ k : Fin r, E (τ I k) = ∑ v ∈ I.1, E v := by
  rw [Equiv.sum_comp (τ I) (fun v : I.1 => E v), Finset.sum_coe_sort I.1 E]

theorem pl_row_zero {R : Type*} [CommRing R] (w : Fin r → ι → R) (j : Fin r) (h : ∀ a, w j a = 0)
    (I : {I : Finset ι // I.card = r}) : pl w I = 0 := by
  rw [pl_eq]
  exact Matrix.det_eq_zero_of_row_eq_zero j fun k => h _

theorem pl_update_sum {R : Type*} [CommRing R] (u : Fin r → ι → R) (m : Fin r → R) (j0 : Fin r)
    (I : {I : Finset ι // I.card = r}) :
    pl (Function.update u j0 (fun a => ∑ j, m j * u j a)) I = m j0 * pl u I := by
  have h := Matrix.det_updateRow_sum (Matrix.of fun j k : Fin r => u j (τ I k)) j0 m
  rw [smul_eq_mul] at h
  rw [pl_eq, pl_eq, ← h]
  congr 1
  ext j k
  by_cases hj : j = j0
  · subst hj
    simp [Matrix.updateRow_self, Finset.sum_apply]
  · simp [Matrix.updateRow_ne hj, Function.update_of_ne hj]

theorem pl_scale_rows {R : Type*} [CommRing R] (u : Fin r → ι → R) (v : Fin r → R)
    (I : {I : Finset ι // I.card = r}) :
    pl (fun j a => v j * u j a) I = (∏ j, v j) * pl u I := by
  rw [pl_eq, pl_eq]
  exact Matrix.det_mul_column v _

/-- extreme coefficient of a Plücker coordinate -/
theorem det_top {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (E : ι → ℤ) (u : Fin r → ι → K[T;T⁻¹])
    (d : Fin r → ℤ) (hb : ∀ j a k, d j + E a < ε * k → (u j a).coeff k = 0)
    (I : {I : Finset ι // I.card = r}) :
    Top ε (pl u I) (∑ j, d j + ∑ v ∈ I.1, E v)
      (Matrix.of fun j k : Fin r => (u j (τ I k)).coeff (ε * (d j + E (τ I k)))).det := by
  rw [pl_eq, Matrix.det_apply', Matrix.det_apply']
  refine Top.sum _ _ _ _ fun σ _ => ?_
  have h1 : Top ε (∏ i : Fin r, u (σ i) (τ I i)) (∑ i : Fin r, (d (σ i) + E (τ I i)))
      (∏ i : Fin r, (u (σ i) (τ I i)).coeff (ε * (d (σ i) + E (τ I i)))) :=
    Top.prod hε _ _ _ _ fun i _ => ⟨fun k hk => hb _ _ _ hk, rfl⟩
  have h2 : ∑ i : Fin r, (d (σ i) + E (τ I i)) = ∑ j, d j + ∑ v ∈ I.1, E v := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ d, sum_τ]
  rw [h2] at h1
  have h3 := Top.C_mul (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) h1
  simpa [Matrix.of_apply] using h3

/-! ### a non-vanishing maximal minor -/

theorem exists_minor (Λ : Fin r → ι → K) (h : LinearIndependent K Λ) :
    ∃ I : {I : Finset ι // I.card = r}, (Matrix.of fun j k : Fin r => Λ j (τ I k)).det ≠ 0 := by
  classical
  let M : Matrix (Fin r) ι K := Matrix.of Λ
  have hrank : M.rank = r := by
    have := LinearIndependent.rank_matrix (M := M) h
    simpa using this
  have hspan : Submodule.span K (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_span_range_col, hrank]; simp
  obtain ⟨b, -, -, hb1, hb2⟩ := exists_linearIndepOn_extension (K := K) (v := M.col)
    (s := ∅) (t := Set.univ) (linearIndepOn_empty _ _) (Set.empty_subset _)
  have hb3 : (⊤ : Submodule K (Fin r → K)) ≤ Submodule.span K (Set.range fun x : b => M.col x) := by
    rw [← hspan]
    apply Submodule.span_le.2
    rw [← Set.image_univ]
    have : (Set.range fun x : b => M.col x) = M.col '' b := by
      ext y; simp
    rw [this]
    exact hb1
  have hcard : b.toFinset.card = r := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk hb2 hb3)
    rw [Set.toFinset_card, ← this]; simp
  refine ⟨⟨b.toFinset, hcard⟩, ?_⟩
  set I : {I : Finset ι // I.card = r} := ⟨b.toFinset, hcard⟩
  have hmem : ∀ k, ((τ I k : I.1) : ι) ∈ b := fun k => Set.mem_toFinset.1 (τ I k).2
  have hinj : Function.Injective (fun k : Fin r => (⟨(τ I k : ι), hmem k⟩ : b)) := by
    intro k k' hkk
    apply (τ I).injective
    apply Subtype.ext
    exact congrArg (fun x : b => (x : ι)) hkk
  have hli : LinearIndependent K (Matrix.of fun j k : Fin r => Λ j (τ I k)).col :=
    hb2.comp _ hinj
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 hli)).ne_zero

/-! ### the reduction -/

/-- one step: a relation between the rows of the matrix of extreme coefficients lowers a level -/
theorem step {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (E : ι → ℤ) (P : (ι → K[T;T⁻¹]) → Prop)
    (hP : ∀ (c : Fin r → K) (n : Fin r → ℕ) (u : Fin r → ι → K[T;T⁻¹]), (∀ j, P (u j)) →
      P (fun a => ∑ j, C (c j) * T (ε * n j) * u j a))
    (u : Fin r → ι → K[T;T⁻¹]) (d : Fin r → ℤ) (hu : ∀ j, P (u j))
    (hb : ∀ j a k, d j + E a < ε * k → (u j a).coeff k = 0)
    (hdep : ¬ LinearIndependent K (fun j a => (u j a).coeff (ε * (d j + E a)))) :
    ∃ (u' : Fin r → ι → K[T;T⁻¹]) (d' : Fin r → ℤ) (c : K), c ≠ 0 ∧
      (∀ I, pl u' I = C c * pl u I) ∧ (∀ j, P (u' j)) ∧
      (∀ j a k, d' j + E a < ε * k → (u' j a).coeff k = 0) ∧ ∑ j, d' j = ∑ j, d j - 1 := by
  classical
  have e2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hc, j0, hj0⟩ := hdep
  have hc' : ∀ a, ∑ j, c j * (u j a).coeff (ε * (d j + E a)) = 0 := fun a => by
    simpa using congrFun hc a
  obtain ⟨js, hjs, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => c j ≠ 0) d
    ⟨j0, by simp [hj0]⟩
  have hcs : c js ≠ 0 := (Finset.mem_filter.1 hjs).2
  have hn : ∀ j, c j ≠ 0 → (((d js - d j).toNat : ℕ) : ℤ) = d js - d j := fun j hj =>
    Int.toNat_of_nonneg (sub_nonneg.2 (hmax j (by simp [hj])))
  set n : Fin r → ℕ := fun j => (d js - d j).toNat with hndef
  set y : ι → K[T;T⁻¹] := fun a => ∑ j, C (c j) * T (ε * n j) * u j a with hydef
  have hy : ∀ a k, (y a).coeff k = ∑ j, c j * (u j a).coeff (k - ε * n j) := fun a k =>
    coeff_comb _ _ _ _ _
  refine ⟨Function.update u js y, Function.update d js (d js - 1), c js, hcs, ?_, ?_, ?_, ?_⟩
  · intro I
    have := pl_update_sum u (fun j => C (c j) * T (ε * n j)) js I
    have hn0 : n js = 0 := by simp [hndef]
    simp only [hn0, Nat.cast_zero, mul_zero, T_zero, mul_one] at this
    exact this
  · intro j
    by_cases hj : j = js
    · subst hj; rw [Function.update_self]; exact hP c n u hu
    · rw [Function.update_of_ne hj]; exact hu j
  · intro j a k hk
    by_cases hj : j = js
    · subst hj
      rw [Function.update_self] at hk ⊢
      rw [hy]
      rcases eq_or_lt_of_le (show d j + E a ≤ ε * k by linarith) with heq | hlt
      · rw [← hc' a]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hci : c i = 0
        · rw [hci, zero_mul, zero_mul]
        · have hk2 : k = ε * (d j + E a) := by rw [heq, ← mul_assoc, e2, one_mul]
          have : k - ε * (n i : ℤ) = ε * (d i + E a) := by
            rw [hn i hci]; rw [hk2]; ring
          rw [this]
      · refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hci : c i = 0
        · rw [hci, zero_mul]
        · have e3 : ε * (k - ε * (n i : ℤ)) = ε * k - (n i : ℤ) := by
            linear_combination (-(n i : ℤ)) * e2
          have := hn i hci
          rw [hb i a _ (by rw [e3]; linarith), mul_zero]
    · rw [Function.update_of_ne hj] at hk ⊢
      exact hb j a k hk
  · rw [Finset.sum_update_of_mem (Finset.mem_univ js)]
    have : ∑ j, d j = d js + ∑ j ∈ Finset.univ \ {js}, d j := by
      conv_lhs => rw [← Function.update_eq_self js d]
      rw [Finset.sum_update_of_mem (Finset.mem_univ js)]
    rw [this]; ring

/-- the reduction: levels are lowered until some Plücker coordinate has a nonzero extreme coefficient -/
theorem reduce {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (E : ι → ℤ) (P : (ι → K[T;T⁻¹]) → Prop)
    (hP : ∀ (c : Fin r → K) (n : Fin r → ℕ) (u : Fin r → ι → K[T;T⁻¹]), (∀ j, P (u j)) →
      P (fun a => ∑ j, C (c j) * T (ε * n j) * u j a))
    (I₀ : {I : Finset ι // I.card = r}) :
    ∀ (N : ℕ) (u : Fin r → ι → K[T;T⁻¹]) (d : Fin r → ℤ), (∀ j, P (u j)) →
      (∀ j a k, d j + E a < ε * k → (u j a).coeff k = 0) →
      ∀ k₀ : ℤ, (pl u I₀).coeff k₀ ≠ 0 → ∑ j, d j + ∑ v ∈ I₀.1, E v - ε * k₀ < N →
      ∃ (u' : Fin r → ι → K[T;T⁻¹]) (d' : Fin r → ℤ) (c : K), c ≠ 0 ∧
        (∀ I, pl u' I = C c * pl u I) ∧ (∀ j, P (u' j)) ∧
        (∀ j a k, d' j + E a < ε * k → (u' j a).coeff k = 0) ∧
        ∃ I' : {I : Finset ι // I.card = r},
          (pl u' I').coeff (ε * (∑ j, d' j + ∑ v ∈ I'.1, E v)) ≠ 0 := by
  intro N
  induction N with
  | zero =>
    intro u d _ hb k₀ hk hN
    exfalso
    have h0 : ((0 : ℕ) : ℤ) = 0 := Nat.cast_zero
    exact hk ((det_top hε E u d hb I₀).1 k₀ (by linarith))
  | succ N ih =>
    intro u d hu hb k₀ hk hN
    by_cases hli : LinearIndependent K (fun j a => (u j a).coeff (ε * (d j + E a)))
    · obtain ⟨I', hI'⟩ := exists_minor _ hli
      refine ⟨u, d, 1, one_ne_zero, by simp, hu, hb, I', ?_⟩
      rw [(det_top hε E u d hb I').2]
      exact hI'
    · obtain ⟨u1, d1, c1, hc1, hpl1, hu1, hb1, hs1⟩ := step hε E P hP u d hu hb hli
      obtain ⟨u2, d2, c2, hc2, hpl2, hu2, hb2, hI⟩ := ih u1 d1 hu1 hb1 k₀
        (by rw [hpl1, coeff_C_mul]; exact mul_ne_zero hc1 hk)
        (by rw [hs1]; push_cast at hN; linarith)
      exact ⟨u2, d2, c2 * c1, mul_ne_zero hc2 hc1,
        fun I => by rw [hpl2, hpl1, map_mul, mul_assoc], hu2, hb2, hI⟩

/-! ### auxiliary facts for the assembly -/

theorem exists_levels {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (E : ι → ℤ) (w : Fin r → ι → K[T;T⁻¹]) :
    ∃ d : Fin r → ℤ, ∀ j a k, d j + E a < ε * k → (w j a).coeff k = 0 := by
  refine ⟨fun j => ∑ a, ((∑ k ∈ (w j a).coeff.support, |k|) + |E a|), fun j a k hk => ?_⟩
  by_contra hne
  have hmem : k ∈ (w j a).coeff.support := Finsupp.mem_support_iff.2 hne
  have h1 : |k| ≤ ∑ k ∈ (w j a).coeff.support, |k| :=
    Finset.single_le_sum (f := fun k : ℤ => |k|) (fun i _ => abs_nonneg i) hmem
  have h2 : (∑ k ∈ (w j a).coeff.support, |k|) + |E a| ≤
      ∑ a, ((∑ k ∈ (w j a).coeff.support, |k|) + |E a|) :=
    Finset.single_le_sum (f := fun a => (∑ k ∈ (w j a).coeff.support, |k|) + |E a|)
      (fun i _ => add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg i) (abs_nonneg _))
      (Finset.mem_univ a)
  have h3 : ε * k ≤ |k| := by
    rcases hε with rfl | rfl
    · rw [one_mul]; exact le_abs_self k
    · rw [neg_one_mul]; exact neg_le_abs k
  have h4 := neg_le_abs (E a)
  simp only at hk
  linarith

omit [Fintype ι] in
theorem span_closed {R : Type*} [CommRing R] (w : Fin r → ι → R) (m : Fin r → R)
    (u : Fin r → ι → R) (hu : ∀ j, ∃ g : Fin r → R, u j = fun a => ∑ i, g i * w i a) :
    ∃ g : Fin r → R, (fun a => ∑ j, m j * u j a) = fun a => ∑ i, g i * w i a := by
  choose G hG using hu
  refine ⟨fun i => ∑ j, m j * G j i, funext fun a => ?_⟩
  simp only [hG, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem exists_nat_gt' (x : ℤ) : ∃ N : ℕ, x < N :=
  ⟨x.toNat + 1, by have := Int.self_le_toNat x; push_cast; linarith⟩

/-! ### the statement -/

theorem windowSection : WindowSectionStmt := by
  intro K _ ι _ _ r hr w B E hne H
  obtain ⟨I₀, hI₀⟩ := hne
  -- phase 1: reduction at `0`
  let P₁ : (ι → K[T;T⁻¹]) → Prop := fun y => ∃ g : Fin r → K[T;T⁻¹], y = fun a => ∑ j, g j * w j a
  have hP₁ : ∀ (c : Fin r → K) (n : Fin r → ℕ) (u : Fin r → ι → K[T;T⁻¹]), (∀ j, P₁ (u j)) →
      P₁ (fun a => ∑ j, C (c j) * T ((-1 : ℤ) * n j) * u j a) := fun c n u hu =>
    span_closed w _ u hu
  have hw : ∀ j, P₁ (w j) := fun j => ⟨fun i => if i = j then 1 else 0, by funext a; simp⟩
  obtain ⟨d0, hd0⟩ := exists_levels (ε := -1) (Or.inr rfl) (fun a => -B a) w
  obtain ⟨k₀, hk₀⟩ := exists_coeff_ne hI₀
  obtain ⟨N1, hN1⟩ := exists_nat_gt' (∑ j, d0 j + ∑ v ∈ I₀.1, -B v - (-1) * k₀)
  obtain ⟨u1, d1, c1, hc1, hpl1, hu1, hb1, I₁, hI₁⟩ :=
    reduce (ε := -1) (Or.inr rfl) (fun a => -B a) P₁ hP₁ I₀ N1 w d0 hw hd0 k₀ hk₀ hN1
  -- normalisation of the levels
  set S1 : ℤ := ∑ j, d1 j with hS1
  let u2 : Fin r → ι → K[T;T⁻¹] := fun j a => T (d1 j) * u1 j a
  have hpl2 : ∀ I k, (pl u2 I).coeff k = c1 * (pl w I).coeff (k - S1) := by
    intro I k
    have : pl u2 I = (∏ j, T (d1 j)) * pl u1 I := pl_scale_rows u1 _ I
    rw [this, T_sum, coeff_T_mul, hpl1, coeff_C_mul]
  -- phase 2: reduction at `∞`
  let P₂ : (ι → K[T;T⁻¹]) → Prop := fun y =>
    (∃ g : Fin r → K[T;T⁻¹], y = fun a => ∑ j, g j * w j a) ∧ ∀ a k, k < B a → (y a).coeff k = 0
  have hP₂ : ∀ (c : Fin r → K) (n : Fin r → ℕ) (u : Fin r → ι → K[T;T⁻¹]), (∀ j, P₂ (u j)) →
      P₂ (fun a => ∑ j, C (c j) * T ((1 : ℤ) * n j) * u j a) := by
    intro c n u hu
    refine ⟨span_closed w _ u fun j => (hu j).1, fun a k hk => ?_⟩
    rw [coeff_comb]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := Int.natCast_nonneg (n j)
    rw [(hu j).2 a _ (by linarith), mul_zero]
  have hu2 : ∀ j, P₂ (u2 j) := by
    intro j
    obtain ⟨g, hg⟩ := hu1 j
    refine ⟨⟨fun i => T (d1 j) * g i, ?_⟩, fun a k hk => ?_⟩
    · funext a
      simp only [u2, hg, Finset.mul_sum, mul_assoc]
    · simp only [u2]
      rw [coeff_T_mul]
      exact hb1 j a _ (by linarith)
  obtain ⟨d2, hd2⟩ := exists_levels (ε := 1) (Or.inl rfl) E u2
  have hk2 : (pl u2 I₀).coeff (k₀ + S1) ≠ 0 := by
    rw [hpl2, add_sub_cancel_right]; exact mul_ne_zero hc1 hk₀
  obtain ⟨N2, hN2⟩ := exists_nat_gt' (∑ j, d2 j + ∑ v ∈ I₀.1, E v - 1 * (k₀ + S1))
  obtain ⟨u3, d3, c3, hc3, hpl3, hu3, hb3, I', hI'⟩ :=
    reduce (ε := 1) (Or.inl rfl) E P₂ hP₂ I₀ N2 u2 d2 hu2 hd2 (k₀ + S1) hk2 hN2
  -- the degree inequality
  have hA : (pl w I₁).coeff ((-1) * (S1 + ∑ v ∈ I₁.1, -B v)) ≠ 0 := by
    rw [hpl1, coeff_C_mul] at hI₁
    exact right_ne_zero_of_mul hI₁
  have hB : (pl w I').coeff (1 * (∑ j, d3 j + ∑ v ∈ I'.1, E v) - S1) ≠ 0 := by
    rw [hpl3, coeff_C_mul, hpl2] at hI'
    exact right_ne_zero_of_mul (right_ne_zero_of_mul hI')
  have hH := H I₁ I' (ne_zero_of_coeff_ne hA) (ne_zero_of_coeff_ne hB)
  have hlo := lo_le_of_coeff_ne hA
  have hhi := le_hi_of_coeff_ne hB
  rw [Finset.sum_neg_distrib] at hlo
  have hS3 : ∑ j, d3 j ≤ 0 := by linarith
  have hex : ∃ j, d3 j ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have : 0 < ∑ j, d3 j :=
      Finset.sum_pos (fun j _ => hcon j) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    linarith
  obtain ⟨j, hj⟩ := hex
  obtain ⟨⟨g, hg⟩, hlow⟩ := hu3 j
  have hga : ∀ a, u3 j a = ∑ i, g i * w i a := fun a => congrFun hg a
  refine ⟨g, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    have hz : pl u3 I' = 0 := pl_row_zero u3 j (fun a => by rw [hga a, hall a]) I'
    rw [hz] at hI'
    exact hI' rfl
  · intro a k hk
    rw [← hga a] at hk
    have hne : (u3 j a).coeff k ≠ 0 := Finsupp.mem_support_iff.1 hk
    constructor
    · by_contra hlt
      exact hne (hlow a k (not_le.1 hlt))
    · by_contra hlt
      exact hne (hb3 j a k (by linarith))

end Circle.QSect
