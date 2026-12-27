import Mathlib
import P.QC.Compound

/-!
# QC/ShortLemmas — generic lemmas for the short polynomial test (Q22)

* degrees and top coefficients of determinants of polynomial matrices (any commutative ring);
* a family of linearly independent rows has a nonzero maximal minor;
* primitive families of polynomials over a field (`Prim`): content, divisibility, substitution `T ↦ qT`;
* divisors of `κ (T − r₁)^α (T − r₂)^β`.
-/

open Polynomial Matrix Finset

noncomputable section

namespace Circle.QC

/-! ### degrees of determinants -/

section Deg

variable {R : Type*} [CommRing R]

theorem coeff_mul_of_natDegree_le_g {p r : R[X]} {m n : ℕ} (hp : p.natDegree ≤ m) (hr : r.natDegree ≤ n) :
    (p * r).coeff (m + n) = p.coeff m * r.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ hij hne
    have hij : i + j = m + n := by simpa using hij
    rcases lt_or_gt_of_ne (show i ≠ m from fun h => hne (by ext <;> simp <;> omega)) with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (show r.natDegree < j by omega), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega), zero_mul]
  · intro h; simp at h

theorem coeff_prod_of_natDegree_le_g {ι : Type*} (s : Finset ι) (f : ι → R[X]) (k : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ k i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, k i) = ∏ i ∈ s, (f i).coeff (k i) ∧
      (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨?_, ?_⟩
    · rw [coeff_mul_of_natDegree_le_g ha' ih2, ih1]
    · exact (natDegree_mul_le).trans (Nat.add_le_add ha' ih2)

/-- column bounds: degree and top coefficient of the determinant -/
theorem coeff_det_of_natDegree_le_g {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R[X])
    (k : n → ℕ) (h : ∀ i j, (M i j).natDegree ≤ k j) :
    M.det.coeff (∑ j, k j) = (Matrix.of fun i j => (M i j).coeff (k j)).det ∧
      M.det.natDegree ≤ ∑ j, k j := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine ⟨?_, ?_⟩
  · rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, Polynomial.coeff_smul]
    congr 1
    exact (coeff_prod_of_natDegree_le_g Finset.univ (fun i => M (σ i) i) k fun i _ => h _ _).1
  · refine (natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_)
    rw [Units.smul_def]
    exact (natDegree_smul_le _ _).trans
      (coeff_prod_of_natDegree_le_g Finset.univ (fun i => M (σ i) i) k fun i _ => h _ _).2

/-- row bounds: degree of the determinant -/
theorem natDegree_det_le_rows {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R[X])
    (k : n → ℕ) (h : ∀ i j, (M i j).natDegree ≤ k i) : M.det.natDegree ≤ ∑ i, k i := by
  rw [← det_transpose]
  exact (coeff_det_of_natDegree_le_g Mᵀ k fun i j => h j i).2

end Deg

/-! ### a nonzero maximal minor -/

theorem exists_minor_ne_zero {F : Type*} [Field F] {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ}
    (v : Fin k → κ → F) (hv : LinearIndependent F v) :
    ∃ f : Fin k → κ, (Matrix.of fun l r => v l (f r)).det ≠ 0 := by
  set X : Matrix (Fin k) κ F := Matrix.of v
  have hrank : X.rank = k := by
    rw [Matrix.rank_eq_finrank_span_row]
    rw [show Set.range X.row = Set.range v from rfl, finrank_span_eq_card hv, Fintype.card_fin]
  have htop : LinearMap.range X.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [show Module.finrank F (LinearMap.range X.mulVecLin) = X.rank from Matrix.finrank_range_mulVecLin X, hrank]
    simp
  have hsurj : ∀ j : Fin k, ∃ y : κ → F, X *ᵥ y = Pi.single j 1 := by
    intro j
    have : Pi.single j (1 : F) ∈ LinearMap.range X.mulVecLin := by rw [htop]; trivial
    obtain ⟨y, hy⟩ := this
    exact ⟨y, hy⟩
  choose y hy using hsurj
  set Y : Matrix κ (Fin k) F := Matrix.of fun c j => y j c
  have hXY : X * Y = 1 := by
    ext i j
    have := congrFun (hy j) i
    simp only [mulVec, dotProduct] at this
    simp only [Matrix.mul_apply, Y, Matrix.of_apply, this, Matrix.one_apply, Pi.single_apply]
  have h1 := det_mul_eq_sum_fun' X Y
  rw [hXY, det_one] at h1
  by_contra hc
  push_neg at hc
  rw [Finset.sum_eq_zero fun f _ => by
    rw [show X.submatrix id f = Matrix.of fun l r => v l (f r) from rfl, hc f, mul_zero]] at h1
  exact one_ne_zero h1

/-! ### primitive families -/

section Prim

variable {k : Type*} [Field k] [DecidableEq k] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- a family of polynomials without common factor -/
def Prim (D : ι → k[X]) : Prop := ∀ p : k[X], (∀ i, p ∣ D i) → IsUnit p

theorem exists_prim (D : ι → k[X]) (hD : D ≠ 0) :
    ∃ g : k[X], g ≠ 0 ∧ ∃ D' : ι → k[X], Prim D' ∧ ∀ i, D i = g * D' i := by
  set g := Finset.univ.gcd D
  have hg : g ≠ 0 := by
    intro h
    rw [Finset.gcd_eq_zero_iff] at h
    exact hD (funext fun i => h i (Finset.mem_univ i))
  have hdvd : ∀ i, g ∣ D i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  choose D' hD' using hdvd
  refine ⟨g, hg, D', fun p hp => ?_, hD'⟩
  have : g * p ∣ g := by
    apply Finset.dvd_gcd
    intro i _
    rw [hD' i]
    exact mul_dvd_mul_left g (hp i)
  obtain ⟨u, hu⟩ := this
  have : p * u = 1 := by
    apply mul_left_cancel₀ hg
    rw [mul_one, ← mul_assoc]; exact hu.symm
  exact isUnit_iff_exists_inv.2 ⟨u, this⟩

theorem Prim.dvd {D : ι → k[X]} (hD : Prim D) {a b : k[X]} (h : ∀ i, a ∣ b * D i) : a ∣ b := by
  have h1 : a ∣ Finset.univ.gcd (fun i => b * D i) := Finset.dvd_gcd fun i _ => h i
  rw [Finset.gcd_mul_left] at h1
  have hu : IsUnit (Finset.univ.gcd D) := hD _ fun i => Finset.gcd_dvd (Finset.mem_univ i)
  exact ((hu.dvd_mul_right).1 h1).trans (normalize_dvd_iff.2 dvd_rfl)

theorem Prim.ne_zero [Nonempty ι] {D : ι → k[X]} (hD : Prim D) : D ≠ 0 := by
  intro h
  have := hD 0 fun i => by rw [h]; exact dvd_zero 0
  exact not_isUnit_zero this

theorem Prim.exists_eval_zero_ne {D : ι → k[X]} (hD : Prim D) : ∃ i, (D i).eval 0 ≠ 0 := by
  by_contra hc
  push_neg at hc
  have := hD X fun i => by rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact hc i
  exact not_isUnit_X this

/-- the substitution `T ↦ qT` -/
def sub (q : k) : k[X] →+* k[X] := Polynomial.compRingHom (C q * X)

theorem sub_apply (q : k) (p : k[X]) : sub q p = p.comp (C q * X) := rfl

theorem sub_sub {q q' : k} (p : k[X]) : sub q (sub q' p) = sub (q' * q) p := by
  simp only [sub_apply, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]

theorem sub_one' (p : k[X]) : sub 1 p = p := by simp [sub_apply]

theorem sub_injective {q : k} (hq : q ≠ 0) : Function.Injective (sub q) := by
  intro p p' h
  have := congrArg (sub q⁻¹) h
  rwa [sub_sub, sub_sub, mul_inv_cancel₀ hq, sub_one', sub_one'] at this

theorem eval_zero_sub (q : k) (p : k[X]) : (sub q p).eval 0 = p.eval 0 := by
  simp [sub_apply, eval_comp]

theorem natDegree_sub_le (q : k) (p : k[X]) : (sub q p).natDegree ≤ p.natDegree := by
  rw [sub_apply]
  refine natDegree_comp_le.trans ?_
  have : (C q * X : k[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
  calc p.natDegree * (C q * X).natDegree ≤ p.natDegree * 1 := Nat.mul_le_mul_left _ this
    _ = p.natDegree := mul_one _

theorem coeff_sub (q : k) (p : k[X]) (n : ℕ) : (sub q p).coeff n = q ^ n * p.coeff n := by
  rw [sub_apply, comp_C_mul_X_coeff]; ring

theorem Prim.subst {D : ι → k[X]} (hD : Prim D) {q : k} (hq : q ≠ 0) : Prim (fun i => sub q (D i)) := by
  intro p hp
  have : ∀ i, sub q⁻¹ p ∣ D i := fun i => by
    have := map_dvd (sub q⁻¹) (hp i)
    rwa [sub_sub, mul_inv_cancel₀ hq, sub_one'] at this
  have hu := hD _ this
  have := hu.map (sub q)
  rwa [sub_sub, inv_mul_cancel₀ hq, sub_one'] at this

end Prim

/-! ### divisors of `κ (T − r₁)^α (T − r₂)^β` -/

theorem dvd_two_roots {k : Type*} [Field k] {z : k[X]} {κ r₁ r₂ : k} {α β : ℕ} (hκ : κ ≠ 0)
    (h : z ∣ C κ * (X - C r₁) ^ α * (X - C r₂) ^ β) :
    ∃ κ' : k, κ' ≠ 0 ∧ ∃ a b : ℕ, z = C κ' * (X - C r₁) ^ a * (X - C r₂) ^ b := by
  rw [mul_assoc, (isUnit_C.2 (Ne.isUnit hκ)).dvd_mul_left] at h
  obtain ⟨z₁, z₂, h₁, h₂, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨a, -, ha⟩ := (dvd_prime_pow (prime_X_sub_C r₁) α).1 h₁
  obtain ⟨b, -, hb⟩ := (dvd_prime_pow (prime_X_sub_C r₂) β).1 h₂
  obtain ⟨u₁, hu₁⟩ := ha.symm
  obtain ⟨u₂, hu₂⟩ := hb.symm
  obtain ⟨c₁, hc₁, hcu₁⟩ := Polynomial.isUnit_iff.1 u₁.isUnit
  obtain ⟨c₂, hc₂, hcu₂⟩ := Polynomial.isUnit_iff.1 u₂.isUnit
  refine ⟨c₁ * c₂, mul_ne_zero hc₁.ne_zero hc₂.ne_zero, a, b, ?_⟩
  rw [← hu₁, ← hu₂, ← hcu₁, ← hcu₂, C_mul]
  ring

end Circle.QC
