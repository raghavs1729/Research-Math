import P.QA.SU
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Complex.Module

/-!
# QA/SL — `lem:w3-simple`, ideals (w3-mono.tex l.48–70)

* `sl_ideal`: a complex subspace `I` of traceless matrices, nonzero and stable under `m ↦ T m − m T` for all
  traceless `T`, contains every traceless matrix.
* `su_ideal`: a real subspace `𝔞 ⊆ su(n)`, nonzero and stable under brackets with `su(n)`, is `su(n)`.

The source diagonalizes an element of `𝔞` by `SU(n)` (using the exponential); here the proof is algebraic:
`[E_pq, [E_pq, A]] = −2 A_qp E_pq` extracts an `E_pq` from an element with a nonzero off-diagonal entry, the
diagonal case uses `[E_ij, A] = (A_jj − A_ii) E_ij`, and `su(n)` is reduced to `sl(n)` through the complex
span `𝔞 + i𝔞`, whose intersection with `su(n)` is `𝔞`.
-/

open Matrix

namespace QA

variable {n : ℕ}

/-- the matrix unit `E_pq` -/
abbrev Eu (p q : Fin n) : Matrix (Fin n) (Fin n) ℂ := single p q 1

theorem trace_Eu {p q : Fin n} (h : p ≠ q) : (Eu p q).trace = 0 := trace_single_eq_of_ne _ _ _ h

theorem Eu_mul_Eu (p q r : Fin n) : Eu p q * Eu q r = Eu p r := by
  simp [Eu, single_mul_single_same]

theorem Eu_mul_Eu_ne {p q r s : Fin n} (h : q ≠ r) : Eu p q * Eu r s = 0 :=
  single_mul_single_of_ne _ _ _ _ h _

section ideal

variable {I : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
  (hI : ∀ T : Matrix (Fin n) (Fin n) ℂ, T.trace = 0 → ∀ m ∈ I, T * m - m * T ∈ I)
include hI

theorem Eu_swap {p q : Fin n} (h : p ≠ q) (hm : Eu p q ∈ I) : Eu q p ∈ I := by
  have h1 := hI _ (trace_Eu h.symm) _ hm
  rw [Eu_mul_Eu, Eu_mul_Eu] at h1
  have h2 := hI _ (trace_Eu h.symm) _ h1
  have e : Eu q p * (Eu q q - Eu p p) - (Eu q q - Eu p p) * Eu q p = (-2 : ℂ) • Eu q p := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Eu_mul_Eu, Eu_mul_Eu, Eu_mul_Eu_ne h, Eu_mul_Eu_ne h]
    rw [show (-2 : ℂ) • Eu q p = -(Eu q p) - Eu q p by rw [neg_smul, two_smul]; abel]
    abel
  rw [e] at h2
  have := I.smul_mem (-1 / 2 : ℂ) h2
  rwa [smul_smul, show (-1 / 2 : ℂ) * -2 = 1 by norm_num, one_smul] at this

theorem Eu_row {p q r : Fin n} (hm : Eu p q ∈ I) (hr : r ≠ q) : Eu r q ∈ I := by
  by_cases hrp : r = p
  · rwa [hrp]
  have h1 := hI _ (trace_Eu hrp) _ hm
  rwa [Eu_mul_Eu, Eu_mul_Eu_ne (Ne.symm hr), sub_zero] at h1

theorem Eu_col {p q s : Fin n} (hm : Eu p q ∈ I) (hs : s ≠ p) : Eu p s ∈ I := by
  by_cases hsq : s = q
  · rwa [hsq]
  have h1 := hI _ (trace_Eu (Ne.symm hsq)) _ hm
  rw [Eu_mul_Eu_ne hs, Eu_mul_Eu, zero_sub] at h1
  simpa using I.neg_mem h1

theorem Eu_all {p q : Fin n} (hpq : p ≠ q) (hm : Eu p q ∈ I) {a b : Fin n} (hab : a ≠ b) :
    Eu a b ∈ I := by
  by_cases haq : a = q
  · subst haq
    by_cases hbp : b = p
    · subst hbp; exact Eu_swap hI hpq hm
    · exact Eu_row hI (Eu_col hI hm hbp) hab
  · exact Eu_col hI (Eu_row hI hm haq) (Ne.symm hab)

theorem mem_of_Eu (hE : ∀ a b : Fin n, a ≠ b → Eu a b ∈ I) (o : Fin n) {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.trace = 0) : T ∈ I := by
  classical
  have hdiag : ∀ a, Eu a a - Eu o o ∈ I := fun a => by
    by_cases hao : a = o
    · rw [hao, sub_self]; exact I.zero_mem
    · have := hI _ (trace_Eu hao) _ (hE o a (Ne.symm hao))
      rwa [Eu_mul_Eu, Eu_mul_Eu] at this
  set g : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ := fun i j =>
    if i = j then T i i • (Eu i i - Eu o o) else T i j • Eu i j
  have hg : ∀ i j, g i j ∈ I := fun i j => by
    simp only [g]; split_ifs with h
    · exact I.smul_mem _ (hdiag i)
    · exact I.smul_mem _ (hE i j h)
  have hsum : T = ∑ i, ∑ j, g i j + T.trace • Eu o o := by
    have htr : T.trace = ∑ i, T i i := rfl
    rw [htr, Finset.sum_smul, ← Finset.sum_add_distrib]
    conv_lhs => rw [matrix_eq_sum_single T]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [g, Eu, smul_single, smul_sub]
    · intro j _ hji
      simp [g, Ne.symm hji, Eu, smul_single]
    · simp
  rw [hsum, hT, zero_smul, add_zero]
  exact I.sum_mem fun i _ => I.sum_mem fun j _ => hg i j

theorem exists_Eu {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ I) (hA0 : A ≠ 0) (htr : A.trace = 0) :
    ∃ p q : Fin n, p ≠ q ∧ Eu p q ∈ I := by
  classical
  by_cases hoff : ∃ p q : Fin n, q ≠ p ∧ A q p ≠ 0
  · obtain ⟨p, q, hqp, hA'⟩ := hoff
    have h1 := hI _ (trace_Eu (Ne.symm hqp)) _ hA
    have h2 := hI _ (trace_Eu (Ne.symm hqp)) _ h1
    have hEE : Eu p q * Eu p q = 0 := Eu_mul_Eu_ne hqp
    have e : Eu p q * (Eu p q * A - A * Eu p q) - (Eu p q * A - A * Eu p q) * Eu p q =
        -(Eu p q * A * Eu p q) - Eu p q * A * Eu p q + (Eu p q * Eu p q) * A +
          A * (Eu p q * Eu p q) := by noncomm_ring
    rw [e, hEE, Matrix.zero_mul, Matrix.mul_zero, add_zero, add_zero, Eu, single_mul_mul_single,
      one_mul, mul_one] at h2
    have e2 : -single p q (A q p) - single p q (A q p) = (-(2 * A q p)) • Eu p q := by
      ext a b
      simp only [Eu, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, single_apply]
      split_ifs <;> simp <;> ring
    rw [e2] at h2
    have h3 := I.smul_mem (-(2 * A q p))⁻¹ h2
    have hc : -(2 * A q p) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hA')
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
    exact ⟨p, q, Ne.symm hqp, h3⟩
  · push_neg at hoff
    -- `A` is diagonal with two different diagonal entries
    have hne : Nonempty (Fin n) := by
      by_contra h
      exact hA0 (Matrix.ext fun i => (h ⟨i⟩).elim)
    obtain ⟨o⟩ := hne
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, A i i ≠ A j j := by
      by_contra h
      push_neg at h
      apply hA0
      have hA1 : A = A o o • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp [h a o]
        · simp [hab, hoff b a hab]
      have : A o o = 0 := by
        rw [hA1, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at htr
        have hn : (n : ℂ) ≠ 0 := by
          have : 0 < n := Fin.pos o
          exact_mod_cast this.ne'
        exact (mul_eq_zero.mp htr).resolve_right hn
      rw [hA1, this, zero_smul]
    have hij' : i ≠ j := fun h => hij (h ▸ rfl)
    have h1 := hI _ (trace_Eu hij') _ hA
    have hAd : A = diagonal fun k => A k k := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · rw [diagonal_apply_ne _ hab, hoff b a hab]
    have e : Eu i j * A - A * Eu i j = (A j j - A i i) • Eu i j := by
      conv_lhs => rw [hAd]
      ext a b
      simp only [Eu, Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, single_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; simp
      · simp
    rw [e] at h1
    have hd : A j j - A i i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    refine ⟨i, j, hij', ?_⟩
    have := I.smul_mem (A j j - A i i)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hd, one_smul] at this

/-- **`sl(n, ℂ)` is simple** -/
theorem sl_ideal {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ I) (hA0 : A ≠ 0) (htr : A.trace = 0)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.trace = 0) : T ∈ I := by
  obtain ⟨p, q, hpq, hm⟩ := exists_Eu hI hA hA0 htr
  exact mem_of_Eu hI (fun a b hab => Eu_all hI hpq hm hab) p hT

end ideal

theorem real_smul_eq (r : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) : r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

/-- **`su(n)` is simple** -/
theorem su_ideal (𝔞 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) (hsub : ∀ A ∈ 𝔞, A ∈ suSet n)
    (hbr : ∀ X ∈ suSet n, ∀ A ∈ 𝔞, X * A - A * X ∈ 𝔞) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ 𝔞)
    (hA0 : A ≠ 0) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ suSet n) : X ∈ 𝔞 := by
  set I := Submodule.span ℂ (𝔞 : Set (Matrix (Fin n) (Fin n) ℂ))
  have hin : ∀ x ∈ 𝔞, x ∈ I := fun x hx => Submodule.subset_span hx
  -- elements of `I` are `x + i y` with `x, y ∈ 𝔞`
  have rep : ∀ m ∈ I, ∃ x ∈ 𝔞, ∃ y ∈ 𝔞, m = x + Complex.I • y := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m h => exact ⟨m, h, 0, 𝔞.zero_mem, by simp⟩
    | zero => exact ⟨0, 𝔞.zero_mem, 0, 𝔞.zero_mem, by simp⟩
    | add m m' _ _ ih ih' =>
      obtain ⟨x, hx, y, hy, rfl⟩ := ih
      obtain ⟨x', hx', y', hy', rfl⟩ := ih'
      exact ⟨x + x', 𝔞.add_mem hx hx', y + y', 𝔞.add_mem hy hy', by rw [smul_add]; abel⟩
    | smul c m _ ih =>
      obtain ⟨x, hx, y, hy, rfl⟩ := ih
      refine ⟨c.re • x - c.im • y, 𝔞.sub_mem (𝔞.smul_mem _ hx) (𝔞.smul_mem _ hy),
        c.im • x + c.re • y, 𝔞.add_mem (𝔞.smul_mem _ hx) (𝔞.smul_mem _ hy), ?_⟩
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      conv_lhs => rw [← Complex.re_add_im c]
      ring_nf
      simp only [Complex.I_sq]
      ring
  -- `I` is an ideal of `sl(n)`
  have hI : ∀ T : Matrix (Fin n) (Fin n) ℂ, T.trace = 0 → ∀ m ∈ I, T * m - m * T ∈ I := by
    intro T hT m hm
    set X₁ : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) • (T - Tᴴ)
    set Y₁ : Matrix (Fin n) (Fin n) ℂ := (-Complex.I / 2) • (T + Tᴴ)
    have htrH : Tᴴ.trace = 0 := by rw [trace_conjTranspose, hT, star_zero]
    have hX₁ : X₁ ∈ suSet n := by
      refine ⟨?_, ?_⟩
      · simp only [X₁, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
        rw [show star (1 / 2 : ℂ) = 1 / 2 by simp, ← smul_neg, neg_sub]
      · simp [X₁, trace_smul, trace_sub, hT, htrH]
    have hY₁ : Y₁ ∈ suSet n := by
      refine ⟨?_, ?_⟩
      · simp only [Y₁, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
        rw [show star (-Complex.I / 2) = -(-Complex.I / 2) by simp [Complex.conj_I, neg_div], neg_smul,
          add_comm]
      · simp [Y₁, trace_smul, trace_add, hT, htrH]
    have hT' : T = X₁ + Complex.I • Y₁ := by
      simp only [X₁, Y₁, smul_smul]
      rw [show Complex.I * (-Complex.I / 2) = 1 / 2 by
        rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]]
      rw [← smul_add, sub_add_add_cancel, ← two_smul ℂ T, smul_smul]; norm_num
    clear_value X₁ Y₁
    induction hm using Submodule.span_induction with
    | mem m h =>
      rw [hT', Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
      have e : X₁ * m + Complex.I • (Y₁ * m) - (m * X₁ + Complex.I • (m * Y₁)) =
          (X₁ * m - m * X₁) + Complex.I • (Y₁ * m - m * Y₁) := by rw [smul_sub]; abel
      rw [e]
      exact I.add_mem (hin _ (hbr _ hX₁ _ h)) (I.smul_mem _ (hin _ (hbr _ hY₁ _ h)))
    | zero => simp
    | add m m' _ _ ih ih' =>
      rw [Matrix.mul_add, Matrix.add_mul]
      have e : T * m + T * m' - (m * T + m' * T) = (T * m - m * T) + (T * m' - m' * T) := by abel
      rw [e]; exact I.add_mem ih ih'
    | smul c m _ ih =>
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]; exact I.smul_mem _ ih
  have htrA : A.trace = 0 := (hsub A hA).2
  have hXI : X ∈ I := sl_ideal hI (hin A hA) hA0 htrA hX.2
  obtain ⟨x, hx, y, hy, hxy⟩ := rep X hXI
  have hy0 : Complex.I • y = 0 := by
    have h1 : (Complex.I • y)ᴴ = Complex.I • y := by
      rw [conjTranspose_smul, (hsub y hy).1, Complex.star_def, Complex.conj_I, smul_neg, neg_smul,
        neg_neg]
    have h2 : (Complex.I • y)ᴴ = -(Complex.I • y) := by
      have : Complex.I • y = X - x := by rw [hxy]; abel
      rw [this, conjTranspose_sub, hX.1, (hsub x hx).1]; abel
    have h3 : Complex.I • y + Complex.I • y = 0 := by
      nth_rewrite 1 [← h1]; rw [h2]; abel
    rw [← two_smul ℂ] at h3
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  rw [hxy, hy0, add_zero]; exact hx

/-- `su(n)` as a real subspace -/
def suSub (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := suSet n
  add_mem' {X Y} hX hY := ⟨by rw [conjTranspose_add, hX.1, hY.1, neg_add], by rw [trace_add, hX.2, hY.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' r X hX := ⟨by rw [real_smul_eq, conjTranspose_smul, hX.1, Complex.star_def, Complex.conj_ofReal,
    smul_neg], by rw [real_smul_eq, trace_smul, hX.2, smul_zero]⟩

theorem bracket_mem_su {Y Z : Matrix (Fin n) (Fin n) ℂ} (hY : Y ∈ suSet n) (hZ : Z ∈ suSet n) :
    Y * Z - Z * Y ∈ suSet n :=
  ⟨by rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hY.1, hZ.1]; noncomm_ring,
    by rw [trace_sub, trace_mul_comm, sub_self]⟩

/-- **`[su(n), su(n)] = su(n)`** for `n ≥ 2` -/
theorem su_perfect (hn : 2 ≤ n) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ suSet n) :
    X ∈ Submodule.span ℝ {M | ∃ Y ∈ suSet n, ∃ Z ∈ suSet n, M = Y * Z - Z * Y} := by
  set 𝔞 := Submodule.span ℝ {M | ∃ Y ∈ suSet n, ∃ Z ∈ suSet n, M = Y * Z - Z * Y}
  have hgen : ∀ Y ∈ suSet n, ∀ Z ∈ suSet n, Y * Z - Z * Y ∈ 𝔞 :=
    fun Y hY Z hZ => Submodule.subset_span ⟨Y, hY, Z, hZ, rfl⟩
  have hsub : ∀ A ∈ 𝔞, A ∈ suSet n := by
    intro A hA
    have : 𝔞 ≤ suSub n := Submodule.span_le.mpr (by
      rintro M ⟨Y, hY, Z, hZ, rfl⟩; exact bracket_mem_su hY hZ)
    exact this hA
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set X₀ := Eu i0 i1 - Eu i1 i0
  set Y₀ := Complex.I • (Eu i0 i1 + Eu i1 i0)
  have hX₀ : X₀ ∈ suSet n := ⟨by
      ext a b
      simp only [X₀, Eu, conjTranspose_apply, Matrix.sub_apply, Matrix.neg_apply, single_apply, star_sub]
      by_cases h1 : i0 = a <;> by_cases h2 : i1 = b <;> by_cases h3 : i1 = a <;> by_cases h4 : i0 = b <;>
        simp_all,
    by simp [X₀, trace_sub, trace_single_eq_of_ne _ _ _ h01, trace_single_eq_of_ne _ _ _ (Ne.symm h01)]⟩
  have hY₀ : Y₀ ∈ suSet n := ⟨by
      ext a b
      simp only [Y₀, Eu, conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
        single_apply, smul_eq_mul, star_mul', star_add]
      by_cases h1 : i0 = a <;> by_cases h2 : i1 = b <;> by_cases h3 : i1 = a <;> by_cases h4 : i0 = b <;>
        simp_all,
    by simp [Y₀, trace_smul, trace_add, trace_single_eq_of_ne _ _ _ h01,
      trace_single_eq_of_ne _ _ _ (Ne.symm h01)]⟩
  have hne : X₀ * Y₀ - Y₀ * X₀ ≠ 0 := by
    intro h
    have := congrFun (congrFun h i0) i0
    simp only [X₀, Y₀, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Eu, single_mul_single_same, single_mul_single_of_ne _ _ _ _ h01,
      single_mul_single_of_ne _ _ _ _ (Ne.symm h01)] at this
    simp [single_apply, h01, Ne.symm h01] at this
  exact su_ideal 𝔞 hsub (fun Y hY A hA => hgen Y hY A (hsub A hA)) (hgen X₀ hX₀ Y₀ hY₀) hne hX

end QA
