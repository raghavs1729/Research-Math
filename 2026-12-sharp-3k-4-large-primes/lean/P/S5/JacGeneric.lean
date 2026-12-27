import P.S5.JacInj
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# S5/JacGeneric — from one injective coefficient vector to generic injectivity

focalroots.md l.43–45: "This can be tested at one specialization of `X` because the entries in the
coefficient matrix are polynomial in its coefficients." The coefficient matrix `A(ξ)` of
`Y ↦ J_{X_ξ}(Y)` (columns: digits, rows: powers of `T`) has entries polynomial in `ξ`; with
`A₀ = A(ξ₀)` injective, `p(ξ) = det(A₀ᴴ A(ξ))` is a polynomial with `p(ξ₀) = det(A₀ᴴ A₀) ≠ 0`, and
`p(ξ) ≠ 0` forces `A(ξ)` injective.
-/

open Polynomial Finset Matrix
open scoped ComplexOrder

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the generic digit family over the coefficient ring `ℂ[ξ]` -/
def gX (lo hi : Idx m₁ m₂ m₃ → ℤ) (a : Idx m₁ m₂ m₃) :
    (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ)[X] :=
  ∑ u ∈ Icc (lo a) (hi a), C (MvPolynomial.X (a, u)) * X ^ u.toNat

/-- the generic `g(T^Q, X(T))` -/
def gRoot (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ)[X] :=
  MvPolynomial.aeval (fun o => Option.elim o (X ^ Q) (gX lo hi)) g

/-- specialization of the coefficients at `ξ` -/
def spec (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ) :
    (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ)[X] →ₐ[ℂ] ℂ[X] :=
  Polynomial.mapAlgHom (MvPolynomial.aeval ξ)

theorem spec_apply (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ) (p : (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ)[X]) :
    spec ξ p = p.map (MvPolynomial.eval ξ) := by
  simp only [spec, Polynomial.coe_mapAlgHom]
  rfl

theorem spec_gX (lo hi : Idx m₁ m₂ m₃ → ℤ) (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ) (a : Idx m₁ m₂ m₃) :
    spec ξ (gX lo hi a) = digitFamily lo hi (fun a u => ξ (a, u)) a := by
  simp [gX, digitFamily, spec_apply]

theorem spec_gRoot (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ) (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ)
    (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    spec ξ (gRoot Q lo hi g) = rootPoly Q g (digitFamily lo hi (fun a u => ξ (a, u))) := by
  rw [gRoot, MvPolynomial.comp_aeval_apply, rootPoly]
  congr 2
  funext o
  cases o with
  | none => simp [spec_apply]
  | some a => exact spec_gX lo hi ξ a

/-- `J_X(Y)` expanded over the digits -/
theorem jac_expand (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (Xf Y : Idx m₁ m₂ m₃ → ℂ[X])
    (hYw : ∀ a n, (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) :
    jacPoly Q f l Xf Y = ∑ d ∈ digitSet l lo hi,
      C ((Y d.1).coeff d.2) * (X ^ d.2 * rootPoly Q (MvPolynomial.pderiv (some d.1) f) Xf) := by
  classical
  rw [jacPoly, digitSet, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
    conv_lhs => rw [(Y a).as_sum_support_C_mul_X_pow]
    rw [Finset.mul_sum]
    refine Finset.sum_subset (fun n hn => ?_) (fun n _ hn => ?_) |>.trans
      (Finset.sum_congr rfl (fun n _ => by ring))
    · have := hYw a n (mem_support_iff.mp hn)
      rw [mem_Ico]; omega
    · rw [notMem_support_iff.mp hn, C_0, zero_mul, mul_zero]
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxa
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hxb
    exact hab (Prod.mk.inj h).1.symm


/-- the generic entries `T^{d₂} ∂_{d₁} f(T^Q, X(T))` -/
def gE (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (d : Idx m₁ m₂ m₃ × ℕ) : (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ)[X] :=
  X ^ d.2 * gRoot Q lo hi (MvPolynomial.pderiv (some d.1) f)

/-- coefficients of `J_{X_ξ}(Y)` through the generic entries -/
theorem jac_coeff (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ) (Y : Idx m₁ m₂ m₃ → ℂ[X])
    (hYw : ∀ a n, (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) (n : ℕ) :
    (jacPoly Q f l (digitFamily lo hi (fun a u => ξ (a, u))) Y).coeff n =
      ∑ d ∈ digitSet l lo hi, MvPolynomial.eval ξ ((gE Q f lo hi d).coeff n) * (Y d.1).coeff d.2 := by
  rw [jac_expand Q f l lo hi _ Y hYw, finsetSum_coeff]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [coeff_C_mul, mul_comm]
  congr 1
  have : X ^ d.2 * rootPoly Q (MvPolynomial.pderiv (some d.1) f)
      (digitFamily lo hi (fun a u => ξ (a, u))) = spec ξ (gE Q f lo hi d) := by
    rw [gE, map_mul, map_pow, spec_gRoot]
    simp [spec_apply]
  rw [this, spec_apply, coeff_map]

variable {Q : ℕ} [hQ : Fact Q.Prime]

/-- **B5.5, first half, generic form (focalroots.md l.41–65):** for generic coefficients `ξ` the map
`Y ↦ d_x f(T^Q, X_ξ(T))[Y]` is injective on fields of list `l` supported on the shortened windows. -/
theorem jac_injective_generic (l : Fin 3) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (hwin : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a)
    (hres : Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q)) (digitSet l lo hi))
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : OnlyList l f) (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hB : atOne f = uPoly l * B) (huB : ¬ uPoly l ∣ B) :
    Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
      ∀ Y : Idx m₁ m₂ m₃ → ℂ[X], (∀ a, listOf a ≠ l → Y a = 0) →
        (∀ a (n : ℕ), (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) →
        jacPoly Q f l (digitFamily lo hi (fun a u => ξ (a, u))) Y = 0 → ∀ a, Y a = 0 := by
  classical
  obtain ⟨ξ₀', hξ₀'⟩ := jac_injective_special (Q := Q) l lo hi hwin hres f hf B hB huB
  set ξ₀ : Idx m₁ m₂ m₃ × ℤ → ℂ := fun p => ξ₀' p.1 p.2
  set Dg := digitSet l lo hi with hDg
  set K := Dg.sup (fun d => (gE Q f lo hi d).natDegree) + 1
  have hK : ∀ d ∈ Dg, ∀ n, K ≤ n → (gE Q f lo hi d).coeff n = 0 := by
    intro d hd n hn
    apply coeff_eq_zero_of_natDegree_lt
    have := Finset.le_sup (f := fun d => (gE Q f lo hi d).natDegree) hd
    omega
  let gA : Matrix (Fin K) Dg (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ) :=
    Matrix.of fun n d => (gE Q f lo hi d.1).coeff n
  let A : (Idx m₁ m₂ m₃ × ℤ → ℂ) → Matrix (Fin K) Dg ℂ := fun ξ => gA.map (MvPolynomial.eval ξ)
  -- the coefficient vector of a field `Y`
  let yv : (Idx m₁ m₂ m₃ → ℂ[X]) → Dg → ℂ := fun Y d => (Y d.1.1).coeff d.1.2
  have hAy : ∀ ξ Y, (∀ a (n : ℕ), (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) →
      jacPoly Q f l (digitFamily lo hi (fun a u => ξ (a, u))) Y = 0 → A ξ *ᵥ yv Y = 0 := by
    intro ξ Y hYw hJ
    ext n
    have := congrArg (fun p => p.coeff n) hJ
    simp only [jac_coeff Q f l lo hi ξ Y hYw, coeff_zero] at this
    rw [Pi.zero_apply, ← this, ← Finset.sum_coe_sort Dg]
    simp only [Matrix.mulVec, dotProduct, A, gA, Matrix.map_apply, Matrix.of_apply, yv,
      Pi.zero_apply]
  have hYzero : ∀ Y : Idx m₁ m₂ m₃ → ℂ[X], (∀ a, listOf a ≠ l → Y a = 0) →
      (∀ a (n : ℕ), (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) → yv Y = 0 → ∀ a, Y a = 0 := by
    intro Y hYl hYw hy a
    ext n
    rw [coeff_zero]
    by_contra hne
    by_cases ha : listOf a = l
    · have hw := hYw a n hne
      have hmem : (a, n) ∈ Dg := by
        rw [hDg, mem_digitSet]; refine ⟨ha, ?_, ?_⟩
        · rw [Int.toNat_le]; exact hw.1
        · rw [Int.lt_toNat]; show (n : ℤ) < hi a; omega
      exact hne (congrFun hy ⟨(a, n), hmem⟩)
    · exact hne (by rw [hYl a ha, coeff_zero])
  -- `A ξ₀` is injective
  have hA₀ : ∀ y : Dg → ℂ, A ξ₀ *ᵥ y = 0 → y = 0 := by
    intro y hy
    let Y : Idx m₁ m₂ m₃ → ℂ[X] := fun a =>
      ∑ d ∈ Dg.attach, if d.1.1 = a then C (y d) * X ^ d.1.2 else 0
    have hYc : ∀ a n, (Y a).coeff n = if h : (a, n) ∈ Dg then y ⟨(a, n), h⟩ else 0 := by
      intro a n
      simp only [Y, finsetSum_coeff, apply_ite (fun p : ℂ[X] => p.coeff n), coeff_C_mul_X_pow,
        coeff_zero]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨(a, n), h⟩]
        · simp
        · intro d _ hd
          split_ifs with h1 h2
          · exact absurd (Subtype.ext (Prod.ext h1 h2.symm)) hd
          · rfl
          · rfl
        · simp
      · refine Finset.sum_eq_zero (fun d _ => ?_)
        split_ifs with h1 h2
        · exact absurd (by rw [← h1, h2]; exact d.2) h
        · rfl
        · rfl
    have hYl : ∀ a, listOf a ≠ l → Y a = 0 := by
      intro a ha
      ext n
      rw [hYc, coeff_zero, dif_neg]
      intro h; exact ha (mem_digitSet.mp h).1
    have hYw : ∀ a (n : ℕ), (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1 := by
      intro a n hn
      rw [hYc] at hn
      split_ifs at hn with h
      · obtain ⟨hal, h1, h2⟩ := mem_digitSet.mp h
        have h0 := (hwin a hal).1
        refine ⟨?_, ?_⟩
        · have := Int.toNat_of_nonneg h0; simp only at h1; omega
        · have := Int.lt_toNat.mp h2; simp only at this; omega
      · exact absurd rfl hn
    have hyv : yv Y = y := by
      funext d
      simp only [yv, hYc, dif_pos d.2]
    have hJ : jacPoly Q f l (digitFamily lo hi (fun a u => ξ₀ (a, u))) Y = 0 := by
      ext n
      rw [jac_coeff Q f l lo hi ξ₀ Y hYw, coeff_zero]
      by_cases hn : n < K
      · have := congrFun hy ⟨n, hn⟩
        simp only [Matrix.mulVec, dotProduct, A, gA, Matrix.map_apply, Matrix.of_apply,
          Pi.zero_apply] at this
        rw [← this, ← Finset.sum_coe_sort Dg]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [← hyv]
      · refine Finset.sum_eq_zero (fun d hd => ?_)
        rw [hK d hd n (by omega), map_zero, zero_mul]
    have := hξ₀' Y hYl hYw hJ
    rw [← hyv]
    funext d
    simp [yv, this]
  -- the polynomial `det(A₀ᴴ A(ξ))`
  let A₀h : Matrix Dg (Fin K) ℂ := (A ξ₀)ᴴ
  let PM : Matrix Dg Dg (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ) :=
    Matrix.of fun i j => ∑ k : Fin K, MvPolynomial.C (A₀h i k) * gA k j
  have hPM : ∀ ξ, PM.map (MvPolynomial.eval ξ) = A₀h * A ξ := by
    intro ξ
    ext i j
    simp [PM, Matrix.mul_apply, A]
  refine ⟨PM.det, ?_, ?_⟩
  · have heval : ∀ ξ, MvPolynomial.eval ξ PM.det = (A₀h * A ξ).det := by
      intro ξ
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hPM]
    intro h0
    have h1 := heval ξ₀
    rw [h0, map_zero] at h1
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr h1.symm
    apply hv0
    apply hA₀
    have : star v ⬝ᵥ (A₀h *ᵥ (A ξ₀ *ᵥ v)) = 0 := by
      rw [Matrix.mulVec_mulVec, hv, dotProduct_zero]
    rw [Matrix.dotProduct_mulVec, show A₀h = (A ξ₀)ᴴ from rfl, ← Matrix.star_mulVec] at this
    exact dotProduct_star_self_eq_zero.mp this
  · intro ξ hξ Y hYl hYw hJ
    have heval : MvPolynomial.eval ξ PM.det = (A₀h * A ξ).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hPM]
    rw [heval] at hξ
    have hy := hAy ξ Y hYw hJ
    have : (A₀h * A ξ) *ᵥ yv Y = 0 := by rw [← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]
    have hy0 := Matrix.eq_zero_of_mulVec_eq_zero hξ this
    exact hYzero Y hYl hYw hy0

end Circle.S5
