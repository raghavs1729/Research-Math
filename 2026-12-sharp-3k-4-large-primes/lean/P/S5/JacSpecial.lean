import P.S5.JacEval
import P.S5.FourierDigits
import P.S5.KerNonvanish
import P.S5.CommonNonvanish

/-!
# S5/JacSpecial — injectivity of `Y ↦ d_x f(T^Q, X(T))[Y]` at one coefficient vector

focalroots.md l.41–65 ("Injectivity before evaluation"), first half of B5.5. For a prime `Q`, windows
`[lo a, hi a]` on list `l` whose shortened digits `[lo a, hi a − 1]` are distinct modulo `Q`, and
`f(1,x) = u(x) B(x)` with `u ∤ B`, there is a coefficient vector `ξ₀` such that `Y ↦ J_{X_{ξ₀}}(Y)` is
injective on fields `Y` supported on the shortened windows. Construction: `M` = number of digits,
`S = {ζ^k : k < M}`; `ξ₀` with `u(X(t)) = 0` and `B(X(t)) ≠ 0` for all `t ∈ S` (each condition alone by
prescribing `X(t)` in `ker u` with Fourier corrections `(T − t)·W`, all together on a line); then
`J(Y)(t) = B(X(t)) u(Y(t))` and Fourier injectivity.
-/

open Polynomial Finset

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the shortened-window digit set of list `l` -/
def digitSet (l : Fin 3) (lo hi : Idx m₁ m₂ m₃ → ℤ) : Finset (Idx m₁ m₂ m₃ × ℕ) :=
  (univ.filter fun a => listOf a = l).biUnion fun a =>
    (Ico (lo a).toNat (hi a).toNat).image fun n => (a, n)

theorem mem_digitSet {l : Fin 3} {lo hi : Idx m₁ m₂ m₃ → ℤ} {d : Idx m₁ m₂ m₃ × ℕ} :
    d ∈ digitSet l lo hi ↔ listOf d.1 = l ∧ (lo d.1).toNat ≤ d.2 ∧ d.2 < (hi d.1).toNat := by
  rcases d with ⟨a, n⟩
  simp only [digitSet, mem_biUnion, mem_filter, mem_univ, true_and, mem_image, mem_Ico,
    Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, k, hk, rfl, rfl⟩; exact ⟨hb, hk⟩
  · rintro ⟨ha, hn⟩; exact ⟨a, ha, n, hn, rfl, rfl⟩

theorem digitFamily_add (lo hi : Idx m₁ m₂ m₃ → ℤ) (ξ η : Idx m₁ m₂ m₃ → ℤ → ℂ) (a : Idx m₁ m₂ m₃) :
    digitFamily lo hi (ξ + η) a = digitFamily lo hi ξ a + digitFamily lo hi η a := by
  simp [digitFamily, sum_add_distrib, add_mul]

theorem digitFamily_smul (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (a : Idx m₁ m₂ m₃) : digitFamily lo hi (c • ξ) a = C c * digitFamily lo hi ξ a := by
  simp [digitFamily, mul_sum, mul_assoc]

theorem digitFamily_zero (lo hi : Idx m₁ m₂ m₃ → ℤ) (a : Idx m₁ m₂ m₃) :
    digitFamily lo hi 0 a = 0 := by
  simp [digitFamily]

/-- a polynomial family with coefficients in the windows is a digit family -/
theorem digitFamily_of_poly (lo hi : Idx m₁ m₂ m₃ → ℤ) (p : Idx m₁ m₂ m₃ → ℂ[X])
    (hp : ∀ a, p a ≠ 0 → 0 ≤ lo a ∧ ∀ n : ℕ, (p a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a) :
    digitFamily lo hi (fun a u => (p a).coeff u.toNat) = p := by
  funext a
  by_cases h0 : p a = 0
  · simp [digitFamily, h0]
  obtain ⟨hlo, hw⟩ := hp a h0
  ext n
  simp only [digitFamily, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (n : ℤ)]
  · simp
  · intro u hu hun
    rw [if_neg]
    intro h
    apply hun
    have hu0 : 0 ≤ u := le_trans hlo (Finset.mem_Icc.mp hu).1
    rw [h, Int.toNat_of_nonneg hu0]
  · intro hn
    simp only [Int.toNat_natCast, ite_true]
    by_contra hc
    exact hn (Finset.mem_Icc.mpr (hw n hc))


/-- `Σ_{a∈l} Y_a(s)` as a digit sum, for `Y` supported on the shortened windows -/
theorem sum_eval_eq_digits (l : Fin 3) (lo hi : Idx m₁ m₂ m₃ → ℤ) (Y : Idx m₁ m₂ m₃ → ℂ[X])
    (hYw : ∀ a n, (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) (s : ℂ) :
    ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (Y a).eval s =
      ∑ d ∈ digitSet l lo hi, (Y d.1).coeff d.2 * s ^ d.2 := by
  classical
  rw [digitSet, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2), eval_eq_sum, Polynomial.sum_def]
    refine Finset.sum_subset (fun n hn => ?_) (fun n _ hn => ?_)
    · have := hYw a n (mem_support_iff.mp hn)
      rw [mem_Ico]; omega
    · rw [notMem_support_iff.mp hn, zero_mul]
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxa
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hxb
    exact hab (Prod.mk.inj h).1.symm

variable {Q : ℕ} [hQ : Fact Q.Prime]

/-- the final step: at a coefficient vector with `u(X(ζ^k)) = 0`, `B(X(ζ^k)) ≠ 0` for `k < M`,
`J(Y) = 0` forces `Y = 0` -/
theorem final_step (l : Fin 3) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (hres : Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q)) (digitSet l lo hi))
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hB : atOne f = uPoly l * B) (Xf : Idx m₁ m₂ m₃ → ℂ[X])
    (hW : ∀ k < (digitSet l lo hi).card,
      ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (Xf a).eval (zeta Q ^ k) = 0)
    (hP : ∀ k < (digitSet l lo hi).card, MvPolynomial.eval (evalFamily Xf (zeta Q ^ k)) B ≠ 0)
    (Y : Idx m₁ m₂ m₃ → ℂ[X]) (hYl : ∀ a, listOf a ≠ l → Y a = 0)
    (hYw : ∀ a n, (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1)
    (hJ : jacPoly Q f l Xf Y = 0) : ∀ a, Y a = 0 := by
  have hζQ : ∀ k : ℕ, (zeta Q ^ k) ^ Q = 1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, (zeta_isPrimitiveRoot Q).pow_eq_one, one_pow]
  have hzero : ∀ d ∈ digitSet l lo hi, (Y d.1).coeff d.2 = 0 := by
    refine fourier_inj (digitSet l lo hi) Prod.snd hres _ (fun k hk => ?_)
    have h1 := eval_jacPoly Q f l B hB Xf Y (zeta Q ^ k) (hζQ k) (hW k hk)
    rw [hJ, eval_zero] at h1
    have h2 := (mul_eq_zero.mp h1.symm).resolve_left (hP k hk)
    rw [sum_eval_eq_digits l lo hi Y hYw] at h2
    rw [← h2]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← pow_mul]
  intro a
  ext n
  rw [coeff_zero]
  by_contra hne
  by_cases ha : listOf a = l
  · have hw := hYw a n hne
    have hmem : (a, n) ∈ digitSet l lo hi := by
      rw [mem_digitSet]; refine ⟨ha, ?_, ?_⟩
      · rw [Int.toNat_le]; exact hw.1
      · rw [Int.lt_toNat]; show (n : ℤ) < hi a; omega
    exact hne (hzero _ hmem)
  · exact hne (by rw [hYl a ha, coeff_zero])

end Circle.S5
