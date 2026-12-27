import P.S5.MarkedLin

/-!
# S5/MarkedGen — generic points: polynomial functions of the coefficients

`IsPolyFn φ`: `φ` is the evaluation of a polynomial in the coordinates. Closed under sums, products,
composition of a polynomial with a linear map (`isPolyFn_eval_linear`). `exists_common`: finitely many
polynomial functions, each nonzero somewhere, are simultaneously nonzero somewhere (graphroots.md
l.82, 126: "take a generic initial tuple / a generic point").
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.S5c

open Circle

/-- `φ` is a polynomial function of the coordinates -/
def IsPolyFn {D : Type*} (φ : (D → ℂ) → ℂ) : Prop :=
  ∃ P : MvPolynomial D ℂ, ∀ c, φ c = MvPolynomial.eval c P

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem isPolyFn_const (r : ℂ) : IsPolyFn (D := D) fun _ => r :=
  ⟨MvPolynomial.C r, fun c => by simp⟩

theorem IsPolyFn.add {φ ψ : (D → ℂ) → ℂ} (hφ : IsPolyFn φ) (hψ : IsPolyFn ψ) :
    IsPolyFn fun c => φ c + ψ c := by
  obtain ⟨P, hP⟩ := hφ; obtain ⟨R, hR⟩ := hψ
  exact ⟨P + R, fun c => by simp [hP, hR]⟩

theorem IsPolyFn.mul {φ ψ : (D → ℂ) → ℂ} (hφ : IsPolyFn φ) (hψ : IsPolyFn ψ) :
    IsPolyFn fun c => φ c * ψ c := by
  obtain ⟨P, hP⟩ := hφ; obtain ⟨R, hR⟩ := hψ
  exact ⟨P * R, fun c => by simp [hP, hR]⟩

theorem isPolyFn_sum {ι : Type*} (s : Finset ι) (φ : ι → (D → ℂ) → ℂ)
    (h : ∀ i ∈ s, IsPolyFn (φ i)) : IsPolyFn fun c => ∑ i ∈ s, φ i c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyFn_const (D := D) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isPolyFn_linear (ℓ : (D → ℂ) →ₗ[ℂ] ℂ) : IsPolyFn fun c => ℓ c := by
  refine ⟨∑ d, MvPolynomial.C (ℓ (Pi.single d 1)) * MvPolynomial.X d, fun c => ?_⟩
  show ℓ c = _
  rw [LinearMap.pi_apply_eq_sum_univ ℓ c]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, smul_eq_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_comm]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- a polynomial composed with a linear map -/
theorem isPolyFn_eval_linear {σ : Type*} (P : MvPolynomial σ ℂ) (ℓ : (D → ℂ) →ₗ[ℂ] (σ → ℂ)) :
    IsPolyFn fun c => MvPolynomial.eval (ℓ c) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using isPolyFn_const (D := D) r
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (isPolyFn_linear ((LinearMap.proj i).comp ℓ))

/-- **a common generic point** -/
theorem exists_common {ι : Type*} [Fintype ι] (φ : ι → (D → ℂ) → ℂ) (hp : ∀ k, IsPolyFn (φ k))
    (hw : ∀ k, ∃ c, φ k c ≠ 0) : ∃ c, ∀ k, φ k c ≠ 0 := by
  classical
  choose P hP using hp
  have hP0 : ∀ k, P k ≠ 0 := by
    intro k h
    obtain ⟨c, hc⟩ := hw k
    exact hc (by rw [hP k c, h, map_zero])
  have hprod : ∏ k, P k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hP0 k
  obtain ⟨c, hc⟩ : ∃ c, MvPolynomial.eval c (∏ k, P k) ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hprod (MvPolynomial.funext fun c => by simpa using hne c)
  refine ⟨c, fun k => ?_⟩
  rw [hP k c]
  rw [map_prod] at hc
  exact (Finset.prod_ne_zero_iff.mp hc) k (Finset.mem_univ _)

end Circle.S5c
