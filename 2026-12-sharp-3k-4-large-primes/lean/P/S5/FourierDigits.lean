import P.S5.FourierMinor

/-!
# S5/FourierDigits — evaluation of digit sums at the first `M` powers of `ζ`

For a finite digit set `Dg` with exponents `e i` pairwise distinct modulo the prime `Q`, the map
`c ↦ (Σ_{i∈Dg} c_i ζ^{k e_i})_{k < |Dg|}` is bijective (B5.3, kernelvariation.md l.93–110). This is
the form used in focalroots.md l.41–65 ("by the prime Fourier minors").
-/

open Matrix Finset

noncomputable section

namespace Circle.S5

variable {Q : ℕ} [hQ : Fact Q.Prime]

theorem zeta_pow_mod (m : ℕ) : zeta Q ^ m = zeta Q ^ (m % Q) := by
  conv_lhs => rw [← Nat.mod_add_div m Q, pow_add, pow_mul, (zeta_isPrimitiveRoot Q).pow_eq_one,
    one_pow, mul_one]

theorem card_le_of_injOn {ι : Type*} (Dg : Finset ι) (e : ι → ℕ)
    (he : Set.InjOn (fun i => (e i : ZMod Q)) Dg) : Dg.card ≤ Q := by
  have := Finset.card_le_card_of_injOn (fun i => (e i : ZMod Q)) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) he
  simpa [ZMod.card] using this

/-- the square Fourier matrix of the digit set: rows `k < |Dg|`, columns the digits -/
def digitMatrix {ι : Type*} (Dg : Finset ι) (e : ι → ℕ) :
    Matrix (Fin Dg.card) (Fin Dg.card) ℂ :=
  Matrix.of fun k j => zeta Q ^ ((k : ℕ) * e (Dg.equivFin.symm j))

theorem digitMatrix_det_ne_zero {ι : Type*} (Dg : Finset ι) (e : ι → ℕ)
    (he : Set.InjOn (fun i => (e i : ZMod Q)) Dg) : (digitMatrix (Q := Q) Dg e).det ≠ 0 := by
  have hM := card_le_of_injOn Dg e he
  have hs : Function.Injective fun j : Fin Dg.card => ((e (Dg.equivFin.symm j) : ℕ) : ZMod Q) := by
    intro j j' h
    have := he (Dg.equivFin.symm j).2 (Dg.equivFin.symm j').2 h
    exact Dg.equivFin.symm.injective (Subtype.ext this)
  have h := primeFourier_minor Q (fun k : Fin Dg.card => (k : ℕ))
    (fun j => ((e (Dg.equivFin.symm j) : ℕ) : ZMod Q)) (fun _ _ h => Fin.ext h)
    (fun k => lt_of_lt_of_le k.2 hM) hs
  convert h using 2
  ext k j
  simp only [digitMatrix, Matrix.of_apply, ZMod.val_natCast]
  rw [zeta_pow_mod, zeta_pow_mod (((e _) % Q) * _)]
  congr 1
  rw [mul_comm]
  simp [Nat.mul_mod, Nat.mod_mod]

omit hQ in
theorem digitMatrix_mulVec {ι : Type*} (Dg : Finset ι) (e : ι → ℕ) (c : ι → ℂ) (k : Fin Dg.card) :
    (digitMatrix (Q := Q) Dg e *ᵥ fun j => c (Dg.equivFin.symm j)) k =
      ∑ i ∈ Dg, c i * zeta Q ^ ((k : ℕ) * e i) := by
  simp only [Matrix.mulVec, dotProduct, digitMatrix, Matrix.of_apply]
  rw [← Finset.sum_coe_sort Dg]
  refine (Fintype.sum_equiv Dg.equivFin.symm _ _ (fun j => ?_)).trans rfl
  ring

/-- **injectivity**: a digit combination vanishing at `ζ^k`, `k < |Dg|`, is zero -/
theorem fourier_inj {ι : Type*} (Dg : Finset ι) (e : ι → ℕ)
    (he : Set.InjOn (fun i => (e i : ZMod Q)) Dg) (c : ι → ℂ)
    (h : ∀ k < Dg.card, ∑ i ∈ Dg, c i * zeta Q ^ (k * e i) = 0) : ∀ i ∈ Dg, c i = 0 := by
  intro i hi
  have hv : digitMatrix (Q := Q) Dg e *ᵥ (fun j => c (Dg.equivFin.symm j)) = 0 := by
    ext k
    rw [digitMatrix_mulVec]
    exact h k k.2
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero (digitMatrix_det_ne_zero Dg e he) hv
  have := congrFun h0 (Dg.equivFin ⟨i, hi⟩)
  simpa using this

/-- **surjectivity**: any values at `ζ^k`, `k < |Dg|`, are attained by a digit combination
(supported on `Dg`) -/
theorem fourier_surj {ι : Type*} [DecidableEq ι] (Dg : Finset ι) (e : ι → ℕ)
    (he : Set.InjOn (fun i => (e i : ZMod Q)) Dg) (g : ℕ → ℂ) :
    ∃ c : ι → ℂ, (∀ i ∉ Dg, c i = 0) ∧ ∀ k < Dg.card, ∑ i ∈ Dg, c i * zeta Q ^ (k * e i) = g k := by
  set A := digitMatrix (Q := Q) Dg e
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (digitMatrix_det_ne_zero Dg e he)
  set c' : Fin Dg.card → ℂ := A⁻¹ *ᵥ fun k => g k
  refine ⟨fun i => if h : i ∈ Dg then c' (Dg.equivFin ⟨i, h⟩) else 0, fun i hi => by simp [hi],
    fun k hk => ?_⟩
  have h1 := digitMatrix_mulVec (Q := Q) Dg e
    (fun i => if h : i ∈ Dg then c' (Dg.equivFin ⟨i, h⟩) else 0) ⟨k, hk⟩
  have h2 : (fun j => (fun i => if h : i ∈ Dg then c' (Dg.equivFin ⟨i, h⟩) else 0)
      (Dg.equivFin.symm j)) = c' := by
    ext j; simp
  rw [h2, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec] at h1
  exact h1.symm
