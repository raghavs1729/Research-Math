import P.Circle.Q35Statements
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# QB/FourierFull — Q38, last step: Fourier inversion with all `Q`-th roots (any `Q`)

quarter/roots.md l.262–265: "Thus all three section sums vanish at every grid point. Within each list
the digits are distinct modulo `Q`, so Fourier inversion gives the zero section."

`S5.fourier_inj` needs `Q` prime and uses only the first `|digits|` powers; at the quarter `Q` is a
multiple of `4d` but all `Q` points are available, so a full Vandermonde matrix suffices.

* `fourier_inj_full` — digit combinations with exponents distinct mod `Q` vanishing at every `Q`-th root of
  unity are zero.
* `section_zero_of_sums` — the list form: if the list sum of a full-digit family vanishes at every `Q`-th
  root of unity and the list's digits are distinct mod `Q`, the family is zero on the list.
-/

open Matrix Finset

noncomputable section

namespace Circle.QB

/-- **Fourier inversion over all `Q`-th roots**: exponents pairwise distinct modulo `Q` -/
theorem fourier_inj_full {α : Type*} {Q : ℕ} (hQ : 0 < Q) (S : Finset α) (e : α → ℤ)
    (he : Set.InjOn (fun s => (e s : ZMod Q)) S) (c : α → ℂ)
    (h : ∀ ζ : ℂ, ζ ^ Q = 1 → ∑ s ∈ S, c s * ζ ^ e s = 0) : ∀ s ∈ S, c s = 0 := by
  classical
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / Q)
  have hζ : IsPrimitiveRoot ζ Q := Complex.isPrimitiveRoot_exp Q hQ.ne'
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hQ.ne'
  set n := S.card
  let f : Fin n ≃ S := S.equivFin.symm
  let x : Fin n → ℂ := fun j => ζ ^ e (f j)
  have hx : Function.Injective x := by
    intro i j hij
    have h1 : ζ ^ (e (f j) - e (f i)) = 1 := by
      rw [zpow_sub₀ hζ0]; simp only [x] at hij; rw [hij, div_self (zpow_ne_zero _ hζ0)]
    have h2 := (hζ.zpow_eq_one_iff_dvd _).1 h1
    have h3 : (e (f i) : ZMod Q) = e (f j) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h2
    exact f.injective (Subtype.ext (he (f i).2 (f j).2 h3))
  let c' : Fin n → ℂ := fun j => c (f j)
  have hsum : ∀ k : Fin n, ((vandermonde x)ᵀ *ᵥ c') k = 0 := by
    intro k
    have hk := h (ζ ^ (k : ℕ)) (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
    rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp f] at hk
    rw [← hk]
    simp only [mulVec, dotProduct, transpose_apply, vandermonde, of_apply, x, c']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm (e _)]
  have hdet : (vandermonde x)ᵀ.det ≠ 0 := by
    rw [det_transpose]; exact det_vandermonde_ne_zero_iff.2 hx
  have hc' := eq_zero_of_mulVec_eq_zero hdet (funext hsum)
  intro s hs
  have := congrFun hc' (f.symm ⟨s, hs⟩)
  simpa [c'] using this

variable {m₁ m₂ m₃ : ℕ}

/-- **Q38, last step**: a family on the full digits of list `l` whose list sum vanishes at every `Q`-th
root of unity is zero on the list, when the list's digits are pairwise distinct modulo `Q` -/
theorem section_zero_of_sums (T : Trio m₁ m₂ m₃) {Q : ℕ} (hQ : 0 < Q) (l : Fin 3)
    (y : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (hdist : ∀ v w, listOf v = l → listOf w = l → ∀ u ∈ fullDigits T Q v, ∀ u' ∈ fullDigits T Q w,
      (u : ZMod Q) = u' → v = w ∧ u = u')
    (h : ∀ ζ : ℂ, ζ ^ Q = 1 → listSum l (evalArr T Q y ζ) = 0) :
    ∀ v, listOf v = l → ∀ u ∈ fullDigits T Q v, y v u = 0 := by
  classical
  let S : Finset (Σ _ : Idx m₁ m₂ m₃, ℤ) :=
    (Finset.univ.filter fun v : Idx m₁ m₂ m₃ => listOf v = l).sigma fun v => fullDigits T Q v
  have key := fourier_inj_full hQ S (fun p => p.2) (by
      rintro ⟨v, u⟩ hp ⟨w, u'⟩ hq hvw
      have hp := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
      have hq := Finset.mem_sigma.1 (Finset.mem_coe.1 hq)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      obtain ⟨rfl, rfl⟩ := hdist v w hp.1 hq.1 u hp.2 u' hq.2 hvw
      rfl) (fun p => y p.1 p.2) (by
      intro ζ hζ
      have := h ζ hζ
      rw [← this, Finset.sum_sigma]
      rfl)
  intro v hv u hu
  exact key ⟨v, u⟩ (by simp [S, hv, hu])

end Circle.QB
