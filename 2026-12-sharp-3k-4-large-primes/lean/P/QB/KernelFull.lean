import P.S5.ExpWindow
import P.QB.KernelLine

/-!
# QB/KernelFull — Q36, last assertion, with the windows proved (full digits)

quarter/roots.md l.141–147. With **full** digits, `Y_a` has its powers in the same window `[pl a, pu a]`
as `X_a`, and then `J_X(Y)` has its powers in the window `[L, U]` of `P = f(T^Q, X(T))`
(`jac_window_full`; the trimmed version `[L, U − 1]` is `S5.jac_window`, copied unchanged in
`P/S5/ExpWindow.lean`). Here `L ≤ min (Q j + β·pl)` and `U ≥ max (Q j + β·pu)` over
the terms `z^j x^β` of `f`; no genericity is involved. The genericity sits in the root count
(`U − L` distinct nonzero roots of `P`, Q36 first part) and in the injectivity of `J_X` (Q35).

* `jac_window_full` — powers of `J_X(Y)` in `[L, U]`.
* `fullAdm` — tuples with powers in `[pl a, pu a]` on list `l` (a `ℂ`-subspace).
* `kernel_eq_line_full` — `kernel_eq_line` with the window hypotheses discharged.
-/

open Polynomial

noncomputable section

namespace Circle.QB

open Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- **window of `J_X(Y)` with full digits**: powers in `[L, U]` when `Y_a` has powers in `[pl a, pu a]` -/
theorem jac_window_full (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (Xf Y : Idx m₁ m₂ m₃ → ℂ[X]) (pl pu : Idx m₁ m₂ m₃ → ℕ)
    (hX : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → Win (pl a) (pu a) (Xf a))
    (hY : ∀ a, listOf a = l → ∀ n, (Y a).coeff n ≠ 0 → pl a ≤ n ∧ n ≤ pu a) (L U : ℕ)
    (hL : ∀ c ∈ f.support, L ≤ wt Q pl c) (hU : ∀ c ∈ f.support, wt Q pu c ≤ U) :
    ∀ n, (jacPoly Q f l Xf Y).coeff n ≠ 0 → L ≤ n ∧ n ≤ U := by
  classical
  intro n hn
  rw [jacPoly, finsetSum_coeff] at hn
  obtain ⟨a, ha_mem, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hal : listOf a = l := (Finset.mem_filter.1 ha_mem).2
  rw [coeff_mul] at ha
  obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hi : (rootPoly Q (MvPolynomial.pderiv (some a) f) Xf).coeff i ≠ 0 := left_ne_zero_of_mul hne
  have hj : (Y a).coeff j ≠ 0 := right_ne_zero_of_mul hne
  have hsum : i + j = n := Finset.mem_antidiagonal.mp hij
  have hsupp : ∀ m ∈ (MvPolynomial.pderiv (some a) f).support,
      m + Finsupp.single (some a) 1 ∈ f.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hwin := win_rootPoly Q (MvPolynomial.pderiv (some a) f) Xf pl pu
    (fun m hm b hb => hX _ (hsupp m hm) b (by simp [hb])) (L - pl a) (U - pu a)
    (fun m hm => by have := hL _ (hsupp m hm); rw [wt_add_single] at this; omega)
    (fun m hm => by have := hU _ (hsupp m hm); rw [wt_add_single] at this; omega)
  obtain ⟨hi1, hi2⟩ := hwin.coeff hi
  obtain ⟨hj1, hj2⟩ := hY a hal j hj
  have hder : MvPolynomial.pderiv (some a) f ≠ 0 := by
    intro h0; apply hi; simp [h0, rootPoly]
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hder
  have hpu : pu a ≤ U := by
    have := hU _ (hsupp m (MvPolynomial.mem_support_iff.mpr hm))
    rw [wt_add_single] at this; omega
  omega

/-- tuples with powers in `[pl a, pu a]` on list `l` (entries off the list are free) -/
def fullAdm (l : Fin 3) (pl pu : Idx m₁ m₂ m₃ → ℕ) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ[X]) where
  carrier := {Y | ∀ a, listOf a = l → ∀ n, (Y a).coeff n ≠ 0 → pl a ≤ n ∧ n ≤ pu a}
  add_mem' := by
    intro Y Y' hY hY' a ha n hn
    rw [Pi.add_apply, coeff_add] at hn
    by_cases h : (Y a).coeff n = 0
    · rw [h, zero_add] at hn; exact hY' a ha n hn
    · exact hY a ha n h
  zero_mem' := by intro a _ n hn; simp at hn
  smul_mem' := by
    intro c Y hY a ha n hn
    rw [Pi.smul_apply, Polynomial.coeff_smul, smul_eq_mul] at hn
    exact hY a ha n (right_ne_zero_of_mul hn)

/-- **Q36, last assertion, full digits**: if `X` and `Y` have powers in the full digit windows on list
`l`, `P = f(T^Q, X(T)) ≠ 0` has at least `U − L` distinct nonzero roots, and `J_X` is injective on such
tuples (Q35), then `J_X(Y)` vanishing at every nonzero root of `P` gives `Y = cX` on the list. -/
theorem kernel_eq_line_full (Q : ℕ) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3}
    (hf : OnlyList l f) {n : ℕ} (hn0 : n ≠ 0)
    (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n)
    (pl pu : Idx m₁ m₂ m₃ → ℕ) {Xf : Idx m₁ m₂ m₃ → ℂ[X]}
    (hX : ∀ a, listOf a = l → Win (pl a) (pu a) (Xf a)) {L U : ℕ}
    (hL : ∀ c ∈ f.support, L ≤ wt Q pl c) (hU : ∀ c ∈ f.support, wt Q pu c ≤ U)
    (hP0 : rootPoly Q f Xf ≠ 0) (hcard : U - L ≤ (nzRoots (rootPoly Q f Xf)).card)
    (hinj : ∀ Y ∈ fullAdm l pl pu, jacPoly Q f l Xf Y = 0 → ∀ a, listOf a = l → Y a = 0)
    {Y : Idx m₁ m₂ m₃ → ℂ[X]} (hY : Y ∈ fullAdm l pl pu)
    (hvan : ∀ t ∈ nzRoots (rootPoly Q f Xf), (jacPoly Q f l Xf Y).eval t = 0) :
    ∃ c : ℂ, ∀ a, listOf a = l → Y a = C c * Xf a := by
  have hX' : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → Win (pl a) (pu a) (Xf a) :=
    fun c hc a ha => hX a (hf c hc a ha)
  have hXadm : Xf ∈ fullAdm l pl pu := fun a ha k hk => (hX a ha).coeff hk
  exact kernel_eq_line Q hf hn0 hn hP0 (fun k hk => (win_rootPoly Q f Xf pl pu hX' L U hL hU).coeff hk) hcard
    (fullAdm l pl pu) hXadm
    (fun Y' hY' => jac_window_full Q f l Xf Y' pl pu hX' hY' L U hL hU) hinj hY hvan

end Circle.QB
