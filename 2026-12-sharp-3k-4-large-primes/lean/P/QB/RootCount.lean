import P.QB.GenericExt
import P.QB.KernelFull
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# QB/RootCount — `U − L` simple nonzero roots from the extreme coefficients; Q36's kernel assertion with
the genericity reduced to simplicity

If `P ≠ 0` has its powers in `[L, U]` with nonzero coefficients at `T^L` and `T^U` (generic by
`generic_low`, `generic_top`), then `P = T^L P₁` with `P₁(0) ≠ 0`, `deg P₁ = U − L`; if the nonzero roots of
`P` are simple, there are exactly `U − L` of them (`card_nzRoots_eq`). This replaces the count hypothesis of
`kernel_eq_line_full` by the simplicity of the nonzero roots (`kernel_eq_line_simple`), the remaining
genericity input of Q36 besides the monodromy (roots.md l.108–117).
-/

open Polynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- **root count** -/
theorem card_nzRoots_eq {P : ℂ[X]} {L U : ℕ} (hP : P ≠ 0)
    (hw : ∀ n, P.coeff n ≠ 0 → L ≤ n ∧ n ≤ U) (hL : P.coeff L ≠ 0) (hU : P.coeff U ≠ 0)
    (hs : ∀ r ∈ nzRoots P, P.rootMultiplicity r = 1) : (nzRoots P).card = U - L := by
  classical
  obtain ⟨P₁, rfl⟩ := X_pow_dvd_of_window hw
  have hXL : (X ^ L : ℂ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hP₁ : P₁ ≠ 0 := right_ne_zero_of_mul hP
  have h0 : P₁.coeff 0 ≠ 0 := by
    have := hL; rwa [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at this
  have hdeg : P₁.natDegree = U - L := by
    have h1 : (X ^ L * P₁).natDegree = U :=
      le_antisymm (natDegree_le_of_window hw hP) (le_natDegree_of_ne_zero hU)
    rw [natDegree_mul hXL hP₁, natDegree_X_pow] at h1
    omega
  -- the nonzero roots of `P` are the roots of `P₁`
  have hroots : nzRoots (X ^ L * P₁) = P₁.roots.toFinset := by
    ext r
    simp only [nzRoots, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP, mem_roots hP₁,
      IsRoot.def, eval_mul, eval_pow, eval_X]
    constructor
    · rintro ⟨h, hr⟩; exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hr)
    · intro h
      have hr : r ≠ 0 := by rintro rfl; rw [← coeff_zero_eq_eval_zero] at h; exact h0 h
      exact ⟨by rw [h, mul_zero], hr⟩
  have hnodup : P₁.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    rw [count_roots]
    by_cases hr : P₁.IsRoot r
    · have hr0 : r ≠ 0 := by rintro rfl; rw [IsRoot.def, ← coeff_zero_eq_eval_zero] at hr; exact h0 hr
      have hmem : r ∈ nzRoots (X ^ L * P₁) := by
        rw [hroots, Multiset.mem_toFinset]; exact (mem_roots hP₁).2 hr
      have h1 := hs r hmem
      rw [rootMultiplicity_mul hP] at h1
      omega
    · rw [rootMultiplicity_eq_zero hr]; exact zero_le_one
  rw [hroots, Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree, hdeg]

/-- **Q36, last assertion, with simple roots**: `kernel_eq_line_full` with the count of nonzero roots
replaced by nonzero extreme coefficients at `T^L`, `T^U` and simplicity of the nonzero roots -/
theorem kernel_eq_line_simple (Q : ℕ) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3}
    (hf : OnlyList l f) {n : ℕ} (hn0 : n ≠ 0)
    (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n)
    (pl pu : Idx m₁ m₂ m₃ → ℕ) {Xf : Idx m₁ m₂ m₃ → ℂ[X]}
    (hX : ∀ a, listOf a = l → S5.Win (pl a) (pu a) (Xf a)) {L U : ℕ}
    (hL : ∀ c ∈ f.support, L ≤ S5.wt Q pl c) (hU : ∀ c ∈ f.support, S5.wt Q pu c ≤ U)
    (hPL : (rootPoly Q f Xf).coeff L ≠ 0) (hPU : (rootPoly Q f Xf).coeff U ≠ 0)
    (hs : ∀ r ∈ nzRoots (rootPoly Q f Xf), (rootPoly Q f Xf).rootMultiplicity r = 1)
    (hinj : ∀ Y ∈ fullAdm l pl pu, jacPoly Q f l Xf Y = 0 → ∀ a, listOf a = l → Y a = 0)
    {Y : Idx m₁ m₂ m₃ → ℂ[X]} (hY : Y ∈ fullAdm l pl pu)
    (hvan : ∀ t ∈ nzRoots (rootPoly Q f Xf), (jacPoly Q f l Xf Y).eval t = 0) :
    ∃ c : ℂ, ∀ a, listOf a = l → Y a = C c * Xf a := by
  have hP0 : rootPoly Q f Xf ≠ 0 := fun h => hPL (by rw [h, coeff_zero])
  have hX' : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → S5.Win (pl a) (pu a) (Xf a) :=
    fun c hc a ha => hX a (hf c hc a ha)
  have hw := fun k (hk : (rootPoly Q f Xf).coeff k ≠ 0) =>
    (S5.win_rootPoly Q f Xf pl pu hX' L U hL hU).coeff hk
  exact kernel_eq_line_full Q hf hn0 hn pl pu hX hL hU hP0
    (card_nzRoots_eq hP0 hw hPL hPU hs).ge hinj hY hvan

end Circle.QB
