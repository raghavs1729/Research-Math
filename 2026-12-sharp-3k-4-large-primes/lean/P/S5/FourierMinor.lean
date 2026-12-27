import P.Circle.Grid
import P.Poly.PrimeMinors

/-!
# S5/FourierMinor — bridge for B5.3 (prime Fourier minors)

the original statement `Circle.primeFourier_minor` (lean/P/Circle/S5Statements.lean) from the
theorem `CirclePlan.Poly.det_pow_mul_ne_zero` (files
`P/Poly/SparseRoot.lean`, `P/Poly/PrimeMinors.lean`, copied unchanged).
The statement below is literally (same binders, same matrix).
-/

noncomputable section

namespace Circle.S5

open Circle

/-- `ζ = exp(2πi/Q)` is a primitive `Q`-th root of unity. -/
theorem zeta_isPrimitiveRoot (Q : ℕ) [NeZero Q] : IsPrimitiveRoot (zeta Q) Q := by
  have h := Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)
  simpa [zeta] using h

/-- **B5.3** (`primeFourier_minor`, same statement): every square minor of `(ζ^{s n})`
is nonzero for `Q` prime. -/
theorem primeFourier_minor (Q : ℕ) [hQ : Fact Q.Prime] {b : ℕ} (n : Fin b → ℕ) (s : Fin b → ZMod Q)
    (hn : Function.Injective n) (hnQ : ∀ i, n i < Q) (hs : Function.Injective s) :
    (Matrix.of fun i j : Fin b => zeta Q ^ ((s j).val * n i)).det ≠ 0 := by
  have hζ := zeta_isPrimitiveRoot Q
  have ha : Function.Injective fun i => (n i : ZMod Q) := by
    intro i j hij
    apply hn
    have := congrArg ZMod.val hij
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hnQ i), Nat.mod_eq_of_lt (hnQ j)] using this
  have hb : Function.Injective fun j => ((s j).val : ZMod Q) := by
    intro i j hij
    apply hs
    simpa [ZMod.natCast_zmod_val] using hij
  have := CirclePlan.Poly.det_pow_mul_ne_zero hζ n (fun j => (s j).val) ha hb
  simpa [mul_comm] using this

end Circle.S5
