import Mathlib

/-!
# Block `HalfB`: the paper's Lemma integer, as one named hypothesis

Paper, `parts/w4.tex`,
Lemma `lem:integer` ("integer `3k − 4` theorem in the form used"), from Bardaji–Grynkiewicz [BG],
Theorem A (p. 336) and Corollary 2 (pp. 337–338).

B1's auxiliary statement `int_3k4_diam'` (`Extremal/Covers.lean`) takes the correction
`δ = 1` as soon as a translate of one set lies in the other; the paper takes `δ = 1` only when the two
sets **are translates** (for `|U| ≠ |V|` the containment costs nothing in [BG]'s minimum, see the proof
of Lemma integer). Lemma w8b-primary (tp5) needs the paper's form. `IntegerLemma` is
`int_3k4_diam` with exactly that change of `δ`, normalized to `gcd* = 1` as `int_3k4_diam` is
(the paper's general `g` reduces to this by `(U − u₀)/g`, `(V − v₀)/g`).

See `Cited.integerLemma` for the proof.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open Classical in
/-- **Lemma integer** (w4.tex, `lem:integer`; [BG] Theorem A, Corollary 2): for finite nonempty
`U, V ⊆ ℤ` with `gcd(U − U + V − V) = 1`, `diam V ≤ diam U`, `δ = 1` if `V` is a translate of `U` and
`0` otherwise, and `s = |U + V| ≤ |U| + |V| + min(|U|, |V|) − 3 − δ`: `diam U ≤ s − |V|`,
`diam V ≤ s − |U|`, and `U + V` contains `|U| + |V| − 1` consecutive integers. -/
def IntegerLemma : Prop :=
  ∀ (U V : Finset ℤ) (hU : U.Nonempty) (hV : V.Nonempty),
    (U - U + (V - V)).gcd id = 1 →
    V.max' hV - V.min' hV ≤ U.max' hU - U.min' hU →
    ∀ δ : ℕ, δ = (if ∃ t : ℤ, V = U.image (· + t) then 1 else 0) →
    ((U + V).card : ℤ) ≤ U.card + V.card + min U.card V.card - 3 - δ →
    U.max' hU - U.min' hU ≤ (U + V).card - V.card ∧
    V.max' hV - V.min' hV ≤ (U + V).card - U.card ∧
    ∃ a : ℤ, ∀ i : ℕ, i < U.card + V.card - 1 → a + i ∈ U + V

end BridgePlan.HalfB
