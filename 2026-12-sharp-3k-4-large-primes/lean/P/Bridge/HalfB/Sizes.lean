import P.Bridge.HalfTurnStatements

/-!
# Block `HalfB`: 2.5 first bullet (`halfTurn_sizes`)

LARGEPRIMES l.215–217: "The initial two reflections give `|X_j| + |X_k| ≤ p/2 + o(p)` for every pair.
The total is at least `3p/4`, so all sizes are `p/4 + o(p)`."

The pair bound is LIMITFORMS "Why the sizes are forced" (LIMITFORMS l.17–21), owned by the
first half of block B3 (`HalfA`); it enters here as the named hypothesis `LimitformsPairBound`. The
total bound `|A| + |B| + |C| = p − r ≥ 3p/4` is proved here from admissibility.
-/

open Finset Filter Topology
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

/-- **Named hypothesis (first half, LIMITFORMS l.17–21).** Under three half-turn diameters in a common
direction, every two sides have total size at most `p/2 + o(p)`. -/
def LimitformsPairBound : Prop :=
  ∀ (F : FailSeq) (d : (n : ℕ) → ZMod (F.p n)), (∀ᶠ n in Uf, d n ≠ 0) →
    (∀ ε > 0, ∀ᶠ n in Uf, ∀ i : Fin 3, DiamLE (d n) (F.X i n) ⌊((1 : ℝ) / 2 + ε) * F.p n⌋₊) →
    ∀ ε > 0, ∀ᶠ n in Uf, ∀ i j : Fin 3, i ≠ j →
      ((F.X i n).card : ℝ) + (F.X j n).card ≤ ((1 : ℝ) / 2 + ε) * F.p n

theorem delta_nonneg {p : ℕ} [Fact p.Prime] (r : ℤ) (X Y Z : Finset (ZMod p)) :
    0 ≤ delta r X Y Z := by
  unfold delta; split_ifs <;> norm_num

/-- `|X| ≥ r + 3` for every side of an admissible trio. -/
theorem admissible_card_ge {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Admissible A B C) :
    trioR A B C + 3 ≤ A.card ∧ trioR A B C + 3 ≤ B.card ∧ trioR A B C + 3 ≤ C.card := by
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := h
  have := delta_nonneg (trioR A B C) A B C
  have := delta_nonneg (trioR A B C) B A C
  have := delta_nonneg (trioR A B C) C A B
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- `4 (|A| + |B| + |C|) ≥ 3p + 9` for an admissible trio. -/
theorem admissible_total {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Admissible A B C) :
    3 * (p : ℤ) + 9 ≤ 4 * ((A.card : ℤ) + B.card + C.card) := by
  obtain ⟨h1, h2, h3⟩ := admissible_card_ge h
  unfold trioR at h1 h2 h3
  linarith

theorem failSeq_total (F : FailSeq) (n : ℕ) :
    3 * (F.p n : ℝ) + 9 ≤ 4 * (((F.X 0 n).card : ℝ) + (F.X 1 n).card + (F.X 2 n).card) := by
  have := F.fact n
  have h := admissible_total (F.extremal n).bad.1
  have : (3 * (F.p n : ℤ) + 9 : ℤ) ≤ 4 * (((F.A n).card : ℤ) + (F.B n).card + (F.C n).card) := h
  exact_mod_cast this

/-- **2.5, sizes** (the specified statement), proved from the first half's pair bound. -/
theorem halfTurn_sizes' (hPB : LimitformsPairBound) (F : FailSeq) (h : HalfTurn F) :
    ∀ i : Fin 3, Tendsto (fun n => ((F.X i n).card : ℝ) / F.p n) Uf (𝓝 (1 / 4)) := by
  obtain ⟨d, hd, hh⟩ := h
  have key : ∀ ε > 0, ∀ᶠ n in Uf, ∀ i : Fin 3,
      |((F.X i n).card : ℝ) / F.p n - 1 / 4| ≤ 2 * ε := by
    intro ε hε
    filter_upwards [hPB F d hd hh ε hε] with n hn i
    have hp : (0 : ℝ) < F.p n := by
      have := (F.fact n).out.pos; exact_mod_cast this
    have ht := failSeq_total F n
    have h01 := hn 0 1 (by decide)
    have h02 := hn 0 2 (by decide)
    have h12 := hn 1 2 (by decide)
    have hx : ((1 : ℝ) / 4 - 2 * ε) * F.p n ≤ (F.X i n).card ∧
        ((F.X i n).card : ℝ) ≤ ((1 : ℝ) / 4 + 2 * ε) * F.p n := by
      fin_cases i <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith
    have e : ((F.X i n).card : ℝ) / F.p n - 1 / 4 = (((F.X i n).card : ℝ) - F.p n / 4) / F.p n := by
      field_simp
    rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
    constructor <;> nlinarith [hx.1, hx.2]
  intro i
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [key (ε / 4) (by positivity)] with n hn
  rw [Real.dist_eq]
  have := hn i
  linarith

end BridgePlan.HalfB
