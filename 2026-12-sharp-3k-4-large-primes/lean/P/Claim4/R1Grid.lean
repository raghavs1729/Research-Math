import P.Claim4.R1Rank

/-!
# (R1): the grid sizes for the frequency-`0` surjectivity

`hone_of_grid`: for every band `L ≥ 2M` and every order `Q` that is a multiple of a fixed `q₁` (large enough that
every arc has at least two digits), the arc polynomials at `T = 1` are onto (`Grid.surj0_trio`, `arcMat_eval_one`).
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

theorem arcs_nonempty {m : ℕ} (X : ArcList m) (closed : Bool) (Q : ℕ) [NeZero Q]
    (hQ : ∀ i, 2 < (Q : ℝ) * (X.e i - X.b i)) (i : Fin m) : (arcReps Q X closed i).Nonempty := by
  have h := Grid.card_arcReps_ge Q X closed i
  have h2 : (0 : ℝ) < (arcReps Q X closed i).card := by linarith [hQ i]
  exact Finset.card_pos.1 (by exact_mod_cast h2)

/-- the threshold making every arc long -/
def longQ {m : ℕ} (X : ArcList m) : ℕ := ∑ i, ⌈2 / (X.e i - X.b i)⌉₊ + 1

theorem long_of_ge {m : ℕ} (X : ArcList m) (Q : ℕ) (hQ : longQ X ≤ Q) (i : Fin m) :
    2 < (Q : ℝ) * (X.e i - X.b i) := by
  have hw : 0 < X.e i - X.b i := sub_pos.2 (X.pos i)
  have h1 : ⌈2 / (X.e i - X.b i)⌉₊ ≤ ∑ i, ⌈2 / (X.e i - X.b i)⌉₊ :=
    Finset.single_le_sum (f := fun i => ⌈2 / (X.e i - X.b i)⌉₊) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : ⌈2 / (X.e i - X.b i)⌉₊ < Q := by unfold longQ at hQ; omega
  have h3 : 2 / (X.e i - X.b i) < Q := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h2)
  rwa [div_lt_iff₀ hw] at h3

theorem band_le_run (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ)
    (hL : 2 * (m₁ + m₂ + m₃) ≤ L) {m : ℕ} (X : ArcList m) (closed : Bool) (hm : m ≤ m₁ + m₂ + m₃)
    (hmass : X.mass = MM.T.A.mass) : ⌊MM.T.A.mass * Q⌋₊ - L ≤ (Grid.runDigits Q X closed 1).card := by
  have hc := Grid.card_runDigits_ge Q X closed 1
  rw [hmass] at hc
  rcases le_or_gt ⌊MM.T.A.mass * Q⌋₊ L with h | h
  · rw [Nat.sub_eq_zero_of_le h]; exact Nat.zero_le _
  · have ha0 : 0 ≤ MM.T.A.mass * Q := by have := MM.quarter_lt; positivity
    have hfl : (⌊MM.T.A.mass * Q⌋₊ : ℝ) ≤ MM.T.A.mass * Q := Nat.floor_le ha0
    have hR : ((⌊MM.T.A.mass * Q⌋₊ - L : ℕ) : ℝ) = ⌊MM.T.A.mass * Q⌋₊ - L := by rw [Nat.cast_sub h.le]
    have hLr : (2 * (m₁ + m₂ + m₃) : ℝ) ≤ L := by exact_mod_cast hL
    have hmr : (m : ℝ) ≤ m₁ + m₂ + m₃ := by exact_mod_cast hm
    have : ((⌊MM.T.A.mass * Q⌋₊ - L : ℕ) : ℝ) ≤ (Grid.runDigits Q X closed 1).card := by
      rw [hR]; push_cast at hc; nlinarith
    exact_mod_cast this

/-- **the arc polynomials at `T = 1` are onto** for large bands and long arcs -/
theorem hone_of_grid (MM : MatchedMinimum m₁ m₂ m₃) :
    ∃ L₁ q₁ : ℕ, 0 < q₁ ∧ ∀ L ≥ L₁, ∀ Q, ∀ [NeZero Q], q₁ ∣ Q →
      ∀ t : Idx m₁ m₂ m₃ → ℂ, ∃ c, (MM.T.arcMat Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q)).map
        (Polynomial.eval 1) *ᵥ c = t := by
  refine ⟨2 * (m₁ + m₂ + m₃), longQ MM.T.A + longQ MM.T.B + longQ MM.T.C, by unfold longQ; omega,
    fun L hL Q _ hq t => ?_⟩
  set R := ⌊MM.T.A.mass * Q⌋₊ - L
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQge := Nat.le_of_dvd hQpos hq
  have hRQ : R < Q := Trio.band_lt Q MM L hQpos
  have hBm : MM.T.B.mass = MM.T.A.mass := MM.balanced.1.symm
  have hCm : MM.T.C.mass = MM.T.A.mass := MM.balanced.2.symm.trans MM.balanced.1.symm
  obtain ⟨x, hxW, hxV⟩ := Grid.surj0_trio Q MM R hRQ
    (band_le_run MM Q L hL MM.T.A true (by omega) rfl)
    (band_le_run MM Q L hL MM.T.B true (by omega) hBm)
    (band_le_run MM Q L hL MM.T.C false (by omega) hCm)
    (arcs_nonempty MM.T.A true Q (long_of_ge MM.T.A Q (by omega)))
    (arcs_nonempty MM.T.B true Q (long_of_ge MM.T.B Q (by omega)))
    (arcs_nonempty MM.T.C false Q (long_of_ge MM.T.C Q (by omega))) t
  obtain ⟨c, rfl⟩ := exists_inputsOf Q R (digits MM Q) x hxW
  exact ⟨c, funext fun u => (MM.T.arcMat_eval_one Q R (digits MM Q) c u).trans (congrFun hxV u)⟩

end Circle
