import P.Bridge.HalfB.PlanHyps
import P.Bridge.HalfB.Chain
import P.Bridge.ExtremalStatements

/-!
# Block `HalfB`: SEAM, QONE and the `q ≥ 2` endgame as finite statements on a clean exact cut

On a clean exact cut (output of QUARTERTRANSFER) SEAM's argument needs no further limit: its section
"Making the cut exact" is skipped (`η = 0`; SEAM l.70, l.130 "After QUARTERTRANSFER one can also use an
exact cut directly"; LIMITFORMS l.49). QONE, TAILPRICE, CONTAINED and HALFTURN are exact on the cut.
So these steps are stated at a fixed prime, for some error constant `k` of `CleanCut` (`∃ k` since a fixed constant such as 1000 might not suffice, while the
sequence glue works for every constant) and some lower bound `r₀` on `r` (since `r → ∞`). The only sequential inputs left are the exclusion of common-step progression tips
(HIGHINTERVAL for step one, this half; HIGHSPARSE for larger steps, first half) and QUARTERTRANSFER.

The extremality facts used inside the proofs (saturation, EXCHANGE, RIGID contacts, LASTHOLE, RUNTHREE,
the two corrections, G Theorem 1.1) are not hypotheses of these statements: they follow from
`Extremal` and the statements of blocks B1, B2 and lowdensity, and enter in the proofs.
-/

open Finset Filter
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity HalfAI

/-- All three high-deficit sets through `N` are progressions `{0, g, …, (h_i − 1) g}` of one step `g`
(QUARTERTRANSFER l.65; HIGHINTERVAL is step one, HIGHSPARSE larger steps). -/
def CommonProg {p : ℕ} (K : Config p) (N : ℤ) (g : ℤ) : Prop :=
  ∀ i, ∀ v : ℤ, v ∈ K.H N i ↔ (0 ≤ v ∧ g ∣ v ∧ v ≤ g * (K.h N i - 1))

/-- **SEAM** on a clean exact cut (SEAM l.7–128 with `η = 0`): no negative forbidden lift. -/
def SeamFinite : Prop :=
  ∃ k r₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)) (c : LiftCfg p) (N : ℤ),
    Extremal A B C → c.IsLiftOf (side A B C) → (r₀ : ℤ) ≤ trioR A B C →
    CleanCut k c.toConfig N → c.q < 0 → False

/-- **QONE** on a clean exact cut (QONE, with NOSHORT and the low-end inequality of QUARTERTRANSFER
l.104–110; LARGEPRIMES l.257–273): no forbidden lift `1`. -/
def QoneFinite : Prop :=
  ∃ k r₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)) (c : LiftCfg p) (N : ℤ),
    Extremal A B C → c.IsLiftOf (side A B C) → (r₀ : ℤ) ≤ trioR A B C →
    CleanCut k c.toConfig N → (∃ i, c.q ≤ c.D i) → (∀ g ≥ 1, ¬ CommonProg c.toConfig N g) →
    c.q = 1 → False

/-- **TAILPRICE + CONTAINED + HALFTURN** on a clean exact cut (with NOSHORT and QONE's contact count;
LARGEPRIMES l.274–294): no forbidden lift `≥ 2`. -/
def QgeTwoFinite : Prop :=
  ∃ k r₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)) (c : LiftCfg p) (N : ℤ),
    Extremal A B C → c.IsLiftOf (side A B C) → (r₀ : ℤ) ≤ trioR A B C →
    CleanCut k c.toConfig N → (∃ i, c.q ≤ c.D i) → (∀ g ≥ 1, ¬ CommonProg c.toConfig N g) →
    2 ≤ c.q → False

/-- **No common-step progression tips** along a clean cut (HIGHINTERVAL for `g = 1`, this half;
HIGHSPARSE for `g ≥ 2`, first half's `HighSparseStmt`). -/
def NoCommonProgStmt : Prop :=
  ∀ (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)), QInput F c → ∀ N : ℕ → ℤ,
    (∀ k : ℕ, ∀ᶠ n in Uf, CleanCut k (c n).toConfig (N n)) →
    ¬ ∀ᶠ n in Uf, ∃ g ≥ 1, CommonProg (c n).toConfig (N n) g

/-- Along `Uf`: `r₀ ≤ r` eventually (B1 `density_window`, statement). -/
theorem eventually_r_ge [PlanHyps] (F : FailSeq) (r₀ : ℤ) : ∀ᶠ n in Uf, r₀ ≤ F.r n :=
  (tendsto_atTop.1 (density_window F).2.2) r₀

/-- The three ingredients at one index, from the sequence data. -/
theorem exists_index [PlanHyps] (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hQ : QInput F c) (r₀ : ℤ)
    (P : ℕ → Prop) (hP : ∀ᶠ n in Uf, P n) :
    ∃ n, P n ∧ (letI := F.fact n; (c n).IsLiftOf (side (F.A n) (F.B n) (F.C n))) ∧
      r₀ ≤ trioR (F.A n) (F.B n) (F.C n) := by
  have h := (hP.and (hQ.1.lift.and (eventually_r_ge F r₀))).exists
  obtain ⟨n, hn, hl, hr⟩ := h
  exact ⟨n, hn, hl, hr⟩

theorem seamStmt_of_finite [PlanHyps] (h : SeamFinite) : SeamStmt := by
  rintro F c hQ ⟨N, hcut, -⟩ hneg
  obtain ⟨k, r₀, h⟩ := h
  obtain ⟨n, ⟨hc, hq⟩, hl, hr⟩ := exists_index F c hQ r₀ _ ((hcut k).and hneg)
  have := F.fact n
  exact h _ _ _ _ _ (N n) (F.extremal n) hl hr hc hq

theorem qoneStmt_of_finite [PlanHyps] (h : QoneFinite) (hP : NoCommonProgStmt) : QoneStmt := by
  rintro F c hQ ⟨N, hcut, hlow⟩ h1
  obtain ⟨k, r₀, h⟩ := h
  have hnp := hP F c hQ N hcut
  have hnot : ∀ᶠ n in Uf, ¬ ∃ g ≥ 1, CommonProg (c n).toConfig (N n) g := by
    rcases Ultrafilter.em (f := hyperfilter ℕ) (fun n => ∃ g ≥ 1, CommonProg (c n).toConfig (N n) g)
      with h' | h'
    · exact absurd h' hnp
    · exact h'
  obtain ⟨n, ⟨⟨⟨hc, hlo⟩, hnc⟩, hq⟩, hl, hr⟩ :=
    exists_index F c hQ r₀ _ ((((hcut k).and hlow).and hnot).and h1)
  have := F.fact n
  exact h _ _ _ _ _ (N n) (F.extremal n) hl hr hc hlo (fun g hg hcp => hnc ⟨g, hg, hcp⟩) hq

theorem qgeTwoStmt_of_finite [PlanHyps] (h : QgeTwoFinite) (hP : NoCommonProgStmt) : QgeTwoStmt := by
  rintro F c hQ ⟨N, hcut, hlow⟩ h2
  obtain ⟨k, r₀, h⟩ := h
  have hnp := hP F c hQ N hcut
  have hnot : ∀ᶠ n in Uf, ¬ ∃ g ≥ 1, CommonProg (c n).toConfig (N n) g := by
    rcases Ultrafilter.em (f := hyperfilter ℕ) (fun n => ∃ g ≥ 1, CommonProg (c n).toConfig (N n) g)
      with h' | h'
    · exact absurd h' hnp
    · exact h'
  obtain ⟨n, ⟨⟨⟨hc, hlo⟩, hnc⟩, hq⟩, hl, hr⟩ :=
    exists_index F c hQ r₀ _ ((((hcut k).and hlow).and hnot).and h2)
  have := F.fact n
  exact h _ _ _ _ _ (N n) (F.extremal n) hl hr hc hlo (fun g hg hcp => hnc ⟨g, hg, hcp⟩) hq

/-- **2.0** reduced to: the first half's `LimitFormsStmt`; QUARTERTRANSFER; the no-progression
statement; and the three finite statements of this half. -/
theorem no_halfTurn_of_finite [PlanHyps] (hA : LimitFormsStmt) (hQT : QuarterTransferStmt)
    (hP : NoCommonProgStmt) (hS : SeamFinite) (hQ1 : QoneFinite) (hQ2 : QgeTwoFinite)
    (F : FailSeq) : ¬ HalfTurn F :=
  no_halfTurn' hA hQT (seamStmt_of_finite hS) (qoneStmt_of_finite hQ1 hP)
    (qgeTwoStmt_of_finite hQ2 hP) F

end BridgePlan.HalfB
