import P.Bridge.FiniteStatements

/-!
# Runs of finite sets of integers and their reductions (2.3f)

* `runs_le_zruns_proof`: runs of a reduction (w4b, Lemma `lem:w4b-runs`,
  first half). The proof needs neither `n < p` nor `d ≤ n`: every run start of the reduction is the
  image of a run start of the integer set.
* `zruns_eq_ends`: run starts and run ends of a finite set of integers are equinumerous.
-/

open Finset

namespace BridgePlan.Finite

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- Run starts of the reduction are images of run starts of the integer set. -/
theorem runs_image_le (X' : Finset ℤ) (d : ℤ) :
    runs (X'.image (fun z : ℤ => (z : ZMod p))) (d : ZMod p) ≤ zruns X' d := by
  classical
  unfold runs zruns
  refine le_trans (card_le_card (t := (X'.filter (fun x => x - d ∉ X')).image
    (fun z : ℤ => (z : ZMod p))) ?_) card_image_le
  intro y hy
  simp only [mem_filter, mem_image] at hy ⊢
  obtain ⟨⟨x, hx, rfl⟩, hnot⟩ := hy
  refine ⟨x, ⟨hx, fun hxd => hnot ⟨x - d, hxd, by push_cast; ring⟩⟩, rfl⟩

/-- Reduction modulo `p` does not increase the number of runs. -/
theorem runs_le_zruns_proof (X' : Finset ℤ) (n : ℕ) (_hn : n < p) (_hX' : ∀ x ∈ X', 0 ≤ x ∧ x ≤ n)
    (d : ℕ) (_hd : 1 ≤ d) (_hdn : d ≤ n) :
    runs (X'.image (fun z : ℤ => (z : ZMod p))) (d : ZMod p) ≤ zruns X' d := by
  have := runs_image_le (p := p) X' (d : ℤ)
  simpa using this

/-- Run ends in direction `d`. -/
def zends (X : Finset ℤ) (d : ℤ) : ℕ := (X.filter (fun x => x + d ∉ X)).card

/-- Points with a successor at distance `d`. -/
def zpairs (X : Finset ℤ) (d : ℤ) : Finset ℤ := X.filter (fun x => x + d ∈ X)

theorem card_zpairs_add_zends (X : Finset ℤ) (d : ℤ) : (zpairs X d).card + zends X d = X.card := by
  unfold zpairs zends
  exact card_filter_add_card_filter_not _

theorem zruns_eq_zends (X : Finset ℤ) (d : ℤ) : zruns X d = zends X d := by
  classical
  have h1 : (X.filter (fun x => x - d ∈ X)).card = (zpairs X d).card := by
    refine card_bij (fun x _ => x - d) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, zpairs] at hx ⊢
      exact ⟨hx.2, by simpa using hx.1⟩
    · intro x _ y _ h; simpa using h
    · intro y hy
      simp only [mem_filter, zpairs] at hy
      exact ⟨y + d, by simp [hy.1, hy.2], by ring⟩
  have h2 := card_filter_add_card_filter_not (s := X) (fun x => x - d ∈ X)
  have h3 := card_zpairs_add_zends X d
  unfold zruns
  omega

end BridgePlan.Finite
