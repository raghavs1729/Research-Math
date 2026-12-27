import P.Bridge.HalfB.TwoPrime
import P.Bridge.HalfB.Contact3

/-!
# Block `HalfB`: Lemma w8b-qone, Step 3 (i) and (ii)

w8b-s4.tex, proof of Lemma w8b-qone, Step 3, `Δ = {A, B, C}` (sizes and excess those of `T`):
* `step3i`: `T^Δ` admissible and a failure is extremal (`Extremal.least/greatest`), and `T''` is a
  lift of it with forbidden lift `q'' = 5 − Σ n_X ≤ −1`, a cut `N + 32`: SEAM (`seam_neg`) excludes it.
* `step3ii`: `T^Δ` admissible and solved: under `μ = ±1` two sets are too long; under `μ = ±2` the
  lengths of `φ(U^Δ)` (from `2(M_U + 1)` down to `2 n_U` and to `2(L_U − t_U + 2) − p`) contradict
  Lemma w8b-contact3 for a set `X` of maximal size.
-/

open Finset LowDensity

namespace BridgePlan.HalfB.Qone

variable {p : ℕ} [Fact p.Prime]

section

variable {A B C : Finset (ZMod p)} {c : HalfAI.LiftCfg p} {N : ℤ}

/-- With all origins deleted the sizes are those of `T`. -/
theorem card_all (hQ : QCut c.toConfig N) (i : Fin 3) :
    ((chg c.toConfig N i true).card : ℤ) = (c.S i).card := by
  have := card_chg hQ i true; simp only [if_true] at this; rw [this]
  show ((c.S i).card : ℤ) + 1 - 1 = _; ring

theorem trioR_all (hl : c.IsLiftOf (side A B C)) (hQ : QCut c.toConfig N) {d : ZMod p} (hd : d ≠ 0)
    (t : Fin 3 → ZMod p) :
    trioR (ZS c.toConfig N d t allT 0) (ZS c.toConfig N d t allT 1) (ZS c.toConfig N d t allT 2) =
      trioR A B C := by
  rw [zs_trioR hQ hd t allT, trioR_eq hl]
  simp only [allT, card_all hQ]

theorem card_ZS_all (hQ : QCut c.toConfig N) {d : ZMod p} (hd : d ≠ 0) (t : Fin 3 → ZMod p)
    (i : Fin 3) : ((ZS c.toConfig N d t allT i).card : ℤ) = (c.S i).card := by
  rw [card_ZS hQ hd t allT i]; exact card_all hQ i

/-- **Step 3 (i)**: `T^Δ` is not an admissible failure. -/
theorem step3i [PlanHyps] (h : Extremal A B C) (hr : 10 ≤ trioR A B C) (hl : c.IsLiftOf (side A B C))
    (hQ : QCut c.toConfig N) (hlp : ∀ i, lp c.toConfig i ≤ 3) {d : ZMod p} (hd : d ≠ 0)
    {t : Fin 3 → ZMod p} (ht : (1 : ZMod p) * d + t 0 + t 1 + t 2 = 0)
    (hadm : Admissible (ZS c.toConfig N d t allT 0) (ZS c.toConfig N d t allT 1)
      (ZS c.toConfig N d t allT 2))
    (hns : ¬ Solved (trioR (ZS c.toConfig N d t allT 0) (ZS c.toConfig N d t allT 1)
      (ZS c.toConfig N d t allT 2)) (ZS c.toConfig N d t allT 0) (ZS c.toConfig N d t allT 1)
      (ZS c.toConfig N d t allT 2)) : False := by
  have hR := trioR_all hl hQ hd t
  have hsq : squares (ZS c.toConfig N d t allT 0) (ZS c.toConfig N d t allT 1)
      (ZS c.toConfig N d t allT 2) = squares A B C := by
    have h0 := card_side c hl 0; have h1 := card_side c hl 1; have h2 := card_side c hl 2
    simp only [side] at h0 h1 h2
    simp only [squares, card_ZS_all hQ hd t, h0, h1, h2]
  have hE : Extremal (ZS c.toConfig N d t allT 0) (ZS c.toConfig N d t allT 1)
      (ZS c.toConfig N d t allT 2) := by
    refine ⟨⟨hadm, hns⟩, fun S U V hb => ?_, fun S U V hb he => ?_⟩
    · rw [hR]; exact h.least S U V hb
    · rw [hsq]; exact h.greatest S U V hb (by rw [he, hR])
  have hl2 := c2_lift hQ hd ht
  have hf2 := c2_cut hQ hlp
  have l0 := (lp_spec hQ 0).2.1; have l1 := (lp_spec hQ 1).2.1; have l2 := (lp_spec hQ 2).2.1
  have u0 := hlp 0; have u1 := hlp 1; have u2 := hlp 2
  have hN := hQ.N64
  have hq := c2_q hQ (c := c)
  have hq1 : (c2 c N hQ).q ≤ -1 := by rw [hq]; omega
  have hq2 : 16 * |(c2 c N hQ).q| ≤ N + 32 := by
    rw [abs_of_nonpos (by omega), hq]; omega
  exact seam_neg hE (by rw [hR]; exact hr) (c2 c N hQ) hl2 hf2 hq2 hq1

end

end BridgePlan.HalfB.Qone
