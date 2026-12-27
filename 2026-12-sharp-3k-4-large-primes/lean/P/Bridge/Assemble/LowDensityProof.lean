import P.Bridge.Assemble.LowDensityHyps
import LowDensity.LargePrime.T63
import LowDensity.LargePrime.Criterion
import LowDensity.LargePrime.Removal
import LowDensity.LargePrime.Sizes
import LowDensity.MainZ
import LowDensity.Int.Main

/-!
# `LowDensityHyps` proved from the low-density library

The library uses the namespace `LowDensityLib` because
`Bridge/Defs.lean` and `Bridge/Statement.lean` copy its definitions under the original names. The two copies of each
definition are definitionally equal; for the structure `Extremal` the equivalence is `extremal_iff`.
`BalanceCovers` is not exported by the library: `balanceCovers_lib` repeats Steps 1–4 of its `Extremal.crit43_refined`.
-/

open Finset

namespace BridgePlan.Assemble

variable {p : ℕ} [Fact p.Prime]

theorem extremal_iff {A B C : Finset (ZMod p)} :
    LowDensity.Extremal A B C ↔ LowDensityLib.Extremal A B C :=
  ⟨fun h => ⟨h.bad, h.least, h.greatest⟩, fun h => ⟨h.bad, h.least, h.greatest⟩⟩

section
open LowDensityLib

/-- The covers inside `LowDensityLib.Extremal.crit43_refined` (Theorem 4.3 there, Steps 1, 3, 4). -/
theorem covers_lib {A B C A' B' C' : Finset (ZMod p)} (hE : LowDensityLib.Extremal A B C) (h : ℕ)
    (hav : LowDensityLib.Avoids A' B' C')
    (lA : (A \ A').card ≤ h) (lB : (B \ B').card ≤ h) (lC : (C \ C').card ≤ h)
    (gA : A.card + 3 * h + 1 ≤ A'.card) (gB : B.card + 3 * h + 1 ≤ B'.card)
    (gC : C.card + 3 * h + 1 ≤ C'.card) :
    ∃ d : ZMod p, d ≠ 0 ∧
      LowDensityLib.CoveredBy d (A.card + LowDensityLib.trioR A B C + 2 * h + 1) A ∧
      LowDensityLib.CoveredBy d (B.card + LowDensityLib.trioR A B C + 2 * h + 1) B ∧
      LowDensityLib.CoveredBy d (C.card + LowDensityLib.trioR A B C + 2 * h + 1) C := by
  classical
  have H : LowDensityLib.IntThreeKFour := intThreeKFour
  have hbad := hE.bad
  obtain ⟨hA, hB, hC, havABC, cA, cB, cC⟩ := hbad.1
  have dA := LowDensityLib.delta_nonneg (LowDensityLib.trioR A B C) A B C
  have dB := LowDensityLib.delta_nonneg (LowDensityLib.trioR A B C) B A C
  have dC := LowDensityLib.delta_nonneg (LowDensityLib.trioR A B C) C A B
  have hr : LowDensityLib.trioR A B C = (p : ℤ) - A.card - B.card - C.card := rfl
  have hA'ne : A'.Nonempty := Finset.card_pos.mp (by omega)
  have hB'ne : B'.Nonempty := Finset.card_pos.mp (by omega)
  have hC'ne : C'.Nonempty := Finset.card_pos.mp (by omega)
  have hrs1 := LowDensityLib.trioR_ge_neg_one hA'ne hB'ne hC'ne hav
  have hrs : LowDensityLib.trioR A' B' C' = (p : ℤ) - A'.card - B'.card - C'.card := rfl
  have hlt : LowDensityLib.trioR A' B' C' < LowDensityLib.trioR A B C := by omega
  have hadm' : LowDensityLib.Admissible A' B' C' := by
    refine ⟨hA'ne, hB'ne, hC'ne, hav, ?_, ?_, ?_⟩
    · have := LowDensityLib.delta_le_one (LowDensityLib.trioR A' B' C') A' B' C'; omega
    · have := LowDensityLib.delta_le_one (LowDensityLib.trioR A' B' C') B' A' C'; omega
    · have := LowDensityLib.delta_le_one (LowDensityLib.trioR A' B' C') C' A' B'; omega
  have hsol : LowDensityLib.Solved (LowDensityLib.trioR A' B' C') A' B' C' := by
    by_contra hns
    have := hE.least A' B' C' ⟨hadm', hns⟩
    omega
  obtain ⟨d, hd, ⟨aA, nA, hnA, hA'c⟩, ⟨aB, nB, hnB, hB'c⟩, ⟨aC, nC, hnC, hC'c⟩⟩ := hsol
  have havBAC : LowDensityLib.Avoids B A C := fun b hb a ha c hc h0 =>
    havABC a ha b hb c hc (by linear_combination h0)
  have havCAB : LowDensityLib.Avoids C A B := fun c hc a ha b hb h0 =>
    havABC a ha b hb c hc (by linear_combination h0)
  have hav2 : LowDensityLib.Avoids B' A' C' := fun b hb a ha c hc h0 =>
    hav a ha b hb c hc (by linear_combination h0)
  have hav3 : LowDensityLib.Avoids C' A' B' := fun c hc a ha b hb h0 =>
    hav a ha b hb c hc (by linear_combination h0)
  obtain ⟨eA, NA, hNA, hAN⟩ := crit43_step4 H hd hB'c hC'c hA havABC hav h (LowDensityLib.trioR A B C)
    (LowDensityLib.trioR A' B' C') hr hrs hrs1 (by omega) (by omega) (by omega) lB lC gA gB gC hnB hnC
  obtain ⟨eB, NB, hNB, hBN⟩ := crit43_step4 H hd hA'c hC'c hB havBAC hav2 h (LowDensityLib.trioR A B C)
    (LowDensityLib.trioR A' B' C') (by omega) (by omega) hrs1 (by omega) (by omega) (by omega) lA lC gB gA
    gC hnA hnC
  obtain ⟨eC, NC, hNC, hCN⟩ := crit43_step4 H hd hA'c hB'c hC havCAB hav3 h (LowDensityLib.trioR A B C)
    (LowDensityLib.trioR A' B' C') (by omega) (by omega) hrs1 (by omega) (by omega) (by omega) lA lB gC gA
    gB hnA hnB
  exact ⟨d, hd, ⟨eA, NA, by omega, hAN⟩, ⟨eB, NB, by omega, hBN⟩, ⟨eC, NC, by omega, hCN⟩⟩

end

/-- **`LowDensityHyps`, proved.** -/
theorem lowDensityHyps : LowDensityHyps where
  prop211 := fun p _ => LowDensityLib.prop211_of_published' (p := p)
    (LowDensityLib.prop211Published_of_int LowDensityLib.intThreeKFour)
  intThreeKFour := LowDensityLib.intThreeKFour
  trioT63 := ⟨LowDensityLib.p0T63, fun p _ hp A B C h h63 => LowDensityLib.trio_T63 hp A B C h h63⟩
  removal := fun κ hκ => ⟨27 * SimpleGraph.triangleRemovalBound (κ / 27), by
      have := SimpleGraph.triangleRemovalBound_pos (ε := κ / 27) (by positivity)
      positivity, fun p _ A₁ A₂ A₃ hT => LowDensityLib.removal_zmod κ hκ A₁ A₂ A₃ hT⟩
  balanceCovers := fun p _ A B C A' B' C' h hE hav lA lB lC gA gB gC => by
    have hE' := extremal_iff.1 hE
    obtain ⟨d, hd, c1, c2, c3⟩ := covers_lib hE' h hav lA lB lC gA gB gC
    exact ⟨d, hd, c1, c2, c3, hE'.finite_criterion h hav lA lB lC gA gB gC⟩
  lowDensity := fun p _ A B C h1 h2 => LowDensityLib.trio_lowDensity_unconditional A B C h1 h2
  smallSides := fun ε h0 h1 => ⟨LowDensityLib.p0B ε, fun p _ hp A B C h hab hbc =>
    (extremal_iff.1 h).small_sides hab hbc ε h0 h1 hp⟩

end BridgePlan.Assemble

#print axioms BridgePlan.Assemble.lowDensityHyps
