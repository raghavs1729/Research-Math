import P.Bridge.HalfB.Half7

/-!
# Block `HalfB`: Shape II, Proposition w8-S5, and `QgeTwoFinite`

* `shapeII`: Shape II (`α_a > q̂ = α_b = α_c`, `a = 1`, `e = 0`).
* `stage5`: **Proposition w8-S5**: the Stage 5 setting is contradictory (given `IntegerLemma`).
* `qgeTwoFinite_of`: **`QgeTwoFinite`** (with `k = 16`, `r₀ = 10`) from `IntegerLemma`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Local Config APz

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {K : Config p} {N : ℤ}

namespace S5

variable (hS : S5 K N)
include hS

/-- **Shape II.** -/
theorem shapeII (hI : IntegerLemma) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hxa : K.q + 1 < K.aa N a) (hyb : K.aa N b = K.q + 1) (hzc : K.aa N c = K.q + 1)
    (hA1 : K.Ap N = 1) (he : esum (K := K) = 0) : False := by
  have hq := hS.q2
  obtain ⟨-, hPb, hPc⟩ := hS.tail_a hab hbc hac (by omega) (by omega)
  have hAp : K.Ap N = K.Pp N a + K.Pp N b + K.Pp N c := by
    have := sum3 (fun i => K.Pp N i) hab hbc hac; simp only [Ap]; linarith
  have hPa : K.Pp N a = 1 := by omega
  have e0 : ∀ l, K.e l = 0 := by
    have := hS.e0 0; have := hS.e0 1; have := hS.e0 2
    simp only [esum] at he
    intro l; fin_cases l <;> simp <;> omega
  have ea := K.aa_eq N hab hbc hac
  have eb := K.aa_eq N hab.symm hac hbc
  have ec := K.aa_eq N hac.symm hab hbc.symm
  have nAB := hS.tm_ne hab hbc hac
  have nAC := hS.tm_ne hac hbc.symm hab
  have nBA := hS.tm_ne hab.symm hac hbc
  have nBC := hS.tm_ne hbc hac.symm hab.symm
  have nCA := hS.tm_ne hac.symm hab hbc.symm
  have nCB := hS.tm_ne hbc.symm hab.symm hac.symm
  have σ0 := sg_nonneg hS.hc a; have σ1 := sg_nonneg hS.hc b; have σ2 := sg_nonneg hS.hc c
  have d0 := d_nonneg (K := K) N a; have d1 := d_nonneg (K := K) N b
  have d2 := d_nonneg (K := K) N c
  have ea0 := e0 a; have eb0 := e0 b; have ec0 := e0 c
  have h2c := hS.two_clipped hI hab hbc hac (by omega) (by omega) (by omega)
  by_cases MAC : K.m b < K.t N c
  · have MAB : K.m c < K.t N b := by omega
    by_cases MBC : K.m a < K.t N c
    · by_cases MCB : K.m a < K.t N b
      · have pa := hS.pairc hab hbc hac MCB MBC
        by_cases MBA : K.m c < K.t N a
        · by_cases MCA : K.m b < K.t N a
          · exact hS.six he (fun V W hVW => by
              rcases fin3_cases hab hbc hac V with rfl | rfl | rfl <;>
              rcases fin3_cases hab hbc hac W with rfl | rfl | rfl <;> first | exact absurd rfl hVW |
                assumption)
          · have pb := hS.pairb hab.symm hac hbc MAC (by omega)
            have mb := hS.meet_b hac hbc.symm hab MAC
            rw [if_neg (by omega)] at mb
            have pc := hS.pairc hac.symm hab hbc.symm MBA MAB
            clear * - pa pb mb pc hPa hPb hPc hA1 ea0 eb0 ec0 σ0 σ1 σ2 d0 d1 d2; omega
        · have pc := hS.pairb hac.symm hab hbc.symm MAB (by omega)
          have mc := hS.meet_b hab hbc hac MAB
          rw [if_neg (by omega)] at mc
          by_cases MCA : K.m b < K.t N a
          · have pb := hS.pairc hab.symm hac hbc MCA MAC
            clear * - pa pb mc pc hPa hPb hPc hA1 ea0 eb0 ec0 σ0 σ1 σ2 d0 d1 d2; omega
          · have pb := hS.pairb hab.symm hac hbc MAC (by omega)
            have mb := hS.meet_b hac hbc.symm hab MAC
            rw [if_neg (by omega)] at mb
            clear * - pa pb mb mc pc hPa hPb hPc hA1 ea0 eb0 ec0 σ0 σ1 σ2 d0 d1 d2; omega
      · have pa := hS.pairb hab hbc hac MBC (by omega)
        have ma := hS.meet_b hbc hac.symm hab.symm MBC
        rw [if_neg (by omega)] at ma
        have pb := hS.pairb hab.symm hac hbc MAC (by omega)
        have mb := hS.meet_b hac hbc.symm hab MAC
        rw [if_neg (by omega)] at mb
        linarith
    · have MCB : K.m a < K.t N b := by omega
      have pa := hS.pairb hac hbc.symm hab MCB (by omega)
      have ma := hS.meet_b hbc.symm hab.symm hac.symm MCB
      rw [if_neg (by omega)] at ma
      have pc := hS.pairb hac.symm hab hbc.symm MAB (by omega)
      have mc := hS.meet_b hab hbc hac MAB
      rw [if_neg (by omega)] at mc
      linarith
  · have MBC : K.m a < K.t N c := by omega
    have MCB : K.m a < K.t N b := by omega
    exact hS.shapeII_neither hab hbc hac hxa hyb hzc hA1 hPb hPc he (by omega) (by omega) MBC MCB

/-- **Proposition w8-S5**: the Stage 5 setting is contradictory. -/
theorem stage5 (hI : IntegerLemma) : False := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image univ (fun i => K.aa N i) univ_nonempty
  have h1 : a ≠ j3 a := by fin_cases a <;> decide
  have h2 : j3 a ≠ k3 a := by fin_cases a <;> decide
  have h3 : a ≠ k3 a := by fin_cases a <;> decide
  have go : ∀ {b c : Fin 3}, a ≠ b → b ≠ c → a ≠ c → K.aa N c ≤ K.aa N b → False := by
    intro b c hab hbc hac hcb
    have hba := ha b (mem_univ _)
    obtain ⟨hy, he, halt⟩ := hS.tail hI hab hbc hac hba hcb
    rcases halt with ⟨hx, hz, hA⟩ | ⟨hx, hz, hA⟩
    · exact hS.shapeII hI hab hbc hac hx hy hz hA he
    · exact hS.shapeI hI hab hbc hac hx hy hz hA he
  rcases le_total (K.aa N (k3 a)) (K.aa N (j3 a)) with e | e
  · exact go h1 h2 h3 e
  · exact go h3 h2.symm h1 e

end S5

/-- **`QgeTwoFinite`** (TAILPRICE + CONTAINED + HALFTURN on a clean exact cut), with `k = 16`,
`r₀ = 10`, from the paper's Lemma integer. -/
theorem qgeTwoFinite_of [PlanHyps] (hI : IntegerLemma) : QgeTwoFinite := by
  refine ⟨16, 10, fun p _ A B C c N h hl hr hcut _ hnp hq2 => ?_⟩
  exact (s5_of h (by exact_mod_cast hr) c hl hcut hq2 hnp).stage5 hI

end BridgePlan.HalfB
