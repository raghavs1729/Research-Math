import P.Linalg.LocalTest
import P.Linalg.Specialize

/-!
# Linalg/Claim1 — B2.4, claim (1) (PROOF.md l.111–141)

At the generic point `v = genE` of `E` (over `ℂ(x)`): the local test reaches
`2k + 2j + 2⌊(3−j)/2⌋` (B2.1), is at most `2r` (B2.2) and `2r ≤ 2k + 2` (B2.3, hypothesis
`UnitaryRankBound`). So `j = 0` and `2r = 2k + 2`.
-/

open Matrix Module

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

theorem genE_mem (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃) ∈ zeroSum := by
  simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
  intro l
  have : CharZero (Kx m₁ m₂ m₃) := charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  set s := Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l)
  have hs : s.Nonempty := ⟨rep h₁ h₂ h₃ l, by simp [s, listOf_rep]⟩
  have hcard : ((s.card : ℕ) : Kx m₁ m₂ m₃) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
  show ∑ v ∈ s, genE v = 0
  have : ∀ v ∈ s, (genE v : Kx m₁ m₂ m₃) =
      genPt v - (∑ w ∈ s, genPt w) / (s.card : Kx m₁ m₂ m₃) := by
    intro v hv
    have hl : listOf v = l := (Finset.mem_filter.1 hv).2
    simp only [genE, s, hl]
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- **B2.4 = claim (1)** -/
theorem claim1_proof : Claim1Stmt := by
  intro hU m₁ m₂ m₃ MM
  obtain ⟨c₁, c₂, c₃⟩ := MM.counts
  have h₁ : 0 < m₁ := by omega
  have h₂ : 0 < m₂ := by omega
  have h₃ : 0 < m₃ := by omega
  have hv := genE_mem h₁ h₂ h₃
  have hloc := localTest_rank_proof MM.T genE hv h₁ h₂ h₃
  have hle : sSup {n | ∃ p, n = (contract (MM.T.Sexp (F := Kx m₁ m₂ m₃)) genE +
      contract Jform p).rank} ≤ twoR MM.T := by
    apply csSup_le
    · exact ⟨_, 0, rfl⟩
    rintro n ⟨p, rfl⟩
    exact localTest_le_twoR_gen_proof MM.T genE p hv
  rw [hloc] at hle
  have hUb := hU MM
  have hk : restrictRank (contract (MM.T.Sexp (F := Kx m₁ m₂ m₃)) genE) zeroSum = twoK MM.T := rfl
  rw [hk] at hle
  constructor <;> omega

end Circle
