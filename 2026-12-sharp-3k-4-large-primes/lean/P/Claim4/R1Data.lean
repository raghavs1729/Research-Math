import P.Claim4.R1

/-!
# (R1): the `b_D`-attaining data exist, and survive appending further pairs

* `Trio.BData T lj`: the data of `r1_of_data` for the pairs `lj`;
* `Trio.exists_BData`: they exist (`exists_rank_gMat_eq_bMax` at the generic point, maximal by `isMax_tauZ_gen`);
* `Trio.BData.append`: appending pairs `l₂` (directions `0` there) keeps them;
* `Trio.r1_of_BData`: (R1) of `Trio.RankHyps2` for such pairs.
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (T : Trio m₁ m₂ m₃)

/-- **the `b_D`-attaining data** for the pairs `lj` -/
def BData {N : ℕ} (lj : Fin N → Fin 3) : Prop :=
  ∃ (ρ : ℕ) (r₀ c₀ : Fin ρ → Idx m₁ m₂ m₃) (coef : Fin N → K1 m₁ m₂ m₃)
    (p q : Fin N → Idx m₁ m₂ m₃ → K1 m₁ m₂ m₃),
    ((contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).submatrix r₀ c₀).det ≠ 0 ∧
    (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).rank = ρ ∧
    (∀ j, p j ∈ onList (lj j)) ∧ (∀ j, q j ∈ onList (lj j)) ∧
    (Claim4.gMat (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen) r₀ c₀ coef
      (fun a => contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) (p a))
      (fun a => contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) (q a))).rank = T.bGen

/-- **the data exist** -/
theorem exists_BData : ∃ (N : ℕ) (lj : Fin N → Fin 3), T.BData lj := by
  classical
  set M := contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen
  obtain ⟨r₀, c₀, hδ⟩ := Circle.GenRank.exists_submatrix_det_ne_zero M
  have halt : Mᵀ = -M := by
    rw [show M = contr (altE fun i j k => (zGen : K1 m₁ m₂ m₃) ^ (-(T.K i j k))) xGen from rfl,
      contr_altE_transpose]
  obtain ⟨N, p, q, coef, hpq, hG⟩ := Claim4.exists_rank_gMat_eq_bMax (tri (T.tauZ (zGen : K1 m₁ m₂ m₃)))
    (contract (T.tauZ (zGen : K1 m₁ m₂ m₃))) (fun ξ => rfl) (fun ξ u => tri_altExtend_self₂₃ _ ξ u)
    T.isMax_tauZ_gen pairsD r₀ c₀ hδ (by rw [Fintype.card_fin]) halt
  choose lj hlj using hpq
  exact ⟨N, lj, M.rank, r₀, c₀, coef, p, q, hδ, rfl, fun j => (hlj j).1, fun j => (hlj j).2, hG⟩

/-- **appending pairs keeps the data** (directions `0` on the new pairs) -/
theorem BData.append {N₁ N₂ : ℕ} {l₁ : Fin N₁ → Fin 3} (h : T.BData l₁) (l₂ : Fin N₂ → Fin 3) :
    T.BData (Fin.append l₁ l₂) := by
  classical
  obtain ⟨ρ, r₀, c₀, coef, p, q, hδ, hρ, hp, hq, hG⟩ := h
  refine ⟨ρ, r₀, c₀, Fin.append coef (fun _ => 0), Fin.append p (fun _ => 0), Fin.append q (fun _ => 0),
    hδ, hρ, fun j => ?_, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact hp i
    · simp only [Fin.append_right]; exact (onList _).zero_mem
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact hq i
    · simp only [Fin.append_right]; exact (onList _).zero_mem
  · rw [← hG]
    congr 1
    simp only [Claim4.gMat]
    congr 3
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, zero_smul, Finset.sum_const_zero, add_zero]

/-- **(R1) of `Trio.RankHyps2`** for pairs carrying the `b_D`-attaining data -/
theorem r1_of_BData (MM : MatchedMinimum m₁ m₂ m₃) {N : ℕ} {lj : Fin N → Fin 3} (h : MM.T.BData lj) :
    ∃ L₁ q₁ : ℕ, 0 < q₁ ∧ ∀ L ≥ L₁, ∀ Q, ∀ [NeZero Q], q₁ ∣ Q → MM.T.GridOK Q →
      Generically fun c : Trio.SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) N → ℂ =>
        ∀ D : Claim4.Adapted (MM.T.secBase Q N (Trio.baseIn Q _ (digits MM Q) c))
            (MM.T.secDir Q N lj (Trio.dirIn Q _ (digits MM Q) lj c)),
          MM.T.bGen * 2 ^ N ≤ D.Γ.rank := by
  obtain ⟨ρ, r₀, c₀, coef, p, q, hδ, hρ, hp, hq, hG⟩ := h
  exact Trio.r1_of_data MM lj r₀ c₀ hδ hρ coef p q hp hq hG

end Trio

end Circle
