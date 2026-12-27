import P.Claim4.CountRoot
import P.Claim4.CountDim
import P.Claim4.CountU1b

/-!
# `count` proved, and claim (4)

* `Trio.rootVanish_of`: for pairs with the `b_D`- and the `g`-attaining data, when `g = b_D > b_E`, the list sums of
  all sections (both direction families) vanish at the run roots, generically (`rv_point` at the generic inputs
  where (R1), (U1), (R2), (L2), constant rank and `generic_simker` hold; the swapped family by exchanging the
  direction variables);
* **`countHyp_of_data`**: the field `count` (`CountHyp MM lj`) for such pairs (`countHyp_of_rootVanish`);
* **`claim4Open'_of`**, **`claim4_of_leaf`**: `Claim4Open' MM` and claim (4) (`Claim4Stmt MM.T`) from claim (1), the
  response-leaf facts and the scalar test, with pairs `Fin.append l_B l_G` (`exists_BData`, `exists_GData`).
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- exchanging the two directions of every pair in the coefficient variables -/
def Trio.swapVar (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (n₀ : ℕ) :
    Trio.SecVar Q R X0 n₀ → Trio.SecVar Q R X0 n₀ :=
  Sum.map id fun t => (t.1, 1 - t.2.1, t.2.2)

theorem Trio.swapVar_injective (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (n₀ : ℕ) :
    Function.Injective (Trio.swapVar Q R X0 n₀) := by
  intro a b h
  rcases a with a | ⟨j, k, i⟩ <;> rcases b with b | ⟨j', k', i'⟩ <;> simp [Trio.swapVar] at h ⊢
  · exact h
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, ?_, h3⟩
    have : (1 : Fin 2) - (1 - k) = 1 - (1 - k') := by rw [h2]
    simpa using this

theorem Trio.dirIn_swapVar (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) {n₀ : ℕ}
    (lj : Fin n₀ → Fin 3) (c : Trio.SecVar Q R X0 n₀ → ℂ) :
    Trio.dirIn Q R X0 lj (c ∘ Trio.swapVar Q R X0 n₀) = Trio.swapDir Q (Trio.dirIn Q R X0 lj c) := by
  funext j k
  fin_cases k <;> rfl

/-- **the vanishing at the run roots** for pairs with both data, when `g = b_D > b_E` -/
theorem Trio.rootVanish_of (MM : MatchedMinimum m₁ m₂ m₃) (hc1 : twoR MM.T = twoK MM.T + 2)
    (hsc : MM.T.ScalarTest) (hleaf : MM.T.LeafFacts) {n₀ : ℕ} {lj : Fin n₀ → Fin 3} (hB : MM.T.BData lj)
    (hG : MM.T.GData lj) :
    ∃ L₁ q₁ : ℕ, 0 < q₁ ∧ ∀ L ≥ L₁, MM.T.gGen = MM.T.bGen → MM.T.bEGen < MM.T.gGen →
      ∀ Q, ∀ [NeZero Q], q₁ ∣ Q → MM.T.GridOK Q → Trio.RootVanish Q MM L lj := by
  classical
  obtain ⟨L1, q1, hq1, hR1⟩ := Trio.r1_of_BData MM hB
  obtain ⟨L2, q2, hq2, hU1⟩ := Trio.u1_generic MM lj
  obtain ⟨L3, q3, hq3, hR2⟩ := Trio.r2_full MM hsc lj
  obtain ⟨L4, q4, hq4, hL2⟩ := Trio.l2_full MM hsc hG
  obtain ⟨LS, qS, hqS, hS⟩ := hsurj_of_sim MM
  refine ⟨L1 + L2 + L3 + L4 + LS, q1 * q2 * q3 * q4 * qS, by positivity, fun L hL hgb hbg Q _ hq ok => ?_⟩
  have d1 : q1 ∣ Q := dvd_trans ⟨q2 * q3 * q4 * qS, by ring⟩ hq
  have d2 : q2 ∣ Q := dvd_trans ⟨q1 * q3 * q4 * qS, by ring⟩ hq
  have d3 : q3 ∣ Q := dvd_trans ⟨q1 * q2 * q4 * qS, by ring⟩ hq
  have d4 : q4 ∣ Q := dvd_trans ⟨q1 * q2 * q3 * qS, by ring⟩ hq
  have dS : qS ∣ Q := dvd_trans ⟨q1 * q2 * q3 * q4, by ring⟩ hq
  set R := ⌊MM.T.A.mass * Q⌋₊ - L
  have hsurj := hS L (by omega) Q dS
  obtain ⟨r₀, c₀, coef, vG, wG, hδG, hvE, hvL, hwL, hGG⟩ := hG
  have hGU : ∀ ε : Aux n₀, MM.T.gGen ≤ ((MM.T.GU lj (Claim4.sgnAux ε) r₀ c₀).map
      (algebraMap (Trio.RS m₁ m₂ m₃ n₀) (FractionRing (Trio.RS m₁ m₂ m₃ n₀)))).rank := fun ε =>
    MM.T.le_rank_GU lj r₀ c₀ coef vG wG hvE hvL hwL hGG _ (fun j => by
      simp only [Claim4.sgnAux]; split_ifs <;> norm_num)
  have h₁ : 0 < m₁ := by have := MM.counts.1; omega
  have h₂ : 0 < m₂ := by have := MM.counts.2.1; omega
  have h₃ : 0 < m₃ := by have := MM.counts.2.2; omega
  have hgen : Generically fun c : Trio.SecVar Q R (digits MM Q) n₀ → ℂ =>
      MM.T.RootVanishAt Q R n₀ lj (Trio.baseIn Q R (digits MM Q) c) (Trio.dirIn Q R (digits MM Q) lj c) := by
    refine ((((((MM.T.exists_adapted_generic Q R (digits MM Q) n₀ lj).and
      (hR1 L (by omega) Q d1 ok)).and (hU1 L (by omega) Q d2 ok)).and
      ((hcr_generic MM hsc Q R ok hsurj n₀).comp' Sum.inl Sum.inl_injective)).and
      (hR2 L (by omega) Q d3 ok)).and ((hL2 L (by omega) Q d4 ok).and
      (((generic_btest MM Q R hsurj).comp' Sum.inl Sum.inl_injective).and
      (Trio.generic_simker MM Q R lj hc1 hsc hleaf h₁ h₂ h₃ hbg hsurj r₀ c₀ hδG hGU)))).mono
      fun c ⟨⟨⟨⟨⟨hD, hβ1⟩, hβ2⟩, hcr⟩, hR2c⟩, hL2c, hc, hsk⟩ => ?_
    intro Y hY e s hs
    obtain ⟨D⟩ := hD (Trio.dirIn Q R (digits MM Q) lj c) (Trio.dirIn_mem Q MM R lj c)
    have hβ : D.Γ.rank = MM.T.gGen * 2 ^ n₀ := by
      rw [hgb]; exact le_antisymm (hβ2 _ D) (hβ1 D)
    have hγ : ∀ s ∈ Srun Q R, ∀ (m : ℕ) (b : Fin m → Idx m₁ m₂ m₃ × Aux n₀) (hb : Function.Injective b),
        (((MM.T.N1 Q (Grid.ell Q s) n₀ (Trio.baseIn Q R (digits MM Q) c)).submatrix b b).map
          (eval (Grid.ell Q s))).det ≠ 0 →
        m = ((MM.T.N1 Q (Grid.ell Q s) n₀ (Trio.baseIn Q R (digits MM Q) c)).map (eval (Grid.ell Q s))).rank →
          Trio.gamRoot Q MM.T (Grid.ell Q s) lj (Trio.baseIn Q R (digits MM Q) c)
            (Trio.dirIn Q R (digits MM Q) lj c) b hb = MM.T.gGen * 2 ^ n₀ :=
      fun s hs m b hb hd hm => le_antisymm (hR2c s hs m b hb hd hm) (hL2c s hs m b hb hd hm)
    exact Trio.rv_point MM Q ok R hsc lj r₀ c₀ c hc hsk D hβ hcr hγ s hs Y hY.1 e
  refine (hgen.and (hgen.comp' (Trio.swapVar Q R (digits MM Q) n₀) (Trio.swapVar_injective Q R _ n₀))).mono
    fun c ⟨h1, h2⟩ => ⟨h1, ?_⟩
  rw [Trio.dirIn_swapVar] at h2
  exact h2

/-- **the field `count`** for pairs with both data -/
theorem countHyp_of_data (MM : MatchedMinimum m₁ m₂ m₃) (hc1 : twoR MM.T = twoK MM.T + 2)
    (hsc : MM.T.ScalarTest) (hleaf : MM.T.LeafFacts) {n₀ : ℕ} {lj : Fin n₀ → Fin 3} (hB : MM.T.BData lj)
    (hG : MM.T.GData lj) : CountHyp MM lj :=
  countHyp_of_rootVanish MM lj (Trio.rootVanish_of MM hc1 hsc hleaf hB hG)

/-- **`Claim4Open'` holds** (from claim (1), the leaf facts and the scalar test) -/
theorem claim4Open'_of (MM : MatchedMinimum m₁ m₂ m₃) (hc1 : twoR MM.T = twoK MM.T + 2)
    (hsc : MM.T.ScalarTest) (hleaf : MM.T.LeafFacts) : Claim4Open' MM := by
  obtain ⟨N₁, l₁, hB⟩ := MM.T.exists_BData
  obtain ⟨N₂, l₂, hG⟩ := MM.T.exists_GData
  have hB' := Trio.BData.append MM.T hB l₂
  have hG' := Trio.GData.prepend MM.T l₁ hG
  exact ⟨N₁ + N₂, Fin.append l₁ l₂, hB', countHyp_of_data MM hc1 hsc hleaf hB' hG'⟩

/-- **claim (4)** from claim (1), the response-leaf facts and the scalar test -/
theorem claim4_of_leaf (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (hleaf : MM.T.LeafFacts) (hsc : MM.T.ScalarTest) : Claim4Stmt MM.T :=
  claim4_of_open' MM hc1 hleaf hsc (claim4Open'_of MM hc1.1 hsc hleaf)

end Circle
