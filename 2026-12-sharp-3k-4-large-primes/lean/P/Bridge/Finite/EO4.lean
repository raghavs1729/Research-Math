import P.Bridge.Finite.EO3d

/-!
# Prop E0 (b): the odd case and the assembly

`EO.two_false`: two missing residues are impossible (coprime step, or the quotient cases).
`e0odd_proof`: `E0OddHyp` from Kneser and Lemma integer (`|2Λ| ∈ {m − 2, m − 1}`; `m − 1` gives few
runs by the cut). `propE0b_proof`: `PropE0b` from the integer consequence, the auxiliary B1 statement,
Kneser and Lemma integer.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace EO

variable {m a b : ℤ} {A B : Finset ℤ} (h : EO m a b A B)
include h

set_option maxHeartbeats 1600000 in
/-- Two missing residues are impossible. -/
theorem two_false (hK : KneserRes)
    (hD2 : ((resid ((A ∪ B) + (A ∪ B)) m).card : ℤ) = 2 * a - 1) : False := by
  have hm0 := h.mpos
  obtain ⟨q, q', hq0, hqm, hq'0, hq'm, hqq', hq, hq'⟩ := h.two_missing hD2
  have hqb : 0 ≤ q ∧ q < m := ⟨hq0, hqm⟩
  have hq'b : 0 ≤ q' ∧ q' < m := ⟨hq'0, hq'm⟩
  by_cases hg : Int.gcd ((q' - q) % m) m = 1
  · exact h.coprime_false hqb hq'b hqq' hq hq' hD2 hg
  have hg2 : 2 ≤ (Int.gcd ((q' - q) % m) m : ℤ) := by
    have : Int.gcd ((q' - q) % m) m ≠ 0 := by
      intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
    have : (Int.gcd ((q' - q) % m) m : ℤ) ≠ 1 := by exact_mod_cast hg
    omega
  obtain ⟨s, hs⟩ := h.one_end hqb hq'b hqq' hq hq' hD2
  obtain ⟨e, he⟩ := h.end_exists hqb hq'b hqq' hq hq' hD2
  have hsΛ : s ∈ cends (resid (A ∪ B) m) m ((q' - q) % m) := by rw [← hs e he]; exact he
  obtain ⟨hh3, hαU, hfull, hg0f⟩ := h.cls_data hqb hq'b hqq' hq hq' hD2 hs hsΛ hg2
  set g0 : ℤ := (Int.gcd ((q' - q) % m) m : ℤ) with hg0
  have hg0pos : 0 < g0 := by omega
  have hg0m : g0 ∣ m := Int.gcd_dvd_right _ _
  set U := resid (A ∪ B) g0 with hU
  set α := s % g0 with hα
  set F := U.erase α with hF
  have hUF : U = insert α F := (insert_erase hαU).symm
  have hFc : (F.card : ℤ) = U.card - 1 := by
    rw [hF, card_erase_of_mem hαU]
    have : 1 ≤ U.card := card_pos.2 ⟨α, hαU⟩
    push_cast; omega
  have hFfull : ∀ X ∈ F, (((resid (A ∪ B) m).filter (fun x => x % g0 = X)).card : ℤ) = m / g0 :=
    fun X hX => hfull X (mem_of_mem_erase hX) (ne_of_mem_erase hX)
  have hFU : ∀ X ∈ F, X ∈ U := fun X hX => mem_of_mem_erase hX
  have hFF : ∀ X ∈ F, ∀ Y ∈ F, (X + Y) % g0 ∈ U := fun X hX Y hY =>
    h.FF hqb hq'b hqq' hq hq' hD2 hg0pos hg0m hh3 (hFU X hX) (hFU Y hY) (hFfull X hX) (hFfull Y hY)
  have hPQ : ∀ X ∈ F, X ∈ resid A g0 ∧ X ∈ resid B g0 := fun X hX =>
    h.cls_PQ (by have := hFfull X hX; omega)
  have hsW : s ∈ A ∪ B := ((h.memΛ).1 (mem_filter.1 hsΛ).1).1
  have hαPQ : α ∈ resid A g0 ∨ α ∈ resid B g0 := by
    rcases mem_union.1 hsW with hsA | hsB
    · exact Or.inl (mem_resid.2 ⟨s, hsA, rfl⟩)
    · exact Or.inr (mem_resid.2 ⟨s, hsB, rfl⟩)
  rcases (show F.card = 0 ∨ F.card = 1 ∨ F.card = 2 ∨ 3 ≤ F.card by omega) with hf | hf | hf | hf
  · push_cast [hf] at hFc; omega
  · obtain ⟨X, hXe⟩ := card_eq_one.1 hf
    have hX : X ∈ F := by rw [hXe]; exact mem_singleton_self _
    have hXα : X ≠ α := ne_of_mem_erase hX
    exact h.f1_false (g0 := g0) (by push_cast [hf] at hFc; omega) hg0m
      (by show U = {X, α}; rw [hUF, hXe]; ext z; simp only [mem_insert, mem_singleton]; tauto) hXα
      (hPQ X hX).1 (hPQ X hX).2 hαPQ
  · obtain ⟨X1, X2, h12, hXe⟩ := card_eq_two.1 hf
    have hX1 : X1 ∈ F := by rw [hXe]; simp
    have hX2 : X2 ∈ F := by rw [hXe]; simp
    exact h.f2_false (g0 := g0) (by push_cast [hf] at hFc; omega) hg0m
      (by show U = {X1, X2, α}; rw [hUF, hXe]; ext z; simp only [mem_insert, mem_singleton]; tauto) h12
      (ne_of_mem_erase hX1) (ne_of_mem_erase hX2) (hFF X1 hX1 X1 hX1) (hFF X1 hX1 X2 hX2)
      (hFF X2 hX2 X2 hX2) (hPQ X1 hX1).1 (hPQ X2 hX2).1
  · exact fbig_false hK (g0 := g0) (α := α) (F := F) (by omega) hf
      (fun x hx => resid_bd hg0pos (hFU x hx))
      (fun X hX Y hY => by rw [← hUF]; exact hFF X hX Y hY)

end EO

/-- **The odd case** of Prop E0 (b). -/
theorem e0odd_proof (hK : KneserRes) (hAP : IntegerAP) : E0OddHyp := by
  intro m a b c A B ha hA hB h0A h0B hmA hmB hcA hcB hab hb1 hbc hT hm2 hgcd hAB hR hD hWc hnd hm
  have h : EO m a b A B := ⟨ha, hA, hB, h0A, h0B, hmA, hmB, hcA, hcB, hab, hb1, hT, hR, hWc, hnd,
    hm, hAB⟩
  have hbig := h.big hK
  have hcnt := h.count
  have hβ := betaR_nonneg' ((A ∪ B) + (A ∪ B)) m (resid (A ∪ B) m)
  rcases (show ((resid ((A ∪ B) + (A ∪ B)) m).card : ℤ) = 2 * a - 1 ∨
      ((resid ((A ∪ B) + (A ∪ B)) m).card : ℤ) = 2 * a by omega) with e | e
  · exact (h.two_false hK e).elim
  · exact h.one_miss hAP e

/-- **Prop E0 (b)** from the integer consequence, the auxiliary B1 statement, Kneser and Lemma
integer. -/
theorem propE0b_proof (hIC : IntConsHyp) (h3k4 : Int3k4Hyp) (hK : KneserRes) (hAP : IntegerAP) :
    PropE0b :=
  propE0b_of hIC h3k4 (e0odd_proof hK hAP)

end BridgePlan.Finite
