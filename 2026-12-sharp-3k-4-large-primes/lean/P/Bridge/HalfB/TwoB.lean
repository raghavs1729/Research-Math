import P.Bridge.HalfB.TwoA

/-!
# Block `HalfB`: Lemma w8b-twosides, the budgets

w8b-s4.tex, Lemma w8b-twosides, "Budgets". At a cut `N` with the window conditions, for each side `V`:
`ε_V = d_V − h_V + 1`, `β'_V = e_V + ε_j + ε_k`, `r_V = |V ∩ [0, −m_V − 1]|`,
`λ_V = P_V + m_V + r_V − |F_V|`, `θ_V = |F_V| − (h_j + h_k − 1)`:
* `oA`: `D_V = 1 + 2q + 2h_V − P_V − ΣP − β'_V` (from SEAM (2), `m_identity`);
* `lam_nonneg`: `λ_V ≥ 0` (`s ↦ s − m_V` maps `F_V` into the non-elements of `V` in `[−m_V, N − m_V]`);
* `oB`: `Σ (β' + θ + λ) + 3 ΣP − Σ r = 6 + 3q`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.Config

variable {p : ℕ} (K : Config p)

def eps (n : ℤ) (V : Fin 3) : ℤ := K.d n V - K.h n V + 1
def bet (n : ℤ) (V : Fin 3) : ℤ := K.e V + K.eps n (j3 V) + K.eps n (k3 V)
def rr (V : Fin 3) : ℤ := ((K.S V).filter (fun x => x ≤ -K.m V - 1)).card
def lam (n : ℤ) (V : Fin 3) : ℤ := K.P n V + K.m V + K.rr V - (K.FF n V).card

variable {K}

/-- **(w8b-oA)**. -/
theorem oA {n : ℤ} (hw : K.Window n) (V : Fin 3) :
    K.D V = 1 + 2 * K.q + 2 * K.h n V - K.P n V - K.Ptot n - K.bet n V := by
  have hm := K.m_identity hw V
  have hU := U_eq (K := K) n V
  have : K.D V = K.m V + K.q := by simp [m]
  simp only [bet, eps] at *
  linarith

/-- `λ_V ≥ 0`. -/
theorem lam_nonneg {n : ℤ} (hn : 0 ≤ n) (V : Fin 3) (hF : ∀ s ∈ K.FF n V, s ≤ n) :
    0 ≤ K.lam n V := by
  classical
  -- `F_V` injects into the non-elements of `V` in `[−m_V, n − m_V]`
  have h1 : (K.FF n V).card ≤ ((Icc (-K.m V) (n - K.m V)) \ K.S V).card := by
    apply card_le_card_of_injOn (fun s => s - K.m V)
    · intro s hs
      have hs' := mem_coe.1 hs
      have := FF_nonneg hs'; have := hF s hs'
      simp only [mem_coe, mem_sdiff, mem_Icc]
      exact ⟨⟨by omega, by omega⟩, FF_hole hs'⟩
    · intro a _ b _ e; simp only at e; linarith
  have hsub_nonneg : ∀ x ∈ K.S V, 0 ≤ x := fun x hx => (mem_Icc.1 (K.sub V hx)).1
  -- count the non-elements
  have h2 : (((Icc (-K.m V) (n - K.m V)) \ K.S V).card : ℤ) ≤ K.P n V + K.m V + K.rr V := by
    rcases le_or_gt 0 (K.m V) with hm | hm
    · have hcov : (Icc (-K.m V) (n - K.m V)) \ K.S V ⊆ Icc (-K.m V) (-1) ∪ ((Icc 0 (n - K.m V)) \ K.S V) := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
        rw [mem_Icc] at hx1
        rcases lt_or_ge x 0 with h | h
        · exact mem_union_left _ (mem_Icc.2 ⟨hx1.1, by omega⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨mem_Icc.2 ⟨h, hx1.2⟩, hx2⟩)
      have := (card_le_card hcov).trans (card_union_le _ _)
      rw [Int.card_Icc] at this
      have e : ((-1 + 1 - -K.m V).toNat : ℤ) = K.m V := by rw [Int.toNat_of_nonneg (by omega)]; ring
      have hr : 0 ≤ K.rr V := by unfold rr; positivity
      unfold P
      have : (((Icc (-K.m V) (n - K.m V)) \ K.S V).card : ℤ) ≤ ((-1 + 1 - -K.m V).toNat : ℤ) +
          (((Icc 0 (n - K.m V)) \ K.S V).card : ℤ) := by exact_mod_cast this
      linarith
    · -- `m_V < 0`: the non-elements of `[−m_V, n − m_V]` are those of `[0, n − m_V]` minus those below
      have hsub : (Icc 0 (-K.m V - 1)) \ K.S V ⊆ (Icc 0 (n - K.m V)) \ K.S V := by
        intro x hx; obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx; rw [mem_Icc] at hx1
        exact mem_sdiff.2 ⟨mem_Icc.2 ⟨hx1.1, by omega⟩, hx2⟩
      have hdiff : (Icc (-K.m V) (n - K.m V)) \ K.S V =
          ((Icc 0 (n - K.m V)) \ K.S V) \ ((Icc 0 (-K.m V - 1)) \ K.S V) := by
        ext x; by_cases hx : x ∈ K.S V <;> simp only [mem_sdiff, mem_Icc, hx, not_true_eq_false,
          not_false_eq_true, and_true, and_false, true_and, not_and, not_le] <;> omega
      have hlow : (((Icc 0 (-K.m V - 1)) \ K.S V).card : ℤ) = -K.m V - K.rr V := by
        have h1 := card_sdiff_add_card_inter (Icc 0 (-K.m V - 1)) (K.S V)
        have h2 : Icc 0 (-K.m V - 1) ∩ K.S V = (K.S V).filter (fun x => x ≤ -K.m V - 1) := by
          ext x; simp only [mem_inter, mem_Icc, mem_filter]
          constructor
          · rintro ⟨⟨-, h⟩, hx⟩; exact ⟨hx, h⟩
          · rintro ⟨hx, h⟩; exact ⟨⟨hsub_nonneg x hx, h⟩, hx⟩
        rw [h2, Int.card_Icc] at h1
        unfold rr
        have : ((-K.m V - 1 + 1 - 0).toNat : ℤ) = -K.m V := by rw [Int.toNat_of_nonneg (by omega)]; ring
        omega
      rw [hdiff, card_sdiff_of_subset hsub]
      rw [Nat.cast_sub (card_le_card hsub), hlow]
      unfold P; linarith
  unfold lam
  have : ((K.FF n V).card : ℤ) ≤ (((Icc (-K.m V) (n - K.m V)) \ K.S V).card : ℤ) := by exact_mod_cast h1
  linarith

/-- **(w8b-oB)**. -/
theorem oB {n : ℤ} (hw : K.Window n) :
    (K.bet n 0 + K.th n 0 + K.lam n 0) + (K.bet n 1 + K.th n 1 + K.lam n 1) +
      (K.bet n 2 + K.th n 2 + K.lam n 2) + 3 * K.Ptot n - (K.rr 0 + K.rr 1 + K.rr 2) = 6 + 3 * K.q := by
  have a0 := oA hw 0; have a1 := oA hw 1; have a2 := oA hw 2
  simp only [th, lam, bet, eps, Ptot, m, j3, k3, Fin.isValue] at *
  simp only [Fin.reduceAdd] at *
  linarith

end BridgePlan.HalfB.Config
