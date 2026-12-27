import P.Bridge.Windows.AboveExt

/-!
# Above four: proof of `MainStmt` (w5, proof of `prop:above4grid` from Lemma exterior)

`arcA`: for tight spans with `min(a,b) < 2` and `E < 1`, `A_*` lies in an arc of length `≤ 2`:
if `E = 0`, Lemma exterior and the support of `B` at `0` and `b` leave no exterior point; if `E > 0`,
`a, b < 2` (Lemma remainders), and replacing the span of `A` by `[-α₂, a]` (still `Kept`) Lemma
exterior bounds the right excursion `β₂ ≤ 2 - a'`. With the same for `B_*` (exchange), (D3) with
`q = 1` gives the contradiction: `mainStmt : MainStmt`.
-/

open Set

namespace BridgePlan.Above

lemma int_zero_of_bound {j : ℤ} {L : ℝ} (hL : 4 < L) (h1 : -4 ≤ j * L) (h2 : j * L ≤ 4) : j = 0 := by
  rcases lt_trichotomy j 0 with hj | hj | hj
  · have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj
    nlinarith
  · exact hj
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith

lemma spans_swap {C : Cfg} {a b : ℝ} (h : Spans C a b) : Spans C.swap b a :=
  ⟨h.hb1, h.hb2, h.ha1, h.ha2, h.massB, h.massA, h.sB0, h.sBb, h.sA0, h.sAa⟩

/-- `A_*` lies in an arc of length at most `2`. -/
theorem arcA {C : Cfg} {a b : ℝ} (hs : Spans C a b) (hmin : min a b < 2)
    (hσ : 2 < C.S (a + b) - C.S 0) :
    ∃ lo, ∀ x ∈ C.As, ∃ j : ℤ, lo ≤ x + j * C.L ∧ x + j * C.L ≤ lo + 2 := by
  have h := Kept.of_spans hs hmin hσ
  have hL := h.L4
  have ha1 := h.ha1; have ha2 := h.ha2; have hb1 := h.hb1; have hb2 := h.hb2
  have hσ3 := h.sigma_le
  rcases hσ3.lt_or_eq with hE | hE
  swap
  · -- `E = 0`: no exterior point
    refine ⟨0, fun x hx => ?_⟩
    obtain ⟨j, h1 | ⟨d, hd, hd0, hdA, hdB⟩ | ⟨d, hd, hd0, hdA, hdB⟩⟩ := h.exterior hx
    · exact ⟨j, h1.1, by linarith [h1.2]⟩
    · exfalso
      rw [hE, sub_self] at hdB
      have := hs.sB0 (min d 1) (lt_min hd0 one_pos)
      rw [h.B_left (x := 0 - min d 1) (by linarith [min_le_right d 1]) (by linarith [lt_min hd0 one_pos])] at this
      have := C.monoB (show 0 + min d 1 ≤ d by linarith [min_le_left d 1])
      linarith
    · exfalso
      rw [hE, sub_self] at hdB
      have := hs.sBb (min d 1) (lt_min hd0 one_pos)
      rw [h.B_right (x := b + min d 1) (by linarith [lt_min hd0 one_pos]) (by linarith [min_le_right d 1])] at this
      have := C.monoB (show b - d ≤ b - min d 1 by linarith [min_le_left d 1])
      linarith
  · -- `E > 0`
    have rA := (h.rem_A_bounds le_rfl (by linarith) le_rfl).1
    rw [h.PJA_zero, h.PJA_end] at rA
    have rB := (h.rem_B_bounds le_rfl (by linarith) le_rfl).1
    have zB := h.swap.PJA_zero
    have eB := h.swap.PJA_end
    rw [show C.swap.S = C.S from rfl, add_comm b a] at eB
    rw [zB, eB] at rB
    have ha2' : a < 2 := by linarith
    have hb2' : b < 2 := by linarith
    -- extreme points of `A_*` in `[-Δ_A, a + Δ_A]`
    set T := Icc (-(2 - a)) (a + (2 - a)) ∩ C.As
    have hTc : IsCompact T := isCompact_Icc.inter_right C.closedAs
    have h0T : (0 : ℝ) ∈ T := ⟨⟨by linarith, by linarith⟩, h.eA0⟩
    have haT : a ∈ T := ⟨⟨by linarith, by linarith⟩, h.eAa⟩
    have hTne : T.Nonempty := ⟨0, h0T⟩
    set lo := sInf T
    set hi := sSup T
    have hlo : lo ∈ T := hTc.sInf_mem hTne
    have hhi : hi ∈ T := hTc.sSup_mem hTne
    have hlo0 : lo ≤ 0 := csInf_le hTc.bddBelow h0T
    have hhia : a ≤ hi := le_csSup hTc.bddAbove haT
    -- every point of `A_*` has a representative in `[lo, hi]`
    have inT : ∀ x ∈ C.As, ∃ j : ℤ, lo ≤ x + j * C.L ∧ x + j * C.L ≤ hi := by
      intro x hx
      obtain ⟨j, hj⟩ := h.exterior hx
      have hmem : x + j * C.L ∈ T := by
        refine ⟨?_, C.perAs x j hx⟩
        rcases hj with h1 | ⟨d, hd, hd0, hdA, -⟩ | ⟨d, hd, hd0, hdA, -⟩
        · exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
      exact ⟨j, csInf_le hTc.bddBelow hmem, le_csSup hTc.bddAbove hmem⟩
    refine ⟨lo, fun x hx => ?_⟩
    obtain ⟨j, hj1, hj2⟩ := inT x hx
    refine ⟨j, hj1, ?_⟩
    -- the replaced span `[lo, a]`, i.e. `[0, a']` with `a' = a - lo`
    set C' := C.translate lo 0
    have hlo' : -(2 - a) ≤ lo := hlo.1.1
    have hk : Kept C' (a - lo) b := by
      refine ⟨by linarith, by linarith, hb1, hb2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show C.A (a - lo + lo) - C.A (0 + lo) = 1
        rw [sub_add_cancel, zero_add, h.A_left (by linarith) hlo0]; exact h.massA
      · show C.B (b + 0) - C.B (0 + 0) = 1
        rw [add_zero, add_zero]; exact h.massB
      · show 0 + lo ∈ C.As; rw [zero_add]; exact hlo.2
      · show a - lo + lo ∈ C.As; rw [sub_add_cancel]; exact h.eAa
      · show 0 + 0 ∈ C.Bs; rw [add_zero]; exact h.eB0
      · show b + 0 ∈ C.Bs; rw [add_zero]; exact h.eBb
      · show 2 < C.S (a - lo + b + (lo + 0)) - C.S (0 + (lo + 0))
        rw [show a - lo + b + (lo + 0) = a + b by ring, zero_add, add_zero]
        have := C.monoS hlo0; linarith
      · rw [min_lt_iff]; right; exact hb2'
      · intro _
        refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
        · show C.B (0 - ε + 0) < C.B (0 + ε + 0)
          simpa using hs.sB0 ε hε
        · show C.B (b - ε + 0) < C.B (b + ε + 0)
          simpa using hs.sBb ε hε
      · intro hb; exact absurd hb (by linarith)
    -- the point `hi - lo` of `A'_*`
    have hiA : hi - lo ∈ C'.As := by show hi - lo + lo ∈ C.As; rw [sub_add_cancel]; exact hhi.2
    have hβ : hi - lo ≤ 2 := by
      have hL' : C'.L = C.L := rfl
      obtain ⟨j', h1 | ⟨d, hd, hd0, hdA, -⟩ | ⟨d, hd, hd0, hdA, -⟩⟩ := hk.exterior hiA
      · rw [hL'] at h1
        have : j' = 0 := int_zero_of_bound hL (by linarith [h1.1, hhi.1.2]) (by linarith [h1.2])
        rw [this] at h1; push_cast at h1; linarith [h1.2]
      · rw [hL'] at hd
        have : j' = 0 := int_zero_of_bound hL (by linarith [hhi.1.2]) (by linarith [hhi.1.2])
        rw [this] at hd; push_cast at hd; linarith [hhi.1.2]
      · rw [hL'] at hd
        have : j' = 0 := int_zero_of_bound hL (by linarith [hhi.1.2]) (by linarith [hhi.1.2])
        rw [this] at hd; push_cast at hd; linarith
    linarith

/-- **`MainStmt` holds.** -/
theorem mainStmt : MainStmt := by
  intro C a b hs hmin hσ
  obtain ⟨loA, hA⟩ := arcA hs hmin hσ
  obtain ⟨loB, hB⟩ := arcA (spans_swap hs) (by rw [min_comm]; exact hmin)
    (by show 2 < C.S (b + a) - C.S 0; rw [add_comm]; exact hσ)
  have hL := C.hL
  refine C.diam 1 le_rfl loA 2 loB 2 (by norm_num) (by norm_num) (by linarith) ?_ ?_
  · intro x hx
    obtain ⟨j, h1, h2⟩ := hA x hx
    exact ⟨j, by push_cast; linarith, by push_cast; linarith⟩
  · intro x hx
    obtain ⟨j, h1, h2⟩ := hB x hx
    have h1' : loB ≤ x + j * C.L := h1
    have h2' : x + j * C.L ≤ loB + 2 := h2
    exact ⟨j, by push_cast; linarith, by push_cast; linarith⟩

end BridgePlan.Above
