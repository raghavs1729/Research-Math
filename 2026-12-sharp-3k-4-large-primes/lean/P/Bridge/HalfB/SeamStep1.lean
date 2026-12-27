import P.Bridge.HalfB.Local

/-!
# Block `HalfB`: Proposition w8b-seam, Step 1 (positive tails), in abstract form

w8b-s4.tex, proof of Proposition w8b-seam, Step 1. The data: three finite sets `H_A, H_B, H_C` of
nonnegative integers containing `0` with maxima `t_X`; thresholds `m_X ≥ 1`; low hole counts `P_X`,
interior slacks `d_X`, size excesses `e_X`, `b = −1 − q ≥ 0`, all nonnegative. What the step uses
(`Ax`): Lemma w8b-seamid (a) (`m_X ∉ H_Y + H_Z`, at most `P_X` sums above `m_X`) and (b) (the identity
for `m_X`); Lemma w8b-seampath (`(w8b-om)`) under the contact bound (w8b-K), in the form: for
`0 ≤ v ≤ t_X − α_Y, t_X − α_Z`, `ω_X ≤ v + 2|H_X ∩ (v, ∞)|`. With `α_A ≥ α_B ≥ α_C` the
conclusion is `α_A ≤ 0` (`step1`). The text's "`P_C = e = b = 0`" from (w8b-11b) also uses that
`e = e_A + e_B + e_C = p − 4r − 9` is even (`p` odd): (w8b-11b) alone gives only `e ≤ 1` (`epar`). Notation: `h_X = |H_X|`, `ω_X = 2h_X − 2 − d_X`,
`ψ_X = t_X − ω_X`, `α_X = t_Y + t_Z + 1 − m_X`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.Local

variable {H H' : Finset ℤ} {t t' m : ℤ}

theorem cnt_top (ht : ∀ w ∈ H, w ≤ t) : cnt H t = 0 := by
  unfold cnt
  have e : H.filter (fun w => t < w) = ∅ :=
    Finset.filter_eq_empty_iff.2 (fun w hw => by have := ht w hw; omega)
  rw [e]; simp

theorem cnt_self (ht : t ∈ H) : 1 ≤ cnt H (t - 1) := by
  unfold cnt
  have : 0 < (H.filter (fun w => t - 1 < w)).card := card_pos.2 ⟨t, mem_filter.2 ⟨ht, by omega⟩⟩
  omega

theorem card_le_top (hH : ∀ w ∈ H, 0 ≤ w) (ht : ∀ w ∈ H, w ≤ t) (ht0 : 0 ≤ t) :
    (H.card : ℤ) ≤ t + 1 := by
  have := card_le_card (show H ⊆ Icc 0 t from fun w hw => mem_Icc.2 ⟨hH w hw, ht w hw⟩)
  rw [Int.card_Icc] at this; omega

theorem card_le_top' (hH : ∀ w ∈ H, 0 ≤ w) (ht : ∀ w ∈ H, w ≤ t) {a : ℤ} (ha0 : 0 ≤ a)
    (hat : a ≤ t) (ha : a ∉ H) : (H.card : ℤ) ≤ t := by
  have hs : H ⊆ (Icc 0 t).erase a := fun w hw =>
    mem_erase.2 ⟨fun h => ha (h ▸ hw), mem_Icc.2 ⟨hH w hw, ht w hw⟩⟩
  have := card_le_card hs
  rw [card_erase_of_mem (mem_Icc.2 ⟨ha0, hat⟩), Int.card_Icc] at this; omega

/-- `|H + H'| ≤ m + Υ` (Lemma w8b-seamid (a), counting part). -/
theorem card_sum_le (hH : ∀ w ∈ H, 0 ≤ w) (hH' : ∀ w ∈ H', 0 ≤ w) (hm0 : 0 ≤ m)
    (hm : m ∉ H + H') : ((H + H').card : ℤ) ≤ m + ups H H' m := by
  unfold ups
  have e := card_filter_add_card_filter_not (s := H + H') (fun s => m < s)
  have hs : (H + H').filter (fun s => ¬ m < s) ⊆ (Icc 0 m).erase m := by
    intro s hs
    obtain ⟨hs, hsm⟩ := mem_filter.1 hs
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    have := hH a ha; have := hH' b hb
    exact mem_erase.2 ⟨fun h => hm (h ▸ add_mem_add ha hb), mem_Icc.2 ⟨by omega, by omega⟩⟩
  have := card_le_card hs
  rw [card_erase_of_mem (mem_Icc.2 ⟨hm0, le_rfl⟩), Int.card_Icc] at this
  omega

/-- Integer Cauchy–Davenport. -/
theorem cd_card (hne : H.Nonempty) (hne' : H'.Nonempty) :
    (H.card : ℤ) + H'.card - 1 ≤ (H + H').card := by
  have := cauchy_davenport_add_of_linearOrder_isCancelAdd hne hne'
  omega

end Local

namespace SeamStep1

open Local

/-- The inputs of Step 1. -/
structure Ax (HA HB HC : Finset ℤ) (tA tB tC mA mB mC PA PB PC dA dB dC eA eB eC b : ℤ) : Prop where
  sA : (0 : ℤ) ∈ HA ∧ (∀ w ∈ HA, 0 ≤ w) ∧ tA ∈ HA ∧ ∀ w ∈ HA, w ≤ tA
  sB : (0 : ℤ) ∈ HB ∧ (∀ w ∈ HB, 0 ≤ w) ∧ tB ∈ HB ∧ ∀ w ∈ HB, w ≤ tB
  sC : (0 : ℤ) ∈ HC ∧ (∀ w ∈ HC, 0 ≤ w) ∧ tC ∈ HC ∧ ∀ w ∈ HC, w ≤ tC
  mA1 : 1 ≤ mA
  mB1 : 1 ≤ mB
  mC1 : 1 ≤ mC
  nA : mA ∉ HB + HC
  nB : mB ∉ HA + HC
  nC : mC ∉ HA + HB
  uA : ups HB HC mA ≤ PA
  uB : ups HA HC mB ≤ PB
  uC : ups HA HB mC ≤ PC
  PA0 : 0 ≤ PA
  PB0 : 0 ≤ PB
  PC0 : 0 ≤ PC
  dA0 : 0 ≤ dA
  dB0 : 0 ≤ dB
  dC0 : 0 ≤ dC
  eA0 : 0 ≤ eA
  eB0 : 0 ≤ eB
  eC0 : 0 ≤ eC
  b0 : 0 ≤ b
  epar : (eA + eB + eC) % 2 = 0
  idA : mA = (HA.card + HB.card + HC.card : ℤ) + HA.card - 2 - b - (PA + PB + PC) - PA - eA - dB - dC
  idB : mB = (HA.card + HB.card + HC.card : ℤ) + HB.card - 2 - b - (PA + PB + PC) - PB - eB - dA - dC
  idC : mC = (HA.card + HB.card + HC.card : ℤ) + HC.card - 2 - b - (PA + PB + PC) - PC - eC - dA - dB
  pA : ∀ v : ℤ, 0 ≤ v → v ≤ tA - (tC + tA + 1 - mB) → v ≤ tA - (tA + tB + 1 - mC) →
    2 * (HA.card : ℤ) - 2 - dA ≤ v + 2 * cnt HA v
  pB : ∀ v : ℤ, 0 ≤ v → v ≤ tB - (tB + tC + 1 - mA) → v ≤ tB - (tA + tB + 1 - mC) →
    2 * (HB.card : ℤ) - 2 - dB ≤ v + 2 * cnt HB v
  pC : ∀ v : ℤ, 0 ≤ v → v ≤ tC - (tB + tC + 1 - mA) → v ≤ tC - (tC + tA + 1 - mB) →
    2 * (HC.card : ℤ) - 2 - dC ≤ v + 2 * cnt HC v

variable {HA HB HC : Finset ℤ} {tA tB tC mA mB mC PA PB PC dA dB dC eA eB eC b : ℤ}

/-- The final congruence of Step 1 (arithmetic). -/
theorem last_arith (hA hB hC aA aB PA' : ℤ) (h1 : aA - PA' = (hA + hB + hC) - 3 * hA)
    (h2 : aB = (hA + hB + hC) - 3 * hB) (hPA : PA' = 1) (hA2 : aA = 2) (hB0 : aB = 0) : False := by
  omega

/-- **Proposition w8b-seam, Step 1**: with `α_A ≥ α_B ≥ α_C`, `α_A ≤ 0`. -/
theorem step1 (ax : Ax HA HB HC tA tB tC mA mB mC PA PB PC dA dB dC eA eB eC b)
    (hAB : tA + tC + 1 - mB ≤ tB + tC + 1 - mA) (hBC : tA + tB + 1 - mC ≤ tA + tC + 1 - mB) :
    tB + tC + 1 - mA ≤ 0 := by
  obtain ⟨⟨zA, nnA, tmA, ltA⟩, ⟨zB, nnB, tmB, ltB⟩, ⟨zC, nnC, tmC, ltC⟩, mA1, mB1, mC1, nA, nB, nC,
    uA, uB, uC, PA0, PB0, PC0, dA0, dB0, dC0, eA0, eB0, eC0, b0, epar, idA, idB, idC, pA, pB, pC⟩ := ax
  set hA : ℤ := ((HA.card : ℕ) : ℤ) with hhA
  set hB : ℤ := ((HB.card : ℕ) : ℤ) with hhB
  set hC : ℤ := ((HC.card : ℕ) : ℤ) with hhC
  set aA := tB + tC + 1 - mA with haA
  set aB := tC + tA + 1 - mB with haB
  set aC := tA + tB + 1 - mC with haC
  have tA0 := nnA _ tmA; have tB0 := nnB _ tmB; have tC0 := nnC _ tmC
  have hA1 : 1 ≤ hA := by have := card_pos.2 ⟨_, zA⟩; omega
  have hB1 : 1 ≤ hB := by have := card_pos.2 ⟨_, zB⟩; omega
  have hC1 : 1 ≤ hC := by have := card_pos.2 ⟨_, zC⟩; omega
  -- (a), (c): `2h_X + h_Y + h_Z ≤ m_Y + m_Z + P_Y + P_Z + 2`
  have nB' : mB ∉ HC + HA := by rw [add_comm]; exact nB
  have sAC := card_sum_le nnA nnC (by omega) nB
  have sAB := card_sum_le nnA nnB (by omega) nC
  have cdAC := cd_card ⟨_, zA⟩ ⟨_, zC⟩
  have cdAB := cd_card ⟨_, zA⟩ ⟨_, zB⟩
  have cA : mA ≤ mB + mC - 2 * PA - b - eA - dB - dC := by
    linarith
  -- `α_X ≠ 1`, and `α_X ≥ 1` gives `P_X ≥ 1`
  have ne1 : ∀ {H H' : Finset ℤ} {t t' m : ℤ}, t ∈ H → t' ∈ H' → m ∉ H + H' → t + t' ≠ m :=
    fun ht ht' hm he => hm (he ▸ add_mem_add ht ht')
  have pos1 : ∀ {H H' : Finset ℤ} {t t' m P : ℤ}, t ∈ H → t' ∈ H' → m ∉ H + H' →
      ups H H' m ≤ P → m ≤ t + t' → 1 ≤ P := by
    intro H H' t t' m P ht ht' hm hu hle
    have := cnt_self ht; have := cnt_le_ups (H := H) ht' hm (u := t - 1) (by omega); omega
  -- `ψ_A ≥ 0` when `α_B, α_C ≤ 0`
  by_contra hpos
  push Not at hpos
  have aA2 : 2 ≤ aA := by have := ne1 tmB tmC nA; omega
  have PA1 : 1 ≤ PA := pos1 tmB tmC nA uA (by omega)
  -- (8) via Lemma w8b-local
  have sideB : Side HB tB (2 * hB - 2 - dB) (tB - aA + 1) :=
    ⟨zB, nnB, tmB, ltB, by omega, fun v hv0 hv => pB v hv0 (by omega) (by omega)⟩
  have sideC : Side HC tC (2 * hC - 2 - dC) (tC - aA + 1) :=
    ⟨zC, nnC, tmC, ltC, by omega, fun v hv0 hv => pC v hv0 (by omega) (by omega)⟩
  have e8 := local_tails sideB sideC mA1 nA (by omega) (by omega) (by omega)
  have e8' : (2 * hB - 2 - dB) + (2 * hC - 2 - dC) ≤ mA - 1 + 2 * PA := by linarith
  -- `α_B ≤ t_A`
  have aBt : aB ≤ tA := by
    by_contra hc
    push Not at hc
    have hcA := cnt_le_ups (H := HA) tmC nB (u := -1) (by omega)
    rw [cnt_neg_one nnA] at hcA
    have := uB
    -- identity (e) with (8) and (c)
    have : eA + eB + eC + 3 * b + 4 * PC ≤ -2 * PA - b - eA - dB - dC := by
      linarith
    omega
  -- `T ≤ 4 P_B` and the refined bound when `α_B ≥ 1`
  have hT : ∃ c : ℤ, 0 ≤ c ∧ c ≤ PB ∧ (2 * hA - 2 - dA ≤ tA - aB + 2 * c ∨ (aB ≤ 0 ∧ c = 0 ∧ 2 * hA - 2 - dA ≤ tA)) := by
    by_cases hb : aB ≤ 0
    · refine ⟨0, le_rfl, PB0, Or.inr ⟨hb, rfl, ?_⟩⟩
      have := pA tA tA0 (by omega) (by omega); rw [cnt_top ltA] at this; omega
    · push Not at hb
      have p := pA (tA - aB) (by omega) le_rfl (by omega)
      have c1 := cnt_le_ups (H := HA) tmC nB (u := tA - aB) (by omega)
      exact ⟨cnt HA (tA - aB), cnt_nonneg _ _, by omega, Or.inl p⟩
  obtain ⟨c, c0, cPB, hc⟩ := hT
  -- (11b)
  have key : aA + 4 * PC + (eA + eB + eC) + 3 * b + 4 * PB ≤ 3 + (aB + aC - 2 * (tA - (2 * hA - 2 - dA))) := by
    linarith
  have aA3 : aA ≤ 3 := by rcases hc with h | ⟨h1, h2, h3⟩ <;> omega
  have PC0' : PC = 0 := by rcases hc with h | ⟨h1, h2, h3⟩ <;> omega
  have hb0 : b = 0 := by rcases hc with h | ⟨h1, h2, h3⟩ <;> omega
  have he0 : eA = 0 ∧ eB = 0 ∧ eC = 0 := by rcases hc with h | ⟨h1, h2, h3⟩ <;> omega
  have aC0 : aC ≤ 0 := by
    by_contra hc'; push Not at hc'
    have := pos1 tmA tmB nC uC (by omega); omega
  have aB0 : aB ≤ 0 := by
    by_contra hc'; push Not at hc'
    have := ne1 tmC tmA nB'
    rcases hc with h | ⟨h1, h2, h3⟩
    · omega
    · omega
  have psiA : 2 * hA - 2 - dA ≤ tA := by
    have := pA tA tA0 (by omega) (by omega); rw [cnt_top ltA] at this; omega
  have PB0' : PB = 0 := by omega
  have aBC : -1 ≤ aB + aC := by omega
  -- `t_B, t_C ≠ m_A`
  have tBm : tB ≠ mA := fun h => nA (by rw [← h, show tB = tB + 0 by ring]; exact add_mem_add tmB zC)
  have tCm : tC ≠ mA := fun h => nA (by rw [← h, show tC = 0 + tC by ring]; exact add_mem_add zB tmC)
  -- the case `t_C > m_A`
  have caseC : ¬ mA < tC := by
    intro h
    have tB1 : tB ≤ 1 := by omega
    have tBlt : tB < mA := by omega
    rcases (show tB = 0 ∨ tB = 1 by omega) with h0 | h1
    · -- `t_B = 0`: `h_B = 1`, and (b) for `B` against `α_B ≤ 0`
      have hB1' : hB = 1 := by have := card_le_top nnB ltB tB0; omega
      have hCt : hC ≤ tC := card_le_top' nnC ltC (by omega) h.le
        (fun hm => nA (by rw [show mA = 0 + mA by ring]; exact add_mem_add zB hm))
      have hAt := card_le_top nnA ltA tA0
      omega
    · -- `t_B = 1`: the refined (10)
      have p2 := pC (mA - tB - 1) (by omega) (by omega) (by omega)
      have c2 := cnt_le_ups' (H' := HC) tmB nA (u := mA - tB - 1) (by omega)
      have lg := low_le_gaps nnB ltB tB0 nA
      have cp := cnt_pred (H := HC) (m := mA) zB (by rw [add_comm]; exact nA)
      have hr : 1 ≤ cnt HC mA := by
        unfold cnt
        have : 0 < (HC.filter (fun w => mA < w)).card := card_pos.2 ⟨tC, mem_filter.2 ⟨tmC, h⟩⟩
        omega
      have cd := cd_ups nnB ⟨_, zB⟩ hr
      have hB2 : hB = 2 := by
        have := card_le_top nnB ltB tB0
        have : ({0, 1} : Finset ℤ) ⊆ HB := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact zB
          · rw [← h1]; exact tmB
        have := card_le_card this; simp at this; omega
      rcases hc with h' | ⟨h1', h2', h3'⟩ <;> omega
  have caseB : ¬ mA < tB := by
    intro h
    have tC1 : tC ≤ 1 := by omega
    have tClt : tC < mA := by omega
    rcases (show tC = 0 ∨ tC = 1 by omega) with h0 | h1
    · have hC1' : hC = 1 := by have := card_le_top nnC ltC tC0; omega
      have hBt : hB ≤ tB := card_le_top' nnB ltB (by omega) h.le
        (fun hm => nA (by rw [show mA = mA + 0 by ring]; exact add_mem_add hm zC))
      have hAt := card_le_top nnA ltA tA0
      omega
    · have p2 := pB (mA - tC - 1) (by omega) (by omega) (by omega)
      have c2 := cnt_le_ups (H := HB) tmC nA (u := mA - tC - 1) (by omega)
      have nA' : mA ∉ HC + HB := by rw [add_comm]; exact nA
      have lg := low_le_gaps nnC ltC tC0 nA'
      have cp := cnt_pred (H := HB) (m := mA) zC nA
      have hr : 1 ≤ cnt HB mA := by
        unfold cnt
        have : 0 < (HB.filter (fun w => mA < w)).card := card_pos.2 ⟨tB, mem_filter.2 ⟨tmB, h⟩⟩
        omega
      have cd := cd_ups nnC ⟨_, zC⟩ hr
      rw [ups_comm] at cd
      have hC2 : hC = 2 := by
        have := card_le_top nnC ltC tC0
        have : ({0, 1} : Finset ℤ) ⊆ HC := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact zC
          · rw [← h1]; exact tmC
        have := card_le_card this; simp at this; omega
      rcases hc with h' | ⟨h1', h2', h3'⟩ <;> omega
  -- so `t_B, t_C < m_A`: (9) and the congruence
  have hBl : tB < mA := by omega
  have hCl : tC < mA := by omega
  have p1 := pB (mA - tC - 1) (by omega) (by omega) (by omega)
  have p2 := pC (mA - tB - 1) (by omega) (by omega) (by omega)
  have c1 := cnt_le_ups (H := HB) tmC nA (u := mA - tC - 1) (by omega)
  have c2 := cnt_le_ups' (H' := HC) tmB nA (u := mA - tB - 1) (by omega)
  have pr := pair_le ltB ltC nA (by omega)
  have PA1' : PA = 1 := by
    rcases hc with h' | ⟨h1', h2', h3'⟩ <;> omega
  have aA2' : aA = 2 := by
    rcases hc with h' | ⟨h1', h2', h3'⟩ <;> omega
  have aB0' : aB = 0 := by
    rcases hc with h' | ⟨h1', h2', h3'⟩ <;> omega
  -- identity (d) for `A` and `B` (all `ψ = 0`, `b = e = 0`, `ΣP = 1`)
  have psis : tB - (2 * hB - 2 - dB) = 0 ∧ tC - (2 * hC - 2 - dC) = 0 ∧ tA - (2 * hA - 2 - dA) = 0 := by
    rcases hc with h' | ⟨h1', h2', h3'⟩ <;> omega
  apply last_arith hA hB hC aA aB PA
  · linarith
  · linarith
  · exact PA1'
  · exact aA2'
  · exact aB0'

end SeamStep1

end BridgePlan.HalfB
