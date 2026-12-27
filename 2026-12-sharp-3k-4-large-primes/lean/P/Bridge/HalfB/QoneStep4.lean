import P.Bridge.HalfB.SeamStep1

/-!
# Block `HalfB`: Lemma w8b-qone, Step 4 (the new translate), in abstract form

w8b-s4.tex, proof of Lemma w8b-qone, Step 4. Data of the translated trio `T''` (index `a` for `X''`,
`b` for `Y'' = Z''`): high-deficit sets `H_a, H_b` (those of `T`), `𝖬 = m''_b − 3 ≥ 1`,
`𝖱 = m''_a − 2 − j ≥ 1`, `j ∈ {0, 1}`, `J = 1 + j`, `P''_a, P''_b`, `ω''_a, ω''_b`, the seam lengths
`K_a, K_b`, `e = e_X + 2e_Y`, `d''_b`. Inputs (`Ax4`), all as stated in the text:
`𝖬, 𝖬 + 1 ∉ H_a + H_b`, `𝖬 + 2 ∈ H_a + H_b`, `𝖱, m''_a ∉ H_b + H_b`; at most `P''_b + 1` sums of
`H_a + H_b` above `𝖬`, at most `P''_a + 1 + j` sums of `H_b + H_b` above `𝖱`, at most `P''_a` above
`m''_a` (Lemma w8b-seamid (a)); `ω''_V ≤ 2h_V − 2` and the seam paths (w8b-om) for `v < K_V`;
`K_a ≥ 𝖬 − t_b`, `K_b ≥ min(𝖱 − t_b, 𝖬 + 1 − t_a)` (w8b-q1); (w8b-q2) and (w8b-q3).
* `q5`: the bound (w8b-q5).
* `step4`: the contradiction.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.QoneStep4

open Local

/-- The inputs of Step 4. -/
structure Ax4 (Ha Hb : Finset ℤ) (ta tb M R j J Pa Pb ωa ωb Ka Kb e eX db : ℤ) : Prop where
  sa : (0 : ℤ) ∈ Ha ∧ (∀ w ∈ Ha, 0 ≤ w) ∧ ta ∈ Ha ∧ ∀ w ∈ Ha, w ≤ ta
  sb : (0 : ℤ) ∈ Hb ∧ (∀ w ∈ Hb, 0 ≤ w) ∧ tb ∈ Hb ∧ ∀ w ∈ Hb, w ≤ tb
  M1 : 1 ≤ M
  R1 : 1 ≤ R
  j0 : 0 ≤ j
  j1 : j ≤ 1
  hJ : J = 1 + j
  nM : M ∉ Ha + Hb
  sM2 : M + 2 ∈ Ha + Hb
  nR : R ∉ Hb + Hb
  nma : R + 2 + j ∉ Hb + Hb
  upM : ups Ha Hb M ≤ Pb + 1
  upR : ups Hb Hb R ≤ Pa + 1 + j
  upa : ups Hb Hb (R + 2 + j) ≤ Pa
  oa : ωa ≤ 2 * (Ha.card : ℤ) - 2
  ob : ωb ≤ 2 * (Hb.card : ℤ) - 2
  pa : ∀ v : ℤ, 0 ≤ v → v ≤ Ka - 1 → ωa ≤ v + 2 * cnt Ha v
  pb : ∀ v : ℤ, 0 ≤ v → v ≤ Kb - 1 → ωb ≤ v + 2 * cnt Hb v
  Ka_ge : M - tb ≤ Ka
  Kb_ge : min (R - tb) (M + 1 - ta) ≤ Kb
  Pa0 : 0 ≤ Pa
  Pb0 : 0 ≤ Pb
  e0 : eX ≤ e
  eX0 : 0 ≤ eX
  db0 : 0 ≤ db
  q2 : (R + 2 + j) - 2 * (M + 3) ≤ -2 * Pa - J - eX - 2 * db
  q3 : 4 * (Pa + 2 * Pb) + e + 3 * j = 2 * (ωa + 2 * ωb) + 3 - (R + 2 + j) - 2 * (M + 3)

/-- **(w8b-q5)**. -/
theorem q5 {Hi Hk : Finset ℤ} {ti tk M ωi Ki Pb : ℤ}
    (si : (0 : ℤ) ∈ Hi ∧ (∀ w ∈ Hi, 0 ≤ w) ∧ ti ∈ Hi ∧ ∀ w ∈ Hi, w ≤ ti) (htk : tk ∈ Hk)
    (nM : M ∉ Hi + Hk) (up : ups Hi Hk M ≤ Pb + 1) (oi : ωi ≤ 2 * (Hi.card : ℤ) - 2)
    (pi : ∀ v : ℤ, 0 ≤ v → v ≤ Ki - 1 → ωi ≤ v + 2 * cnt Hi v) (hK : M - tk ≤ Ki)
    (hs : M + 2 ≤ ti + tk) :
    (ti + tk - M - 2 + 3 ≤ ti → ti + tk - M - 2 + 1 - 2 * Pb ≤ ti - ωi) ∧
      (ti < ti + tk - M - 2 + 3 → ωi ≤ 2 * Pb) := by
  obtain ⟨z, nn, tm, lt⟩ := si
  constructor
  · intro h
    have c := cnt_le_ups (H := Hi) htk nM (u := M - tk - 1) (by omega)
    have p := pi (M - tk - 1) (by omega) (by omega)
    omega
  · intro h
    have c := cnt_le_ups (H := Hi) htk nM (u := -1) (by omega)
    rw [cnt_neg_one nn] at c
    omega

/-- **Lemma w8b-qone, Step 4**: the inputs are contradictory. -/
theorem step4 {Ha Hb : Finset ℤ} {ta tb M R j J Pa Pb ωa ωb Ka Kb e eX db : ℤ}
    (ax : Ax4 Ha Hb ta tb M R j J Pa Pb ωa ωb Ka Kb e eX db) : False := by
  obtain ⟨⟨za, nna, tma, lta⟩, ⟨zb, nnb, tmb, ltb⟩, M1, R1, j0, j1, hJ, nM, sM2, nR, nma, upM, upR,
    upa, oa, ob, pa, pb, Ka_ge, Kb_ge, Pa0, Pb0, e0, eX0, db0, q2, q3⟩ := ax
  have hs : M + 2 ≤ ta + tb := by
    obtain ⟨u, hu, w, hw, he⟩ := mem_add.1 sM2
    have := lta u hu; have := ltb w hw; omega
  have tb0 := nnb _ tmb
  have ta0 := nna _ tma
  have nM' : M ∉ Hb + Ha := by rw [add_comm]; exact nM
  have upM' : ups Hb Ha M ≤ Pb + 1 := by rw [ups_comm]; exact upM
  have qa := q5 ⟨za, nna, tma, lta⟩ tmb nM upM oa pa Ka_ge (by omega)
  have hmin1 := min_le_left (R - tb) (M + 1 - ta)
  have hmin2 := min_le_right (R - tb) (M + 1 - ta)
  by_cases hab : 2 * tb + 1 - (R + 2 + j) ≤ ta + tb - M - 2
  · -- `α''_b ≥ α''_a`
    have hKb : M - ta ≤ Kb := by
      rcases le_total (R - tb) (M + 1 - ta) with h | h
      · rw [min_eq_left h] at Kb_ge; omega
      · rw [min_eq_right h] at Kb_ge; omega
    have qb := q5 ⟨zb, nnb, tmb, ltb⟩ tma nM' upM' ob pb hKb (by omega)
    have sideA : Side Ha ta ωa Ka := ⟨za, nna, tma, lta, oa, fun v h0 h1 => pa v h0 h1⟩
    have sideB : Side Hb tb ωb Kb := ⟨zb, nnb, tmb, ltb, ob, fun v h0 h1 => pb v h0 h1⟩
    have lt := local_tails sideA sideB M1 nM (by omega) (by omega) (by omega)
    by_cases htb : tb < ta + tb - M - 2 + 3
    · have := qb.2 (by omega); omega
    · have := qb.1 (by omega); omega
  · -- `α''_a > α''_b`
    push Not at hab
    have h2 : 2 * tb ≠ R + 2 + j := fun h => nma (by rw [← h, two_mul]; exact add_mem_add tmb tmb)
    have hPa : 1 ≤ Pa := by
      have := cnt_le_ups (H := Hb) tmb nma (u := tb - 1) (by omega)
      have := cnt_self tmb
      omega
    have hKb : R - tb ≤ Kb := by
      rcases le_total (R - tb) (M + 1 - ta) with h | h
      · rw [min_eq_left h] at Kb_ge; omega
      · rw [min_eq_right h] at Kb_ge; omega
    have sideB : Side Hb tb ωb Kb := ⟨zb, nnb, tmb, ltb, ob, fun v h0 h1 => pb v h0 h1⟩
    have lt := local_tails sideB sideB R1 nR (by omega) hKb hKb
    by_cases hta : ta + tb - M - 2 + 3 ≤ ta
    · have := qa.1 hta; omega
    · have := qa.2 (by omega); omega

end BridgePlan.HalfB.QoneStep4
