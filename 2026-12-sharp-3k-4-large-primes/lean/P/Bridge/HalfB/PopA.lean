import P.Bridge.HalfB.BoundedW

/-!
# Block `HalfB`: Lemma w8b-populated, the cut quantities and step (1)

w8b-s4.tex, Lemma w8b-clusters' notation (eq. w8b-Ebound) and Lemma w8b-populated (1). For a cut `n`
(window conditions) and each side `V`:
* `aH n V`: holes of `V` in `(max(q, −1), n − m_V]`; `sig V = σ_V` (`= 0` for `q < 0`); `bq = (−1 − q)₊`;
* `P_split'`: `P_V = (q + 1)₊ − s'_V + a_V` (both signs of `q`);
* `Ebound`: `E_X = h_Y + h_Z − σ_X − a_Y − a_Z − d_X − b`;
* `hole_count`: elements of `H_X` above `D_Y + b` give distinct holes of `Y` counted by `a_Y`;
* `step1`: with `h_Y, h_Z ≤ ζ`: `σ_X + a_Y + a_Z + d_X + b ≤ 3ζ`, `D_Y, D_Z = h_X + O(ζ)`, `E_X ≥ 2 − ζ`,
  `σ_Y + a_X + d_Y ≤ 6ζ` (and for `Z`), `[0, h_X] ∖ H_X` has at most `9ζ` elements.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

namespace Config

variable {p : ℕ} (K : Config p)

/-- Holes of `V` in `(max(q, −1), n − m_V]`. -/
def aH (n : ℤ) (V : Fin 3) : ℤ := ((Icc (max K.q (-1) + 1) (n - K.m V)) \ K.S V).card

/-- `σ_V` for `q ≥ 0`, `0` for `q < 0`. -/
def sig (V : Fin 3) : ℤ := if 0 ≤ K.q then K.sg V else 0

/-- `b = (−1 − q)₊`. -/
def bq : ℤ := max (-1 - K.q) 0

theorem aH_nonneg (n : ℤ) (V : Fin 3) : 0 ≤ K.aH n V := by unfold aH; positivity

theorem bq_nonneg : 0 ≤ K.bq := le_max_right _ _

theorem sig_nonneg (V : Fin 3) : 0 ≤ K.sig V := by
  unfold sig
  split_ifs with hq
  · have := K.card_JJ_sub_j hq (j3 V)
    rw [show k3 (j3 V) = V from by fin_cases V <;> rfl] at this
    rw [← this]; positivity
  · exact le_rfl

/-- Holes of `V` in `[0, n − m_V]`: those up to `q` and those above. -/
theorem P_split' (n : ℤ) (V : Fin 3) (hD : K.D V ≤ n) :
    K.P n V = (if 0 ≤ K.q then K.q + 1 - K.s V else 0) + K.aH n V := by
  unfold P aH
  split_ifs with hq
  · have hsplit : (Icc 0 (n - K.m V)) \ K.S V =
        ((Icc 0 K.q) \ K.S V) ∪ ((Icc (max K.q (-1) + 1) (n - K.m V)) \ K.S V) := by
      rw [max_eq_left (by omega)]
      ext v; by_cases hv : v ∈ K.S V <;> simp only [mem_sdiff, mem_union, mem_Icc, hv,
        not_true_eq_false, not_false_eq_true, and_true, and_false, or_false, m] <;> omega
    have hdisj : Disjoint ((Icc 0 K.q) \ K.S V) ((Icc (max K.q (-1) + 1) (n - K.m V)) \ K.S V) := by
      rw [Finset.disjoint_left]; intro v h1 h2; simp only [mem_sdiff, mem_Icc] at h1 h2
      have := le_max_left K.q (-1); omega
    have hlow : (((Icc 0 K.q) \ K.S V).card : ℤ) = K.q + 1 - K.s V := by
      have h1 := Finset.card_sdiff_add_card_inter (Icc 0 K.q) (K.S V)
      have h2 : Icc 0 K.q ∩ K.S V = (K.S V).filter (fun v => v ≤ K.q) := by
        ext v
        simp only [mem_inter, mem_Icc, mem_filter]
        constructor
        · rintro ⟨⟨-, h⟩, hv⟩; exact ⟨hv, h⟩
        · rintro ⟨hv, h⟩
          have := K.sub V hv; simp only [mem_Icc] at this
          exact ⟨⟨this.1, h⟩, hv⟩
      rw [h2, Int.card_Icc] at h1
      unfold s
      have : ((K.q + 1 - 0).toNat : ℤ) = K.q + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
      omega
    rw [hsplit, card_union_of_disjoint hdisj]
    push_cast; omega
  · rw [max_eq_right (by omega)]; simp

/-- **Eq. (w8b-Ebound)**. -/
theorem Ebound {n : ℤ} (hw : K.Window n) (hD : ∀ V, K.D V ≤ n) (X : Fin 3) :
    K.E X = K.h n (j3 X) + K.h n (k3 X) - K.sig X - K.aH n (j3 X) - K.aH n (k3 X) - K.d n X - K.bq := by
  have hE := K.E_identity hw X
  rw [K.P_split' n _ (hD _), K.P_split' n _ (hD _)] at hE
  unfold sig bq sg
  split_ifs with hq
  · rw [max_eq_right (by omega)]; rw [if_pos hq, if_pos hq] at hE; linarith
  · rw [max_eq_left (by omega)]; rw [if_neg hq, if_neg hq] at hE; linarith

/-- An element `v ∈ H_X` gives the non-element `v − m_Y` of `Y`. -/
theorem H_hole {n : ℤ} (hn : 0 ≤ n) {X Y : Fin 3} (hXY : X ≠ Y) {v : ℤ} (hv : v ∈ K.H n X) :
    v - K.m Y ∉ K.S Y := by
  intro hs
  rcases others hXY.symm (show X ≠ (3 - Y - X : Fin 3) by fin_cases X <;> fin_cases Y <;> simp_all <;> decide)
    (show Y ≠ (3 - Y - X : Fin 3) by fin_cases X <;> fin_cases Y <;> simp_all <;> decide) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hv
    exact K.highsum_hole Y hv (zero_mem_H hn _) hs (by ring)
  · rw [h1] at hv
    exact K.highsum_hole Y (zero_mem_H hn _) hv hs (by ring)

/-- **Holes from high deficits**: the elements of `H_X` above `D_Y + b` are at most `a_Y`. -/
theorem hole_count {n : ℤ} (hn : 0 ≤ n) {X Y : Fin 3} (hXY : X ≠ Y) :
    (((K.H n X).filter (fun v => K.D Y + K.bq < v)).card : ℤ) ≤ K.aH n Y := by
  unfold aH
  have : ((K.H n X).filter (fun v => K.D Y + K.bq < v)).card ≤
      ((Icc (max K.q (-1) + 1) (n - K.m Y)) \ K.S Y).card := by
    apply card_le_card_of_injOn (fun v => v - K.m Y)
    · intro v hv
      obtain ⟨hvH, hvD⟩ := mem_filter.1 (mem_coe.1 hv)
      have hvn := (K.mem_H.1 hvH).2
      have hb1 := le_max_left (-1 - K.q) 0
      have hb2 := le_max_right (-1 - K.q) 0
      simp only [mem_coe, mem_sdiff, mem_Icc]
      refine ⟨⟨?_, by omega⟩, K.H_hole hn hXY hvH⟩
      have : K.m Y = K.D Y - K.q := rfl
      unfold bq at hvD
      rcases le_total K.q (-1) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    · intro a _ b _ e; simp only at e; linarith
  exact_mod_cast this

/-- `h_X ≤ D_Y + b + 1 + a_Y`. -/
theorem h_le_D {n : ℤ} (hn : 0 ≤ n) {X Y : Fin 3} (hXY : X ≠ Y) (hDY : 0 ≤ K.D Y) :
    K.h n X ≤ K.D Y + K.bq + 1 + K.aH n Y := by
  have hc := K.hole_count hn hXY
  have hsplit := card_filter_add_card_filter_not (s := K.H n X) (fun v => K.D Y + K.bq < v)
  have hlow : ((K.H n X).filter (fun v => ¬ K.D Y + K.bq < v)) ⊆ Icc 0 (K.D Y + K.bq) := by
    intro v hv
    obtain ⟨hvH, hvD⟩ := mem_filter.1 hv
    exact mem_Icc.2 ⟨H_nonneg hvH, by omega⟩
  have := card_le_card hlow
  rw [Int.card_Icc] at this
  have hb := K.bq_nonneg
  have e : ((K.D Y + K.bq + 1 - 0).toNat : ℤ) = K.D Y + K.bq + 1 := by
    rw [Int.toNat_of_nonneg (by omega)]; ring
  unfold h
  omega

/-- Missing elements of `[0, h_X]` from `H_X`. -/
theorem miss_le {n : ℤ} (hn : 0 ≤ n) {X Y : Fin 3} (hXY : X ≠ Y) (hDY : 0 ≤ K.D Y) :
    (((Icc 0 (K.h n X)) \ K.H n X).card : ℤ) ≤
      max (K.D Y + K.bq + 1 - K.h n X) 0 + 2 * K.aH n Y + 1 := by
  classical
  have hc := K.hole_count hn hXY
  set T := K.D Y + K.bq with hT
  have hb := K.bq_nonneg
  -- `H_X ∩ [0, T]` has at least `h_X − a_Y` elements
  have hsplit := card_filter_add_card_filter_not (s := K.H n X) (fun v => T < v)
  have hlow : ((K.H n X).filter (fun v => ¬ T < v)) ⊆ Icc 0 T := by
    intro v hv
    obtain ⟨hvH, hvD⟩ := mem_filter.1 hv
    exact mem_Icc.2 ⟨H_nonneg hvH, by omega⟩
  have hcov : (Icc 0 (K.h n X)) \ K.H n X ⊆
      ((Icc 0 T) \ ((K.H n X).filter (fun v => ¬ T < v))) ∪ Icc (T + 1) (K.h n X) := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
    rw [mem_Icc] at hv1
    rcases le_or_gt v T with h | h
    · refine mem_union_left _ (mem_sdiff.2 ⟨mem_Icc.2 ⟨hv1.1, h⟩, fun h' => hv2 (mem_filter.1 h').1⟩)
    · exact mem_union_right _ (mem_Icc.2 ⟨by omega, hv1.2⟩)
  have c1 := card_le_card hcov
  have c2 := card_union_le ((Icc 0 T) \ ((K.H n X).filter (fun v => ¬ T < v))) (Icc (T + 1) (K.h n X))
  rw [card_sdiff_of_subset hlow, Int.card_Icc, Int.card_Icc] at c2
  have hlowc := card_le_card hlow
  rw [Int.card_Icc] at hlowc
  have e1 : ((T + 1 - 0).toNat : ℤ) = T + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
  have e2 : ((K.h n X + 1 - (T + 1)).toNat : ℤ) ≤ max (K.h n X - T) 0 := by
    rcases le_total 0 (K.h n X - T) with h | h
    · rw [Int.toNat_of_nonneg (by omega), max_eq_left h]; omega
    · rw [Int.toNat_of_nonpos (by omega), max_eq_right h]; simp
  have hhX := K.h_le_D hn hXY hDY
  have hpush : (((Icc 0 (K.h n X)) \ K.H n X).card : ℤ) ≤
      ((T + 1 - 0).toNat - ((K.H n X).filter (fun v => ¬ T < v)).card : ℕ) +
        ((K.h n X + 1 - (T + 1)).toNat : ℤ) := by
    have := le_trans c1 c2; exact_mod_cast this
  have hsub : (((T + 1 - 0).toNat - ((K.H n X).filter (fun v => ¬ T < v)).card : ℕ) : ℤ) =
      (T + 1) - ((K.H n X).filter (fun v => ¬ T < v)).card := by
    rw [Nat.cast_sub hlowc, e1]
  have hh : K.h n X = ((K.H n X).filter (fun v => T < v)).card +
      ((K.H n X).filter (fun v => ¬ T < v)).card := by unfold h; exact_mod_cast hsplit.symm
  rw [hsub] at hpush
  have : max (K.h n X - T) 0 ≤ K.aH n Y + 1 := by
    apply max_le _ (by linarith [K.aH_nonneg n Y]); omega
  have : (T + 1) - ((K.H n X).filter (fun v => ¬ T < v)).card ≤ max (T + 1 - K.h n X) 0 + K.aH n Y := by
    have := le_max_left (T + 1 - K.h n X) 0; omega
  omega

/-- The facts of step (1) at one cut. -/
structure S1 (n : ℤ) (X : Fin 3) (ζ : ℤ) : Prop where
  hw : K.Window n
  hn : 0 ≤ n
  hD : ∀ V, K.D V ≤ n
  D0 : ∀ V, 0 ≤ K.D V
  e0 : ∀ V, 0 ≤ K.e V
  hY : K.h n (j3 X) ≤ ζ
  hZ : K.h n (k3 X) ≤ ζ

variable {K}

/-- **Lemma w8b-populated (1)**: orders of magnitude. -/
theorem S1.bounds {n : ℤ} {X : Fin 3} {ζ : ℤ} (hs : K.S1 n X ζ) :
    K.sig X + K.aH n (j3 X) + K.aH n (k3 X) + K.d n X + K.bq ≤ 3 * ζ - 2 ∧
    K.h n X - 1 - 3 * ζ ≤ K.D (j3 X) ∧ K.D (j3 X) ≤ K.h n X + 3 * ζ - 3 ∧
    K.h n X - 1 - 3 * ζ ≤ K.D (k3 X) ∧ K.D (k3 X) ≤ K.h n X + 3 * ζ - 3 ∧
    K.sig (j3 X) + K.aH n X + K.d n (j3 X) ≤ 6 * ζ - 2 ∧
    K.sig (k3 X) + K.aH n X + K.d n (k3 X) ≤ 6 * ζ - 2 ∧
    2 - ζ ≤ K.E X ∧ K.E X ≤ 2 * ζ ∧ K.E (j3 X) ≤ K.h n X + ζ ∧ K.E (k3 X) ≤ K.h n X + ζ ∧
    (((Icc 0 (K.h n X)) \ K.H n X).card : ℤ) ≤ 12 * ζ + 1 := by
  have EX := K.Ebound hs.hw hs.hD X
  have EY := K.Ebound hs.hw hs.hD (j3 X)
  have EZ := K.Ebound hs.hw hs.hD (k3 X)
  have DY := K.D_eq_E (j3 X)
  have DZ := K.D_eq_E (k3 X)
  rw [j3_k3, k3_j3] at EY DY
  rw [j3_k3', k3_k3] at EZ DZ
  have hXY : X ≠ j3 X := by fin_cases X <;> decide
  have hXZ : X ≠ k3 X := by fin_cases X <;> decide
  have hY1 := K.h_le_D hs.hn hXY (hs.D0 _)
  have hZ1 := K.h_le_D hs.hn hXZ (hs.D0 _)
  have hm1 := K.miss_le hs.hn hXY (hs.D0 _)
  have := K.sig_nonneg X; have := K.sig_nonneg (j3 X); have := K.sig_nonneg (k3 X)
  have := K.aH_nonneg n X; have := K.aH_nonneg n (j3 X); have := K.aH_nonneg n (k3 X)
  have := d_nonneg (K := K) n X; have := d_nonneg (K := K) n (j3 X)
  have := d_nonneg (K := K) n (k3 X); have := K.bq_nonneg
  have := hs.e0 X; have := hs.e0 (j3 X); have := hs.e0 (k3 X)
  have hh0 : 0 ≤ K.h n (j3 X) := by unfold h; positivity
  have hh1 : 0 ≤ K.h n (k3 X) := by unfold h; positivity
  have hY := hs.hY; have hZ := hs.hZ
  have o1 : K.sig X + K.aH n (j3 X) + K.aH n (k3 X) + K.d n X + K.bq ≤ 3 * ζ - 2 := by linarith
  have o2 : K.D (j3 X) ≤ K.h n X + 3 * ζ - 3 := by linarith
  have o3 : K.h n X - 1 - 3 * ζ ≤ K.D (j3 X) := by linarith
  refine ⟨o1, o3, o2, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, ?_⟩
  have : max (K.D (j3 X) + K.bq + 1 - K.h n X) 0 ≤ 6 * ζ := max_le (by linarith) (by linarith)
  linarith

end Config

end BridgePlan.HalfB
