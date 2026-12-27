import P.Bridge.HalfB.PopA

/-!
# Block `HalfB`: Lemma w8b-populated, step (2) (`q = o(W)`), the doubling

w8b-s4.tex, Lemma w8b-populated (2). Abstract form: integer sets `SX, SY, SZ` with `0 ∈ SY`, no
`a ∈ SX, c ∈ SZ` with `a + c ≤ q` and `q − a − c ∈ SY`, and at most `σZ` (resp. `σX`) integers `j ∈ [0, q]`
with `j ∉ SX` (resp. `SZ`) and `q − j ∉ SY`. If `SY` has at most `μ` points in `[q − n, q]`, then
`SX, SZ` miss at most `μ + σ` points of `[0, n]` (`miss_bound`), so every `t ∈ [0, min(2n, q)]` far from
both ends is a sum `a + c` and `q − t ∉ SY`: at most `4μ + 2σ` points of `SY` in `[q − min(2n, q), q]`
(`double`); at `n = q`, `t = q` gives `q < 2μ + σ` (`final`). Iterated (`iterate`): if `2^J n₀ ≥ q`,
`q < 2 · 4^J (μ₀ + σ)`.
-/

open Finset

namespace BridgePlan.HalfB.Doubling

variable {SX SY SZ : Finset ℤ} {q σX σZ : ℤ}

structure Hyp (SX SY SZ : Finset ℤ) (q σX σZ : ℤ) : Prop where
  q0 : 0 ≤ q
  y0 : (0 : ℤ) ∈ SY
  av : ∀ a ∈ SX, ∀ c ∈ SZ, 0 ≤ a → 0 ≤ c → a + c ≤ q → q - (a + c) ∉ SY
  covZ : (((Icc 0 q).filter (fun j => j ∉ SX ∧ q - j ∉ SY)).card : ℤ) ≤ σZ
  covX : (((Icc 0 q).filter (fun j => j ∉ SZ ∧ q - j ∉ SY)).card : ℤ) ≤ σX

theorem miss_aux (S : Finset ℤ) (σ : ℤ) (hq : 0 ≤ q)
    (hcov : (((Icc 0 q).filter (fun j => j ∉ S ∧ q - j ∉ SY)).card : ℤ) ≤ σ)
    {n μ : ℤ} (hn : 0 ≤ n) (hnq : n ≤ q) (hμ : ((SY.filter (fun y => q - n ≤ y ∧ y ≤ q)).card : ℤ) ≤ μ) :
    (((Icc 0 n) \ S).card : ℤ) ≤ μ + σ := by
  classical
  have hcovs : (Icc 0 n) \ S ⊆ ((Icc 0 n).filter (fun j => q - j ∈ SY)) ∪
      ((Icc 0 q).filter (fun j => j ∉ S ∧ q - j ∉ SY)) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_sdiff.1 hj
    rw [mem_Icc] at hj1
    by_cases h : q - j ∈ SY
    · exact mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 hj1, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_Icc.2 ⟨hj1.1, by omega⟩, hj2, h⟩)
  have h1 : ((Icc 0 n).filter (fun j => q - j ∈ SY)).card ≤
      (SY.filter (fun y => q - n ≤ y ∧ y ≤ q)).card := by
    apply card_le_card_of_injOn (fun j => q - j)
    · intro j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.1 (mem_coe.1 hj)
      rw [mem_Icc] at hj1
      simp only [coe_filter, Set.mem_setOf_eq]
      exact ⟨hj2, by omega, by omega⟩
    · intro a _ b _ e; simp only at e; linarith
  have := (card_le_card hcovs).trans (card_union_le _ _)
  have h1' : (((Icc 0 n).filter (fun j => q - j ∈ SY)).card : ℤ) ≤ μ := le_trans (by exact_mod_cast h1) hμ
  have : (((Icc 0 n) \ S).card : ℤ) ≤ ((Icc 0 n).filter (fun j => q - j ∈ SY)).card +
      ((Icc 0 q).filter (fun j => j ∉ S ∧ q - j ∉ SY)).card := by exact_mod_cast this
  linarith

/-- No point `q − t` of `SY` with `t` far from both ends of `[0, 2n]`. -/
theorem far_free (h : Hyp SX SY SZ q σX σZ) {n t R : ℤ} (hn : 0 ≤ n) (hnq : n ≤ q)
    (hR : (((Icc 0 n) \ SX).card : ℤ) + (((Icc 0 n) \ SZ).card : ℤ) ≤ R)
    (ht0 : R ≤ t) (ht1 : R ≤ 2 * n - t) (htq : t ≤ q) : q - t ∉ SY := by
  classical
  intro hy
  set A := Icc (max 0 (t - n)) (min n t)
  have hA : R + 1 ≤ (A.card : ℤ) := by
    rw [Int.card_Icc]
    rcases le_total t n with h1 | h1
    · rw [max_eq_left (by omega), min_eq_right h1, Int.toNat_of_nonneg (by omega)]; omega
    · rw [max_eq_right (by omega), min_eq_left h1, Int.toNat_of_nonneg (by omega)]; omega
  have hsub : A ⊆ ((Icc 0 n) \ SX) ∪ (((Icc 0 n) \ SZ).image (fun c => t - c)) := by
    intro a ha
    rw [mem_Icc] at ha
    have ha1 := le_max_left 0 (t - n); have ha2 := le_max_right 0 (t - n)
    have ha3 := min_le_left n t; have ha4 := min_le_right n t
    by_cases hX : a ∈ SX
    · by_cases hZ : t - a ∈ SZ
      · exact absurd hy (by
          have := h.av a hX (t - a) hZ (by omega) (by omega) (by omega)
          rwa [show a + (t - a) = t by ring] at this)
      · exact mem_union_right _ (mem_image.2 ⟨t - a, mem_sdiff.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hZ⟩,
          by ring⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hX⟩)
  have c1 := (card_le_card hsub).trans (card_union_le _ _)
  have c2 := card_image_le (s := (Icc 0 n) \ SZ) (f := fun c => t - c)
  have : (A.card : ℤ) ≤ (((Icc 0 n) \ SX).card : ℤ) + (((Icc 0 n) \ SZ).card : ℤ) := by
    exact_mod_cast c1.trans (Nat.add_le_add_left c2 _)
  linarith

/-- **The doubling step.** -/
theorem double (h : Hyp SX SY SZ q σX σZ) {n μ : ℤ} (hn : 0 ≤ n) (hnq : n ≤ q)
    (hμ : ((SY.filter (fun y => q - n ≤ y ∧ y ≤ q)).card : ℤ) ≤ μ) :
    ((SY.filter (fun y => q - min (2 * n) q ≤ y ∧ y ≤ q)).card : ℤ) ≤ 4 * μ + 2 * (σX + σZ) := by
  classical
  have mX := miss_aux SX σZ h.q0 h.covZ hn hnq hμ
  have mZ := miss_aux SZ σX h.q0 h.covX hn hnq hμ
  set R := (((Icc 0 n) \ SX).card : ℤ) + (((Icc 0 n) \ SZ).card : ℤ)
  have hR0 : 0 ≤ R := by positivity
  have hsub : (SY.filter (fun y => q - min (2 * n) q ≤ y ∧ y ≤ q)).image (fun y => q - y) ⊆
      Icc 0 (R - 1) ∪ Icc (2 * n - R + 1) (2 * n) := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := mem_image.1 ht
    obtain ⟨hyS, hy1, hy2⟩ := mem_filter.1 hy
    have hm1 := min_le_left (2 * n) q; have hm2 := min_le_right (2 * n) q
    by_contra hno
    simp only [mem_union, mem_Icc, not_or, not_and_or, not_le] at hno
    apply far_free h hn hnq le_rfl (t := q - y) (by omega) (by omega) (by omega)
    rwa [show q - (q - y) = y by ring]
  have c1 := card_le_card hsub
  rw [card_image_of_injective _ (fun a b e => by simpa using e)] at c1
  have c2 := card_union_le (Icc 0 (R - 1)) (Icc (2 * n - R + 1) (2 * n))
  rw [Int.card_Icc, Int.card_Icc] at c2
  have e1 : ((R - 1 + 1 - 0).toNat : ℤ) = R := by rw [Int.toNat_of_nonneg (by omega)]; ring
  have e2 : ((2 * n + 1 - (2 * n - R + 1)).toNat : ℤ) = R := by rw [Int.toNat_of_nonneg (by omega)]; ring
  have : ((SY.filter (fun y => q - min (2 * n) q ≤ y ∧ y ≤ q)).card : ℤ) ≤ 2 * R := by
    have := c1.trans c2
    have h' : ((SY.filter (fun y => q - min (2 * n) q ≤ y ∧ y ≤ q)).card : ℤ) ≤
        ((R - 1 + 1 - 0).toNat : ℤ) + ((2 * n + 1 - (2 * n - R + 1)).toNat : ℤ) := by exact_mod_cast this
    linarith
  linarith

/-- **The last step**: at `n = q`, `q < 2μ + σ`. -/
theorem final (h : Hyp SX SY SZ q σX σZ) {μ : ℤ}
    (hμ : ((SY.filter (fun y => q - q ≤ y ∧ y ≤ q)).card : ℤ) ≤ μ) : q < 2 * μ + σX + σZ := by
  have mX := miss_aux SX σZ h.q0 h.covZ h.q0 le_rfl hμ
  have mZ := miss_aux SZ σX h.q0 h.covX h.q0 le_rfl hμ
  by_contra hno
  push Not at hno
  exact far_free h h.q0 le_rfl le_rfl (t := q) (by omega) (by omega) le_rfl
    (by rw [sub_self]; exact h.y0)

/-- **Iterated doubling.** -/
theorem iterate (h : Hyp SX SY SZ q σX σZ) {n0 μ0 : ℤ} (hn0 : 0 ≤ n0) (hn0q : n0 ≤ q)
    (hμ0 : ((SY.filter (fun y => q - n0 ≤ y ∧ y ≤ q)).card : ℤ) ≤ μ0) (J : ℕ)
    (hJ : q ≤ 2 ^ J * n0) : q < 2 * (4 ^ J * (μ0 + σX + σZ)) := by
  have hσ : 0 ≤ σX + σZ := by
    have := h.covX; have := h.covZ
    have : (0 : ℤ) ≤ (((Icc 0 q).filter (fun j => j ∉ SZ ∧ q - j ∉ SY)).card : ℤ) := by positivity
    have : (0 : ℤ) ≤ (((Icc 0 q).filter (fun j => j ∉ SX ∧ q - j ∉ SY)).card : ℤ) := by positivity
    linarith
  -- `μ_k ≤ 4^k (μ0 + σ) − σ` at `n_k = min(2^k n0, q)`
  have key : ∀ k : ℕ, ((SY.filter (fun y => q - min (2 ^ k * n0) q ≤ y ∧ y ≤ q)).card : ℤ) ≤
      4 ^ k * (μ0 + σX + σZ) - (σX + σZ) := by
    intro k
    induction k with
    | zero => simp only [pow_zero, one_mul, min_eq_left hn0q]; linarith
    | succ k ih =>
      have hk0 : 0 ≤ min (2 ^ k * n0) q := le_min (by positivity) h.q0
      have := double h hk0 (min_le_right _ _) ih
      have e : min (2 * min (2 ^ k * n0) q) q = min (2 ^ (k + 1) * n0) q := by
        rw [pow_succ]
        rcases le_total (2 ^ k * n0) q with h1 | h1
        · rw [min_eq_left h1]; ring_nf
        · rw [min_eq_right h1, min_eq_right (by omega)]
          have : q ≤ 2 ^ k * 2 * n0 := by nlinarith
          rw [min_eq_right (by linarith)]
      rw [e] at this
      have : (4 : ℤ) ^ (k + 1) = 4 * 4 ^ k := by ring
      nlinarith
  have hk := key J
  rw [min_eq_right hJ] at hk
  have := final h hk
  have : (0 : ℤ) ≤ 4 ^ J * (μ0 + σX + σZ) := by
    have : 0 ≤ μ0 := le_trans (by positivity) hμ0
    exact mul_nonneg (by positivity) (by linarith)
  linarith

end BridgePlan.HalfB.Doubling

namespace BridgePlan.HalfB.Config

variable {p : ℕ} {K : Config p}

theorem filter_eq_JJ (X Y : Fin 3) :
    (Icc 0 K.q).filter (fun j => j ∉ K.S X ∧ K.q - j ∉ K.S Y) = K.JJ Y \ K.S X := by
  ext j; simp only [mem_filter, mem_sdiff, JJ]; tauto

/-- `S_Y` near `q`: positions `q − j` with `D_Y − j ∈ H_X` are not in `Y`. -/
theorem top_bound {n : ℤ} (hn : 0 ≤ n) {X Y : Fin 3} (hXY : X ≠ Y) (hDY : 0 ≤ K.D Y) :
    (((K.S Y).filter (fun y => K.q - min K.q (K.D Y) ≤ y ∧ y ≤ K.q)).card : ℤ) ≤
      (((Icc 0 (K.h n X)) \ K.H n X).card : ℤ) + max (K.D Y - K.h n X) 0 := by
  classical
  have h1 : ((K.S Y).filter (fun y => K.q - min K.q (K.D Y) ≤ y ∧ y ≤ K.q)).card ≤
      ((Icc 0 (K.D Y)) \ K.H n X).card := by
    apply card_le_card_of_injOn (fun y => y - K.q + K.D Y)
    · intro y hy
      obtain ⟨hyS, hy1, hy2⟩ := mem_filter.1 (mem_coe.1 hy)
      have := min_le_right K.q (K.D Y)
      simp only [mem_coe, mem_sdiff, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, fun hH => ?_⟩
      have := K.H_hole hn hXY hH
      apply this
      rwa [show y - K.q + K.D Y - K.m Y = y by simp only [m]; ring]
    · intro a _ b _ e; simp only at e; linarith
  have hcov : (Icc 0 (K.D Y)) \ K.H n X ⊆ ((Icc 0 (K.h n X)) \ K.H n X) ∪ Icc (K.h n X + 1) (K.D Y) := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
    rw [mem_Icc] at hv1
    rcases le_or_gt v (K.h n X) with h | h
    · exact mem_union_left _ (mem_sdiff.2 ⟨mem_Icc.2 ⟨hv1.1, h⟩, hv2⟩)
    · exact mem_union_right _ (mem_Icc.2 ⟨by omega, hv1.2⟩)
  have c2 := (card_le_card hcov).trans (card_union_le _ _)
  rw [Int.card_Icc] at c2
  have e : ((K.D Y + 1 - (K.h n X + 1)).toNat : ℤ) ≤ max (K.D Y - K.h n X) 0 := by
    rcases le_total 0 (K.D Y - K.h n X) with h | h
    · rw [Int.toNat_of_nonneg (by omega), max_eq_left h]; omega
    · rw [Int.toNat_of_nonpos (by omega), max_eq_right h]; simp
  have : (((K.S Y).filter (fun y => K.q - min K.q (K.D Y) ≤ y ∧ y ≤ K.q)).card : ℤ) ≤
      (((Icc 0 (K.h n X)) \ K.H n X).card : ℤ) + ((K.D Y + 1 - (K.h n X + 1)).toNat : ℤ) := by
    exact_mod_cast h1.trans c2
  linarith

/-- **Lemma w8b-populated (2)**, finite form: `q < 2 · 4^J (24ζ + 1)` if `2^J min(q, D_Y) ≥ q`. -/
theorem S1.q_small {n : ℤ} {X : Fin 3} {ζ : ℤ} (hs : K.S1 n X ζ) (hq : 0 ≤ K.q) (J : ℕ)
    (hJ : K.q ≤ 2 ^ J * min K.q (K.D (j3 X))) : K.q < 2 * (4 ^ J * (24 * ζ + 1)) := by
  classical
  obtain ⟨o1, o2, o3, -, -, -, o6, -, -, -, -, o7⟩ := hs.bounds
  have hXY : X ≠ j3 X := by fin_cases X <;> decide
  have hY : j3 (j3 X) = k3 X := j3_k3 X
  have hY' : k3 (j3 X) = X := k3_j3 X
  have hH : Doubling.Hyp (K.S X) (K.S (j3 X)) (K.S (k3 X)) K.q (K.sg X) (K.sg (k3 X)) := by
    refine ⟨hq, K.zero_mem _, fun a ha c hc _ _ _ hy => ?_, ?_, ?_⟩
    · exact K.avoid3 X ha hy hc (by ring)
    · rw [filter_eq_JJ]
      have := K.card_JJ_sub_k hq (j3 X)
      rw [hY'] at this; rw [this, hY]
    · rw [filter_eq_JJ]
      have := K.card_JJ_sub_j hq (j3 X)
      rw [hY] at this; rw [this, hY']
  have htop := K.top_bound hs.hn hXY (hs.D0 _)
  have hmax : max (K.D (j3 X) - K.h n X) 0 ≤ 3 * ζ := max_le (by linarith) (by
    have := K.aH_nonneg n (j3 X); have := K.bq_nonneg; have := K.sig_nonneg X
    have := d_nonneg (K := K) n X; have := K.aH_nonneg n (k3 X); linarith)
  have hn0 : 0 ≤ min K.q (K.D (j3 X)) := le_min hq (hs.D0 _)
  have := Doubling.iterate hH hn0 (min_le_left _ _) (μ0 := 15 * ζ + 1)
    (by linarith) J hJ
  have hsX : K.sg X ≤ 3 * ζ := by
    have : K.sig X = K.sg X := by unfold sig; rw [if_pos hq]
    have := K.aH_nonneg n (j3 X); have := K.bq_nonneg
    have := d_nonneg (K := K) n X; have := K.aH_nonneg n (k3 X); linarith
  have hsZ : K.sg (k3 X) ≤ 6 * ζ := by
    have : K.sig (k3 X) = K.sg (k3 X) := by unfold sig; rw [if_pos hq]
    have := K.aH_nonneg n X; have := d_nonneg (K := K) n (k3 X); linarith
  have hJ4 : (0 : ℤ) ≤ 4 ^ J := by positivity
  have : 4 ^ J * (15 * ζ + 1 + K.sg X + K.sg (k3 X)) ≤ 4 ^ J * (24 * ζ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hJ4
  linarith

end BridgePlan.HalfB.Config
