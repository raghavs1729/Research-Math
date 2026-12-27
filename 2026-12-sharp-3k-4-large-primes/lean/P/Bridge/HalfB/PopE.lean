import P.Bridge.HalfB.PopD
import P.Bridge.HalfB.Seam7

/-!
# Block `HalfB`: Lemma w8b-populated, step (5) (a contact gives a contradiction)

w8b-s4.tex, Lemma w8b-populated (5).
* `contact_w`: on a pair of sides whose points are core points (`10s ≤ 3p`) or high points (`L − s ≤ w`,
  `100 w ≤ p`), with `100 |2L − p| ≤ p`, some core–core sum equals a mixed sum (the height
  `2s − p·[s high]` would otherwise respect the modular equalities of the pair, contradicting RIGID,
  `PlanHyps.rigid_rational`). Same proof as halfb's `contact`, with wider ranges.
* `step5`: with the contact on `(Y, Z)` the seam length `k = Qs − min V_Y − min V_Z` is at least
  `h_X − O(ζ) − q − w`; SEAM (7) for a configuration (`seam7_config`, halfb) with `v = min(k − 1, h_X)`
  and `H_X ⊇ [0, h_X]` up to `O(ζ)` gives `v ≤ d_X + O(ζ)`: impossible when `h_X` is large.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

variable {p : ℕ} [Fact p.Prime]

set_option linter.unusedSectionVars false

/-- High points for the threshold `w`. -/
def HiW (c : HalfAI.LiftCfg p) (w : ℤ) (i : Fin 3) (s : ℤ) : Prop := c.L i - s ≤ w

instance (c : HalfAI.LiftCfg p) (w : ℤ) (i : Fin 3) (s : ℤ) : Decidable (HiW c w i s) := by
  unfold HiW; infer_instance

/-- The height `2s − p·[s high]`. -/
def htW (c : HalfAI.LiftCfg p) (w : ℤ) (i : Fin 3) (s : ℤ) : ℤ :=
  2 * s - (if HiW c w i s then (p : ℤ) else 0)

/-- A contact on the pair `(j, l)` for the threshold `w`. -/
def ContactW (c : HalfAI.LiftCfg p) (w : ℤ) (j l : Fin 3) : Prop :=
  ∃ y ∈ c.S j, ∃ z ∈ c.S l, ∃ y' ∈ c.S j, ∃ z' ∈ c.S l,
    ¬ HiW c w j y ∧ ¬ HiW c w l z ∧ (HiW c w j y' ↔ ¬ HiW c w l z') ∧ y + z = y' + z'

/-- The ranges of the populated case. -/
structure WFacts (c : HalfAI.LiftCfg p) (w : ℤ) (j l : Fin 3) : Prop where
  w0 : 0 ≤ w
  wp : 100 * w ≤ p
  Lj : 100 * |2 * c.L j - p| ≤ p
  Ll : 100 * |2 * c.L l - p| ≤ p
  cj : ∀ s ∈ c.S j, ¬ HiW c w j s → 10 * s ≤ 3 * p
  cl : ∀ s ∈ c.S l, ¬ HiW c w l s → 10 * s ≤ 3 * p

theorem lin_of_abs {x P : ℤ} (h : 100 * |x| ≤ P) : 100 * x ≤ P ∧ -P ≤ 100 * x := by
  have := le_abs_self x; have := neg_abs_le x
  constructor <;> linarith

set_option maxHeartbeats 1600000 in
theorem htW_respects (c : HalfAI.LiftCfg p) (w : ℤ) (j l : Fin 3) (hf : WFacts c w j l)
    (hno : ¬ ContactW c w j l) {y y' z z' : ℤ} (hy : y ∈ c.S j) (hy' : y' ∈ c.S j) (hz : z ∈ c.S l)
    (hz' : z' ∈ c.S l) (hd : (p : ℤ) ∣ (y + z) - (y' + z')) :
    htW c w j y + htW c w l z = htW c w j y' + htW c w l z' := by
  obtain ⟨m, hm⟩ := hd
  have by0 := c.sub j y hy; have by1 := c.sub j y' hy'
  have bz0 := c.sub l z hz; have bz1 := c.sub l z' hz'
  have hLj1 := lin_of_abs hf.Lj; have hLl1 := lin_of_abs hf.Ll
  have hw0 := hf.w0; have hwp := hf.wp
  have cy := hf.cj y hy; have cy' := hf.cj y' hy'
  have cz := hf.cl z hz; have cz' := hf.cl z' hz'
  have nc1 : ¬ (¬ HiW c w j y ∧ ¬ HiW c w l z ∧ (HiW c w j y' ↔ ¬ HiW c w l z') ∧ y + z = y' + z') :=
    fun h => hno ⟨y, hy, z, hz, y', hy', z', hz', h⟩
  have nc2 : ¬ (¬ HiW c w j y' ∧ ¬ HiW c w l z' ∧ (HiW c w j y ↔ ¬ HiW c w l z) ∧ y' + z' = y + z) :=
    fun h => hno ⟨y', hy', z', hz', y, hy, z, hz, h⟩
  have hp : (100 : ℤ) ≤ 100 * p := by have := (Fact.out : p.Prime).two_le; omega
  have hm1 : -1 ≤ m ∧ m ≤ 1 := by
    have hp0 : (0 : ℤ) < p := by have := (Fact.out : p.Prime).pos; omega
    constructor
    · by_contra h; push Not at h
      have : (p : ℤ) * m ≤ p * (-2) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · by_contra h; push Not at h
      have : (p : ℤ) * 2 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  unfold htW
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  all_goals simp only [mul_neg, mul_one, mul_zero] at hm
  all_goals
    by_cases a1 : HiW c w j y <;> by_cases a2 : HiW c w l z <;> by_cases a3 : HiW c w j y' <;>
      by_cases a4 : HiW c w l z' <;>
      simp only [a1, a2, a3, a4, ↓reduceIte, not_true, not_false_eq_true, true_and,
        false_and, and_false, iff_true, iff_false, forall_const,
        IsEmpty.forall_iff] at nc1 nc2 cy cy' cz cz' ⊢ <;>
      unfold HiW at a1 a2 a3 a4 <;> omega

/-- **Contact for the threshold `w`.** -/
theorem contact_w [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {w : ℤ} (j l : Fin 3) (hjl : j ≠ l)
    (hf : WFacts c w j l) {s0 : ℤ} (hs0 : s0 ∈ c.S j) (hs00 : 0 < s0) (hs0c : ¬ HiW c w j s0) :
    ContactW c w j l := by
  classical
  by_contra hno
  obtain ⟨d, hd, t, hX, -⟩ := hl
  let f : ZMod p → ℚ := fun x =>
    if hx : ∃ s ∈ c.S j, d * (s : ZMod p) + t j = x then (htW c w j (Classical.choose hx) : ℚ) else 0
  let g : ZMod p → ℚ := fun x =>
    if hx : ∃ s ∈ c.S l, d * (s : ZMod p) + t l = x then (htW c w l (Classical.choose hx) : ℚ) else 0
  have inj : ∀ i, ∀ s ∈ c.S i, ∀ s' ∈ c.S i, d * (s : ZMod p) + t i = d * (s' : ZMod p) + t i →
      s = s' := by
    intro i s hs s' hs' he
    have b := c.sub i s hs; have b' := c.sub i s' hs'
    exact eq_of_cast_eq b.1 (lt_of_le_of_lt b.2 (c.L_lt i)) b'.1 (lt_of_le_of_lt b'.2 (c.L_lt i))
      (mul_left_cancel₀ hd (add_right_cancel he))
  have hfv : ∀ s ∈ c.S j, f (d * (s : ZMod p) + t j) = htW c w j s := by
    intro s hs
    have hx : ∃ s' ∈ c.S j, d * (s' : ZMod p) + t j = d * (s : ZMod p) + t j := ⟨s, hs, rfl⟩
    simp only [f, dif_pos hx]
    have := Classical.choose_spec hx
    rw [inj j _ this.1 s hs this.2]
  have hgv : ∀ s ∈ c.S l, g (d * (s : ZMod p) + t l) = htW c w l s := by
    intro s hs
    have hx : ∃ s' ∈ c.S l, d * (s' : ZMod p) + t l = d * (s : ZMod p) + t l := ⟨s, hs, rfl⟩
    simp only [g, dif_pos hx]
    have := Classical.choose_spec hx
    rw [inj l _ this.1 s hs this.2]
  have hpair := extremal_pair A B C h j l hjl
  have hr' : 1 ≤ trioR (side A B C (3 - j - l)) (side A B C j) (side A B C l) := by
    rw [trioR_pair A B C j l hjl]; exact hr
  have hrig := rigid_rational hpair hr' f g (by
    intro x hx x' hx' y hy y' hy' he
    rw [hX j] at hx hx'; rw [hX l] at hy hy'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hy'
    rw [hfv s hs, hfv s' hs', hgv u hu, hgv u' hu']
    have hdv : (p : ℤ) ∣ (s + u) - (s' + u') := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have : d * (((s + u) - (s' + u') : ℤ) : ZMod p) = 0 := by
        push_cast; linear_combination he
      exact (mul_eq_zero.1 this).resolve_left hd
    exact_mod_cast htW_respects c w j l hf hno hs hs' hu hu' hdv)
  have h0 := c.zero_mem j
  have e := hrig.1 (d * ((0 : ℤ) : ZMod p) + t j) (by rw [hX j]; exact Finset.mem_image_of_mem _ h0)
    (d * ((s0 : ℤ) : ZMod p) + t j) (by rw [hX j]; exact Finset.mem_image_of_mem _ hs0)
  rw [hfv 0 h0, hfv s0 hs0] at e
  have h00 : ¬ HiW c w j 0 := by
    unfold HiW; have := lin_of_abs hf.Lj; have := hf.wp
    have := (Fact.out : p.Prime).two_le
    omega
  have : htW c w j 0 ≠ htW c w j s0 := by
    unfold htW; rw [if_neg h00, if_neg hs0c]; omega
  exact this (by exact_mod_cast e)

/-- **Lemma w8b-populated (5)**, finite form. -/
theorem step5 (c : HalfAI.LiftCfg p) {n ζ w : ℤ} {X : Fin 3} (hs : c.toConfig.S1 n X ζ)
    (hcon : ContactW c w (j3 X) (k3 X))
    (hcoreY : ∀ s ∈ c.S (j3 X), ¬ HiW c w (j3 X) s → 10 * s ≤ 3 * p)
    (hcoreZ : ∀ s ∈ c.S (k3 X), ¬ HiW c w (k3 X) s → 10 * s ≤ 3 * p)
    (hL : ∀ i, 100 * |2 * c.L i - p| ≤ p) (hnp : 100 * (n + 1) ≤ p) (hm : ∀ i, |c.toConfig.m i| ≤ n)
    (hwp : 100 * w ≤ p)
    (hw0 : 0 ≤ w) (hhX : 30 * ζ + 3 + |c.q| + w < c.toConfig.h n X) : False := by
  classical
  set K := c.toConfig with hK
  obtain ⟨o1, o2, -, o4, -, -, -, -, -, -, -, o7⟩ := hs.bounds
  obtain ⟨y0, hy0, z0, hz0, y1, hy1, z1, hz1, cy0, cz0, hmix, hsum⟩ := hcon
  have hQ : ∀ i, K.L i + K.m i = K.Qs := fun i => by have := K.L_sub_Qs i; linarith
  -- the contact points are interior
  have iy : n + 1 - K.m (j3 X) ≤ y0 ∧ y0 ≤ c.L (j3 X) - n - 1 := by
    have h1 := hcoreY y0 hy0 cy0; have h2 := hcoreZ z0 hz0 cz0
    have a1 := lin_of_abs (hL (j3 X)); have a2 := lin_of_abs (hL (k3 X))
    have m1 := abs_le.1 (hm (j3 X))
    have bz1 := c.sub _ z1 hz1; have by1 := c.sub _ y1 hy1
    by_cases hh : HiW c w (j3 X) y1
    · unfold HiW at hh; constructor <;> linarith
    · have hz1h : HiW c w (k3 X) z1 := by tauto
      unfold HiW at hz1h; constructor <;> linarith
  have iz : n + 1 - K.m (k3 X) ≤ z0 ∧ z0 ≤ c.L (k3 X) - n - 1 := by
    have h1 := hcoreY y0 hy0 cy0; have h2 := hcoreZ z0 hz0 cz0
    have a1 := lin_of_abs (hL (j3 X)); have a2 := lin_of_abs (hL (k3 X))
    have m1 := abs_le.1 (hm (k3 X))
    have bz1 := c.sub _ z1 hz1; have by1 := c.sub _ y1 hy1
    by_cases hh : HiW c w (j3 X) y1
    · unfold HiW at hh; constructor <;> linarith
    · have hz1h : HiW c w (k3 X) z1 := by tauto
      unfold HiW at hz1h; constructor <;> linarith
  have hVY : K.L (j3 X) - y0 ∈ K.V n (j3 X) := by
    rw [Config.mem_V' (K := K)]
    have := c.sub _ y0 hy0
    refine ⟨K.mem_dfc.2 ⟨by simpa [hK, HalfAI.LiftCfg.toConfig] using hy0, by
      simp only [hK, HalfAI.LiftCfg.toConfig]; linarith, by simp only [hK, HalfAI.LiftCfg.toConfig]; linarith⟩,
      by simp only [hK, HalfAI.LiftCfg.toConfig] at iy ⊢; linarith, by have := hQ (j3 X); linarith [iy.1]⟩
  have hVZ : K.L (k3 X) - z0 ∈ K.V n (k3 X) := by
    rw [Config.mem_V' (K := K)]
    have := c.sub _ z0 hz0
    refine ⟨K.mem_dfc.2 ⟨by simpa [hK, HalfAI.LiftCfg.toConfig] using hz0, by
      simp only [hK, HalfAI.LiftCfg.toConfig]; linarith, by simp only [hK, HalfAI.LiftCfg.toConfig]; linarith⟩,
      by simp only [hK, HalfAI.LiftCfg.toConfig] at iz ⊢; linarith, by have := hQ (k3 X); linarith [iz.1]⟩
  have hBY := min'_le _ _ hVY
  have hBZ := min'_le _ _ hVZ
  set kk := K.Qs - (K.V n (j3 X)).min' ⟨_, hVY⟩ - (K.V n (k3 X)).min' ⟨_, hVZ⟩
  -- the seam is long: `k ≥ h_X − 1 − 3ζ − q − w`
  have hQs : K.Qs = c.L 0 + c.L 1 + c.L 2 - p - c.q := rfl
  have hsum3 : c.L X + c.L (j3 X) + c.L (k3 X) = c.L 0 + c.L 1 + c.L 2 := by
    fin_cases X <;> simp [j3, k3] <;> ring
  have hDY : K.D (j3 X) = c.L X + c.L (k3 X) - p := by
    simp only [Config.D, Config.j3_k3, Config.k3_j3, hK, HalfAI.LiftCfg.toConfig]; try ring
  have hDZ : K.D (k3 X) = c.L X + c.L (j3 X) - p := by
    simp only [Config.D, Config.j3_k3', Config.k3_k3, hK, HalfAI.LiftCfg.toConfig]; try ring
  have hqabs := le_abs_self c.q
  have hk : K.h n X - 1 - 3 * ζ - |c.q| - w ≤ kk := by
    have bz1 := c.sub _ z1 hz1; have by1 := c.sub _ y1 hy1
    by_cases hh : HiW c w (j3 X) y1
    · unfold HiW at hh
      have : K.Qs - (K.L (j3 X) - y0) - (K.L (k3 X) - z0) ≥ K.D (k3 X) - c.q - w := by
        simp only [hK, HalfAI.LiftCfg.toConfig] at *; rw [hDZ]; linarith
      linarith
    · have hz1h : HiW c w (k3 X) z1 := by tauto
      unfold HiW at hz1h
      have : K.Qs - (K.L (j3 X) - y0) - (K.L (k3 X) - z0) ≥ K.D (j3 X) - c.q - w := by
        simp only [hK, HalfAI.LiftCfg.toConfig] at *; rw [hDY]; linarith
      linarith
  -- `v = min(k − 1, h_X)`
  have hh0 : 0 ≤ K.h n X := by unfold Config.h; positivity
  have hζ : 0 ≤ ζ := by have := hs.hY; have : 0 ≤ K.h n (j3 X) := by unfold Config.h; positivity
                        linarith
  set v : ℕ := (min (kk - 1) (K.h n X)).toNat with hv
  have hv' : (v : ℤ) = min (kk - 1) (K.h n X) := Int.toNat_of_nonneg (le_min (by
    have := abs_nonneg c.q; linarith) hh0)
  have h7 := K.seam7_config n hs.hn X ⟨_, hVY⟩ ⟨_, hVZ⟩ v (by rw [hv']; have := min_le_left (kk - 1) (K.h n X); linarith)
  -- `H_X` contains all but `12ζ + 1` points of `[0, v]`
  have hvh : (v : ℤ) ≤ K.h n X := by rw [hv']; exact min_le_right _ _
  have hlow : (v : ℤ) + 1 - (12 * ζ + 1) ≤ (((K.H n X).filter (fun u => u ≤ (v : ℤ))).card : ℤ) := by
    have hcov : Icc 0 (v : ℤ) ⊆ ((K.H n X).filter (fun u => u ≤ (v : ℤ))) ∪ ((Icc 0 (K.h n X)) \ K.H n X) := by
      intro u hu
      rw [mem_Icc] at hu
      by_cases huH : u ∈ K.H n X
      · exact mem_union_left _ (mem_filter.2 ⟨huH, hu.2⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_Icc.2 ⟨hu.1, by linarith⟩, huH⟩)
    have := (card_le_card hcov).trans (card_union_le _ _)
    rw [Int.card_Icc] at this
    have e : ((v + 1 - 0 : ℤ).toNat : ℤ) = v + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
    have : (((v : ℤ) + 1 - 0).toNat : ℤ) ≤ (((K.H n X).filter (fun u => u ≤ (v : ℤ))).card : ℤ) +
        (((Icc 0 (K.h n X)) \ K.H n X).card : ℤ) := by exact_mod_cast this
    linarith
  have hsplit := card_filter_add_card_filter_not (s := K.H n X) (fun u => u ≤ (v : ℤ))
  have hsplit' : (((K.H n X).filter (fun u => (v : ℤ) < u)).card : ℤ) =
      K.h n X - (((K.H n X).filter (fun u => u ≤ (v : ℤ))).card : ℤ) := by
    have e : (K.H n X).filter (fun u => ¬ u ≤ (v : ℤ)) = (K.H n X).filter (fun u => (v : ℤ) < u) := by
      ext u; simp only [mem_filter, not_le]
    rw [e] at hsplit
    unfold Config.h; push_cast [← hsplit]; ring
  have hd := Config.d_nonneg (K := K) n X
  have hvlow : K.h n X - 2 - 3 * ζ - |c.q| - w ≤ (v : ℤ) := by
    rw [hv']; exact le_min (by linarith) (by have := abs_nonneg c.q; linarith)
  rw [hsplit'] at h7
  have := K.sig_nonneg X; have := K.aH_nonneg n (j3 X); have := K.aH_nonneg n (k3 X)
  have := K.bq_nonneg
  linarith

end BridgePlan.HalfB
