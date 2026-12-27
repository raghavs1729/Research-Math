import P.Bridge.HalfB.SeamStep3

/-!
# Block `HalfB`: Lemma w8b-five (f) — at most one `α_X > q̂`

w8b-s5.tex, Lemma w8b-five (f). The text uses (I6) (exchange). Here the same trio
`(Z ∖ {z*}, X ∪ {w_X}, Y ∪ {w_Y})` is shown admissible with excess `r − 1` and containing the old sides
`X, Y` in their positions, which B1's statement `no_earlier_containing_two` (1.5(d)) excludes; so no
named exchange hypothesis is needed.
* `exch_contra`: the general deletion–insertion step for a lift (one point deleted from side `Z`, one
  integer added to each of `X`, `Y`, avoidance checked on integers).
* `five_f`: if `q ≥ 0`, `16q ≤ N`, then not both `α_X > q + 1` and `α_Y > q + 1` (`X ≠ Y`).
-/

open Finset

namespace BridgePlan.HalfB

open LowDensity

variable {p : ℕ} [Fact p.Prime]

theorem side_three_sub {A B C : Finset (ZMod p)} {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z)
    (hXZ : X ≠ Z) : side A B C (3 - X - Y) = side A B C Z := by
  fin_cases X <;> fin_cases Y <;> fin_cases Z <;> simp_all <;> rfl

theorem sum3' {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) {a b c : Fin 3} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) : f a + f b + f c = f 0 + f 1 + f 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> abel

theorem card_translate {X Y : Finset (ZMod p)} (h : IsTranslate X Y) : X.card = Y.card := by
  obtain ⟨t, rfl⟩ := h; exact card_image_of_injective _ (add_left_injective t)

/-- Deleting one point of side `Z` and adding one integer to each of `X`, `Y` keeps an avoiding trio:
impossible for an extremal lift (B1 `no_earlier_containing_two`). -/
theorem exch_contra [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (c : HalfAI.LiftCfg p)
    (hl : c.IsLiftOf (side A B C)) {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    {z0 wX wY : ℤ} (hz0 : z0 ∈ c.S Z) (hZ2 : 2 ≤ (c.S Z).card)
    (hwX : wX ∉ c.S X) (hwX0 : 0 ≤ wX) (hwXp : wX < p)
    (hwY : wY ∉ c.S Y) (hwY0 : 0 ≤ wY) (hwYp : wY < p)
    (hav : ∀ z ∈ c.S Z, z ≠ z0 → ∀ x, (x ∈ c.S X ∨ x = wX) → ∀ y, (y ∈ c.S Y ∨ y = wY) →
      ¬ ((p : ℤ) ∣ x + y + z - c.q)) : False := by
  classical
  have hl' := hl
  obtain ⟨d, hd, t, hX, hsum⟩ := hl
  set ι : Fin 3 → ℤ → ZMod p := fun i z => d * (z : ZMod p) + t i with hι
  have inj : ∀ i, ∀ z z' : ℤ, 0 ≤ z → z < p → 0 ≤ z' → z' < p → ι i z = ι i z' → z = z' := by
    intro i z z' h1 h2 h3 h4 he
    simp only [hι, add_left_inj] at he
    have := mul_left_cancel₀ hd he
    have hdv : (p : ℤ) ∣ z - z' := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [this]; ring
    obtain ⟨k, hk⟩ := hdv
    have : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hk' | hk'
      · nlinarith
      · nlinarith
    subst this; omega
  have Lp : ∀ i, c.L i < p := c.L_lt
  have subI : ∀ i, ∀ z ∈ c.S i, 0 ≤ z ∧ z < p := fun i z hz => by
    have := c.sub i z hz; have := Lp i; constructor <;> omega
  set A' := (side A B C Z).erase (ι Z z0)
  set B' := insert (ι X wX) (side A B C X)
  set C' := insert (ι Y wY) (side A B C Y)
  have hmem : ∀ i z, z ∈ c.S i → ι i z ∈ side A B C i := fun i z hz => by
    rw [hX i]; exact mem_image.2 ⟨z, hz, rfl⟩
  have hnX : ι X wX ∉ side A B C X := by
    rw [hX X]; intro hm
    obtain ⟨x, hx, he⟩ := mem_image.1 hm
    have := inj X x wX (subI X x hx).1 (subI X x hx).2 hwX0 hwXp he
    exact hwX (this ▸ hx)
  have hnY : ι Y wY ∉ side A B C Y := by
    rw [hX Y]; intro hm
    obtain ⟨y, hy, he⟩ := mem_image.1 hm
    have := inj Y y wY (subI Y y hy).1 (subI Y y hy).2 hwY0 hwYp he
    exact hwY (this ▸ hy)
  have cs := fun i => card_side c hl' i
  have cA : (A'.card : ℤ) = (c.S Z).card - 1 := by
    rw [card_erase_of_mem (hmem Z z0 hz0), cs]; have := hZ2; push_cast [show 1 ≤ (c.S Z).card by omega]; ring
  have cB : (B'.card : ℤ) = (c.S X).card + 1 := by rw [card_insert_of_notMem hnX, cs]; push_cast; ring
  have cC : (C'.card : ℤ) = (c.S Y).card + 1 := by rw [card_insert_of_notMem hnY, cs]; push_cast; ring
  -- avoidance
  have tsum : t X + t Y + t Z = t 0 + t 1 + t 2 := sum3' t hXY hYZ hXZ
  have hav' : Avoids A' B' C' := by
    intro a ha b hb e he
    obtain ⟨ha1, ha2⟩ := mem_erase.1 ha
    rw [hX Z] at ha2
    obtain ⟨z, hz, rfl⟩ := mem_image.1 ha2
    have hzz : z ≠ z0 := fun h' => ha1 (by rw [h'])
    have hbx : ∃ x, (x ∈ c.S X ∨ x = wX) ∧ b = ι X x := by
      rcases mem_insert.1 hb with hb | hb
      · exact ⟨wX, Or.inr rfl, hb⟩
      · rw [hX X] at hb; obtain ⟨x, hx, rfl⟩ := mem_image.1 hb; exact ⟨x, Or.inl hx, rfl⟩
    have hcy : ∃ y, (y ∈ c.S Y ∨ y = wY) ∧ e = ι Y y := by
      rcases mem_insert.1 he with he | he
      · exact ⟨wY, Or.inr rfl, he⟩
      · rw [hX Y] at he; obtain ⟨y, hy, rfl⟩ := mem_image.1 he; exact ⟨y, Or.inl hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hbx
    obtain ⟨y, hy, rfl⟩ := hcy
    intro h0
    apply hav z hz hzz x hx y hy
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : d * (((x + y + z - c.q : ℤ)) : ZMod p) = 0 := by
      push_cast
      have e1 : d * (z : ZMod p) + t Z + (d * (x : ZMod p) + t X) + (d * (y : ZMod p) + t Y) = 0 := h0
      linear_combination e1 - hsum - tsum
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hd
    · exact h'
  -- admissibility with excess `r − 1`
  have hadm := h.bad.1
  have hr' : trioR A' B' C' = trioR A B C - 1 := by
    have e : trioR A B C = c.toConfig.r := trioR_lift c hl'
    rw [e]
    show (p : ℤ) - A'.card - B'.card - C'.card = _
    rw [cA, cB, cC]; simp only [Config.r, Config.x, HalfAI.LiftCfg.toConfig]
    have := sum3 (fun i => ((c.S i).card : ℤ)) hXY hYZ hXZ
    linarith
  have big : ∀ i, trioR A B C + 3 ≤ ((c.S i).card : ℤ) := fun i => by
    have := adm_side hadm i
    have hd0 : 0 ≤ delta (trioR A B C) (side A B C i) (side A B C (j3 i)) (side A B C (k3 i)) := by
      unfold delta; split_ifs <;> norm_num
    rw [← cs]; linarith
  have dle : ∀ (r : ℤ) (U V W : Finset (ZMod p)), delta r U V W ≤ 1 := fun r U V W => by
    unfold delta; split_ifs <;> norm_num
  have hA'ne : A'.Nonempty := by rw [← card_pos]; have := cA; omega
  have hadm' : Admissible A' B' C' := by
    refine ⟨hA'ne, ⟨_, mem_insert_self _ _⟩, ⟨_, mem_insert_self _ _⟩, hav', ?_, ?_, ?_⟩
    · rw [hr']
      unfold delta
      split_ifs with hc
      · rcases hc with ⟨-, hT | hT⟩ | ⟨-, -, h4, -⟩
        · have := card_translate hT; have := big X; push_cast [this] at cA ⊢; omega
        · have := card_translate hT; have := big Y; push_cast [this] at cA ⊢; omega
        · have := big X; have := cB; omega
      · have := big Z; omega
    · rw [hr']; have := dle (trioR A B C - 1) B' A' C'; have := big X; omega
    · rw [hr']; have := dle (trioR A B C - 1) C' A' B'; have := big Y; omega
  have hext := extremal_pair A B C h X Y hXY
  rw [side_three_sub hXY hYZ hXZ] at hext
  have hrr : trioR (side A B C Z) (side A B C X) (side A B C Y) = trioR A B C := by
    rw [← side_three_sub (A := A) (B := B) (C := C) hXY hYZ hXZ]; exact trioR_pair A B C X Y hXY
  exact no_earlier_containing_two hext hadm' (by rw [hr', hrr]; omega)
    (subset_insert _ _) (subset_insert _ _)

theorem dvd_eq_p {n : ℤ} (h1 : 0 < n) (h2 : n < 2 * p) (h : (p : ℤ) ∣ n) : n = p := by
  obtain ⟨k, rfl⟩ := h
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have : k = 1 := by
    rcases lt_trichotomy k 1 with hk | hk | hk
    · have : k ≤ 0 := by omega
      nlinarith
    · exact hk
    · have : 2 ≤ k := by omega
      nlinarith
  subst this; ring

/-- The forced pair: a sum `y + z ≡ q − w` with `q < w`, `w + m_X = t_Y + t_Z` uses the two least high
points. -/
theorem forced_pair (c : HalfAI.LiftCfg p) {N : ℤ} (hf : CutFacts c N) (hq0 : 0 ≤ c.q)
    (hqN : 16 * c.q ≤ N) {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) {w : ℤ}
    (hw1 : c.q < w) (hw2 : w + c.toConfig.m X = c.toConfig.t N Y + c.toConfig.t N Z) {y z : ℤ}
    (hy : y ∈ c.S Y) (hz : z ∈ c.S Z) (hdiv : (p : ℤ) ∣ w + y + z - c.q) :
    z = c.L Z - c.toConfig.t N Z := by
  set K := c.toConfig with hK
  have hn : 0 ≤ N := hf.N_pos.le
  have hNp := hf.Np
  have tY : 16 * K.t N Y ≤ N := H_small c hf Y _ (Config.t_mem hn Y)
  have tZ : 16 * K.t N Z ≤ N := H_small c hf Z _ (Config.t_mem hn Z)
  have tY0 := Config.H_nonneg (Config.t_mem (K := K) hn Y)
  have tZ0 := Config.H_nonneg (Config.t_mem (K := K) hn Z)
  have hmX : K.m X = c.L Y + c.L Z - p - c.q := by
    have := K.m_eq X
    rcases others hXY hYZ hXZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · rw [this]; show c.L (j3 X) + c.L (k3 X) - p - c.q = _; ring
  have ly := hf.L_lo Y; have lz := hf.L_lo Z; have uy := hf.L_hi Y; have uz := hf.L_hi Z
  have by' := c.sub Y y hy; have bz := c.sub Z z hz
  have hLY := c.L_lt Y; have hLZ := c.L_lt Z
  have g1 : 0 < w + y + z - c.q := by omega
  have g2 : w + y + z - c.q < 2 * (p : ℤ) := by omega
  have hs : w + y + z - c.q = p := dvd_eq_p g1 g2 hdiv
  have hyH : Hi c N Y y := by
    by_contra hc; have := hf.core Y y hy hc; omega
  have hzH : Hi c N Z z := by
    by_contra hc; have := hf.core Z z hz hc; omega
  unfold Hi at hyH hzH
  have mY : c.L Y - y ∈ K.H N Y := by
    rw [Config.mem_H, Config.mem_dfc]
    exact ⟨⟨by show c.L Y - (c.L Y - y) ∈ c.S Y; rw [sub_sub_cancel]; exact hy, by omega, by show c.L Y - y ≤ c.L Y; omega⟩, by omega⟩
  have mZ : c.L Z - z ∈ K.H N Z := by
    rw [Config.mem_H, Config.mem_dfc]
    exact ⟨⟨by show c.L Z - (c.L Z - z) ∈ c.S Z; rw [sub_sub_cancel]; exact hz, by omega, by show c.L Z - z ≤ c.L Z; omega⟩, by omega⟩
  have l1 := Config.le_t mY; have l2 := Config.le_t mZ
  show z = c.L Z - K.t N Z
  omega

/-- **Lemma w8b-five (f)**: at most one set has `α_X > q̂`. -/
theorem five_f [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N)
    (hq0 : 0 ≤ c.q) (hqN : 16 * c.q ≤ N) {X Y : Fin 3} (hXY : X ≠ Y)
    (hX : c.q + 1 < c.toConfig.aa N X) (hY : c.q + 1 < c.toConfig.aa N Y) : False := by
  set K := c.toConfig with hK
  obtain ⟨Z, hXZ, hYZ⟩ : ∃ Z, X ≠ Z ∧ Y ≠ Z := by
    fin_cases X <;> fin_cases Y <;> simp at hXY <;> first
      | exact ⟨2, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨0, by decide, by decide⟩
  have hn : 0 ≤ N := hf.N_pos.le
  have hNp := hf.Np
  have eX := K.aa_eq N hXY hYZ hXZ
  have eY := K.aa_eq N hXY.symm hXZ hYZ
  -- the holes `w_X = α_X − 1`, `w_Y = α_Y − 1`
  have holeX : K.t N Y + K.t N Z - K.m X ∉ c.S X := by
    have hm : K.t N Y + K.t N Z ∈ K.FF N X := by
      rw [K.FF_eq N hXY hYZ hXZ]; exact add_mem_add (Config.t_mem hn Y) (Config.t_mem hn Z)
    exact Config.FF_hole hm
  have holeY : K.t N X + K.t N Z - K.m Y ∉ c.S Y := by
    have hm : K.t N X + K.t N Z ∈ K.FF N Y := by
      rw [K.FF_eq N hXY.symm hXZ hYZ]; exact add_mem_add (Config.t_mem hn X) (Config.t_mem hn Z)
    exact Config.FF_hole hm
  have tX : 16 * K.t N X ≤ N := H_small c hf X _ (Config.t_mem hn X)
  have tY : 16 * K.t N Y ≤ N := H_small c hf Y _ (Config.t_mem hn Y)
  have tZ : 16 * K.t N Z ≤ N := H_small c hf Z _ (Config.t_mem hn Z)
  have tX0 := Config.H_nonneg (Config.t_mem (K := K) hn X)
  have tY0 := Config.H_nonneg (Config.t_mem (K := K) hn Y)
  have tZ0 := Config.H_nonneg (Config.t_mem (K := K) hn Z)
  have hmX : K.m X = c.L Y + c.L Z - p - c.q := by
    have := K.m_eq X
    rcases others hXY hYZ hXZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · rw [this]; show c.L (j3 X) + c.L (k3 X) - p - c.q = _; ring
  have hmY : K.m Y = c.L X + c.L Z - p - c.q := by
    have := K.m_eq Y
    rcases others hXY.symm hXZ hYZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · rw [this]; show c.L (j3 Y) + c.L (k3 Y) - p - c.q = _; ring
  have lx := hf.L_lo X; have ly := hf.L_lo Y; have lz := hf.L_lo Z
  have ux := hf.L_hi X; have uy := hf.L_hi Y; have uz := hf.L_hi Z
  have hLZ := c.L_lt Z
  set wX := K.t N Y + K.t N Z - K.m X with hwX
  set wY := K.t N X + K.t N Z - K.m Y with hwY
  have wX1 : c.q < wX := by have : K.q = c.q := rfl; omega
  have wY1 : c.q < wY := by have : K.q = c.q := rfl; omega
  -- the least high point of `Z`
  have hz0 : c.L Z - K.t N Z ∈ c.S Z := by
    have := (K.mem_dfc.1 (K.mem_H.1 (Config.t_mem (K := K) hn Z)).1).1; exact this
  have hZ2 : 2 ≤ (c.S Z).card := by
    have e0 : 0 ≤ K.e Z := e_nonneg h c hl Z
    have hr1 : 1 ≤ K.r := by rw [← trioR_lift c hl]; exact hr
    simp only [Config.e, Config.x] at e0
    have : (2 : ℤ) ≤ ((K.S Z).card : ℤ) := by omega
    exact_mod_cast this
  apply exch_contra h c hl hXY hYZ hXZ hz0 hZ2 holeX (by omega) (by omega) holeY (by omega) (by omega)
  intro z hz hzz x hx y hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact K.avoid_perm hXY hYZ hXZ hx hy hz
  · intro hd
    rw [hy] at hd
    exact hzz (forced_pair c hf hq0 hqN hXY.symm hXZ hYZ wY1 (by rw [hwY]; ring) hx hz
      (by rwa [show wY + x + z - c.q = x + wY + z - c.q by ring]))
  · intro hd
    rw [hx] at hd
    exact hzz (forced_pair c hf hq0 hqN hXY hYZ hXZ wX1 (by rw [hwX]; ring) hy hz hd)
  · intro hd
    rw [hx, hy] at hd
    have hzb := c.sub Z z hz
    have := dvd_eq_p (p := p) (n := wX + wY + z - c.q) (by omega) (by omega) hd
    omega

end BridgePlan.HalfB
