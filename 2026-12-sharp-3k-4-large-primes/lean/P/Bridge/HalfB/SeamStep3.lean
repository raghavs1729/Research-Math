import P.Bridge.HalfB.SeamTightCfg

/-!
# Block `HalfB`: Proposition w8b-seam, Step 3 (two identical sets), and the seam

w8b-s4.tex, Proposition w8b-seam, Step 3, for a lift of an extremal failure on a clean cut at `q ≤ −1`.
Take the two tight sets `Y, Z` of `two_tight` and the third set `X`; colour the seams of `Y` and of `Z`
both starting from `X` (`Config.blueC N X μ_X k`). Then:
* `μ_Y = μ_Z` (both seam lengths are the largest offset missing from the profile of `X`), so the two
  colourings have the same `k` and the same blue set;
* interval type for both (`G_Y = G_Z = ∅`): `Y` has at most three runs in direction 1 — contradiction
  with (I4) (`four_runs`, B2 statement);
* gap type for both: `V_Y = V_Z`, `H_Y = H_Z`, hence `m_Y = m_Z`, `L_Y = L_Z`, `Y = Z` — contradiction
  with (I9) (`ident_false`);
* mixed types are impossible.
`seam_neg`: no extremal lift on a clean cut has `q ≤ −1`.
-/

open Finset

namespace BridgePlan.HalfB

open LowDensity

namespace Tight

theorem H_char {H : Finset ℤ} {t : ℤ} (hH : ∀ w ∈ H, 0 ≤ w) (hle : ∀ w ∈ H, w ≤ t) (h0 : (0 : ℤ) ∈ H)
    (v : ℤ) : v ∈ H ↔ 0 ≤ v ∧ v ≤ t ∧ (v = 0 ∨ v ∉ G H t) := by
  constructor
  · intro hv; exact ⟨hH v hv, hle v hv, Or.inr fun hg => (mem_G.1 hg).2.2 hv⟩
  · rintro ⟨h1, h2, rfl | h3⟩
    · exact h0
    · by_contra hc; exact h3 (mem_G.2 ⟨by rcases eq_or_lt_of_le h1 with h | h <;> [exact absurd (h ▸ h0) hc; omega], h2, hc⟩)

end Tight

variable {p : ℕ} [Fact p.Prime]

theorem third_eq : ∀ l X Y Z : Fin 3, X ≠ Y → Y ≠ Z → X ≠ Z → l ≠ Y → l ≠ Z → l = X := by decide

/-- Strict inclusion of high-deficit sets contradicts equal counts. -/
theorem card_lt_of {H H' : Finset ℤ} (hs : H ⊆ H') {x : ℤ} (hx : x ∈ H') (hx' : x ∉ H) :
    H.card < H'.card := card_lt_card ⟨hs, fun h => hx' (h hx)⟩

/-- **Proposition w8b-seam, Step 3**, for one choice of the two tight sets. -/
theorem step3_pair [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 10 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N)
    (hq : 16 * |c.q| ≤ N) (hq0 : c.q ≤ -1) {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hsY : c.toConfig.ss N Y = 0) (hsZ : c.toConfig.ss N Z = 0)
    (hh : c.toConfig.h N Y = c.toConfig.h N Z) (he : c.toConfig.e Y = c.toConfig.e Z)
    (hsz : c.toConfig.e Y = 0 ∨ (c.toConfig.e Y = 1 ∧ c.toConfig.e X = 0)) : False := by
  classical
  set K := c.toConfig with hK
  have hN := hf.N_pos
  have hn : 0 ≤ N := hN.le
  have hr1 : 1 ≤ trioR A B C := by omega
  obtain ⟨hP, hss, hal, -⟩ := step2 h hr1 c hl hf hq hq0
  have hP0 : ∀ i, K.P N i = 0 := by
    have p0 : 0 ≤ K.P N 0 := by unfold Config.P; positivity
    have p1 : 0 ≤ K.P N 1 := by unfold Config.P; positivity
    have p2 : 0 ≤ K.P N 2 := by unfold Config.P; positivity
    have : K.P N 0 + K.P N 1 + K.P N 2 = 0 := hP
    intro i; fin_cases i <;> simp <;> omega
  obtain ⟨hw, hm1, -⟩ := neg_facts c hf hq hq0 (D_nonneg h c hl)
  have h2 := h_ge_two h hr c hl hf hq hq0
  -- minima of the interior deficits
  have hVne : ∀ a, (K.V N a).Nonempty := fun a => by
    obtain ⟨y, hy, -⟩ := contact_len h hr1 c hl hf hq (k3 a)
    rw [Config.j3_k3'] at hy; exact ⟨y, hy⟩
  set μ : Fin 3 → ℤ := fun a => (K.V N a).min' (hVne a) with hμ
  have μmem : ∀ a, μ a ∈ K.V N a := fun a => min'_mem _ _
  have μmin : ∀ a, ∀ w ∈ K.V N a, μ a ≤ w := fun a w hw => min'_le _ _ hw
  have μJ : ∀ a, N + 1 ≤ μ a ∧ μ a ≤ K.Qs - N - 1 := fun a => (K.mem_V'.1 (μmem a)).2
  -- `t ≥ 1`
  have ht1 : ∀ i, 1 ≤ K.t N i := fun i => by
    have a1 : ((K.H N i).card : ℤ) ≤ K.t N i + 1 :=
      Local.card_le_top (fun w hw => Config.H_nonneg hw) (fun w hw => Config.le_t hw)
        (Config.H_nonneg (Config.t_mem (K := K) hn i))
    have a2 : 2 ≤ K.h N i := h2 i
    simp only [Config.h] at a2; omega
  have htN : ∀ i, 16 * K.t N i ≤ N := fun i => H_small c hf i _ (Config.t_mem hn i)
  -- seam lengths
  have hlen : ∀ {i a b : Fin 3}, i ≠ a → a ≠ b → i ≠ b → K.t N i + 1 ≤ K.Qs - μ a - μ b := by
    intro i a b hia hab hib
    obtain ⟨y, hy, z, hz, hb⟩ := contact_len h hr1 c hl hf hq i
    have m0 : max (K.aa N (j3 i)) (K.aa N (k3 i)) ≤ 0 := max_le (hal _) (hal _)
    rcases others hia hab hib with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := μmin _ y hy; have := μmin _ z hz; linarith
    · have := μmin _ y hy; have := μmin _ z hz; linarith
  -- tightness: `d = t − 2g`
  have hdg : ∀ i, K.ss N i = 0 → K.d N i = K.t N i - 2 * ((Tight.G (K.H N i) (K.t N i)).card : ℤ) := by
    intro i hs
    have := Tight.card_H_G (H := K.H N i) (fun w hw => Config.H_nonneg hw) (fun w hw => Config.le_t hw)
      (Config.zero_mem_H hn i) (by have := ht1 i; omega)
    simp only [Config.ss, Config.h] at hs
    linarith
  -- the two colourings, both starting from `X`
  have hYX : Y ≠ X := hXY.symm
  have hZX : Z ≠ X := hXZ.symm
  have hZY : Z ≠ Y := hYZ.symm
  set k := K.Qs - μ X - μ Z with hk
  have colY := K.col hYX hXZ hYZ hn (ht1 Y) (μmem X) (μmem Z) (by have := hlen hYX hXZ hYZ; have := ht1 Y; omega)
  have bleY := K.blank_le hYX hXZ hYZ (μmem X) (μmem Z)
  have tY : ((Tight.blanks k (K.blueC N X (μ X) k) (K.redC N Z (μ X) k)).card : ℤ) +
      2 * (Tight.G (K.H N Y) (K.t N Y)).card ≤ K.t N Y := by rw [hdg Y hsY] at bleY; linarith
  have PY := Tight.pair_of colY tY colY.b0 colY.rk (by have := hlen hYX hXZ hYZ; omega)
  have eqY : ((Tight.blanks k (K.blueC N X (μ X) k) (K.redC N Z (μ X) k)).card : ℤ) = K.d N Y := by
    have := PY.blanks_ge; rw [hdg Y hsY] at bleY ⊢; linarith
  have colZ := K.col hZX hXY hZY hn (ht1 Z) (μmem X) (μmem Y) (by have := hlen hZX hXY hZY; have := ht1 Z; omega)
  have bleZ := K.blank_le hZX hXY hZY (μmem X) (μmem Y)
  have tZ : ((Tight.blanks (K.Qs - μ X - μ Y) (K.blueC N X (μ X) (K.Qs - μ X - μ Y)) (K.redC N Y (μ X) (K.Qs - μ X - μ Y))).card : ℤ) +
      2 * (Tight.G (K.H N Z) (K.t N Z)).card ≤ K.t N Z := by rw [hdg Z hsZ] at bleZ; linarith
  have PZ := Tight.pair_of colZ tZ colZ.b0 colZ.rk (by have := hlen hZX hXY hZY; omega)
  have eqZ : ((Tight.blanks (K.Qs - μ X - μ Y) (K.blueC N X (μ X) (K.Qs - μ X - μ Y)) (K.redC N Y (μ X) (K.Qs - μ X - μ Y))).card : ℤ) = K.d N Z := by
    have := PZ.blanks_ge; rw [hdg Z hsZ] at bleZ ⊢; linarith
  -- Step 2 (i) for both
  have aXY : ∀ {w}, w ∈ K.J N → K.Qs - μ Z < w → w ∈ K.V N X := fun hw hgt =>
    K.above_a hYX hXZ hYZ (μmem X) (μmem Z) (μmin Z) eqY hw hgt
  have aZY : ∀ {w}, w ∈ K.J N → K.Qs - μ X < w → w ∈ K.V N Z := fun hw hgt =>
    K.above_b hYX hXZ hYZ (μmem X) (μmem Z) (μmin X) eqY hw hgt
  have nXY := K.top_not hYX hXZ hYZ hn (μmem Z)
  have aXZ : ∀ {w}, w ∈ K.J N → K.Qs - μ Y < w → w ∈ K.V N X := fun hw hgt =>
    K.above_a hZX hXY hZY (μmem X) (μmem Y) (μmin Y) eqZ hw hgt
  have aYZ : ∀ {w}, w ∈ K.J N → K.Qs - μ X < w → w ∈ K.V N Y := fun hw hgt =>
    K.above_b hZX hXY hZY (μmem X) (μmem Y) (μmin X) eqZ hw hgt
  have nXZ := K.top_not hZX hXY hZY hn (μmem Y)
  have inJ : ∀ a, K.Qs - μ a ∈ K.J N := fun a => by
    have := μJ a; simp only [Config.J, mem_Icc]; omega
  -- `μ_Y = μ_Z`
  have hμYZ : μ Y = μ Z := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact nXZ (aXY (inJ Y) (by omega))
    · exact nXY (aXZ (inJ Z) (by omega))
  have hkk : K.Qs - μ X - μ Y = k := by rw [hk, hμYZ]
  rw [hkk] at colZ tZ eqZ
  -- descriptions of the colours
  have blueI : ∀ j, j ∈ K.blueC N X (μ X) k ↔ 0 ≤ j ∧ j ≤ k ∧ μ X + j ∈ K.V N X := fun j => by
    simp only [Config.blueC, mem_filter, mem_Icc, and_assoc]
  have redZI : ∀ j, j ∈ K.redC N Z (μ X) k ↔ 0 ≤ j ∧ j ≤ k ∧ K.Qs - μ X - j ∈ K.V N Z := fun j => by
    simp only [Config.redC, mem_filter, mem_Icc, and_assoc]
  have redYI : ∀ j, j ∈ K.redC N Y (μ X) k ↔ 0 ≤ j ∧ j ≤ k ∧ K.Qs - μ X - j ∈ K.V N Y := fun j => by
    simp only [Config.redC, mem_filter, mem_Icc, and_assoc]
  have hkY : K.t N Y + 1 ≤ k := hlen hYX hXZ hYZ
  have hkZ : K.t N Z + 1 ≤ k := by rw [← hkk]; exact hlen hZX hXY hZY
  have sideH : ∀ i, (∀ w ∈ K.H N i, 0 ≤ w) ∧ (∀ w ∈ K.H N i, w ≤ K.t N i) ∧ (0 : ℤ) ∈ K.H N i :=
    fun i => ⟨fun w hw => Config.H_nonneg hw, fun w hw => Config.le_t hw, Config.zero_mem_H hn i⟩
  by_cases gY : (Tight.G (K.H N Y) (K.t N Y)).Nonempty <;>
    by_cases gZ : (Tight.G (K.H N Z) (K.t N Z)).Nonempty
  · ----- gap type for both: `Y = Z`
    have prY := fun j (h0 : 0 ≤ j) (hj : j ≤ k) => Tight.prof_eq colY tY hkY gY h0 hj
    have prZ := fun j (h0 : 0 ≤ j) (hj : j ≤ k) => Tight.prof_eq colZ tZ hkZ gZ h0 hj
    have pYX : ∀ j, 0 ≤ j → j ≤ k → (μ Y + j ∈ K.V N Y ↔ μ X + j ∈ K.V N X) := by
      intro j h0 hj
      have := prZ j h0 hj
      rw [redYI, blueI] at this
      rw [show K.Qs - μ X - (k - j) = μ Y + j by rw [hk]; rw [hμYZ]; ring] at this
      constructor
      · intro h; exact (this.1 ⟨by omega, by omega, h⟩).2.2
      · intro h; exact (this.2 ⟨h0, hj, h⟩).2.2
    have pZX : ∀ j, 0 ≤ j → j ≤ k → (μ Z + j ∈ K.V N Z ↔ μ X + j ∈ K.V N X) := by
      intro j h0 hj
      have := prY j h0 hj
      rw [redZI, blueI] at this
      rw [show K.Qs - μ X - (k - j) = μ Z + j by rw [hk]; ring] at this
      constructor
      · intro h; exact (this.1 ⟨by omega, by omega, h⟩).2.2
      · intro h; exact (this.2 ⟨h0, hj, h⟩).2.2
    have hV : ∀ w, w ∈ K.V N Y ↔ w ∈ K.V N Z := by
      intro w
      constructor
      · intro hwY
        have hwJ := (K.mem_V'.1 hwY).2
        have := μmin Y w hwY
        by_cases hwk : w ≤ μ Y + k
        · have := (pYX (w - μ Y) (by omega) (by omega)).1 (by rwa [add_sub_cancel])
          have := (pZX (w - μ Y) (by omega) (by omega)).2 this
          rwa [hμYZ, add_sub_cancel] at this
        · exact aZY (by simp only [Config.J, mem_Icc]; omega) (by rw [hk] at hwk; omega)
      · intro hwZ
        have hwJ := (K.mem_V'.1 hwZ).2
        have := μmin Z w hwZ
        by_cases hwk : w ≤ μ Z + k
        · have := (pZX (w - μ Z) (by omega) (by omega)).1 (by rwa [add_sub_cancel])
          have := (pYX (w - μ Z) (by omega) (by omega)).2 this
          rwa [hμYZ, add_sub_cancel] at this
        · exact aYZ (by simp only [Config.J, mem_Icc]; omega) (by rw [hk, ← hμYZ] at hwk; omega)
    -- `H_Y = H_Z`
    have hH : ∀ v, v ∈ K.H N Y ↔ v ∈ K.H N Z := by
      have cY := Tight.H_char (sideH Y).1 (sideH Y).2.1 (sideH Y).2.2
      have cZ := Tight.H_char (sideH Z).1 (sideH Z).2.1 (sideH Z).2.2
      have hcard : (K.H N Y).card = (K.H N Z).card := by
        have := hh; simp only [Config.h] at this; exact_mod_cast this
      rcases (show k = K.t N Y + 1 ∨ K.t N Y + 2 ≤ k by omega) with kY | kY <;>
        rcases (show k = K.t N Z + 1 ∨ K.t N Z + 2 ≤ k by omega) with kZ | kZ
      · -- both `k = t + 1`
        have tt : K.t N Y = K.t N Z := by omega
        have GG : ∀ u, 1 ≤ u → u ≤ K.t N Y → (u ∈ Tight.G (K.H N Y) (K.t N Y) ↔ u ∈ Tight.G (K.H N Z) (K.t N Z)) := by
          intro u h1 h2
          have e1 := (Tight.tight_c colY tY kY (j := k - u) (by omega) (by omega)).1
          have e2 := (Tight.tight_c colZ tZ kZ (j := k - u) (by omega) (by omega)).1
          rw [sub_sub_cancel] at e1 e2
          constructor
          · intro hu; exact (e2.1 (e1.2 (Or.inr hu))).resolve_left (by omega)
          · intro hu; exact (e1.1 (e2.2 (Or.inr hu))).resolve_left (by omega)
        intro v
        rw [cY, cZ]
        constructor
        · rintro ⟨h1, h2, h3 | h3⟩
          · exact ⟨h1, by omega, Or.inl h3⟩
          · rcases eq_or_lt_of_le h1 with h | h
            · exact ⟨h1, by omega, Or.inl h.symm⟩
            · exact ⟨h1, by omega, Or.inr fun hg => h3 ((GG v (by omega) h2).2 hg)⟩
        · rintro ⟨h1, h2, h3 | h3⟩
          · exact ⟨h1, by omega, Or.inl h3⟩
          · rcases eq_or_lt_of_le h1 with h | h
            · exact ⟨h1, by omega, Or.inl h.symm⟩
            · exact ⟨h1, by omega, Or.inr fun hg => h3 ((GG v (by omega) (by omega)).1 hg)⟩
      · -- `k = t_Y + 1`, `k ≥ t_Z + 2`: `H_Z ⊊ H_Y`
        exfalso
        obtain ⟨dZ, -, kodd, bZ⟩ := Tight.tight_d colZ tZ kZ gZ
        have hsub : K.H N Z ⊆ K.H N Y := by
          intro v hv
          have hv0 := (sideH Z).1 v hv; have hvt := (sideH Z).2.1 v hv
          rcases eq_or_lt_of_le hv0 with h0 | h0
          · rw [← h0]; exact (sideH Y).2.2
          have hev : v % 2 = 0 := (dZ v (by omega) hvt).1 hv
          rw [cY]
          refine ⟨hv0, by omega, Or.inr fun hg => ?_⟩
          have hb := (Tight.tight_c colY tY kY (j := k - v) (by omega) (by omega)).1.2 (Or.inr (by rwa [sub_sub_cancel]))
          have := ((bZ (k - v) (by omega) (by omega)).1).1 hb
          omega
        have := card_lt_of hsub (Config.t_mem hn Y) (fun hc => by have := (sideH Z).2.1 _ hc; omega)
        omega
      · exfalso
        obtain ⟨dY, -, kodd, bY⟩ := Tight.tight_d colY tY kY gY
        have hsub : K.H N Y ⊆ K.H N Z := by
          intro v hv
          have hv0 := (sideH Y).1 v hv; have hvt := (sideH Y).2.1 v hv
          rcases eq_or_lt_of_le hv0 with h0 | h0
          · rw [← h0]; exact (sideH Z).2.2
          have hev : v % 2 = 0 := (dY v (by omega) hvt).1 hv
          rw [cZ]
          refine ⟨hv0, by omega, Or.inr fun hg => ?_⟩
          have hb := (Tight.tight_c colZ tZ kZ (j := k - v) (by omega) (by omega)).1.2 (Or.inr (by rwa [sub_sub_cancel]))
          have := ((bY (k - v) (by omega) (by omega)).1).1 hb
          omega
        have := card_lt_of hsub (Config.t_mem hn Z) (fun hc => by have := (sideH Y).2.1 _ hc; omega)
        omega
      · -- both of type (d): `H ∩ [1, t]` = evens
        obtain ⟨dY, -, -, -⟩ := Tight.tight_d colY tY kY gY
        obtain ⟨dZ, -, -, -⟩ := Tight.tight_d colZ tZ kZ gZ
        have sub_of : ∀ {a b : Fin 3}, (∀ u, 1 ≤ u → u ≤ K.t N a → (u ∈ K.H N a ↔ u % 2 = 0)) →
            (∀ u, 1 ≤ u → u ≤ K.t N b → (u ∈ K.H N b ↔ u % 2 = 0)) → K.t N a ≤ K.t N b →
            K.H N a ⊆ K.H N b := by
          intro a b da db hab v hv
          have hv0 := (sideH a).1 v hv; have hvt := (sideH a).2.1 v hv
          rcases eq_or_lt_of_le hv0 with h0 | h0
          · rw [← h0]; exact (sideH b).2.2
          exact (db v (by omega) (by omega)).2 ((da v (by omega) hvt).1 hv)
        have tt : K.t N Y = K.t N Z := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have := card_lt_of (sub_of dY dZ hlt.le) (Config.t_mem hn Z)
              (fun hc => by have := (sideH Y).2.1 _ hc; omega)
            omega
          · have := card_lt_of (sub_of dZ dY hlt.le) (Config.t_mem hn Y)
              (fun hc => by have := (sideH Z).2.1 _ hc; omega)
            omega
        intro v
        exact ⟨fun hv => sub_of dY dZ tt.le hv, fun hv => sub_of dZ dY tt.ge hv⟩
    -- `m_Y = m_Z`, `L_Y = L_Z`
    have hVc : (K.V N Y).card = (K.V N Z).card := by
      congr 1; ext w; exact hV w
    have hxY := K.x_count N Y (hw.1 Y) hw.2
    have hxZ := K.x_count N Z (hw.1 Z) hw.2
    have hxx : K.x Y = K.x Z := by simp only [Config.e] at he; linarith
    have hmm : K.m Y = K.m Z := by
      rw [hP0 Y] at hxY; rw [hP0 Z] at hxZ
      have : ((K.V N Y).card : ℤ) = (K.V N Z).card := by exact_mod_cast hVc
      linarith
    have hLL : K.L Y = K.L Z := by
      have := K.L_sub_Qs Y; have := K.L_sub_Qs Z; omega
    -- `Y = Z`
    have full : ∀ i s, 0 ≤ s → s ≤ N - K.m i → s ∈ K.S i := by
      intro i s h1 h2; by_contra hs
      have : s ∈ (Icc 0 (N - K.m i)) \ K.S i := mem_sdiff.2 ⟨mem_Icc.2 ⟨h1, h2⟩, hs⟩
      have h0 := hP0 i; unfold Config.P at h0
      have : 0 < ((Icc 0 (N - K.m i)) \ K.S i).card := card_pos.2 ⟨s, this⟩
      omega
    have transfer : ∀ {a b : Fin 3}, K.L a = K.L b → K.m a = K.m b → (∀ w, w ∈ K.V N a ↔ w ∈ K.V N b) →
        (∀ v, v ∈ K.H N a ↔ v ∈ K.H N b) → ∀ s ∈ K.S a, s ∈ K.S b := by
      intro a b hL hm hVab hHab s hs
      have hb := K.sub a hs; simp only [mem_Icc] at hb
      have hd : K.L a - s ∈ K.dfc a := K.mem_dfc.2 ⟨by rwa [sub_sub_cancel], by omega, by omega⟩
      have hQ := K.L_sub_Qs a
      by_cases h1 : K.L a - s ≤ N
      · have := (hHab _).1 (K.mem_H.2 ⟨hd, h1⟩)
        have := (K.mem_dfc.1 (K.mem_H.1 this).1).1
        rwa [← hL, sub_sub_cancel] at this
      by_cases h2 : K.L a - s ≤ K.Qs - N - 1
      · have := (hVab _).1 (K.mem_V'.2 ⟨hd, by omega, h2⟩)
        have := (K.mem_dfc.1 (K.mem_V'.1 this).1).1
        rwa [← hL, sub_sub_cancel] at this
      · exact full b s hb.1 (by omega)
    have hS : K.S Y = K.S Z := by
      ext s
      exact ⟨transfer hLL hmm hV hH s, transfer hLL.symm hmm.symm (fun w => (hV w).symm)
        (fun v => (hH v).symm) s⟩
    have hrr := trioR_lift c hl
    apply ident_false h (by omega) c hl hYZ hS
    have hxr : ∀ i, ((c.S i).card : ℤ) = K.r + 3 + K.e i := fun i => by
      show ((K.S i).card : ℤ) = _
      simp only [Config.e, Config.x]; ring
    rcases hsz with h0 | ⟨h1, h0⟩
    · left; rw [hxr, hrr, h0]; ring
    · right
      refine ⟨by rw [hxr, hrr, h1]; ring, fun l hlY hlZ => ?_⟩
      have : l = X := third_eq l X Y Z hXY hYZ hXZ hlY hlZ
      rw [this, hxr, hrr, h0]; ring
  · ----- `G_Y ≠ ∅`, `G_Z = ∅`: impossible
    rw [not_nonempty_iff_eq_empty] at gZ
    obtain ⟨β, hβ0, hβk, hcol⟩ := Tight.tight_b colZ tZ hkZ gZ
    have b1 : ∀ j, 0 < j → j ≤ k → j ∈ K.blueC N X (μ X) k → (1 : ℤ) ∈ K.blueC N X (μ X) k := by
      intro j h1 h2 hj
      have := ((hcol j (by omega) h2).1).1 hj
      exact ((hcol 1 (by omega) (by omega)).1).2 (by omega)
    rcases (show k = K.t N Y + 1 ∨ K.t N Y + 2 ≤ k by omega) with kY | kY
    · obtain ⟨u, hu⟩ := gY
      obtain ⟨u1, ut, -⟩ := Tight.mem_G.1 hu
      have hb := (Tight.tight_c colY tY kY (j := k - u) (by omega) (by omega)).1.2 (Or.inr (by rwa [sub_sub_cancel]))
      have h1 := b1 _ (by omega) (by omega) hb
      have := (Tight.tight_c colY tY kY (j := 1) (by omega) (by omega)).1.1 h1
      rcases this with h | h
      · omega
      · exact (Tight.mem_G.1 h).2.2 (by rw [show k - 1 = K.t N Y by omega]; exact Config.t_mem hn Y)
    · obtain ⟨-, -, -, bY⟩ := Tight.tight_d colY tY kY gY
      have h2 := ((bY 2 (by omega) (by omega)).1).2 (by norm_num)
      have h1 := b1 2 (by omega) (by omega) h2
      have := ((bY 1 (by omega) (by omega)).1).1 h1
      omega
  · ----- `G_Y = ∅`, `G_Z ≠ ∅`: impossible
    rw [not_nonempty_iff_eq_empty] at gY
    obtain ⟨β, hβ0, hβk, hcol⟩ := Tight.tight_b colY tY hkY gY
    have b1 : ∀ j, 0 < j → j ≤ k → j ∈ K.blueC N X (μ X) k → (1 : ℤ) ∈ K.blueC N X (μ X) k := by
      intro j h1 h2 hj
      have := ((hcol j (by omega) h2).1).1 hj
      exact ((hcol 1 (by omega) (by omega)).1).2 (by omega)
    rcases (show k = K.t N Z + 1 ∨ K.t N Z + 2 ≤ k by omega) with kZ | kZ
    · obtain ⟨u, hu⟩ := gZ
      obtain ⟨u1, ut, -⟩ := Tight.mem_G.1 hu
      have hb := (Tight.tight_c colZ tZ kZ (j := k - u) (by omega) (by omega)).1.2 (Or.inr (by rwa [sub_sub_cancel]))
      have h1 := b1 _ (by omega) (by omega) hb
      have := (Tight.tight_c colZ tZ kZ (j := 1) (by omega) (by omega)).1.1 h1
      rcases this with h | h
      · omega
      · exact (Tight.mem_G.1 h).2.2 (by rw [show k - 1 = K.t N Z by omega]; exact Config.t_mem hn Z)
    · obtain ⟨-, -, -, bZ⟩ := Tight.tight_d colZ tZ kZ gZ
      have h2 := ((bZ 2 (by omega) (by omega)).1).2 (by norm_num)
      have h1 := b1 2 (by omega) (by omega) h2
      have := ((bZ 1 (by omega) (by omega)).1).1 h1
      omega
  · ----- interval type for both: `Y` has at most three runs
    rw [not_nonempty_iff_eq_empty] at gY gZ
    obtain ⟨β, hβ0, hβk, hcol⟩ := Tight.tight_b colZ tZ hkZ gZ
    have HY : ∀ v, 0 ≤ v → v ≤ K.t N Y → v ∈ K.H N Y := by
      intro v h1 h2
      rw [Tight.H_char (sideH Y).1 (sideH Y).2.1 (sideH Y).2.2, gY]
      exact ⟨h1, h2, Or.inr (by simp)⟩
    set L := K.L Y
    set A' := K.Qs - μ X - β - K.t N Z - 1 with hA'
    have hQ := K.L_sub_Qs Y
    have hWin := hw.2
    have hmY := hw.1 Y
    have full : ∀ s, 0 ≤ s → s ≤ N - K.m Y → s ∈ K.S Y := by
      intro s h1 h2; by_contra hs
      have : s ∈ (Icc 0 (N - K.m Y)) \ K.S Y := mem_sdiff.2 ⟨mem_Icc.2 ⟨h1, h2⟩, hs⟩
      have h0 := hP0 Y; unfold Config.P at h0
      have : 0 < ((Icc 0 (N - K.m Y)) \ K.S Y).card := card_pos.2 ⟨s, this⟩
      omega
    have dfc_of : ∀ v, 0 ≤ v → v ≤ L → L - v ∈ K.S Y → v ∈ K.dfc Y := fun v h1 h2 h3 =>
      K.mem_dfc.2 ⟨h3, h1, h2⟩
    have hsub : (K.S Y).filter (fun x => x - 1 ∉ K.S Y) ⊆ {0, L - K.t N Y, L - A'} := by
      intro x hx
      obtain ⟨hxS, hx1⟩ := mem_filter.1 hx
      have hb := K.sub Y hxS; simp only [mem_Icc] at hb
      simp only [mem_insert, mem_singleton]
      rcases eq_or_lt_of_le hb.1 with h0 | h0
      · left; exact h0.symm
      right
      set v := L - x with hv
      have hvd : v ∈ K.dfc Y := dfc_of v (by omega) (by omega) (by rw [hv, sub_sub_cancel]; exact hxS)
      have hv1 : v + 1 ∉ K.dfc Y := by
        intro hd
        have := (K.mem_dfc.1 hd).1
        exact hx1 (by rwa [show L - (v + 1) = x - 1 by rw [hv]; ring] at this)
      by_cases c1 : v + 1 ≤ N
      · have hvH : v ∈ K.H N Y := K.mem_H.2 ⟨hvd, by omega⟩
        have := Config.le_t hvH
        rcases eq_or_lt_of_le this with e | e
        · left; omega
        · exact absurd (K.mem_H.1 (HY (v + 1) (by omega) (by omega))).1 hv1
      by_cases c2 : v + 1 ≤ K.Qs - N - 1
      · have hvN : N + 1 ≤ v := by
          by_contra hc
          have hvH : v ∈ K.H N Y := K.mem_H.2 ⟨hvd, by omega⟩
          have := Config.le_t hvH; have := htN Y; omega
        have hvV : v ∈ K.V N Y := K.mem_V'.2 ⟨hvd, hvN, by omega⟩
        have hv1V : v + 1 ∉ K.V N Y := fun h => hv1 (K.mem_V'.1 h).1
        have hge := μmin Y v hvV
        by_cases c3 : v + 1 ≤ K.Qs - μ X
        · right
          have r1 := ((hcol (K.Qs - μ X - v) (by omega) (by rw [hk]; rw [← hμYZ]; omega)).2).1
            ((redYI _).2 ⟨by omega, by rw [hk, ← hμYZ]; omega, by rwa [sub_sub_cancel]⟩)
          have r2 : ¬ (β + K.t N Z < K.Qs - μ X - (v + 1)) := fun hlt =>
            hv1V (by
              have := ((hcol (K.Qs - μ X - (v + 1)) (by omega) (by rw [hk, ← hμYZ]; omega)).2).2 hlt
              have := ((redYI _).1 this).2.2
              rwa [sub_sub_cancel] at this)
          omega
        · exact absurd (aYZ (by simp only [Config.J, mem_Icc]; omega) (by omega)) hv1V
      · exfalso
        apply hv1
        apply dfc_of (v + 1) (by omega) (by omega)
        exact full _ (by omega) (by omega)
    have hz : zruns (K.S Y) 1 ≤ 3 := by
      unfold zruns
      calc ((K.S Y).filter (fun x => x - 1 ∉ K.S Y)).card ≤ ({0, L - K.t N Y, L - A'} : Finset ℤ).card :=
            card_le_card hsub
        _ ≤ 3 := card_le_three
    obtain ⟨d, hd, hruns⟩ := runs_side_le c hl
    have hext := extremal_pair A B C h (j3 Y) (k3 Y) (by fin_cases Y <;> decide)
    rw [side_third] at hext
    have hr4 : 10 ≤ trioR (side A B C (3 - j3 Y - k3 Y)) (side A B C (j3 Y)) (side A B C (k3 Y)) := by
      rw [trioR_pair A B C (j3 Y) (k3 Y) (by fin_cases Y <;> decide)]; exact hr
    rw [side_third] at hr4
    have h4 := four_runs hext hr4 d hd
    have := hruns Y
    have e : c.S Y = K.S Y := rfl
    rw [e] at this
    omega

/-- **Proposition w8b-seam**: on a clean cut an extremal lift has no negative forbidden lift. -/
theorem seam_neg [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 10 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N)
    (hq : 16 * |c.q| ≤ N) (hq0 : c.q ≤ -1) : False := by
  rcases two_tight h (by omega) c hl hf hq hq0 with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ |
      ⟨a1, a2, a3, a4, a5⟩
  · exact step3_pair h hr c hl hf hq hq0 (X := 0) (Y := 1) (Z := 2) (by decide) (by decide) (by decide)
      a1 a2 a3 a4 a5
  · exact step3_pair h hr c hl hf hq hq0 (X := 1) (Y := 0) (Z := 2) (by decide) (by decide) (by decide)
      a1 a2 a3 a4 a5
  · exact step3_pair h hr c hl hf hq hq0 (X := 2) (Y := 0) (Z := 1) (by decide) (by decide) (by decide)
      a1 a2 a3 a4 a5

/-- **SEAM**, the finite statement: `SeamFinite` with `k = 16`, `r₀ = 10`. -/
theorem seamFinite [PlanHyps] : SeamFinite := by
  refine ⟨16, 10, fun p _ A B C c N h hl hr hcut hq => ?_⟩
  have hf := cutFacts (le_refl 16) hcut
  have hqN := clean_q (le_refl 16) hcut
  exact seam_neg h (by exact_mod_cast hr) c hl hf hqN (by omega)

end BridgePlan.HalfB
