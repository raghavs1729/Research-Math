import P.Bridge.HalfB.Wire
import P.Bridge.HalfB.SeamH2

/-!
# Block `HalfB`: Lemma w8b-boundedW

w8b-s4.tex, Lemma w8b-boundedW. If `W` stays bounded along `Uf`, a small deficit `1 ≤ g ≤ D_X ≤ 2W` of
some side `V` (from the three collisions of the largest side, `F_card_ge_D`) bounds, for **every** side
`Y`, the number of "run ends" `y ∈ Y` with `y − g ∉ Y` in the interior:

* `ends_other` (`Y ≠ V`): `y − g` is a slack position of the pair `(Y, T)` (a partner would give a
  forbidden sum with `L_V − g ∈ V`): at most `d_V`.
* `ends_self` (`Y = V`): the paper uses input (I10) here (Corollary runs-exchange); instead, either
  `y − g` is a slack position of the pair `(V, T)` (at most `d_U`), or the reflection
  `t = p + q − L_U − y + g ∈ T` is a run end of `T` (as `t − g ∈ T` would give a forbidden sum with
  `y ∈ V`, `L_U ∈ U`), counted by `ends_other` (at most `d_V`).

Then a set of points of `Y` in the middle window, pairwise far apart, has at most `d_U + d_V` elements:
going down from each point in steps `g`, a run end is met within `p/(2a)` (otherwise `p/(2ag)` points of
`Y` beyond the quarter, against the convergence to `[0, 1/4]`).
-/

open Finset Filter
open scoped Pointwise

namespace BridgePlan.HalfB

open HalfAI LowDensity

namespace Config

variable {p : ℕ} (K : Config p)

/-- **Run ends of a side other than `V`.** -/
theorem ends_other (n : ℤ) {i a b : Fin 3} (hia : i ≠ a) (hab : a ≠ b) (hib : i ≠ b) {g : ℤ}
    (hg : g ∈ K.dfc i) (E : Finset ℤ)
    (hE : ∀ y ∈ E, y ∈ K.S a ∧ y - g ∉ K.S a ∧ K.L a - y + g ∈ K.J n) :
    (E.card : ℤ) ≤ K.d n i := by
  rw [← K.card_D n hia hab hib]
  have : E.card ≤ (K.Dset n a b).card := by
    apply card_le_card_of_injOn (fun y => K.L a - y + g)
    · intro y hy
      obtain ⟨hyS, hyg, hJ⟩ := hE y (mem_coe.1 hy)
      simp only [coe_filter, Dset, Set.mem_setOf_eq, mem_coe]
      refine ⟨hJ, ?_, ?_⟩
      · intro hV
        have := (K.mem_dfc.1 (mem_filter.1 hV).1).1
        exact hyg (by rwa [show K.L a - (K.L a - y + g) = y - g by ring] at this)
      · intro hV
        have hb := (mem_filter.1 hV).1
        have hya := K.sub a hyS
        simp only [mem_Icc] at hya
        have hv : K.L a - y ∈ K.dfc a := K.mem_dfc.2 ⟨by simpa using hyS, by omega, by omega⟩
        exact K.forbid hia hab hib hv hb hg (by ring)
    · intro y _ y' _ e; simp only at e; linarith
  exact_mod_cast this

/-- **Run ends of `V` itself** (instead of input (I10)). -/
theorem ends_self (n : ℤ) {i a b : Fin 3} (hia : i ≠ a) (hab : a ≠ b) (hib : i ≠ b) {g : ℤ}
    (hg : g ∈ K.dfc i) (E : Finset ℤ)
    (hE : ∀ y ∈ E, y ∈ K.S i ∧ y - g ∉ K.S i ∧ K.L i - y + g ∈ K.J n ∧
      K.L b - (K.L b + K.L i - K.Qs - y) ∈ K.J n) :
    (E.card : ℤ) ≤ K.d n a + K.d n i := by
  classical
  set E1 := E.filter (fun y => K.Qs - (K.L i - y + g) ∉ K.dfc b)
  set E2 := E.filter (fun y => K.Qs - (K.L i - y + g) ∈ K.dfc b)
  have hsplit : E.card = E2.card + E1.card :=
    (card_filter_add_card_filter_not (fun y => K.Qs - (K.L i - y + g) ∈ K.dfc b)).symm
  -- `E1`: slack positions of the pair `(i, b)`
  have h1 : (E1.card : ℤ) ≤ K.d n a := by
    rw [← K.card_D n hia.symm hib hab]
    have : E1.card ≤ (K.Dset n i b).card := by
      apply card_le_card_of_injOn (fun y => K.L i - y + g)
      · intro y hy
        obtain ⟨hyE, hyb⟩ := mem_filter.1 (mem_coe.1 hy)
        obtain ⟨hyS, hyg, hJ, -⟩ := hE y hyE
        simp only [coe_filter, Dset, Set.mem_setOf_eq, mem_coe]
        refine ⟨hJ, ?_, fun hV => hyb (mem_filter.1 hV).1⟩
        intro hV
        have := (K.mem_dfc.1 (mem_filter.1 hV).1).1
        exact hyg (by rwa [show K.L i - (K.L i - y + g) = y - g by ring] at this)
      · intro y _ y' _ e; simp only at e; linarith
    exact_mod_cast this
  -- `E2`: run ends of `b`
  have h2 : (E2.card : ℤ) ≤ K.d n i := by
    have hmap : ((E2.image (fun y => K.L b + K.L i - K.Qs - y + g)).card : ℤ) ≤ K.d n i := by
      apply K.ends_other n hib (Ne.symm hab) hia
      · exact hg
      intro t ht
      obtain ⟨y, hy, rfl⟩ := mem_image.1 ht
      obtain ⟨hyE, hyb⟩ := mem_filter.1 hy
      obtain ⟨hyS, hyg, hJ, hJ'⟩ := hE y hyE
      have hbm := (K.mem_dfc.1 hyb).1
      refine ⟨by rwa [show K.L b - (K.Qs - (K.L i - y + g)) = K.L b + K.L i - K.Qs - y + g by ring]
        at hbm, ?_, ?_⟩
      · rw [show K.L b + K.L i - K.Qs - y + g - g = K.L b + K.L i - K.Qs - y by ring]
        intro ht'
        have hya := K.sub i hyS
        have htb := K.sub b ht'
        simp only [mem_Icc] at hya htb
        have hv : K.L i - y ∈ K.dfc i := K.mem_dfc.2 ⟨by simpa using hyS, by omega, by omega⟩
        have hw : K.L b - (K.L b + K.L i - K.Qs - y) ∈ K.dfc b :=
          K.mem_dfc.2 ⟨by simpa using ht', by omega, by omega⟩
        have ha0 : (0 : ℤ) ∈ K.dfc a := by
          have := K.sub a (K.L_mem a); simp only [mem_Icc] at this
          exact K.mem_dfc.2 ⟨by simpa using K.L_mem a, le_rfl, this.1⟩
        exact K.forbid (i := a) (a := i) (b := b) hia.symm hib hab hv hw ha0 (by ring)
      · rwa [show K.L b - (K.L b + K.L i - K.Qs - y + g) + g = K.L b - (K.L b + K.L i - K.Qs - y)
          by ring]
    rw [card_image_of_injOn (fun y _ y' _ e => by linarith)] at hmap
    exact hmap
  rw [hsplit]; push_cast; linarith

theorem D_eq_E (i : Fin 3) : K.D i = K.E (j3 i) + K.E (k3 i) - 3 - K.e i := by
  fin_cases i <;> simp [D, E, e, r, x, j3, k3] <;> ring

theorem h_le (n : ℤ) (hn : 0 ≤ n) (i : Fin 3) : K.h n i ≤ n + 1 := by
  have : K.H n i ⊆ Icc 0 n := by
    intro v hv
    rw [K.mem_H, K.mem_dfc] at hv
    exact mem_Icc.2 ⟨hv.1.2.1, hv.2⟩
  have h1 := card_le_card this
  rw [Int.card_Icc] at h1
  have h2 : (((n + 1 - 0).toNat : ℕ) : ℤ) = n + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
  unfold h; omega

theorem E_abs_le_W (i : Fin 3) : |K.E i| ≤ K.W - 1 - |K.q| := by
  unfold W
  fin_cases i
  · simp only [Fin.zero_eta]; have := le_max_left |K.E 0| (max |K.E 1| |K.E 2|); linarith
  · simp only [Fin.mk_one]
    have := le_max_left |K.E 1| |K.E 2|; have := le_max_right |K.E 0| (max |K.E 1| |K.E 2|)
    linarith
  · have := le_max_right |K.E 1| |K.E 2|; have := le_max_right |K.E 0| (max |K.E 1| |K.E 2|)
    simp only [Fin.reduceFinMk, Fin.isValue] at *; linarith

theorem d_le {n : ℤ} (hw : K.Window n) (hn : 0 ≤ n) (i : Fin 3) : K.d n i ≤ 2 * n + 2 + K.W := by
  have hE := K.E_identity hw i
  have h1 := K.h_le n hn (j3 i); have h2 := K.h_le n hn (k3 i)
  have p1 : 0 ≤ K.P n (j3 i) := by unfold P; positivity
  have p2 : 0 ≤ K.P n (k3 i) := by unfold P; positivity
  have := K.E_abs_le_W i
  have := neg_abs_le (K.E i); have := le_abs_self K.q
  linarith

theorem third3 (i a : Fin 3) : ∃ b, b ≠ i ∧ b ≠ a := by
  fin_cases i <;> fin_cases a <;> decide

/-- **Run ends in a window** `[lo, hi]` of the interior, for every side. -/
theorem ends_bound {n : ℤ} (hw : K.Window n) (hn : 0 ≤ n) {V : Fin 3} {g : ℤ} (hg : g ∈ K.dfc V)
    (Y : Fin 3) {lo hi : ℤ} (hlo : ∀ i, n + 1 ≤ lo - g + K.m i ∧ n + 1 ≤ lo + K.m i)
    (hhi : ∀ i, hi ≤ K.L i - n - 1) :
    (((K.S Y).filter (fun y => lo ≤ y ∧ y ≤ hi ∧ y - g ∉ K.S Y)).card : ℤ) ≤
      2 * (2 * n + 2 + K.W) := by
  classical
  have hg0 := (K.mem_dfc.1 hg).2.1
  have hQ : ∀ i, K.L i + K.m i = K.Qs := fun i => by have := K.L_sub_Qs i; linarith
  have dl := fun i => K.d_le hw hn i
  have d0 := fun i => d_nonneg (K := K) n i
  have mem : ∀ y ∈ (K.S Y).filter (fun y => lo ≤ y ∧ y ≤ hi ∧ y - g ∉ K.S Y),
      y ∈ K.S Y ∧ y - g ∉ K.S Y ∧ lo ≤ y ∧ y ≤ hi := by
    intro y hy; obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hy; exact ⟨h1, h4, h2, h3⟩
  have inJ : ∀ a, ∀ y, lo ≤ y → y ≤ hi → K.L a - y + g ∈ K.J n := by
    intro a y h1 h2
    simp only [J, mem_Icc]
    have := hlo a; have := hhi a; have := hQ a
    constructor <;> linarith
  by_cases hYV : Y = V
  · subst hYV
    obtain ⟨a, haY, -⟩ := third3 Y Y
    obtain ⟨b, hbY, hba⟩ := third3 Y a
    have := K.ends_self n (Ne.symm haY) (Ne.symm hba) (Ne.symm hbY) hg _ (fun y hy => by
      obtain ⟨h1, h2, h3, h4⟩ := mem y hy
      refine ⟨h1, h2, inJ Y y h3 h4, ?_⟩
      simp only [J, mem_Icc]
      have := hlo Y; have := hhi Y; have := hQ Y; have := hQ b
      constructor <;> linarith)
    linarith [dl a, dl Y]
  · obtain ⟨b, hbV, hbY⟩ := third3 V Y
    have := K.ends_other n (Ne.symm hYV) (Ne.symm hbY) (Ne.symm hbV) hg _ (fun y hy => by
      obtain ⟨h1, h2, h3, h4⟩ := mem y hy
      exact ⟨h1, h2, inJ Y y h3 h4⟩)
    linarith [dl V, d0 Y]

end Config

/-- The convergence to `[0, 1/4]`, with integers: eventually `K |S_i ∖ [0, p/4]| ≤ p`. -/
theorem quarter_int {F : FailSeq} {c : (n : ℕ) → LiftCfg (F.p n)} (hQL : QuarterLimit F c) (K : ℕ)
    (hK : 1 ≤ K) : ∀ᶠ n in Uf, ∀ i, (K : ℤ) * (((c n).S i \ Icc 0 ((F.p n : ℤ) / 4)).card : ℕ) ≤ F.p n := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  filter_upwards [hQL (1 / K) (by positivity)] with n hn i
  have h := hn i
  push_cast at h
  have h2 : ((((c n).S i \ Icc 0 ((F.p n : ℤ) / 4)).card : ℕ) : ℝ) ≤ 1 / K * F.p n := by
    have : (0 : ℝ) ≤ ((Icc 0 ((F.p n : ℤ) / 4) \ (c n).S i).card : ℕ) := by positivity
    push_cast at this ⊢; linarith
  have h3 : (K : ℝ) * ((((c n).S i \ Icc 0 ((F.p n : ℤ) / 4)).card : ℕ) : ℝ) ≤ F.p n := by
    have := mul_le_mul_of_nonneg_left h2 hK0.le
    rw [← mul_assoc, mul_one_div_cancel hK0.ne', one_mul] at this
    exact this
  exact_mod_cast h3

/-- A small positive deficit of some side (three collisions of the largest side). -/
theorem small_deficit [PlanHyps] {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 10 ≤ trioR A B C) (c : LiftCfg p) (hl : c.IsLiftOf (side A B C)) :
    ∃ V : Fin 3, ∃ g, g ∈ c.toConfig.dfc V ∧ 1 ≤ g ∧ g ≤ 2 * c.toConfig.W := by
  classical
  set K := c.toConfig
  obtain ⟨X, -, hX⟩ := Finset.exists_max_image Finset.univ (fun i => (c.S i).card)
    Finset.univ_nonempty
  have h3 := F_card_ge_D h hr c hl (n := K.D X) X (hX _ (mem_univ _)) (hX _ (mem_univ _)) le_rfl
  have hne : ((K.FF (K.D X) X).erase 0).Nonempty := by
    have h3' : 3 ≤ (K.FF (K.D X) X).card := by exact_mod_cast h3
    rw [← card_pos, card_erase_eq_ite]; split_ifs <;> omega
  obtain ⟨s, hs⟩ := hne
  obtain ⟨hs0, hsF⟩ := mem_erase.1 hs
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hsF
  have hu' := K.mem_H.1 hu; have hv' := K.mem_H.1 hv
  have hu0 := (K.mem_dfc.1 hu'.1).2.1; have hv0 := (K.mem_dfc.1 hv'.1).2.1
  -- `D_X ≤ 2W`
  have hD : K.D X ≤ 2 * K.W := by
    have := K.D_eq_E X
    have := e_nonneg h c hl X
    have := K.E_abs_le_W (j3 X); have := K.E_abs_le_W (k3 X)
    have := le_abs_self (K.E (j3 X)); have := le_abs_self (K.E (k3 X)); have := abs_nonneg K.q
    linarith
  by_cases hu1 : 1 ≤ u
  · exact ⟨j3 X, u, hu'.1, hu1, by linarith⟩
  · exact ⟨k3 X, v, hv'.1, by omega, by linarith⟩

/-- Going down from `t ∈ S` in steps `g`: a run end within `J` steps, or `J + 2` points of `S`. -/
theorem chain (S : Finset ℤ) {g t : ℤ} (hg : 0 ≤ g) (ht : t ∈ S) : ∀ J : ℕ,
    (∀ j : ℕ, j ≤ J + 1 → t - j * g ∈ S) ∨ ∃ y ∈ S, y - g ∉ S ∧ t - J * g ≤ y ∧ y ≤ t := by
  intro J
  induction J with
  | zero =>
    by_cases h : t - g ∈ S
    · left; intro j hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simpa using ht
      · simpa using h
    · right; exact ⟨t, ht, h, by simp, le_rfl⟩
  | succ J ih =>
    rcases ih with h | ⟨y, hy, hy1, hy2, hy3⟩
    · by_cases h2 : t - ((J + 2 : ℕ) : ℤ) * g ∈ S
      · left; intro j hj
        rcases (show j ≤ J + 1 ∨ j = J + 2 by omega) with hj | rfl
        · exact h j hj
        · exact h2
      · right
        refine ⟨t - ((J + 1 : ℕ) : ℤ) * g, h (J + 1) le_rfl, ?_, le_rfl, ?_⟩
        · intro h3; apply h2; convert h3 using 1; push_cast; ring
        · have : (0 : ℤ) ≤ ((J + 1 : ℕ) : ℤ) * g := by positivity
          linarith
    · right
      refine ⟨y, hy, hy1, le_trans ?_ hy2, hy3⟩
      have : (J : ℤ) * g ≤ ((J + 1 : ℕ) : ℤ) * g := by
        apply mul_le_mul_of_nonneg_right _ hg; push_cast; linarith
      linarith

theorem D_le_W {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C) (c : LiftCfg p)
    (hl : c.IsLiftOf (side A B C)) (i : Fin 3) : c.toConfig.D i ≤ 2 * c.toConfig.W - 2 - 2 * |c.toConfig.q| := by
  have := c.toConfig.D_eq_E i
  have := e_nonneg h c hl i
  have := c.toConfig.E_abs_le_W (j3 i); have := c.toConfig.E_abs_le_W (k3 i)
  have := le_abs_self (c.toConfig.E (j3 i)); have := le_abs_self (c.toConfig.E (k3 i))
  linarith

/-- **Lemma w8b-boundedW**, at one index. -/
theorem sep_fin [PlanHyps] {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 10 ≤ trioR A B C) (cc : LiftCfg p) (hl : cc.IsLiftOf (side A B C)) (W0 a : ℕ) (ha : 1 ≤ a)
    (hWn : cc.W ≤ W0)
    (hquar : ∀ i, ((4 * a * W0 + 1 : ℕ) : ℤ) * ((cc.S i \ Icc 0 ((p : ℤ) / 4)).card : ℕ) ≤ p)
    (hWs : ((64 * a * (W0 + 1) : ℕ) : ℤ) * cc.W ≤ p)
    (hLs : ∀ j, ((64 * a * (W0 + 1) : ℕ) : ℤ) * |2 * cc.L j - p| ≤ p)
    (i : Fin 3) (T : Finset ℤ) (hTS : T ⊆ cc.S i) (hTm : ∀ t ∈ T, Out.Mid p a t)
    (hTsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → (p : ℤ) < a * |t - t'|) : T.card ≤ 2 * (10 * W0 + 2) := by
  classical
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  set K := cc.toConfig
  have hKW : K.W = cc.W := LiftCfg.W_toConfig cc
  have hW1 : 1 ≤ cc.W := LiftCfg.W_toConfig cc ▸ K.W_pos
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have hpn : 64 * a * (W0 + 1) ≤ p := by
    have : ((64 * a * (W0 + 1) : ℕ) : ℤ) * 1 ≤ p := le_trans (mul_le_mul_of_nonneg_left (by
      have := LiftCfg.W_toConfig cc ▸ cc.toConfig.W_pos; omega) (by positivity)) hWs
    exact_mod_cast (by linarith : ((64 * a * (W0 + 1) : ℕ) : ℤ) ≤ p)
  set M : ℤ := ((64 * a * (W0 + 1) : ℕ) : ℤ) with hM
  have hM1 : (64 : ℤ) * a ≤ M := by rw [hM]; push_cast; nlinarith
  have hMW : M * cc.W ≤ p := hWs
  have hW0' : cc.W ≤ W0 := hWn
  have hMW0 : (64 : ℤ) * a * W0 ≤ M := by rw [hM]; push_cast; nlinarith
  obtain ⟨V, g, hg, hg1, hg2⟩ := small_deficit h hr cc hl
  rw [hKW] at hg2
  have hqW : |cc.q| ≤ cc.W - 1 := by
    have h1 := K.E_abs_le_W 0; have := abs_nonneg (K.E 0)
    have e1 : |K.q| = |cc.q| := rfl
    rw [hKW, e1] at h1; linarith
  have hLi : ∀ j, M * |2 * cc.L j - p| ≤ p := hLs
  -- the window `N0 = 4W`
  set N0 : ℤ := 4 * cc.W with hN0
  have hm : ∀ j, K.m j ≤ N0 ∧ -cc.W ≤ K.m j := by
    intro j
    have h1 := D_le_W h cc hl j
    have h2 := D_nonneg h cc hl j
    have : K.m j = K.D j - cc.q := rfl
    have e1 : |cc.toConfig.q| = |cc.q| := rfl
    rw [hKW, e1] at h1
    have := le_abs_self cc.q; have := neg_abs_le cc.q
    constructor <;> linarith
  have hLlo : ∀ j, M * (p - 2 * cc.L j) ≤ p := fun j =>
    le_trans (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) (by positivity))
      (hLi j)
  have hQs : 2 * N0 + 1 ≤ K.Qs := by
    have : K.Qs = cc.L 0 + cc.L 1 + cc.L 2 - p - cc.q := rfl
    have := hLlo 0; have := hLlo 1; have := hLlo 2
    have := le_abs_self cc.q
    nlinarith
  have hwin : K.Window N0 := ⟨fun j => (hm j).1, hQs⟩
  have hN0nn : 0 ≤ N0 := by omega
  -- the window of run ends
  obtain ⟨Lmin, hLmin, j0, hj0⟩ : ∃ Lm : ℤ, (∀ j, Lm ≤ cc.L j) ∧ ∃ j, Lm = cc.L j := by
    obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ (fun j => cc.L j) Finset.univ_nonempty
    exact ⟨cc.L j0, fun j => hj0 j (mem_univ _), j0, rfl⟩
  have hLmin' : M * (p - 2 * Lmin) ≤ p := by rw [hj0]; exact hLlo j0
  set E := (cc.S i).filter (fun y => 8 * cc.W + 1 ≤ y ∧ y ≤ Lmin - N0 - 1 ∧ y - g ∉ cc.S i)
  have hE : (E.card : ℤ) ≤ 2 * (2 * N0 + 2 + K.W) :=
    K.ends_bound hwin hN0nn hg i (lo := 8 * cc.W + 1) (hi := Lmin - N0 - 1)
      (fun j => by have := hm j; constructor <;> linarith)
      (fun j => by have := hLmin j; show Lmin - N0 - 1 ≤ cc.L j - N0 - 1; linarith)
  -- every point of `T` leads to a run end within `p/(2a)`
  set J : ℕ := ((p : ℤ) / (2 * a * g)).toNat with hJ
  have h2ag : (0 : ℤ) < 2 * a * g := by positivity
  have hJ0 : (J : ℤ) = (p : ℤ) / (2 * a * g) := by
    rw [hJ, Int.toNat_of_nonneg (Int.ediv_nonneg hp0 h2ag.le)]
  have hJ1 : (J : ℤ) * (2 * a * g) ≤ p := by rw [hJ0]; exact Int.ediv_mul_le _ h2ag.ne'
  have hJ2 : (p : ℤ) < ((J : ℤ) + 1) * (2 * a * g) := by
    rw [hJ0]
    have e1 := Int.emod_lt_of_pos (p : ℤ) h2ag
    have e2 := Int.emod_add_mul_ediv (p : ℤ) (2 * a * g)
    linarith
  -- `2ag ≤ 4aW0 ≤ p/16`
  have hag : (2 * a * g : ℤ) ≤ 4 * a * W0 := by
    have : (g : ℤ) ≤ 2 * W0 := by linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℤ) ≤ 2 * a)
    linarith
  have hpag : 16 * (4 * a * W0 : ℤ) ≤ p := by
    have : (64 : ℤ) * a * W0 ≤ ((64 * a * (W0 + 1) : ℕ) : ℤ) := by push_cast; nlinarith
    have hpn' : ((64 * a * (W0 + 1) : ℕ) : ℤ) ≤ p := by exact_mod_cast hpn
    linarith
  have h64W : (64 : ℤ) * a * cc.W ≤ p := by
    have := mul_le_mul_of_nonneg_right hM1 (by linarith : (0 : ℤ) ≤ cc.W); linarith
  have F2 : (64 : ℤ) * (a * (p - 2 * Lmin)) ≤ p := by
    rcases le_total 0 (p - 2 * Lmin) with h0 | h0
    · have := mul_le_mul_of_nonneg_right hM1 h0
      linarith
    · have : (a : ℤ) * (p - 2 * Lmin) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
      linarith
  have hy : ∀ t ∈ T, ∃ y ∈ E, |y - t| * (2 * a) ≤ p := by
    intro t ht
    obtain ⟨t1, t2⟩ := hTm t ht
    rcases chain (cc.S i) (by omega : (0 : ℤ) ≤ g) (hTS ht) J with hall | ⟨y, hyS, hyg, hy1, hy2⟩
    · exfalso
      -- `J + 2` points beyond the quarter
      have hsub : (range (J + 2)).image (fun j : ℕ => t - j * g) ⊆
          cc.S i \ Icc 0 ((p : ℤ) / 4) := by
        intro z hz
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
        rw [mem_range] at hj
        refine mem_sdiff.2 ⟨hall j (by omega), ?_⟩
        rw [mem_Icc, not_and_or]; right
        push Not
        have hj' : (j : ℤ) ≤ J + 1 := by exact_mod_cast (show j ≤ J + 1 by omega)
        have hjg : (2 * a : ℤ) * (j * g) ≤ (J : ℤ) * (2 * a * g) + 2 * a * g := by
          have := mul_le_mul_of_nonneg_right hj' (show (0 : ℤ) ≤ 2 * a * g by positivity)
          linarith
        have key : (a : ℤ) * p < a * (4 * (t - j * g)) := by linarith
        have : (p : ℤ) < 4 * (t - j * g) := lt_of_mul_lt_mul_left key (by positivity)
        have := Int.ediv_mul_le (p : ℤ) (show (4 : ℤ) ≠ 0 by norm_num)
        linarith
      have hcard := card_le_card hsub
      rw [card_image_of_injective _ (fun j j' e => by
        have e' : t - (j : ℤ) * g = t - (j' : ℤ) * g := e
        have : (j : ℤ) * g = j' * g := by linarith
        exact_mod_cast mul_right_cancel₀ (by omega : g ≠ 0) this), card_range] at hcard
      have hq := hquar i
      have hc : ((J + 2 : ℕ) : ℤ) ≤ ((cc.S i \ Icc 0 ((p : ℤ) / 4)).card : ℕ) := by exact_mod_cast hcard
      have h1 : ((4 * a * W0 + 1 : ℕ) : ℤ) * ((J + 2 : ℕ) : ℤ) ≤ p :=
        le_trans (mul_le_mul_of_nonneg_left hc (by positivity)) hq
      have h2 : ((J : ℤ) + 1) * (2 * a * g) ≤ ((J : ℤ) + 1) * (4 * a * W0) :=
        mul_le_mul_of_nonneg_left hag (by positivity)
      push_cast at h1
      have hJnn : (0 : ℤ) ≤ J := by positivity
      nlinarith
    · have hyt : (2 * a : ℤ) * (t - y) ≤ p := by
        have : (2 * a : ℤ) * (t - y) ≤ 2 * a * (J * g) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      refine ⟨y, mem_filter.2 ⟨hyS, ?_, ?_, hyg⟩, ?_⟩
      · have key : (a : ℤ) * p < a * (4 * y) := by linarith
        have : (p : ℤ) < 4 * y := lt_of_mul_lt_mul_left key (by positivity)
        have : (64 : ℤ) * cc.W ≤ p := by nlinarith
        linarith
      · have key : (a : ℤ) * 0 ≤ a * (2 * (Lmin - N0 - 1) - 2 * t) := by
          rw [hN0]
          have : (a : ℤ) * (8 * cc.W + 2) ≤ a * (10 * cc.W) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have := le_of_mul_le_mul_left key (by positivity : (0 : ℤ) < a)
        linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
  choose! f hf using hy
  have hinj : Set.InjOn f T := by
    intro t ht t' ht' e
    by_contra hne
    have h1 := (hf t ht).2; have h2 := (hf t' ht').2
    rw [mem_coe] at ht ht'
    have := hTsep t ht t' ht' hne
    have e' : f t = f t' := e
    rw [e'] at h1
    have h3 : |t - t'| ≤ |f t' - t| + |f t' - t'| := by
      rw [abs_sub_comm (f t') t]; exact abs_sub_le t (f t') t'
    have h4 : (a : ℤ) * |t - t'| * 2 ≤ |f t' - t| * (2 * a) + |f t' - t'| * (2 * a) := by
      have := mul_le_mul_of_nonneg_left h3 (show (0 : ℤ) ≤ 2 * a by positivity); linarith
    linarith
  have := card_le_card_of_injOn f (fun t ht => (hf t ht).1) hinj
  rw [hKW] at hE
  have : (T.card : ℤ) ≤ E.card := by exact_mod_cast this
  have : (T.card : ℤ) ≤ ((2 * (10 * W0 + 2) : ℕ) : ℤ) := by push_cast; linarith
  exact_mod_cast this

/-- **Lemma w8b-boundedW**: the separation bound when `W` stays bounded. -/
theorem sep_bounded [PlanHyps] (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hQ : QInput F c)
    (W0 : ℕ) (hW : ∀ᶠ n in Uf, (c n).W ≤ W0) : Out.SepStmt F c := by
  refine ⟨2 * (10 * W0 + 2), fun a ha => ?_⟩
  filter_upwards [hW, hQ.1.lift, eventually_r_ge F 10, quarter_int hQ.2.2 (4 * a * W0 + 1) (by omega),
    eventually_small F c hQ.1 (64 * a * (W0 + 1)) (by nlinarith)] with n hWn hl hr hquar ⟨hWs, hLs, _⟩
    i T hTS hTm hTsep
  letI := F.fact n
  exact sep_fin (F.extremal n) hr (c n) hl W0 a ha hWn hquar hWs hLs i T hTS hTm hTsep

end BridgePlan.HalfB
