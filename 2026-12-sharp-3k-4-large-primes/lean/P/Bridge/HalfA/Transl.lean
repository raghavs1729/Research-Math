import P.Bridge.HalfA.Endpoint2

-- ===== TranslationRule =====

/-!
# ENDPOINT (E4) and I3: the translation rule and coinciding patterns (ENDPOINT l.55, l.75)

With `Y`, `Z` avoiding the sum `Q`, the slack `σ = Q + 1 − |Y ∩ [0,Q]| − |Z ∩ [0,Q]|` counts the positions
of `[0, Q]` covered by neither `Y` nor `Q − Z`. A shift `Y + u` that still avoids `Q − Z` loses at most `σ`
points inside `[0, Q]` (translation rule); two sets both avoiding `Q − Z` differ on `[0, Q]` by at most the
sum of their slacks (patterns coincide).
-/

open Finset

namespace BridgePlan.HalfA

/-- **Translation rule.** -/
theorem shift_slack (Y Z : Finset ℤ) {Q u : ℤ} (hQ : 0 ≤ Q) (hY : ∀ y ∈ Y, 0 ≤ y) (hZ : ∀ z ∈ Z, 0 ≤ z)
    (hd : ∀ y ∈ Y, ∀ z ∈ Z, y + z ≠ Q) (hav : ∀ y ∈ Y, ∀ z ∈ Z, y + u + z ≠ Q) :
    (((Y.filter (fun y => 0 ≤ y + u ∧ y + u ≤ Q ∧ y + u ∉ Y)).card : ℤ)) ≤
      Q + 1 - ((Y.filter (· ≤ Q)).card : ℤ) - ((Z.filter (· ≤ Q)).card : ℤ) := by
  rw [slack_holes Y Z hQ hY hZ hd]
  have : (Y.filter (fun y => 0 ≤ y + u ∧ y + u ≤ Q ∧ y + u ∉ Y)).card ≤
      ((Icc 0 Q).filter (fun v => v ∉ Y ∧ Q - v ∉ Z)).card := by
    refine card_le_card_of_injOn (fun y => y + u) (fun y hy => ?_) (fun a _ b _ h => by simpa using h)
    simp only [coe_filter, Set.mem_setOf_eq, mem_coe, mem_filter, mem_Icc] at hy ⊢
    refine ⟨⟨hy.2.1, hy.2.2.1⟩, hy.2.2.2, fun hz => hav _ hy.1 _ hz (by ring)⟩
  exact_mod_cast this

/-- **Patterns coincide**: `X`, `Y` both avoiding `Q − Z` differ on `[0, Q]` by at most `σ(X,Z) + σ(Y,Z)`. -/
theorem symm_diff_slack (X Y Z : Finset ℤ) {Q : ℤ} (hQ : 0 ≤ Q) (hX : ∀ x ∈ X, 0 ≤ x) (hY : ∀ y ∈ Y, 0 ≤ y)
    (hZ : ∀ z ∈ Z, 0 ≤ z) (hXZ : ∀ x ∈ X, ∀ z ∈ Z, x + z ≠ Q) (hYZ : ∀ y ∈ Y, ∀ z ∈ Z, y + z ≠ Q) :
    (((Icc 0 Q).filter (fun w => ¬ (w ∈ X ↔ w ∈ Y))).card : ℤ) ≤
      (Q + 1 - ((X.filter (· ≤ Q)).card : ℤ) - ((Z.filter (· ≤ Q)).card : ℤ)) +
      (Q + 1 - ((Y.filter (· ≤ Q)).card : ℤ) - ((Z.filter (· ≤ Q)).card : ℤ)) := by
  rw [slack_holes X Z hQ hX hZ hXZ, slack_holes Y Z hQ hY hZ hYZ]
  have hsub : (Icc 0 Q).filter (fun w => ¬ (w ∈ X ↔ w ∈ Y)) ⊆
      (Icc 0 Q).filter (fun v => v ∉ X ∧ Q - v ∉ Z) ∪ (Icc 0 Q).filter (fun v => v ∉ Y ∧ Q - v ∉ Z) := by
    intro w hw
    simp only [mem_filter, mem_Icc, mem_union] at hw ⊢
    by_cases hwX : w ∈ X
    · right
      have hwY : w ∉ Y := fun h => hw.2 ⟨fun _ => h, fun _ => hwX⟩
      exact ⟨hw.1, hwY, fun hz => hXZ w hwX _ hz (by ring)⟩
    · left
      have hwY : w ∈ Y := by by_contra h; exact hw.2 ⟨fun h' => absurd h' hwX, fun h' => absurd h' h⟩
      exact ⟨hw.1, hwX, fun hz => hYZ w hwY _ hz (by ring)⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  exact_mod_cast this

-- ===== Propagation =====

/-- Multiples of `h` in an interval of length `n`: at least `n / h`. -/
theorem count_mult_ge {h : ℤ} (hh : 1 ≤ h) (a n : ℤ) (hn : 0 ≤ n) :
    n / h ≤ (((Icc a (a + n - 1)).filter (fun y => h ∣ y)).card : ℤ) := by
  set c := (a + h - 1) / h  -- first multiple index `≥ a / h`
  have hc1 : a ≤ h * c := by
    have := Int.lt_ediv_add_one_mul_self (a + h - 1) (by omega : (0 : ℤ) < h)
    nlinarith
  have hc2 : h * c ≤ a + h - 1 := Int.mul_ediv_self_le (by omega)
  have hsub : (Ico (0 : ℤ) (n / h)).image (fun k => h * (c + k)) ⊆ (Icc a (a + n - 1)).filter (fun y => h ∣ y) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
    rw [mem_Ico] at hk
    have hkn : h * (k + 1) ≤ n := by
      have := Int.mul_ediv_self_le (x := n) (k := h) (by omega)
      nlinarith
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨c + k, rfl⟩⟩
  have hinj : Set.InjOn (fun k => h * (c + k)) (Ico (0 : ℤ) (n / h)) := fun a _ b _ hab => by
    simp only at hab
    have : c + a = c + b := mul_left_cancel₀ (by omega : h ≠ 0) hab
    linarith
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, Int.card_Ico] at this
  have h0 : 0 ≤ n / h := Int.ediv_nonneg hn (by omega)
  have : ((n / h - 0).toNat : ℤ) ≤ (((Icc a (a + n - 1)).filter (fun y => h ∣ y)).card : ℤ) := by exact_mod_cast this
  rwa [show n / h - 0 = n / h by ring, Int.toNat_of_nonneg h0] at this

/-- Missing multiples of `h` of `Y` in `[a, b]`. -/
def hHoles (Y : Finset ℤ) (h a b : ℤ) : Finset ℤ := (Icc a b).filter (fun w => h ∣ w ∧ w ∉ Y)

/-- **Propagation** (ENDPOINT l.77): with `X`, `Y` missing at most `ε` multiples of `h` in `[0, N]`, `X + Y`
avoiding `Q − Z`, and `2ε + σ < N/h`, every multiple of `h` in `(N, Q]` missing from `Y` is uncovered by
`Y ∪ (Q − Z)`; so `Y` misses at most `ε + σ` multiples of `h` in `[0, Q]`. -/
theorem holes_propagate {X Y Z : Finset ℤ} {Q N h ε : ℤ} (hh : 1 ≤ h) (hN : 0 ≤ N) (hQ : 0 ≤ Q)
    (hY : ∀ y ∈ Y, 0 ≤ y) (hZ : ∀ z ∈ Z, 0 ≤ z) (hYZ : ∀ y ∈ Y, ∀ z ∈ Z, y + z ≠ Q)
    (h3 : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x + y + z ≠ Q)
    (hX0 : ((hHoles X h 0 N).card : ℤ) ≤ ε) (hY0 : ((hHoles Y h 0 N).card : ℤ) ≤ ε)
    (hbig : 2 * ε + (Q + 1 - ((Y.filter (· ≤ Q)).card : ℤ) - ((Z.filter (· ≤ Q)).card : ℤ)) < N / h) :
    ((hHoles Y h 0 Q).card : ℤ) ≤ ε + (Q + 1 - ((Y.filter (· ≤ Q)).card : ℤ) - ((Z.filter (· ≤ Q)).card : ℤ)) := by
  rw [slack_holes Y Z hQ hY hZ hYZ] at hbig ⊢
  set U := (Icc 0 Q).filter (fun v => v ∉ Y ∧ Q - v ∉ Z)
  have claim : ∀ n : ℕ, ∀ w, w ≤ N + n → w ∈ hHoles Y h 0 Q → N < w → w ∈ U := by
    intro n
    induction n with
    | zero => intro w hw _ hNw; push_cast at hw; omega
    | succ n ih =>
      intro w hw hwH hNw
      by_cases hle : w ≤ N + n
      · exact ih w hle hwH hNw
      have hwH' := hwH
      simp only [hHoles, mem_filter, mem_Icc] at hwH'
      obtain ⟨⟨hw0, hwQ⟩, hdw, hwY⟩ := hwH'
      refine mem_filter.2 ⟨mem_Icc.2 ⟨hw0, hwQ⟩, hwY, fun hz => ?_⟩
      set I := (Icc (w - N) (w - N + N - 1)).filter (fun y => h ∣ y)
      have hI := count_mult_ge hh (w - N) N hN
      have hsub : I ⊆ (I.filter (fun y => y ∉ Y)) ∪ (I.filter (fun y => w - y ∉ X)) ∪
          (I.filter (fun y => y ∈ Y ∧ w - y ∈ X)) := by
        intro y hy
        simp only [mem_union, mem_filter]
        by_cases a : y ∈ Y
        · by_cases b : w - y ∈ X
          · right; exact ⟨hy, a, b⟩
          · left; right; exact ⟨hy, b⟩
        · left; left; exact ⟨hy, a⟩
      have b1 : (I.filter (fun y => y ∉ Y)) ⊆ hHoles Y h 0 N ∪ U := by
        intro y hy
        simp only [I, mem_filter, mem_Icc] at hy
        obtain ⟨⟨⟨h1, h2⟩, hdy⟩, hyY⟩ := hy
        by_cases hyN : y ≤ N
        · exact mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hyN⟩, hdy, hyY⟩)
        · exact mem_union_right _ (ih y (by push_cast at hw; omega)
            (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hdy, hyY⟩) (by omega))
      have b2 : ((I.filter (fun y => w - y ∉ X)).card : ℤ) ≤ (hHoles X h 0 N).card := by
        have : (I.filter (fun y => w - y ∉ X)).card ≤ (hHoles X h 0 N).card :=
          card_le_card_of_injOn (fun y => w - y) (fun y hy => by
            simp only [I, coe_filter, mem_Icc, Set.mem_setOf_eq, hHoles, mem_coe, mem_filter] at hy ⊢
            exact ⟨⟨by omega, by omega⟩, dvd_sub hdw hy.1.2, hy.2⟩) (fun a _ b _ hab => by simp only at hab; omega)
        exact_mod_cast this
      have hU : U.card ≤ U.card := le_rfl
      have c1 := (card_le_card b1).trans (card_union_le _ _)
      have c0 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      have hgood : (I.filter (fun y => y ∈ Y ∧ w - y ∈ X)).Nonempty := by
        rw [← card_pos]
        have c1' : ((I.filter (fun y => y ∉ Y)).card : ℤ) ≤ (hHoles Y h 0 N).card + U.card := by exact_mod_cast c1
        have c0' : (I.card : ℤ) ≤ (I.filter (fun y => y ∉ Y)).card + (I.filter (fun y => w - y ∉ X)).card +
            (I.filter (fun y => y ∈ Y ∧ w - y ∈ X)).card := by exact_mod_cast c0
        have : (0 : ℤ) < (I.filter (fun y => y ∈ Y ∧ w - y ∈ X)).card := by
          have hI' : N / h ≤ (I.card : ℤ) := hI
          linarith
        exact_mod_cast this
      obtain ⟨y, hy⟩ := hgood
      simp only [mem_filter] at hy
      exact h3 (w - y) hy.2.2 y hy.2.1 (Q - w) hz (by ring)
  have hsub : hHoles Y h 0 Q ⊆ hHoles Y h 0 N ∪ U := by
    intro w hw
    by_cases hwN : w ≤ N
    · have hw' := hw
      simp only [hHoles, mem_filter, mem_Icc] at hw'
      exact mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 ⟨hw'.1.1, hwN⟩, hw'.2⟩)
    · exact mem_union_right _ (claim (w - N).toNat w (by omega) hw (by omega))
  have := (card_le_card hsub).trans (card_union_le _ _)
  have : ((hHoles Y h 0 Q).card : ℤ) ≤ (hHoles Y h 0 N).card + U.card := by exact_mod_cast this
  linarith

/-- **The sum assertion** (ENDPOINT l.77): `Z` missing at most `ε` multiples of `h` in `[0, N]`, `Y` at most
`E` in `[0, Q]`, `ε + E < (N/4)/h`: every multiple of `h` in `[N/4, Q]` is a sum `y + z`. -/
theorem sum_assert {Y Z : Finset ℤ} {Q N h ε E : ℤ} (hh : 1 ≤ h) (hN : 0 ≤ N)
    (hZ0 : ((hHoles Z h 0 N).card : ℤ) ≤ ε) (hYQ : ((hHoles Y h 0 Q).card : ℤ) ≤ E)
    (hbig : ε + E < (N / 4) / h) :
    ∀ t, h ∣ t → N / 4 ≤ t → t ≤ Q → ∃ y ∈ Y, ∃ z ∈ Z, y + z = t := by
  intro t hdt ht1 ht2
  set I := (Icc 0 (0 + N / 4 - 1)).filter (fun z => h ∣ z)
  have hI := count_mult_ge hh 0 (N / 4) (Int.ediv_nonneg hN (by norm_num))
  have hsub : I ⊆ (I.filter (fun z => z ∉ Z)) ∪ (I.filter (fun z => t - z ∉ Y)) ∪
      (I.filter (fun z => z ∈ Z ∧ t - z ∈ Y)) := by
    intro z hz
    simp only [mem_union, mem_filter]
    by_cases a : z ∈ Z
    · by_cases b : t - z ∈ Y
      · right; exact ⟨hz, a, b⟩
      · left; right; exact ⟨hz, b⟩
    · left; left; exact ⟨hz, a⟩
  have b1 : (I.filter (fun z => z ∉ Z)) ⊆ hHoles Z h 0 N := by
    intro z hz
    simp only [I, mem_filter, mem_Icc] at hz
    exact mem_filter.2 ⟨mem_Icc.2 ⟨hz.1.1.1, by omega⟩, hz.1.2, hz.2⟩
  have b2 : (I.filter (fun z => t - z ∉ Y)).card ≤ (hHoles Y h 0 Q).card :=
    card_le_card_of_injOn (fun z => t - z) (fun z hz => by
      simp only [I, coe_filter, mem_Icc, Set.mem_setOf_eq, hHoles, mem_coe, mem_filter] at hz ⊢
      exact ⟨⟨by omega, by omega⟩, dvd_sub hdt hz.1.2, hz.2⟩) (fun a _ b _ hab => by simp only at hab; omega)
  have c0 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have c1 := card_le_card b1
  have hgood : (I.filter (fun z => z ∈ Z ∧ t - z ∈ Y)).Nonempty := by
    rw [← card_pos]
    have c0' : (I.card : ℤ) ≤ (I.filter (fun z => z ∉ Z)).card + (I.filter (fun z => t - z ∉ Y)).card +
        (I.filter (fun z => z ∈ Z ∧ t - z ∈ Y)).card := by exact_mod_cast c0
    have c1' : ((I.filter (fun z => z ∉ Z)).card : ℤ) ≤ (hHoles Z h 0 N).card := by exact_mod_cast c1
    have b2' : ((I.filter (fun z => t - z ∉ Y)).card : ℤ) ≤ (hHoles Y h 0 Q).card := by exact_mod_cast b2
    have : (0 : ℤ) < (I.filter (fun z => z ∈ Z ∧ t - z ∈ Y)).card := by linarith
    exact_mod_cast this
  obtain ⟨z, hz⟩ := hgood
  simp only [mem_filter] at hz
  exact ⟨t - z, hz.2.2, z, hz.2.1, by ring⟩

-- ===== ResidueSubgroup =====

/-- A nonempty set of residues mod `g` closed under addition is the set of multiples of some `h ∣ g`. -/
theorem residue_subgroup {g : ℤ} (hg : 1 ≤ g) {F : Finset ℤ} (hF : F ⊆ Ico 0 g) (hne : F.Nonempty)
    (hadd : ∀ r ∈ F, ∀ s ∈ F, (r + s) % g ∈ F) :
    ∃ h : ℤ, 1 ≤ h ∧ h ∣ g ∧ ∀ r, 0 ≤ r → r < g → (r ∈ F ↔ h ∣ r) := by
  have hg0 : (0 : ℤ) < g := by omega
  -- the integers whose residue lies in `F`
  have hmod : ∀ x : ℤ, x % g ∈ F → ∀ y : ℤ, y % g ∈ F → (x + y) % g ∈ F := fun x hx y hy => by
    rw [Int.add_emod]; exact hadd _ hx _ hy
  have hmul : ∀ x : ℤ, x % g ∈ F → ∀ k : ℕ, ((k : ℤ) + 1) * x % g ∈ F := by
    intro x hx k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have := hmod _ ih x hx
      rwa [show ((k : ℤ) + 1) * x + x = (((k + 1 : ℕ) : ℤ) + 1) * x by push_cast; ring] at this
  obtain ⟨r0, hr0⟩ := hne
  have hr0' : r0 % g ∈ F := by
    have := hF hr0; rw [mem_Ico] at this; rwa [Int.emod_eq_of_lt this.1 this.2]
  have h0 : (0 : ℤ) % g ∈ F := by
    have := hmul r0 hr0' (g - 1).toNat
    rwa [show ((((g - 1).toNat : ℕ) : ℤ) + 1) * r0 = 0 + r0 * g by rw [Int.toNat_of_nonneg (by omega)]; ring,
      Int.add_mul_emod_self_right] at this
  have hneg : ∀ x : ℤ, x % g ∈ F → (-x) % g ∈ F := by
    intro x hx
    rcases eq_or_lt_of_le hg with h1 | h1
    · subst h1; simpa [Int.emod_one] using h0
    · have := hmul x hx (g - 2).toNat
      rwa [show ((((g - 2).toNat : ℕ) : ℤ) + 1) * x = -x + x * g by rw [Int.toNat_of_nonneg (by omega)]; ring,
        Int.add_mul_emod_self_right] at this
  let G : AddSubgroup ℤ :=
    { carrier := {x | x % g ∈ F}
      add_mem' := fun {a b} ha hb => hmod a ha b hb
      zero_mem' := h0
      neg_mem' := fun {a} ha => hneg a ha }
  obtain ⟨d, hd⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq G).1 inferInstance
  have hmemG : ∀ x : ℤ, x % g ∈ F ↔ d ∣ x := by
    intro x
    have : x ∈ G ↔ x ∈ AddSubgroup.zmultiples d := by rw [hd]
    rw [Int.mem_zmultiples_iff] at this
    exact this
  have hgG : d ∣ g := (hmemG g).1 (by rw [Int.emod_self]; exact h0)
  have hd0 : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hgG; omega
  refine ⟨|d|, by have := abs_pos.2 hd0; omega, (abs_dvd d g).2 hgG, fun r hr0 hrg => ?_⟩
  rw [abs_dvd, ← hmemG, Int.emod_eq_of_lt hr0 hrg]

end BridgePlan.HalfA
