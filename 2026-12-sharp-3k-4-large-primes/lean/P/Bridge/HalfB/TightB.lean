import P.Bridge.HalfB.Tight

/-!
# Block `HalfB`: Lemma w8b-tight (b), (c), (d)

w8b-s4.tex, Lemma w8b-tight, for a tight colouring (`Col`, blanks + `2g ≤ t`) with `k ≥ t + 1`:
* `tight_b` (`G = ∅`): there is `β ∈ [0, k − t − 1]` with blue `= [0, β]`, red `= (β + t, k]`;
* `tight_c` (`k = t + 1`): blue `= {0} ∪ (k − G)`, red `= G ∪ {k}`;
* `tight_d` (`G ≠ ∅`, `k ≥ t + 2`): `H ∩ [1, t]` = the even numbers, `t` even, `k` odd, blue = even
  positions, red = odd positions.
-/

open Finset

namespace BridgePlan.HalfB.Tight

variable {H : Finset ℤ} {t k : ℤ} {blue red : Finset ℤ}

theorem pair_of (c : Col H t k blue red) (ht : ((blanks k blue red).card : ℤ) + 2 * (G H t).card ≤ t)
    {β ρ : ℤ} (hb : β ∈ blue) (hr : ρ ∈ red) (hf : β + t < ρ) : Pair H t k blue red β ρ :=
  ⟨c, hb, hr, hf, ht⟩

theorem mem_G {u : ℤ} : u ∈ G H t ↔ 1 ≤ u ∧ u ≤ t ∧ u ∉ H := by
  simp only [G, mem_filter, mem_Icc, and_assoc]

/-- A coloured-or-blank alternative for positions of `(0, k)`. -/
theorem col_or_blank (c : Col H t k blue red) {j : ℤ} (h1 : 0 < j) (h2 : j < k)
    (hj : j ∉ blanks k blue red) : j ∈ blue ∨ j ∈ red := by
  by_contra hc; push Not at hc
  exact hj (mem_filter.2 ⟨mem_Ioo.2 ⟨h1, h2⟩, hc⟩)

/-- **Lemma w8b-tight (c)**: `k = t + 1`. -/
theorem tight_c (c : Col H t k blue red)
    (ht : ((blanks k blue red).card : ℤ) + 2 * (G H t).card ≤ t) (hk : k = t + 1) {j : ℤ}
    (hj0 : 0 ≤ j) (hjk : j ≤ k) :
    (j ∈ blue ↔ j = 0 ∨ k - j ∈ G H t) ∧ (j ∈ red ↔ j = k ∨ j ∈ G H t) := by
  have P := pair_of c ht c.b0 c.rk (by omega)
  rcases (show j = 0 ∨ j = k ∨ (0 < j ∧ j < k) by omega) with rfl | rfl | ⟨h1, h2⟩
  · exact ⟨⟨fun _ => Or.inl rfl, fun _ => c.b0⟩, ⟨fun h => absurd h (c.disj 0 c.b0),
      fun h => h.elim (fun h => by omega) (fun h => by have := (mem_G.1 h).1; omega)⟩⟩
  · exact ⟨⟨fun h => absurd c.rk (c.disj _ h), fun h => h.elim (fun h => by omega)
      (fun h => by have := (mem_G.1 h).1; omega)⟩, ⟨fun _ => Or.inl rfl, fun _ => c.rk⟩⟩
  · by_cases hG : j ∈ G H t
    · have hr := P.red_of_G hG; rw [zero_add] at hr
      have hnb : j ∉ blue := fun h => c.disj _ h hr
      have hkG : k - j ∉ G H t := fun h => by
        have := P.blue_of_G h; rw [sub_sub_cancel] at this; exact hnb this
      exact ⟨⟨fun h => absurd h hnb, fun h => by rcases h with h | h <;> [omega; exact absurd h hkG]⟩,
        ⟨fun _ => Or.inr hG, fun _ => hr⟩⟩
    · by_cases hkG : k - j ∈ G H t
      · have hb := P.blue_of_G hkG; rw [sub_sub_cancel] at hb
        exact ⟨⟨fun _ => Or.inr hkG, fun _ => hb⟩,
          ⟨fun h => absurd h (c.disj _ hb), fun h => by rcases h with h | h <;> [omega; exact absurd h hG]⟩⟩
      · have hjH : j ∈ H := by by_contra h; exact hG (mem_G.2 ⟨by omega, by omega, h⟩)
        have hkjH : k - j ∈ H := by by_contra h; exact hkG (mem_G.2 ⟨by omega, by omega, h⟩)
        have nb : j ∉ blue := fun h => c.rule _ h _ c.rk h2 hkjH
        have nr : j ∉ red := fun h => c.rule _ c.b0 _ h h1 (by rw [sub_zero]; exact hjH)
        exact ⟨⟨fun h => absurd h nb, fun h => by rcases h with h | h <;> [omega; exact absurd h hkG]⟩,
          ⟨fun h => absurd h nr, fun h => by rcases h with h | h <;> [omega; exact absurd h hG]⟩⟩

/-- **Lemma w8b-tight (b)**: `G = ∅`. -/
theorem tight_b (c : Col H t k blue red)
    (ht : ((blanks k blue red).card : ℤ) + 2 * (G H t).card ≤ t) (hk : t + 1 ≤ k)
    (hG : G H t = ∅) :
    ∃ β, 0 ≤ β ∧ β + t + 1 ≤ k ∧ ∀ j, 0 ≤ j → j ≤ k →
      ((j ∈ blue ↔ j ≤ β) ∧ (j ∈ red ↔ β + t < j)) := by
  have hH : ∀ u, 1 ≤ u → u ≤ t → u ∈ H := fun u h1 h2 => by
    by_contra h; have := mem_G.2 ⟨h1, h2, h⟩; rw [hG] at this; simp at this
  have ht0 := ht
  have t1 := c.t1
  rw [hG, card_empty] at ht
  -- the least red position and the largest blue one below it
  set ρ := red.min' ⟨k, c.rk⟩ with hρ
  have hρr : ρ ∈ red := min'_mem _ _
  have hρle : ∀ j ∈ red, ρ ≤ j := fun j hj => min'_le _ _ hj
  set Bl := blue.filter (fun j => j < ρ)
  have h0Bl : (0 : ℤ) ∈ Bl := by
    refine mem_filter.2 ⟨c.b0, ?_⟩
    rcases lt_or_eq_of_le (c.rsub ρ hρr).1 with h | h
    · exact h
    · exact absurd (h ▸ hρr) (c.disj 0 c.b0)
  set β := Bl.max' ⟨0, h0Bl⟩ with hβ
  have hβB : β ∈ Bl := max'_mem _ _
  have hβb : β ∈ blue := (mem_filter.1 hβB).1
  have hβρ : β < ρ := (mem_filter.1 hβB).2
  have hβge : ∀ j ∈ blue, j < ρ → j ≤ β := fun j hj h => le_max' _ _ (mem_filter.2 ⟨hj, h⟩)
  have hβ0 : 0 ≤ β := (c.bsub β hβb).1
  have hfar : β + t < ρ := by
    by_contra hc; push Not at hc
    exact c.rule _ hβb _ hρr hβρ (hH _ (by omega) (by omega))
  have hρk := (c.rsub ρ hρr).2
  -- `(β, ρ)` consists of blanks
  have hsub : Ioo β ρ ⊆ blanks k blue red := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_Ioo.1 hj
    refine mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, by omega⟩, fun hb => ?_, fun hr => ?_⟩
    · have := hβge j hb h2; omega
    · have := hρle j hr; omega
  have hc1 := card_le_card hsub
  rw [Int.card_Ioo] at hc1
  have hρe : ρ = β + t + 1 := by omega
  have hbl : blanks k blue red = Ioo β ρ := by
    symm; apply eq_of_subset_of_card_le hsub
    have : ((Ioo β ρ).card : ℤ) = t := by rw [Int.card_Ioo]; omega
    omega
  refine ⟨β, hβ0, by omega, fun j hj0 hjk => ?_⟩
  have notblank : ∀ j, j ≤ β ∨ ρ ≤ j → j ∉ blanks k blue red := fun j h hb => by
    rw [hbl] at hb; have := mem_Ioo.1 hb; omega
  rcases le_or_gt j β with hjb | hjb
  · -- `j ≤ β`: blue
    have hjb' : j ∈ blue := by
      rcases (show j = 0 ∨ 0 < j by omega) with rfl | h
      · exact c.b0
      · rcases col_or_blank c h (by omega) (notblank j (Or.inl hjb)) with h' | h'
        · exact h'
        · have := hρle j h'; omega
    exact ⟨⟨fun _ => hjb, fun _ => hjb'⟩, ⟨fun h => absurd h (c.disj _ hjb'), fun h => by omega⟩⟩
  rcases le_or_gt j (β + t) with hjt | hjt
  · -- a blank
    have hbk : j ∈ blanks k blue red := by rw [hbl]; exact mem_Ioo.2 ⟨hjb, by omega⟩
    have := (mem_filter.1 hbk).2
    exact ⟨⟨fun h => absurd h this.1, fun h => by omega⟩, ⟨fun h => absurd h this.2, fun h => by omega⟩⟩
  · -- `j > β + t`: red
    have hjr : j ∈ red := by
      rcases (show j = k ∨ j < k by omega) with rfl | h
      · exact c.rk
      · rcases col_or_blank c (by omega) h (notblank j (Or.inr (by omega))) with h' | h'
        · exfalso
          by_cases hd : k - j ≤ t
          · exact c.rule _ h' _ c.rk h (hH _ (by omega) hd)
          · have P := pair_of c ht0 h' c.rk (by omega)
            have hb : β + 1 ∈ blanks k blue red := by rw [hbl]; exact mem_Ioo.2 ⟨by omega, by omega⟩
            have := P.blank_mem hb
            omega
        · exact h'
    exact ⟨⟨fun h => absurd hjr (c.disj _ h), fun h => by omega⟩, ⟨fun _ => hjt, fun _ => hjr⟩⟩

/-- Downward closure kills a nonempty `G` that misses `1`. -/
theorem G_down_contra (hne : (G H t).Nonempty) (h1 : (1 : ℤ) ∉ G H t)
    (hdown : ∀ u ∈ G H t, 2 ≤ u → u - 1 ∈ G H t) : False := by
  set u := (G H t).min' hne
  have hu : u ∈ G H t := min'_mem _ _
  have hu1 := (mem_G.1 hu).1
  have hu2 : 2 ≤ u := by
    by_contra h; push Not at h
    have : u = 1 := by omega
    exact h1 (this ▸ hu)
  have := min'_le _ _ (hdown u hu hu2)
  omega

/-- **Lemma w8b-tight (d)**: `G ≠ ∅`, `k ≥ t + 2`. -/
theorem tight_d (c : Col H t k blue red)
    (ht : ((blanks k blue red).card : ℤ) + 2 * (G H t).card ≤ t) (hk : t + 2 ≤ k)
    (hne : (G H t).Nonempty) :
    (∀ u, 1 ≤ u → u ≤ t → (u ∈ H ↔ u % 2 = 0)) ∧ t % 2 = 0 ∧ k % 2 = 1 ∧
      ∀ j, 0 ≤ j → j ≤ k → ((j ∈ blue ↔ j % 2 = 0) ∧ (j ∈ red ↔ j % 2 = 1)) := by
  have t1 := c.t1
  have P0 := pair_of c ht c.b0 c.rk (by omega)
  have hGle : ∀ u ∈ G H t, u ≤ t - 1 := fun u hu => by
    obtain ⟨h1, h2, h3⟩ := mem_G.1 hu
    rcases lt_or_eq_of_le h2 with h | h
    · omega
    · exact absurd (h ▸ c.ht) h3
  have t2 : 2 ≤ t := by obtain ⟨u, hu⟩ := hne; have := hGle u hu; have := (mem_G.1 hu).1; omega
  -- S1: `1` is not blue
  have s1 : (1 : ℤ) ∉ blue := by
    intro hb1
    have P1 := pair_of c ht hb1 c.rk (by omega)
    refine G_down_contra hne (fun h => c.disj 1 hb1 (by simpa using P0.red_of_G h)) ?_
    intro u hu hu2
    have hr := P0.red_of_G hu; rw [zero_add] at hr
    obtain ⟨a1, a2, a3⟩ := mem_G.1 hu
    exact mem_G.2 ⟨by omega, by omega, c.rule _ hb1 _ hr (by omega)⟩
  -- S2: `t + 1` is red
  have s2 : t + 1 ∈ red := by
    rcases P0.blue_or_red (w := 1) (by omega) (by omega) (by omega) with h | h
    · exact absurd h s1
    · rwa [add_comm] at h
  -- S3: `t + 2` is not red, so `k ≥ t + 3`
  have s3 : t + 2 ∉ red := by
    intro hr2
    have Q1 := pair_of c ht c.b0 s2 (by omega)
    have Q2 := pair_of c ht c.b0 hr2 (by omega)
    refine G_down_contra hne (fun h => ?_) ?_
    · have := Q2.blue_of_G h
      rw [show t + 2 - 1 = t + 1 by ring] at this
      exact c.disj _ this s2
    · intro u hu hu2
      have hb := Q2.blue_of_G hu
      obtain ⟨a1, a2, a3⟩ := mem_G.1 hu
      refine mem_G.2 ⟨by omega, by omega, fun hH => c.rule _ hb _ s2 (by omega) ?_⟩
      rw [show t + 1 - (t + 2 - u) = u - 1 by ring]; exact hH
  have hk3 : t + 3 ≤ k := by
    rcases (show k = t + 2 ∨ t + 3 ≤ k by omega) with h | h
    · exact absurd (h ▸ c.rk) s3
    · exact h
  -- S4: `2` is blue
  have s4 : (2 : ℤ) ∈ blue := by
    rcases P0.blue_or_red (w := 2) (by omega) (by omega) (by omega) with h | h
    · exact h
    · rw [add_comm] at h; exact absurd h s3
  have P2 := pair_of c ht s4 c.rk (by omega)
  -- S5: `G` is closed under `±2` and misses `2`
  have g2 : (2 : ℤ) ∉ G H t := fun h => c.disj 2 s4 (by simpa using P0.red_of_G h)
  have gdown : ∀ u ∈ G H t, 3 ≤ u → u - 2 ∈ G H t := by
    intro u hu hu3
    have hr := P0.red_of_G hu; rw [zero_add] at hr
    obtain ⟨a1, a2, a3⟩ := mem_G.1 hu
    exact mem_G.2 ⟨by omega, by omega, c.rule _ s4 _ hr (by omega)⟩
  have gup : ∀ u ∈ G H t, u + 2 ≤ t → u + 2 ∈ G H t := by
    intro u hu hu3
    have hr := P2.red_of_G hu
    obtain ⟨a1, a2, a3⟩ := mem_G.1 hu
    refine mem_G.2 ⟨by omega, hu3, fun hH => c.rule _ c.b0 _ hr (by omega) ?_⟩
    rw [sub_zero, add_comm]; exact hH
  have g0 : (0 : ℤ) ∉ G H t := fun h => by have := (mem_G.1 h).1; omega
  -- no even element
  have noeven : ∀ n : ℕ, 2 * (n : ℤ) ∉ G H t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h
      rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn
      · simp at h; exact g0 h
      · simp at h; exact g2 h
      · have := gdown _ h (by omega)
        exact ih (n - 1) (by omega) (by push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; convert this using 1; ring)
  have even_not : ∀ u, u % 2 = 0 → u ∉ G H t := by
    intro u hu h
    have h0 := (mem_G.1 h).1
    have := noeven (u / 2).toNat
    rw [Int.toNat_of_nonneg (by omega)] at this
    exact this (by convert h using 1; omega)
  -- all odd elements
  obtain ⟨u₀, hu₀⟩ := hne
  have hodd0 : u₀ % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one u₀ with h | h
    · exact absurd hu₀ (even_not _ h)
    · exact h
  have down_all : ∀ i : ℕ, 1 ≤ u₀ - 2 * i → u₀ - 2 * i ∈ G H t := by
    intro i
    induction i with
    | zero => intro _; simpa using hu₀
    | succ i ih =>
      intro h
      have := gdown _ (ih (by push_cast at h; omega)) (by push_cast at h; omega)
      push_cast; convert this using 1; ring
  have one_G : (1 : ℤ) ∈ G H t := by
    have := down_all ((u₀ - 1) / 2).toNat (by rw [Int.toNat_of_nonneg (by have := (mem_G.1 hu₀).1; omega)]; omega)
    rw [Int.toNat_of_nonneg (by have := (mem_G.1 hu₀).1; omega)] at this
    convert this using 1; omega
  have up_all : ∀ i : ℕ, 1 + 2 * (i : ℤ) ≤ t → 1 + 2 * (i : ℤ) ∈ G H t := by
    intro i
    induction i with
    | zero => intro _; simpa using one_G
    | succ i ih =>
      intro h
      have := gup _ (ih (by push_cast at h; omega)) (by push_cast at h; omega)
      push_cast; convert this using 1; ring
  have Hchar : ∀ u, 1 ≤ u → u ≤ t → (u ∈ H ↔ u % 2 = 0) := by
    intro u h1 h2
    constructor
    · intro hH
      by_contra hc
      have hu1 : u % 2 = 1 := by omega
      have := up_all ((u - 1) / 2).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
      rw [Int.toNat_of_nonneg (by omega)] at this
      exact (mem_G.1 (by convert this using 1; omega)).2.2 hH
    · intro he
      by_contra hc
      exact even_not u he (mem_G.2 ⟨h1, h2, hc⟩)
  have teven : t % 2 = 0 := (Hchar t (by omega) le_rfl).1 c.ht
  have h2H : (2 : ℤ) ∈ H := (Hchar 2 (by omega) (by omega)).2 (by norm_num)
  -- no blanks: `2g ≥ t`
  have hg : t ≤ 2 * ((G H t).card : ℤ) := by
    have : (t / 2).toNat ≤ (G H t).card := by
      have := card_le_card_of_injOn (s := range (t / 2).toNat) (t := G H t)
        (fun i => 1 + 2 * (i : ℤ)) (fun i hi => by
          simp only [coe_range, Set.mem_Iio] at hi
          have : (i : ℤ) < t / 2 := by
            have := Int.toNat_of_nonneg (show 0 ≤ t / 2 by omega); omega
          exact up_all i (by omega))
        (fun a _ b _ h => by simpa using h)
      simpa using this
    have := Int.toNat_of_nonneg (show 0 ≤ t / 2 by omega)
    omega
  have hnb : blanks k blue red = ∅ := by
    rw [← card_eq_zero]; have : ((blanks k blue red).card : ℤ) ≤ 0 := by omega
    omega
  have colj : ∀ j, 0 < j → j < k → j ∈ blue ∨ j ∈ red := fun j h1 h2 =>
    col_or_blank c h1 h2 (by rw [hnb]; simp)
  -- even positions blue, `k` odd
  have evb : ∀ n : ℕ, 2 * (n : ℤ) ≤ k → 2 * (n : ℤ) ∈ blue := by
    intro n
    induction n with
    | zero => intro _; simpa using c.b0
    | succ n ih =>
      intro h
      have hb := ih (by push_cast at h; omega)
      push_cast at h ⊢
      have hne : 2 * (n : ℤ) + 2 ≠ k := fun he =>
        c.rule _ hb _ (he ▸ c.rk) (by omega) (by rw [show 2 * (n : ℤ) + 2 - 2 * n = 2 by ring]; exact h2H)
      rcases colj (2 * n + 2) (by omega) (by omega) with h' | h'
      · convert h' using 1; ring
      · exact absurd h' (fun hr => c.rule _ hb _ hr (by omega)
          (by rw [show 2 * (n : ℤ) + 2 - 2 * n = 2 by ring]; exact h2H))
  have kodd : k % 2 = 1 := by
    by_contra hc
    have := evb (k / 2).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
    rw [Int.toNat_of_nonneg (by omega)] at this
    exact c.disj _ (by convert this using 1; omega) c.rk
  have odr : ∀ i : ℕ, 0 ≤ k - 2 * (i : ℤ) → k - 2 * (i : ℤ) ∈ red := by
    intro i
    induction i with
    | zero => intro _; simpa using c.rk
    | succ i ih =>
      intro h
      push_cast at h ⊢
      have hr := ih (by omega)
      rcases colj (k - 2 * i - 2) (by omega) (by omega) with h' | h'
      · exfalso
        exact c.rule _ h' _ hr (by omega) (by rw [show k - 2 * (i : ℤ) - (k - 2 * i - 2) = 2 by ring]; exact h2H)
      · convert h' using 1; ring
  refine ⟨Hchar, teven, kodd, fun j hj0 hjk => ?_⟩
  rcases Int.emod_two_eq_zero_or_one j with he | ho
  · have hb := evb (j / 2).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
    rw [Int.toNat_of_nonneg (by omega)] at hb
    have hb' : j ∈ blue := by convert hb using 1; omega
    exact ⟨⟨fun _ => he, fun _ => hb'⟩, ⟨fun h => absurd h (c.disj _ hb'), fun h => by omega⟩⟩
  · have hr := odr ((k - j) / 2).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
    rw [Int.toNat_of_nonneg (by omega)] at hr
    have hr' : j ∈ red := by convert hr using 1; omega
    exact ⟨⟨fun h => absurd hr' (c.disj _ h), fun h => by omega⟩, ⟨fun _ => ho, fun _ => hr'⟩⟩

end BridgePlan.HalfB.Tight
