import P.Bridge.HalfA.Interface

-- ===== ConstPieces =====

/-!
# Shapes of limit profiles (LIMITFORMS l.53, "If an empty interval were followed by a full interval")

`const_of_pieces`: a `1`-Lipschitz function constant on every closed subinterval of `[a, b]` avoiding a
finite set `B` is constant on `[a, b]`.
-/

open Finset

namespace BridgePlan.HalfA

theorem const_of_pieces (f : ℝ → ℝ) (B : Finset ℝ)
    (hlip : ∀ s u, s ≤ u → |f u - f s| ≤ u - s) :
    ∀ (n : ℕ) (a b : ℝ), a ≤ b → (B.filter (fun β => β ∈ Set.Icc a b)).card ≤ n →
      (∀ s u, a ≤ s → s ≤ u → u ≤ b → (∀ β ∈ B, β ∉ Set.Icc s u) → f u = f s) → f b = f a := by
  intro n
  induction n with
  | zero =>
    intro a b hab hc h
    have : B.filter (fun β => β ∈ Set.Icc a b) = ∅ := card_eq_zero.1 (Nat.le_zero.1 hc)
    exact h a b le_rfl hab le_rfl (fun β hβ hβI => by
      have : β ∈ B.filter (fun β => β ∈ Set.Icc a b) := mem_filter.2 ⟨hβ, hβI⟩
      rw [‹B.filter _ = ∅›] at this; simp at this)
  | succ n ih =>
    intro a b hab hc h
    by_cases hne : (B.filter (fun β => β ∈ Set.Icc a b)).Nonempty
    · set β := (B.filter (fun β => β ∈ Set.Icc a b)).min' hne
      have hβ := mem_filter.1 (min'_mem _ hne)
      have hβmin : ∀ γ ∈ B, γ ∈ Set.Icc a b → β ≤ γ := fun γ hγ hγI => min'_le _ _ (mem_filter.2 ⟨hγ, hγI⟩)
      obtain ⟨hβa, hβb⟩ := hβ.2
      -- left part: `f β = f a`
      have hleft : f β = f a := by
        refine eq_of_abs_sub_le_all fun ε hε => ?_
        by_cases hβa' : β = a
        · rw [hβa', sub_self, abs_zero]; exact hε.le
        have : a < β := lt_of_le_of_ne hβa (Ne.symm hβa')
        set s := max a (β - ε)
        have hs1 : a ≤ s := le_max_left _ _
        have hs2 : s < β := max_lt this (by linarith)
        have hfs : f s = f a := h a s le_rfl hs1 (by linarith) fun γ hγ hγI => by
          have := hβmin γ hγ ⟨hγI.1, by linarith [hγI.2]⟩
          linarith [hγI.2]
        have := hlip s β hs2.le
        rw [hfs] at this
        have hs3 : β - ε ≤ s := le_max_right _ _
        linarith
      -- right part: `f b = f β`
      have hright : f b = f β := by
        refine eq_of_abs_sub_le_all fun ε hε => ?_
        by_cases hβb' : β = b
        · rw [hβb', sub_self, abs_zero]; exact hε.le
        have hlt : β < b := lt_of_le_of_ne hβb hβb'
        set t := min b (β + ε)
        have ht1 : β < t := lt_min hlt (by linarith)
        have ht2 : t ≤ b := min_le_left _ _
        have hct : (B.filter (fun γ => γ ∈ Set.Icc t b)).card ≤ n := by
          have hsub : B.filter (fun γ => γ ∈ Set.Icc t b) ⊆ (B.filter (fun γ => γ ∈ Set.Icc a b)).erase β := by
            intro γ hγ
            rw [mem_filter] at hγ
            refine mem_erase.2 ⟨fun h' => by rw [h'] at hγ; linarith [hγ.2.1], mem_filter.2 ⟨hγ.1, ?_⟩⟩
            exact ⟨by linarith [hγ.2.1], hγ.2.2⟩
          have := card_le_card hsub
          rw [card_erase_of_mem (min'_mem _ hne)] at this
          omega
        have hft : f b = f t := ih t b ht2 hct fun s u hs hsu hu hB => h s u (by linarith) hsu hu hB
        have := hlip β t ht1.le
        have ht3 : t ≤ β + ε := min_le_right _ _
        rw [hft]
        linarith
      rw [hright, hleft]
    · rw [not_nonempty_iff_eq_empty] at hne
      exact h a b le_rfl hab le_rfl (fun β hβ hβI => by
        have : β ∈ B.filter (fun β => β ∈ Set.Icc a b) := mem_filter.2 ⟨hβ, hβI⟩
        rw [hne] at this; simp at this)

end BridgePlan.HalfA

-- ===== ShapeDichotomy =====

/-!
`shape_dichotomy`: a monotone `1`-Lipschitz profile `G` on `[0, 1/2]`, empty or full on every closed
interval avoiding a finite `B`, with `G 0 = 0` and `G (1/2) = 1/4`, is `max 0 (x − 1/4)`, or has a full
piece `[a, b]` followed by an empty piece `[c, d]` with `0 < a < b ≤ c < d < 1/2`.
-/

namespace BridgePlan.HalfA

open Finset

theorem shape_dichotomy (G : ℝ → ℝ) (B : Finset ℝ) (hmono : ∀ s u, s ≤ u → G s ≤ G u)
    (hlip : ∀ s u, s ≤ u → G u - G s ≤ u - s) (h0 : G 0 = 0) (hhalf : G (1 / 2) = 1 / 4)
    (hpiece : ∀ s u, 0 ≤ s → s ≤ u → u ≤ 1 / 2 → (∀ β ∈ B, β ∉ Set.Icc s u) → G u = G s ∨ G u - G s = u - s) :
    (∀ x, 0 ≤ x → x ≤ 1 / 2 → G x = max 0 (x - 1 / 4)) ∨
      ∃ a b c d : ℝ, 0 < a ∧ a < b ∧ b ≤ c ∧ c < d ∧ d < 1 / 2 ∧ G b - G a = b - a ∧ G d = G c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hnot, hnopat⟩ := hcon
  set Z := {x : ℝ | 0 ≤ x ∧ x ≤ 1 / 2 ∧ G x = 0}
  have hZne : Z.Nonempty := ⟨0, le_rfl, by norm_num, h0⟩
  have hZbdd : BddAbove Z := ⟨1 / 2, fun x hx => hx.2.1⟩
  set t := sSup Z
  have ht0 : 0 ≤ t := le_csSup hZbdd ⟨le_rfl, by norm_num, h0⟩
  have ht1 : t ≤ 1 / 2 := csSup_le hZne fun x hx => hx.2.1
  have hGt : G t = 0 := by
    have hge : 0 ≤ G t := by have := hmono 0 t ht0; linarith
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) hge
    obtain ⟨z, hz, hzt⟩ := exists_lt_of_lt_csSup hZne (show t - ε < t by linarith)
    have hzt' : z ≤ t := le_csSup hZbdd hz
    have := hlip z t hzt'
    rw [hz.2.2] at this; linarith
  have hpos : ∀ x, t < x → x ≤ 1 / 2 → 0 < G x := by
    intro x hx hx2
    have hge : 0 ≤ G x := by have := hmono 0 x (by linarith); linarith
    rcases lt_or_eq_of_le hge with h | h
    · exact h
    · exact absurd (le_csSup hZbdd ⟨by linarith, hx2, h.symm⟩) (not_le.2 hx)
  have ht12 : t < 1 / 2 := by
    rcases lt_or_eq_of_le ht1 with h | h
    · exact h
    · rw [h] at hGt; rw [hGt] at hhalf; norm_num at hhalf
  -- the next breakpoint after `t`
  set β₁ := (insert (1 / 2 : ℝ) (B.filter (fun β => t < β))).min' (insert_nonempty _ _)
  have hβ₁mem : β₁ ∈ insert (1 / 2 : ℝ) (B.filter (fun β => t < β)) := min'_mem _ _
  have hβ₁le : ∀ β ∈ B, t < β → β₁ ≤ β := fun β hβ htβ =>
    min'_le _ _ (mem_insert_of_mem (mem_filter.2 ⟨hβ, htβ⟩))
  have hβ₁h : β₁ ≤ 1 / 2 := min'_le _ _ (mem_insert_self _ _)
  have htβ₁ : t < β₁ := by
    rcases mem_insert.1 hβ₁mem with h | h
    · rw [h]; exact ht12
    · exact (mem_filter.1 h).2
  -- pieces inside `(t, β₁)` are full
  have hfree : ∀ s u, t < s → u < β₁ → ∀ β ∈ B, β ∉ Set.Icc s u := by
    intro s u hs hu β hβ hβI
    have := hβ₁le β hβ (by linarith [hβI.1]); linarith [hβI.2]
  have hfull1 : ∀ s u, t < s → s ≤ u → u < β₁ → G u - G s = u - s := by
    intro s u hs hsu hu
    rcases hpiece s u (by linarith) hsu (by linarith) (hfree s u hs hu) with h | h
    · -- then `G` is constant on `(t, u]`, so `G u = G t = 0`, contradiction
      rcases eq_or_lt_of_le hsu with hsu' | hsu'
      · rw [hsu']; ring
      exfalso
      have hconst : ∀ x, t < x → x ≤ s → G x = G u := by
        intro x hx hxs
        rcases hpiece x u (by linarith) (by linarith) (by linarith) (hfree x u hx hu) with h' | h'
        · exact h'.symm
        · have := hlip x s hxs; have := hmono s u hsu
          have : G u - G s ≥ u - s := by linarith
          linarith
      have : G u ≤ 0 := by
        refine le_of_forall_pos_lt_add fun ε hε => ?_
        set x := min s (t + ε / 2)
        have hx1 : t < x := lt_min hs (by linarith)
        have hx2 : x ≤ s := min_le_left _ _
        have := hlip t x hx1.le
        rw [← hconst x hx1 hx2]
        have : x ≤ t + ε / 2 := min_le_right _ _
        linarith
      linarith [hpos u (by linarith) (by linarith)]
    · exact h
  set a := t + (β₁ - t) / 3
  set b := t + 2 * (β₁ - t) / 3
  have ha0 : 0 < a := by simp only [a]; linarith
  have hab : a < b := by simp only [a, b]; linarith
  have hb1 : b < β₁ := by simp only [b]; linarith
  have hGab : G b - G a = b - a := hfull1 a b (by simp only [a]; linarith) hab.le hb1
  -- every breakpoint-free piece in `[t', 1/2]` (`t < t'`) is full
  have hfull2 : ∀ s u, t < s → s ≤ u → u ≤ 1 / 2 → (∀ β ∈ B, β ∉ Set.Icc s u) → G u - G s = u - s := by
    intro s u hs hsu hu hB
    rcases hpiece s u (by linarith) hsu hu hB with h | h
    · rcases eq_or_lt_of_le hsu with hsu' | hsu'
      · rw [hsu']; ring
      exfalso
      by_cases hub : u ≤ b
      · have := hfull1 s u hs hsu (by linarith); linarith
      · push Not at hub
        set c := max s b
        set d := (c + u) / 2
        have hc1 : b ≤ c := le_max_right _ _
        have hcu : c < u := max_lt hsu' hub
        have hd : d < 1 / 2 := by simp only [d]; linarith
        have hGd : G d = G c := by
          have h1 := hmono s c (le_max_left _ _); have h2 := hmono c d (by simp only [d]; linarith)
          have h3 := hmono d u (by simp only [d]; linarith)
          linarith
        exact hnopat a b c d ha0 hab hc1 (by simp only [d]; linarith) hd hGab hGd
    · exact h
  -- `H x = x − G x` is constant `= t` on `[t, 1/2]`
  have hH : ∀ x, t ≤ x → x ≤ 1 / 2 → x - G x = t := by
    intro x hx hx2
    refine eq_of_abs_sub_le_all fun ε hε => ?_
    rcases eq_or_lt_of_le hx with hxt | hxt
    · rw [← hxt, hGt]; simp; exact hε.le
    set t' := min x (t + ε / 2)
    have ht'1 : t < t' := lt_min hxt (by linarith)
    have ht'2 : t' ≤ x := min_le_left _ _
    have hconst := const_of_pieces (fun y => y - G y) B
      (fun s u hsu => by
        have := hmono s u hsu; have := hlip s u hsu
        rw [abs_le]; constructor <;> linarith)
      _ t' x ht'2 le_rfl (fun s u hs hsu hu hB => by
        have := hfull2 s u (by linarith) hsu (by linarith) hB
        show u - G u = s - G s
        linarith)
    change x - G x = t' - G t' at hconst
    have := hlip t t' ht'1.le
    have := hmono t t' ht'1.le
    have : t' ≤ t + ε / 2 := min_le_right _ _
    rw [hconst, hGt] at *
    rw [abs_le]; constructor <;> linarith
  have htq : t = 1 / 4 := by have := hH (1 / 2) ht1 le_rfl; rw [hhalf] at this; linarith
  obtain ⟨x, hx0, hx2, hne⟩ := hnot
  apply hne
  rcases le_total x t with hxt | hxt
  · have h1 := hmono x t hxt; have h2 := hmono 0 x hx0
    rw [hGt] at h1; rw [h0] at h2
    rw [max_eq_left (by linarith)]; linarith
  · have := hH x hxt hx2
    rw [max_eq_right (by linarith)]; linarith

end BridgePlan.HalfA
