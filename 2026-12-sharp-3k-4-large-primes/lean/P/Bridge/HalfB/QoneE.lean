import P.Bridge.HalfB.QoneD

/-!
# Block `HalfB`: Lemma w8b-qone, Step 3 (iii)

w8b-s4.tex, proof of Lemma w8b-qone, Step 3 (iii): if `T^Δ` (all origins deleted) is not admissible,
some correction of `T^Δ` is `1` where that of `T` is `0`; the two sets concerned are translates in
`T^Δ` (`IsTranslate`) but not in `T`. Translates of `T''`-sets are equal (`Cover.tr_eq`), so
`Y'' = Z''`, and `j_Y ≠ j_Z` (else `Y = Z` by injectivity, and then `T` has the correction `1`).
* `shape_c2`: the shape of the sets of `T''`.
* `tr_c2`: translates in `T^Δ` give equal sets of `T''`.
* `step3iii`: two sets `Y ≠ Z` with `Y'' = Z''`, `lp_Y = 2`, `lp_Z = 3`.
-/

open Finset LowDensity

namespace BridgePlan.HalfB.Qone

variable {p : ℕ} [Fact p.Prime]

section

variable {A B C : Finset (ZMod p)} {c : HalfAI.LiftCfg p} {N : ℤ}

theorem shape_c2 (hQ : QCut c.toConfig N) (hlp : ∀ i, lp c.toConfig i ≤ 3) (i : Fin 3) :
    Cover.Shape p ((c2 c N hQ).S i) := by
  intro s hs
  have ha := c2_mem hQ hs
  have hge := chg_ge hQ ha
  have hb := hQ.big; have hN := hQ.N64; have hNp := hQ.Np
  have hl := hQ.L_lo i; have hu := hQ.L_hi i; have h3 := hlp i
  have l2 := (lp_spec hQ i).2.1
  rcases kind hQ ha with h | ⟨-, h1, h2, -⟩ | ⟨x, hx, e, h1, h2⟩ | ⟨x, hx, e, h1, h2⟩
  · left; omega
  · left; omega
  · left; omega
  · right; omega

/-- Translates in `T^Δ` give equal sets of `T''`. -/
theorem tr_c2 (hQ : QCut c.toConfig N) (hlp : ∀ i, lp c.toConfig i ≤ 3) {d : ZMod p} (hd : d ≠ 0)
    (t : Fin 3 → ZMod p) {U V : Fin 3}
    (htr : IsTranslate (ZS c.toConfig N d t allT U) (ZS c.toConfig N d t allT V)) :
    (c2 c N hQ).S U = (c2 c N hQ).S V := by
  obtain ⟨τ, hτ⟩ := htr
  set τ' : ZMod p := (lp c.toConfig V : ZMod p) - lp c.toConfig U + d⁻¹ * (tt d t V + τ - tt d t U)
  have hdd' : d⁻¹ * d = 1 := inv_mul_cancel₀ hd
  have key : ((c2 c N hQ).S U).image (fun z : ℤ => (z : ZMod p)) =
      ((c2 c N hQ).S V).image (fun y : ℤ => (y : ZMod p) + τ') := by
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have ha := c2_mem hQ hs
      have : d * ((s + lp c.toConfig U : ℤ) : ZMod p) + tt d t U ∈ ZS c.toConfig N d t allT U :=
        mem_image.2 ⟨_, ha, rfl⟩
      rw [hτ] at this
      obtain ⟨y, hy, hye⟩ := mem_image.1 this
      obtain ⟨a, ha', rfl⟩ := mem_image.1 hy
      refine ⟨a - lp c.toConfig V, mem_image.2 ⟨a, ha', rfl⟩, ?_⟩
      simp only [τ']
      push_cast at hye ⊢
      linear_combination d⁻¹ * hye + ((s : ZMod p) + lp c.toConfig U - a) * hdd'
    · rintro ⟨s, hs, rfl⟩
      have ha := c2_mem hQ hs
      have : d * ((s + lp c.toConfig V : ℤ) : ZMod p) + tt d t V + τ ∈ ZS c.toConfig N d t allT U := by
        rw [hτ]; exact mem_image.2 ⟨_, mem_image.2 ⟨_, ha, rfl⟩, rfl⟩
      obtain ⟨a, ha', hae⟩ := mem_image.1 this
      refine ⟨a - lp c.toConfig U, mem_image.2 ⟨a, ha', rfl⟩, ?_⟩
      simp only [τ']
      push_cast at hae ⊢
      linear_combination d⁻¹ * hae - ((a : ZMod p) - s - lp c.toConfig V) * hdd'
  have hb := hQ.big
  have hmid : (p : ℤ) / 8 - lp c.toConfig V ∈ (c2 c N hQ).S V :=
    mem_image.2 ⟨_, mid_chg hQ V true, rfl⟩
  have l2 := (lp_spec hQ V).2.1; have l3 := hlp V
  exact (Cover.tr_eq (by omega) (shape_c2 hQ hlp V) (shape_c2 hQ hlp U) ((c2 c N hQ).zero_mem V)
    ((c2 c N hQ).zero_mem U) hmid (by omega) (by omega) τ' key).symm

theorem delta_cases {r : ℤ} {X Y W : Finset (ZMod p)} (h : delta r X Y W = 1) :
    (0 ≤ r ∧ (IsTranslate X Y ∨ IsTranslate X W)) ∨
      (2 ≤ r ∧ IsTranslate Y W ∧ (Y.card : ℤ) = r + 4 ∧ (W.card : ℤ) = r + 4) := by
  unfold delta at h; split_ifs at h with hc
  · exact hc
  · norm_num at h

theorem delta_one {r : ℤ} {X Y W : Finset (ZMod p)}
    (h : (0 ≤ r ∧ (IsTranslate X Y ∨ IsTranslate X W)) ∨
      (2 ≤ r ∧ IsTranslate Y W ∧ (Y.card : ℤ) = r + 4 ∧ (W.card : ℤ) = r + 4)) :
    delta r X Y W = 1 := by
  unfold delta; rw [if_pos h]

theorem chg_of_c2 (hQ : QCut c.toConfig N) (i : Fin 3) :
    chg c.toConfig N i true = ((c2 c N hQ).S i).image (fun s => s + lp c.toConfig i) := by
  rw [c2_S, image_image]
  have : ((fun s => s + lp c.toConfig i) ∘ fun a => a - lp c.toConfig i) = id := by
    funext a; simp
  rw [this, image_id]

/-- Equal sets of `T''` with equal `lp` give equal sides of `T`. -/
theorem S_eq_of (hQ : QCut c.toConfig N) {U V : Fin 3} (h1 : (c2 c N hQ).S U = (c2 c N hQ).S V)
    (h2 : lp c.toConfig U = lp c.toConfig V) : c.S U = c.S V := by
  have : chg c.toConfig N U true = chg c.toConfig N V true := by
    rw [chg_of_c2 hQ U, chg_of_c2 hQ V, h1, h2]
  exact chg_inj hQ this

/-- The core of Step 3 (iii) for a labelling `(U, V, W)`. -/
theorem iii_core (hl : c.IsLiftOf (side A B C)) (hr : 2 ≤ trioR A B C) (hQ : QCut c.toConfig N)
    (hlp : ∀ i, lp c.toConfig i ≤ 3) {d : ZMod p} (hd : d ≠ 0) (t : Fin 3 → ZMod p)
    {U V W : Fin 3} (hUV : U ≠ V) (hVW : V ≠ W) (hUW : U ≠ W)
    (h1 : delta (trioR A B C) (ZS c.toConfig N d t allT U) (ZS c.toConfig N d t allT V)
      (ZS c.toConfig N d t allT W) = 1)
    (h0 : delta (trioR A B C) (side A B C U) (side A B C V) (side A B C W) = 0) :
    ∃ Y Z : Fin 3, Y ≠ Z ∧ (c2 c N hQ).S Y = (c2 c N hQ).S Z ∧ lp c.toConfig Y ≠ lp c.toConfig Z := by
  have hc : ∀ i, ((ZS c.toConfig N d t allT i).card : ℤ) = (side A B C i).card := by
    intro i; rw [card_ZS_all hQ hd t i, card_side c hl i]
  have hne : delta (trioR A B C) (side A B C U) (side A B C V) (side A B C W) ≠ 1 := by
    rw [h0]; norm_num
  rcases delta_cases h1 with ⟨hr0, htr | htr⟩ | ⟨hr2, htr, hV, hW⟩
  · refine ⟨U, V, hUV, tr_c2 hQ hlp hd t htr, fun he => hne (delta_one (Or.inl ⟨hr0, Or.inl ?_⟩))⟩
    exact translate_of_eq c hl (S_eq_of hQ (tr_c2 hQ hlp hd t htr) he)
  · refine ⟨U, W, hUW, tr_c2 hQ hlp hd t htr, fun he => hne (delta_one (Or.inl ⟨hr0, Or.inr ?_⟩))⟩
    exact translate_of_eq c hl (S_eq_of hQ (tr_c2 hQ hlp hd t htr) he)
  · refine ⟨V, W, hVW, tr_c2 hQ hlp hd t htr, fun he => hne (delta_one (Or.inr ⟨hr2, ?_, ?_, ?_⟩))⟩
    · exact translate_of_eq c hl (S_eq_of hQ (tr_c2 hQ hlp hd t htr) he)
    · rw [← hc V]; exact hV
    · rw [← hc W]; exact hW

/-- **Step 3 (iii)**: if `T^Δ` is not admissible, two sets `Y ≠ Z` have `Y'' = Z''`, `j_Y = 0`,
`j_Z = 1`. -/
theorem step3iii (h : Extremal A B C) (hr : 10 ≤ trioR A B C) (hl : c.IsLiftOf (side A B C))
    (hQ : QCut c.toConfig N) (hlp : ∀ i, lp c.toConfig i ≤ 3) {d : ZMod p} (hd : d ≠ 0)
    {t : Fin 3 → ZMod p} (ht : (1 : ZMod p) * d + t 0 + t 1 + t 2 = 0)
    (hna : ¬ Admissible (ZS c.toConfig N d t allT 0) (ZS c.toConfig N d t allT 1)
      (ZS c.toConfig N d t allT 2)) :
    ∃ Y Z : Fin 3, Y ≠ Z ∧ (c2 c N hQ).S Y = (c2 c N hQ).S Z ∧ lp c.toConfig Y = 2 ∧
      lp c.toConfig Z = 3 := by
  have hR := trioR_all hl hQ hd t
  have hc : ∀ i, ((ZS c.toConfig N d t allT i).card : ℤ) = (side A B C i).card := by
    intro i; rw [card_ZS_all hQ hd t i, card_side c hl i]
  have hne : ∀ i, (ZS c.toConfig N d t allT i).Nonempty := fun i =>
    ⟨_, mem_image.2 ⟨_, mid_chg hQ i (allT i), rfl⟩⟩
  have hav := avoids_ZS hd t ht allT (avoid_all hQ)
  have adm := adm_side h.bad.1
  -- the failing side
  have key : ∃ U V W : Fin 3, U ≠ V ∧ V ≠ W ∧ U ≠ W ∧
      delta (trioR A B C) (ZS c.toConfig N d t allT U) (ZS c.toConfig N d t allT V)
        (ZS c.toConfig N d t allT W) = 1 ∧
      delta (trioR A B C) (side A B C U) (side A B C V) (side A B C W) = 0 := by
    have cases3 : ∀ U V W : Fin 3, U ≠ V → V ≠ W → U ≠ W →
        delta (trioR A B C) (side A B C U) (side A B C V) (side A B C W) =
          delta (trioR A B C) (side A B C U) (side A B C (j3 U)) (side A B C (k3 U)) →
        ((ZS c.toConfig N d t allT U).card : ℤ) < trioR A B C + 3 +
          delta (trioR A B C) (ZS c.toConfig N d t allT U) (ZS c.toConfig N d t allT V)
            (ZS c.toConfig N d t allT W) →
        delta (trioR A B C) (ZS c.toConfig N d t allT U) (ZS c.toConfig N d t allT V)
          (ZS c.toConfig N d t allT W) = 1 ∧
        delta (trioR A B C) (side A B C U) (side A B C V) (side A B C W) = 0 := by
      intro U V W _ _ _ he hlt
      have a := adm U
      rw [← he, ← hc U] at a
      have b1 := delta_bd (trioR A B C) (ZS c.toConfig N d t allT U) (ZS c.toConfig N d t allT V)
        (ZS c.toConfig N d t allT W)
      have b2 := delta_bd (trioR A B C) (side A B C U) (side A B C V) (side A B C W)
      constructor <;> omega
    by_contra hno
    push_neg at hno
    apply hna
    refine ⟨hne 0, hne 1, hne 2, hav, ?_, ?_, ?_⟩
    · by_contra hlt; push_neg at hlt; rw [hR] at hlt
      obtain ⟨a, b⟩ := cases3 0 1 2 (by decide) (by decide) (by decide) rfl hlt
      exact hno 0 1 2 (by decide) (by decide) (by decide) a b
    · by_contra hlt; push_neg at hlt; rw [hR] at hlt
      obtain ⟨a, b⟩ := cases3 1 0 2 (by decide) (by decide) (by decide)
        (by simp only [j3, k3]; rw [delta_swap]; rfl) hlt
      exact hno 1 0 2 (by decide) (by decide) (by decide) a b
    · by_contra hlt; push_neg at hlt; rw [hR] at hlt
      obtain ⟨a, b⟩ := cases3 2 0 1 (by decide) (by decide) (by decide) rfl hlt
      exact hno 2 0 1 (by decide) (by decide) (by decide) a b
  obtain ⟨U, V, W, h1, h2, h3, hd1, hd0⟩ := key
  obtain ⟨Y, Z, hYZ, hS, hlpne⟩ := iii_core hl (by omega) hQ hlp hd t h1 h2 h3 hd1 hd0
  have a1 := (lp_spec hQ Y).2.1; have a2 := (lp_spec hQ Z).2.1
  have b1 := hlp Y; have b2 := hlp Z
  rcases (show lp c.toConfig Y = 2 ∧ lp c.toConfig Z = 3 ∨ lp c.toConfig Y = 3 ∧ lp c.toConfig Z = 2
    by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨Y, Z, hYZ, hS, e1, e2⟩
  · exact ⟨Z, Y, hYZ.symm, hS.symm, e2, e1⟩

end

end BridgePlan.HalfB.Qone
