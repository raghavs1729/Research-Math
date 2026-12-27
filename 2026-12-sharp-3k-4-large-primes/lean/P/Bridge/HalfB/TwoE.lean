import P.Bridge.HalfB.TwoD

/-!
# Block `HalfB`: Lemma w8b-twosides, case `q > 0`, (ii) `Σσ = 1`

w8b-s4.tex, Lemma w8b-twosides (ii). With `σ_X = σ_Y = 0`, `σ_Z = 1`: `q` is even, `s_X = s_Y = q/2`,
the counts are equal, `u_X = u_Y = 0`, `D_X = D_Y = 2h − 2 ≥ 2`; `X, Y` agree on `[0, q]` with a set `S'`
containing exactly one of each pair `{a, q − a}` (`a ≠ q/2`), and `Z ∩ [0, q] = S' ∪ {q/2}` contains
`1, 2`; `q = 2` contradicts `0 ∈ S'`, and for `q ≥ 4` `Z` is closed under `t ↦ t + 1`: `q ∈ Z`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.Config

variable {p : ℕ} {K : Config p}

theorem sum_three_ne {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) (f : Fin 3 → ℤ) :
    f 0 + f 1 + f 2 = f X + f Y + f Z := (sum3 f hXY hYZ hXZ).symm

/-- **Lemma w8b-twosides (ii)**. -/
theorem case_ii {n : ℤ} (hc : K.CutHyp n) (hq1 : 1 ≤ K.q) {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z)
    (hXZ : X ≠ Z) (hsX : K.sg X = 0) (hsY : K.sg Y = 0) (hsZ : K.sg Z = 1)
    (hbet : ∀ V, 0 ≤ K.bet n V) (hlam : ∀ V, 0 ≤ K.lam n V) (hF3 : ∃ V, 3 ≤ (K.FF n V).card) :
    False := by
  classical
  have hq : 0 ≤ K.q := by omega
  have hn := hc.n_nn
  have th0 := fun V => th_nonneg (K := K) hn V
  have pp0 := fun V => Pp_nonneg (K := K) n V
  have u0 := fun V => K.uu'_nonneg V
  have h1 := fun V => one_le_h (K := K) hn V
  -- the sizes `s`
  have others3 : ∀ V W U : Fin 3, V ≠ W → W ≠ U → V ≠ U → K.sg V = K.q + 1 - K.s W - K.s U := by
    intro V W U h1 h2 h3
    rcases others h1 h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · unfold sg; ring
  have eX := others3 X Y Z hXY hYZ hXZ
  have eY := others3 Y X Z (Ne.symm hXY) hXZ hYZ
  have eZ := others3 Z X Y (Ne.symm hXZ) hXY (Ne.symm hYZ)
  have hsXY : K.s X = K.s Y := by linarith
  have h2s : 2 * K.s X = K.q := by linarith
  have hsZ' : K.s Z = K.s X + 1 := by linarith
  -- `P⁺ = 0` and the small budget
  have hoC := K.oC hc hc.D_nn
  have hsum3 := fun f => sum_three_ne hXY hYZ hXZ f
  have hPp : ∀ V, K.Pp n V = 0 := by
    have := hbet 0; have := hbet 1; have := hbet 2; have := hlam 0; have := hlam 1; have := hlam 2
    have := th0 0; have := th0 1; have := th0 2; have := pp0 0; have := pp0 1; have := pp0 2
    have := u0 0; have := u0 1; have := u0 2
    have hs := hsum3 K.sg
    rw [hsX, hsY, hsZ] at hs
    intro V; fin_cases V <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> omega
  have hsmall : K.bet n X + K.th n X + K.lam n X + K.uu' X + (K.bet n Y + K.th n Y + K.lam n Y + K.uu' Y) +
      (K.bet n Z + K.th n Z + K.lam n Z + K.uu' Z) ≤ 1 := by
    have hs := hsum3 K.sg; rw [hsX, hsY, hsZ] at hs
    have := hsum3 (fun V => K.bet n V + K.th n V + K.lam n V + 2 * K.sg V + 3 * K.Pp n V + K.uu' V)
    simp only [hPp] at this hoC
    linarith
  -- `D_X = 2h_X − 2 − β'_X`, `D_Y = 2h_Y − 2 − β'_Y`, `D_Z = 2h_Z − 1 − β'_Z`
  have hP : ∀ V, K.P n V = K.q + 1 - K.s V := fun V => by
    have := P_split hc V; rw [hPp V] at this; linarith
  have hPt : K.Ptot n = 3 * K.s X + 2 := by
    unfold Ptot
    have := hsum3 (fun V => K.q + 1 - K.s V)
    rw [hP 0, hP 1, hP 2, this, ← hsXY, hsZ']; linarith
  have hDX : K.D X = 2 * K.h n X - 2 - K.bet n X := by have := oA hc.window X; rw [hP, hPt] at this; linarith
  have hDY : K.D Y = 2 * K.h n Y - 2 - K.bet n Y := by
    have := oA hc.window Y; rw [hP, hPt, ← hsXY] at this; linarith
  have hDZ : K.D Z = 2 * K.h n Z - 1 - K.bet n Z := by
    have := oA hc.window Z; rw [hP, hPt, hsZ'] at this; linarith
  -- fact C for the three sides
  have fC : ∀ V W U : Fin 3, V ≠ W → W ≠ U → V ≠ U →
      K.th n V + K.h n W + K.h n U - 1 ≤ K.D V + 1 - K.uu' V := by
    intro V W U h1 h2 h3
    have := factC hc V (hPp V)
    rcases others h1 h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold th at *; linarith
    · unfold th at *; linarith
  have cX := fC X Y Z hXY hYZ hXZ
  have cY := fC Y X Z (Ne.symm hXY) hXZ hYZ
  have cZ := fC Z X Y (Ne.symm hXZ) hXY (Ne.symm hYZ)
  have := hbet X; have := hbet Y; have := hbet Z; have := th0 X; have := th0 Y; have := th0 Z
  have := u0 X; have := u0 Y; have := u0 Z
  -- equal counts
  have hcnt : K.h n X = K.h n Z ∧ K.h n Y = K.h n Z := by
    rw [hDX] at cX; rw [hDY] at cY; rw [hDZ] at cZ
    constructor <;> omega
  -- `h ≥ 2`
  have hh2 : 2 ≤ K.h n Z := by
    by_contra hc2; push Not at hc2
    have hh1 : ∀ V, K.h n V = 1 := by
      intro V
      by_cases hVY : V = Y
      · rw [hVY]; linarith [hcnt.2, h1 Y]
      by_cases hVZ : V = Z
      · rw [hVZ]; linarith [h1 Z]
      rw [third_eq V X Y Z hXY hYZ hXZ hVY hVZ]; linarith [hcnt.1, h1 X]
    obtain ⟨V3, hV3⟩ := hF3
    unfold FF at hV3; rw [H_eq_zero hn (hh1 _), H_eq_zero hn (hh1 _)] at hV3; simp at hV3
  have hu : K.uu' X = 0 ∧ K.uu' Y = 0 := by
    rw [hDX] at cX; rw [hDY] at cY; constructor <;> omega
  have hDX2 : 2 ≤ K.D X := by rw [hDX]; omega
  -- set structure on `[0, q]`
  have iffY := fun j (h0 : 0 ≤ j) (h1 : j ≤ K.q) => K.iff_of_sg_zero hq hYZ (Ne.symm hXZ) (Ne.symm hXY) hsX h0 h1
  have iffX := fun j (h0 : 0 ≤ j) (h1 : j ≤ K.q) => K.iff_of_sg_zero hq hXZ (Ne.symm hYZ) hXY hsY h0 h1
  have eqXY : ∀ j, 0 ≤ j → j ≤ K.q → (j ∈ K.S X ↔ j ∈ K.S Y) := fun j h0 h1 => by
    rw [iffX j h0 h1, iffY j h0 h1]
  have hT : ∀ j, 0 ≤ j → j ≤ K.q → (j ∈ K.S Z ↔ K.q - j ∉ K.S Y) := by
    intro j h0 h1
    have := iffY (K.q - j) (by omega) (by omega)
    rw [show K.q - (K.q - j) = j by ring] at this
    tauto
  have hqe : 2 ≤ K.q := by omega
  -- `q − 1, q − 2 ∉ X`
  have hmissX : ∀ j, 1 ≤ j → j ≤ 2 → K.q - j ∉ K.S X := by
    intro j h1j h2j hS
    have := hu.1; unfold uu' at this
    have : 0 < ((K.S X).filter (fun x => max 0 (K.q - K.D X) ≤ x ∧ x ≤ K.q)).card :=
      card_pos.2 ⟨_, mem_filter.2 ⟨hS, max_le (by omega) (by omega), by omega⟩⟩
    omega
  have hZ1 : (1 : ℤ) ∈ K.S Z := by
    rw [hT 1 (by norm_num) (by omega)]; intro h; exact hmissX 1 le_rfl (by norm_num) ((eqXY _ (by omega) (by omega)).2 h)
  -- no pair `{a, q − a}` in `S'`
  have nopair : ∀ a, a ∈ K.S X → K.q - a ∈ K.S X → False := by
    intro a ha hqa
    have hqa' := K.sub X hqa; simp only [mem_Icc] at hqa'
    have ha' := K.sub X ha; simp only [mem_Icc] at ha'
    have hY : K.q - a ∈ K.S Y := (eqXY _ (by omega) (by omega)).1 hqa
    exact K.avoid_perm hXY (Ne.symm hYZ |>.symm) hXZ ha hY (K.zero_mem Z) ⟨0, by ring⟩
  -- exactly one of each pair
  set Sp := (K.S X).filter (fun v => v ≤ K.q) with hSp
  have hSpc : (Sp.card : ℤ) = K.s X := rfl
  have hone : ∀ a, 0 ≤ a → a ≤ K.q → 2 * a ≠ K.q → (a ∈ K.S X ∨ K.q - a ∈ K.S X) := by
    have hdisj : Disjoint Sp (Sp.image (fun v => K.q - v)) := by
      rw [disjoint_left]; intro a ha ha'
      obtain ⟨b, hb, e⟩ := mem_image.1 ha'
      obtain ⟨haS, -⟩ := mem_filter.1 ha
      obtain ⟨hbS, -⟩ := mem_filter.1 hb
      exact nopair b hbS (by rw [e]; exact haS)
    have hsub : Sp ∪ Sp.image (fun v => K.q - v) ⊆ (Icc 0 K.q).erase (K.s X) := by
      intro a ha
      rcases mem_union.1 ha with ha | ha
      · obtain ⟨haS, haq⟩ := mem_filter.1 ha
        have := (mem_Icc.1 (K.sub X haS)).1
        refine mem_erase.2 ⟨fun e => ?_, mem_Icc.2 ⟨this, haq⟩⟩
        exact nopair a haS (by rw [show K.q - a = a by rw [e]; omega]; exact haS)
      · obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
        obtain ⟨hbS, hbq⟩ := mem_filter.1 hb
        have := (mem_Icc.1 (K.sub X hbS)).1
        refine mem_erase.2 ⟨fun e => ?_, mem_Icc.2 ⟨by omega, by omega⟩⟩
        exact nopair b hbS (by rw [show K.q - b = b by omega] at *; exact hbS)
    have hcard : (Sp ∪ Sp.image (fun v => K.q - v)).card = ((Icc 0 K.q).erase (K.s X)).card := by
      apply le_antisymm (card_le_card hsub)
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ sub_right_injective,
        card_erase_of_mem (mem_Icc.2 ⟨by omega, by omega⟩), Int.card_Icc]
      have : ((K.q + 1 - 0).toNat : ℤ) = K.q + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
      omega
    have heq := eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro a h0 hq' h2
    have : a ∈ (Icc 0 K.q).erase (K.s X) := mem_erase.2 ⟨by omega, mem_Icc.2 ⟨h0, hq'⟩⟩
    rw [← heq] at this
    rcases mem_union.1 this with h | h
    · exact Or.inl (mem_filter.1 h).1
    · obtain ⟨b, hb, e⟩ := mem_image.1 h
      right; rw [← e, show K.q - (K.q - b) = b by ring]; exact (mem_filter.1 hb).1
  -- `q = 2` is impossible
  rcases (show K.q = 2 ∨ 4 ≤ K.q by omega) with hq2 | hq4
  · exact hmissX 2 (by norm_num) le_rfl (by rw [hq2, sub_self]; exact K.zero_mem X)
  -- `q ≥ 4`: `1 ∈ S'`, then `Z` is closed under `+1`
  have h1X : (1 : ℤ) ∈ K.S X := by
    rcases hone 1 (by norm_num) (by omega) (by omega) with h | h
    · exact h
    · exact absurd h (hmissX 1 le_rfl (by norm_num))
  have hstep : ∀ t, 0 ≤ t → t + 1 ≤ K.q → t ∈ K.S Z → t + 1 ∈ K.S Z := by
    intro t ht0 ht1 htZ
    rw [hT (t + 1) (by omega) ht1]
    intro hY
    exact K.avoid_perm hXY hYZ hXZ h1X (show K.q - (t + 1) ∈ K.S Y from hY) htZ ⟨0, by ring⟩
  have hall : ∀ j : ℕ, (j : ℤ) ≤ K.q → (j : ℤ) ∈ K.S Z := by
    intro j
    induction j with
    | zero => intro _; simpa using K.zero_mem Z
    | succ j ih =>
      intro hj
      have := hstep j (by positivity) (by push_cast at hj; omega) (ih (by push_cast at hj; omega))
      push_cast; exact this
  have hqZ : K.q ∈ K.S Z := by
    have := hall K.q.toNat (by rw [Int.toNat_of_nonneg hq]); rwa [Int.toNat_of_nonneg hq] at this
  exact K.avoid_perm hXY hYZ hXZ (K.zero_mem X) (K.zero_mem Y) hqZ ⟨0, by ring⟩

end BridgePlan.HalfB.Config
