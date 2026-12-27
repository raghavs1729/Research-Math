import P.Bridge.Finite.Wr1

/-!
# WRAP core: a periodic sum is impossible (w4.tex l.910–929)

With `K` the least period of `D = P + Q` (`h = m/K ≥ 2` residues per class), images `U, V, W`
modulo `K`: Kneser gives `|W| = u + v − 1` and `i + j ≤ h − 1` (`i, j` the missing points); `u ≥ 2`
(else a singleton height or a proper subgroup against generation), `v ≥ 3` (quotient lemma (0)).
The `v − 1` classes of `W` outside `U` avoid `P`, and each receives at least `2h − i − j − 1` sums,
so `β ≥ 2(h − 1 − i − j)`; with `|D| + β ≤ b + E` this forces `i + j = h − 1`, `a = E + 2`, and all
representations of such classes use full-defect fibres: if `i > 0` the deficient class gives the
quotient lemma (1); if `i = 0` a nonzero non-deficient `Y ∈ V` stabilizes `W`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Two fibres add into their class. -/
theorem fibre_sum (A B : Finset ℤ) {n K X Y : ℤ} (hKd : K ∣ n) (hX : X ∈ resid A K)
    (hY : Y ∈ resid B K) :
    (((resid A n).filter (fun x => x % K = X)).card : ℤ) +
      ((resid B n).filter (fun y => y % K = Y)).card - 1 ≤
      (((A + B).filter (fun t => t % K = (X + Y) % K)).card : ℤ) := by
  have hmodK : ∀ t, t % n % K = t % K := fun t => Int.emod_emod_of_dvd t hKd
  obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
  obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
  have hne1 : (A.filter (fun x' => x' % K = x % K)).Nonempty := ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
  have hne2 : (B.filter (fun y' => y' % K = y % K)).Nonempty := ⟨y, mem_filter.2 ⟨hy, rfl⟩⟩
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hne1 hne2
  have hsub : A.filter (fun x' => x' % K = x % K) + B.filter (fun y' => y' % K = y % K) ⊆
      (A + B).filter (fun t => t % K = (x % K + y % K) % K) := by
    intro z hz
    obtain ⟨x', hx', y', hy', rfl⟩ := mem_add.1 hz
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx'
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy'
    exact mem_filter.2 ⟨add_mem_add hx1 hy1, by rw [Int.add_emod, hx2, hy2]⟩
  have hPA : (resid A n).filter (fun z => z % K = x % K) ⊆
      (A.filter (fun x' => x' % K = x % K)).image (· % n) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    obtain ⟨a', ha', rfl⟩ := mem_resid.1 hz1
    exact mem_image.2 ⟨a', mem_filter.2 ⟨ha', by rwa [hmodK] at hz2⟩, rfl⟩
  have hQB : (resid B n).filter (fun z => z % K = y % K) ⊆
      (B.filter (fun y' => y' % K = y % K)).image (· % n) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    obtain ⟨b', hb', rfl⟩ := mem_resid.1 hz1
    exact mem_image.2 ⟨b', mem_filter.2 ⟨hb', by rwa [hmodK] at hz2⟩, rfl⟩
  have e1 := (card_le_card hPA).trans card_image_le
  have e2 := (card_le_card hQB).trans card_image_le
  have e3 := card_le_card hsub
  omega

namespace WD

variable {m l a b E : ℤ} {A B : Finset ℤ} (h : WD m l a b E A B)
include h

set_option maxHeartbeats 1600000 in
/-- **A periodic sum is impossible.** -/
theorem per_false (hK : KneserRes) (hQL : QuotLemmaHyp) (hap : ¬ Aper m (resid (A + B) m)) :
    False := by
  have hm := h.mpos
  have hDb : ∀ z ∈ resid (A + B) m, 0 ≤ z ∧ z < m := fun z hz => resid_bd hm hz
  unfold Aper at hap
  push Not at hap
  obtain ⟨K, hK0, hKm, hKd, hcl, hmin⟩ := min_period hm hDb hap
  obtain ⟨hpre, hcard, haper⟩ := period_quot hm hDb hK0 hKd hcl hmin
  rw [show resid (resid (A + B) m) K = resid (A + B) K from resid_resid _ hKd] at hpre hcard haper
  have hDlt := h.D_lt
  have hK2 : 2 ≤ K := by
    by_contra hc
    have hK1 : K = 1 := by omega
    have h0 : (0 : ℤ) ∈ resid (A + B) K :=
      mem_resid.2 ⟨0 + 0, add_mem_add h.h0A h.h0B, by rw [hK1]; simp⟩
    have hsub : Ico 0 m ⊆ resid (A + B) m := fun r hr => by
      obtain ⟨h0', h1'⟩ := mem_Ico.1 hr
      exact hpre r h0' h1' (by rw [hK1, Int.emod_one]; rw [hK1] at h0; exact h0)
    have := card_le_card hsub
    rw [Int.card_Ico] at this
    omega
  set hh := m / K with hhdef
  have hhpos : 0 < hh := Int.ediv_pos_of_pos_of_dvd hm hK0.le hKd
  have hmK : m = hh * K := (Int.ediv_mul_cancel hKd).symm
  have hh2 : 2 ≤ hh := by
    by_contra hc
    have : hh * K ≤ 1 * K := mul_le_mul_of_nonneg_right (by omega) hK0.le
    omega
  set U := resid A K with hU
  set V := resid B K with hV
  have hPK : resid (resid A m) K = U := resid_resid A hKd
  have hQK : resid (resid B m) K = V := resid_resid B hKd
  have hW : resid (A + B) K = resid (U + V) K := (resid_add A B K).symm
  have h0U : (0 : ℤ) ∈ U := mem_resid.2 ⟨0, h.h0A, by simp⟩
  have h0V : (0 : ℤ) ∈ V := mem_resid.2 ⟨0, h.h0B, by simp⟩
  have hUb : ∀ x ∈ U, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have hVb : ∀ x ∈ V, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  -- Kneser on the images
  obtain ⟨hk, hk0, hkn, -, hkcl, hkK⟩ := hK K U V hK0 ⟨0, h0U⟩ ⟨0, h0V⟩ hUb hVb
  have e : (U + V).image (· % K) = resid (A + B) K := hW.symm
  rw [e] at hkcl hkK
  have hk1 : hk = 1 := by
    by_contra hk1
    obtain ⟨K', hK'⟩ := hkn
    have hK'pos : 0 < K' := by
      rcases lt_trichotomy K' 0 with h' | h' | h'
      · nlinarith
      · rw [h', mul_zero] at hK'; omega
      · exact h'
    have hnK : K / hk = K' := by rw [hK']; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hnK] at hkcl
    have : K' < K := by
      have : 2 ≤ hk := by omega
      rw [hK']; nlinarith
    obtain ⟨c, hc, hc'⟩ := haper K' hK'pos this
    exact hc' (hkcl c hc)
  rw [hk1] at hkK
  -- sizes
  have hPu : ((resid A m).card : ℤ) ≤ hh * U.card := by
    have := card_le_hk_mul (resid A m) K hh m hK0 hhpos (by rw [mul_comm]; exact hmK) h.P_bd
    rwa [hPK] at this
  have hQv : ((resid B m).card : ℤ) ≤ hh * V.card := by
    have := card_le_hk_mul (resid B m) K hh m hK0 hhpos (by rw [mul_comm]; exact hmK) h.Q_bd
    rwa [hQK] at this
  have hDle := h.D_le
  have hcP := h.cardP
  have hcQ := h.cardQ
  have hcnt := h.count
  have hβ0 := betaR_nonneg' (A + B) m (resid A m)
  have hWeq : ((resid (A + B) K).card : ℤ) = U.card + V.card - 1 := by
    by_contra hc
    have hge : U.card + V.card ≤ (resid (A + B) K).card := by omega
    have : hh * ((U.card : ℤ) + V.card) ≤ hh * (resid (A + B) K).card :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hge) hhpos.le
    nlinarith
  rw [hWeq] at hcard
  set i := hh * (U.card : ℤ) - a with hi
  set j := hh * (V.card : ℤ) - (b - 1) with hj
  have hi0 : 0 ≤ i := by omega
  have hj0 : 0 ≤ j := by omega
  have hij : i + j ≤ hh - 1 := by nlinarith
  have hβle : betaR (A + B) m (resid A m) ≤ hh - 1 - i - j - (a - E - 2) := by nlinarith
  -- `u ≥ 2`
  have hu2 : 2 ≤ U.card := by
    by_contra hc
    have hu1 : U.card ≤ 1 := by omega
    exact h.quot_single hK2 hKd (fun x hx => by
      have := card_le_one.1 hu1 x hx 0 h0U; exact this)
  -- `v ≥ 3`
  have hv3 : 3 ≤ V.card := by
    by_contra hc
    apply h.noRes hK0 hKd
    exact hQL K U V hK0 hUb hVb hu2 (card_pos.2 ⟨0, h0V⟩) h0V
      (by rw [← hW]; omega) (Or.inl (by omega))
  -- classes outside `U`
  set C := resid (A + B) K \ U with hC
  have hUW : U ⊆ resid (A + B) K := by
    intro x hx
    rw [hW]; exact mem_resid.2 ⟨x + 0, add_mem_add hx h0V, by
      rw [add_zero]; exact Int.emod_eq_of_lt (hUb x hx).1 (hUb x hx).2⟩
  have hCcard : (C.card : ℤ) = V.card - 1 := by
    have := card_sdiff_add_card_inter (resid (A + B) K) U
    rw [inter_eq_right.2 hUW] at this
    rw [hC]; omega
  have hCb : ∀ c ∈ C, 0 ≤ c ∧ c < K := fun c hc => resid_bd hK0 (mem_sdiff.1 hc).1
  have hCP : ∀ c ∈ C, ∀ s ∈ resid A m, s % K ≠ c := by
    intro c hc s hs e
    apply (mem_sdiff.1 hc).2
    rw [← e, ← hPK]; exact mem_resid.2 ⟨s, hs, rfl⟩
  have hbeta := beta_ge (A + B) (resid A m) C hm hK0 hKd hCb hCP
  -- each such class: a representation and the fibre bound
  have hrep : ∀ c ∈ C, ∃ X ∈ U, ∃ Y ∈ V, (X + Y) % K = c := by
    intro c hc
    have := (mem_sdiff.1 hc).1
    rw [hW] at this
    obtain ⟨t, ht, rfl⟩ := mem_resid.1 this
    obtain ⟨X, hX, Y, hY, rfl⟩ := mem_add.1 ht
    exact ⟨X, hX, Y, hY, rfl⟩
  have hdefP : ∀ X ∈ U, hh - ((resid A m).filter (fun x => x % K = X)).card ≤ i := by
    intro X hX
    have := def_le hK0 hKd hm h.P_bd (show X ∈ resid (resid A m) K by rw [hPK]; exact hX)
    rw [hPK, ← hhdef] at this; omega
  have hdefQ : ∀ Y ∈ V, hh - ((resid B m).filter (fun y => y % K = Y)).card ≤ j := by
    intro Y hY
    have := def_le hK0 hKd hm h.Q_bd (show Y ∈ resid (resid B m) K by rw [hQK]; exact hY)
    rw [hQK, ← hhdef] at this; omega
  have hlow : ∀ X ∈ U, ∀ Y ∈ V, hh - 1 - i - j ≤
      (((A + B).filter (fun t => t % K = (X + Y) % K)).card : ℤ) - hh := by
    intro X hX Y hY
    have := fibre_sum A B hKd hX hY
    have := hdefP X hX; have := hdefQ Y hY
    omega
  have hterm : ∀ c ∈ C, hh - 1 - i - j ≤ (((A + B).filter (fun t => t % K = c)).card : ℤ) - hh := by
    intro c hc
    obtain ⟨X, hX, Y, hY, rfl⟩ := hrep c hc
    exact hlow X hX Y hY
  have hsumlow : (C.card : ℤ) * (hh - 1 - i - j) ≤
      ∑ c ∈ C, ((((A + B).filter (fun t => t % K = c)).card : ℤ) - hh) := by
    have := sum_le_sum hterm
    rwa [sum_const, nsmul_eq_mul] at this
  have hsnn : 0 ≤ hh - 1 - i - j := by omega
  have hchain : (C.card : ℤ) * (hh - 1 - i - j) ≤ hh - 1 - i - j - (a - E - 2) :=
    le_trans hsumlow (le_trans hbeta hβle)
  have h2s : 2 * (hh - 1 - i - j) ≤ (C.card : ℤ) * (hh - 1 - i - j) :=
    mul_le_mul_of_nonneg_right (by omega) hsnn
  have hs0 : hh - 1 - i - j = 0 := by have := h.haE; linarith
  have hsum0 : ∑ c ∈ C, ((((A + B).filter (fun t => t % K = c)).card : ℤ) - hh) ≤ 0 := by
    have := h.haE; linarith
  have hcls : ∀ c ∈ C, (((A + B).filter (fun t => t % K = c)).card : ℤ) - hh ≤ 0 := by
    intro c hc
    have := single_le_sum (f := fun c => (((A + B).filter (fun t => t % K = c)).card : ℤ) - hh)
      (fun c' hc' => by have := hterm c' hc'; omega) hc
    omega
  -- full-defect fibres
  have hexact : ∀ X ∈ U, ∀ Y ∈ V, (X + Y) % K ∉ U →
      (((resid A m).filter (fun x => x % K = X)).card : ℤ) = hh - i ∧
        (((resid B m).filter (fun y => y % K = Y)).card : ℤ) = hh - j := by
    intro X hX Y hY hXY
    have hc : (X + Y) % K ∈ C := by
      refine mem_sdiff.2 ⟨?_, hXY⟩
      rw [hW]; exact mem_resid.2 ⟨X + Y, add_mem_add hX hY, rfl⟩
    have := hcls _ hc
    have := fibre_sum A B hKd hX hY
    have := hdefP X hX; have := hdefQ Y hY
    constructor <;> omega
  have hCne : C.Nonempty := by rw [← card_pos]; omega
  obtain ⟨c0, hc0⟩ := hCne
  obtain ⟨X0, hX0, Y0, hY0, hc0e⟩ := hrep c0 hc0
  have hX0Y0 : (X0 + Y0) % K ∉ U := by rw [hc0e]; exact (mem_sdiff.1 hc0).2
  rcases lt_or_eq_of_le hi0 with hipos | hizero
  · -- the deficient class of `P`: quotient lemma (1)
    apply h.noRes hK0 hKd
    refine hQL K U V hK0 hUb hVb hu2 (card_pos.2 ⟨0, h0V⟩) h0V (by rw [← hW]; omega)
      (Or.inr (Or.inl ⟨X0, hX0, fun X hX hne Y hY => ?_⟩))
    by_contra hXY
    have e1 := (hexact X hX Y hY hXY).1
    have e0 := (hexact X0 hX0 Y0 hY0 hX0Y0).1
    have := def_le2 hK0 hKd hm h.P_bd (show X ∈ resid (resid A m) K by rw [hPK]; exact hX)
      (show X0 ∈ resid (resid A m) K by rw [hPK]; exact hX0) hne
    rw [hPK, ← hhdef] at this
    omega
  · -- `i = 0`: a nonzero non-deficient element of `V` stabilizes `W`
    have hjpos : 0 < j := by omega
    have hclose : ∀ Y ∈ V, Y ≠ Y0 → ∀ X ∈ U, (X + Y) % K ∈ U := by
      intro Y hY hne X hX
      by_contra hXY
      have e1 := (hexact X hX Y hY hXY).2
      have e0 := (hexact X0 hX0 Y0 hY0 hX0Y0).2
      have := def_le2 hK0 hKd hm h.Q_bd (show Y ∈ resid (resid B m) K by rw [hQK]; exact hY)
        (show Y0 ∈ resid (resid B m) K by rw [hQK]; exact hY0) hne
      rw [hQK, ← hhdef] at this
      omega
    obtain ⟨Y1, hY1, hY1ne⟩ : ∃ Y1 ∈ V, Y1 ≠ Y0 ∧ Y1 ≠ 0 := by
      by_contra hno
      push Not at hno
      have : V ⊆ {Y0, 0} := fun y hy => by
        by_cases h1 : y = Y0
        · rw [h1]; simp
        · rw [hno y hy h1]; simp
      have := (card_le_card this).trans (card_insert_le _ _)
      simp at this; omega
    have hY1b := hVb Y1 hY1
    obtain ⟨c, hc, hc'⟩ := haper Y1 (by omega) hY1b.2
    apply hc'
    rw [hW] at hc ⊢
    obtain ⟨t, ht, rfl⟩ := mem_resid.1 hc
    obtain ⟨X, hX, Y, hY, rfl⟩ := mem_add.1 ht
    have hXY1 := hclose Y1 hY1 hY1ne.1 X hX
    refine mem_resid.2 ⟨(X + Y1) % K + Y, add_mem_add hXY1 hY, ?_⟩
    simp only [Int.emod_add_emod]
    ring_nf

end WD

end BridgePlan.Finite
