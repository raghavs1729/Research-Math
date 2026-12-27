import P.Bridge.HalfA.Gap

-- ===== GapBlocks =====

/-!
# HIGHGAP: exits of `t`-steps (HIGHGAP l.23, 27)

For a deficit `t ≥ 1` of `X` (`L_X − t ∈ S_X`) and two `t`-aligned blocks `E = [e, e + t)` (below) and
`F = [f, f + t)` of the partner `Y`: every residue `r` with `f + r ∈ S_Y`, `e + r ∉ S_Y` has an exit
`h ≡ e + r (mod t)`, `h ∉ S_Y`, `h + t ∈ S_Y`, uncovered in the reflection test of `Y` against `Z` about
`p + q − L_X` on the domain `[L_Y − Q, L_Y + (q − D_Z)₊]`. Hence
`t − |F \ S_Y| − |E ∩ S_Y| ≤ Q + 1 + (q − D_Z)₊ − |S_Y| − |S_Z|`.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- The first exit of a `t`-walk from an occupied to an empty position. -/
theorem exit_exists (S : Finset ℤ) (t a : ℤ) (J : ℕ) (ha : a ∈ S) (hJ : a - (J : ℤ) * t ∉ S) :
    ∃ j : ℕ, j < J ∧ a - (j : ℤ) * t ∈ S ∧ a - ((j : ℤ) + 1) * t ∉ S := by
  classical
  have hex : ∃ j : ℕ, a - (j : ℤ) * t ∉ S := ⟨J, hJ⟩
  set j0 := Nat.find hex
  have h0 : a - (j0 : ℤ) * t ∉ S := Nat.find_spec hex
  have hj0 : j0 ≠ 0 := by intro h; rw [h] at h0; simp at h0; exact h0 ha
  have hle : j0 ≤ J := Nat.find_min' hex hJ
  refine ⟨j0 - 1, by omega, ?_, ?_⟩
  · by_contra h
    exact Nat.find_min hex (show j0 - 1 < j0 by omega) h
  · rw [show ((j0 - 1 : ℕ) : ℤ) + 1 = (j0 : ℤ) by omega]; exact h0

theorem block_bound (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hq' : c.q' = c.L X + c.L Y + c.L Z - p - c.q) {t e f : ℤ} (ht : 1 ≤ t) (hx : c.L X - t ∈ c.S X)
    (hdiv : t ∣ f - e) (hef : e + t ≤ f) (he : 0 ≤ e) (hf : f + t - 1 ≤ c.L Y) :
    t - ((Icc f (f + t - 1)).filter (· ∉ c.S Y)).card - ((Icc e (e + t - 1)).filter (· ∈ c.S Y)).card ≤
      max c.q' (c.L Y) + 1 + max 0 (c.q - (c.L X + c.L Y - p)) - (c.S Y).card - (c.S Z).card := by
  classical
  set A := min 0 (c.L Y - c.q')
  set B := c.L Y + max 0 (c.q - (c.L X + c.L Y - p))
  set good := (Icc 0 (t - 1)).filter (fun r => f + r ∈ c.S Y ∧ e + r ∉ c.S Y)
  -- many good residues
  have hgood : t - ((Icc f (f + t - 1)).filter (· ∉ c.S Y)).card -
      ((Icc e (e + t - 1)).filter (· ∈ c.S Y)).card ≤ good.card := by
    have hcov : Icc 0 (t - 1) ⊆ good ∪ ((Icc f (f + t - 1)).filter (· ∉ c.S Y)).image (fun x => x - f) ∪
        ((Icc e (e + t - 1)).filter (· ∈ c.S Y)).image (fun x => x - e) := by
      intro r hr
      rw [mem_Icc] at hr
      by_cases h1 : f + r ∈ c.S Y
      · by_cases h2 : e + r ∈ c.S Y
        · exact mem_union_right _ (mem_image.2 ⟨e + r, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, h2⟩, by ring⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 hr, h1, h2⟩))
      · exact mem_union_left _ (mem_union_right _
          (mem_image.2 ⟨f + r, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, h1⟩, by ring⟩))
    have h1 := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have h2 := card_image_le (s := (Icc f (f + t - 1)).filter (· ∉ c.S Y)) (f := fun x => x - f)
    have h3 := card_image_le (s := (Icc e (e + t - 1)).filter (· ∈ c.S Y)) (f := fun x => x - e)
    have h4 : ((Icc (0 : ℤ) (t - 1)).card : ℤ) = t := by rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
    have : ((Icc (0 : ℤ) (t - 1)).card : ℤ) ≤ (good.card : ℤ) + ((Icc f (f + t - 1)).filter (· ∉ c.S Y)).card +
        ((Icc e (e + t - 1)).filter (· ∈ c.S Y)).card := by
      exact_mod_cast h1.trans (Nat.add_le_add (Nat.add_le_add_left h2 _) h3)
    omega
  -- an exit for every good residue
  have hJ : ∃ J : ℕ, (J : ℤ) * t = f - e := by
    obtain ⟨m, hm⟩ := hdiv
    exact ⟨m.toNat, by rw [Int.toNat_of_nonneg (by nlinarith)]; linarith⟩
  obtain ⟨J, hJ⟩ := hJ
  have hexit : ∀ r ∈ good, ∃ h, (t ∣ h - e - r) ∧ e ≤ h ∧ h + t ≤ f + r ∧ h ∉ c.S Y ∧ h + t ∈ c.S Y := by
    intro r hr
    simp only [good, mem_filter, mem_Icc] at hr
    obtain ⟨⟨hr0, hr1⟩, hfy, hey⟩ := hr
    obtain ⟨j, hjJ, hj1, hj2⟩ := exit_exists (c.S Y) t (f + r) J hfy (by rw [hJ]; rwa [show f + r - (f - e) = e + r by ring])
    have hjJ' : (j : ℤ) + 1 ≤ J := by exact_mod_cast hjJ
    refine ⟨f + r - ((j : ℤ) + 1) * t, ⟨(J : ℤ) - (j + 1), by linear_combination -hJ⟩,
      by nlinarith, by nlinarith, hj2, by rw [show f + r - ((j : ℤ) + 1) * t + t = f + r - (j : ℤ) * t by ring]; exact hj1⟩
  choose! hf' hf1 hf2 hf3 hf4 hf5 using hexit
  -- exits are distinct uncovered positions of the domain `[A, B]`
  set U := (Icc A B).filter (fun h => h ∉ c.S Y ∧ p + c.q - c.L X - h ∉ c.S Z)
  have hsub : good.image hf' ⊆ U := by
    intro h hh
    simp only [mem_image] at hh
    obtain ⟨r, hr, rfl⟩ := hh
    have hr' := hr; simp only [good, mem_filter, mem_Icc] at hr'
    simp only [U, mem_filter, mem_Icc]
    refine ⟨⟨by have := hf2 r hr; have := min_le_left 0 (c.L Y - c.q'); omega,
      by have := hf3 r hr; have := le_max_left 0 (c.q - (c.L X + c.L Y - p)); omega⟩,
      hf4 r hr, fun hz => ?_⟩
    exact avoid_any X Y Z hXY hXZ hYZ hx (hf5 r hr) hz ⟨1, by ring⟩
  have hinj : Set.InjOn hf' good := by
    intro r1 h1 r2 h2 he'
    have a1 := hf1 r1 h1; have a2 := hf1 r2 h2
    simp only [good, coe_filter, mem_Icc, Set.mem_setOf_eq] at h1 h2
    rw [he'] at a1
    obtain ⟨m, hm⟩ := dvd_sub a1 a2
    have : r2 - r1 = t * m := by linarith
    have : m = 0 := by
      by_contra hm0
      rcases lt_or_gt_of_ne hm0 with h | h <;> nlinarith
    rw [this] at hm; linarith
  have hU : (U.card : ℤ) ≤ B - A + 1 - (c.S Y).card - (c.S Z).card := by
    set Zr := (c.S Z).image (fun z => p + c.q - c.L X - z)
    have hZr : Zr.card = (c.S Z).card := card_image_of_injective _ (fun a b h => by simpa using h)
    have hs : c.S Y ∪ Zr ∪ U ⊆ Icc A B := by
      intro h hh
      simp only [Zr, U, mem_union, mem_image, mem_filter, mem_Icc] at hh ⊢
      rcases hh with (h1 | ⟨z, hz, rfl⟩) | ⟨h1, -⟩
      · have := c.sub Y h h1; have := le_max_left 0 (c.q - (c.L X + c.L Y - p))
        have := min_le_left 0 (c.L Y - c.q'); constructor <;> omega
      · have := c.sub Z z hz; have := le_max_right 0 (c.q - (c.L X + c.L Y - p))
        have := min_le_right 0 (c.L Y - c.q'); constructor <;> omega
      · exact h1
    have d1 : Disjoint (c.S Y) Zr := by
      rw [disjoint_left]; intro h h1 h2
      simp only [Zr, mem_image] at h2
      obtain ⟨z, hz, rfl⟩ := h2
      exact avoid_any X Y Z hXY hXZ hYZ (c.L_mem X) h1 hz ⟨1, by ring⟩
    have d2 : Disjoint (c.S Y ∪ Zr) U := by
      rw [disjoint_left]; intro h h1 h2
      simp only [U, mem_filter] at h2
      rcases mem_union.1 h1 with h' | h'
      · exact h2.2.1 h'
      · simp only [Zr, mem_image] at h'; obtain ⟨z, hz, rfl⟩ := h'
        exact h2.2.2 (by rw [show p + c.q - c.L X - (p + c.q - c.L X - z) = z by ring]; exact hz)
    have := card_le_card hs
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hZr] at this
    have : (((c.S Y).card + (c.S Z).card + U.card : ℕ) : ℤ) ≤ (((Icc A B).card : ℕ) : ℤ) := by exact_mod_cast this
    have hBA : 0 ≤ B + 1 - A := by
      have := le_max_left 0 (c.q - (c.L X + c.L Y - p)); have := min_le_left 0 (c.L Y - c.q')
      have := c.L_nonneg' Y; omega
    rw [Int.card_Icc, Int.toNat_of_nonneg hBA] at this
    push_cast at this; omega
  have := card_le_card hsub
  rw [card_image_of_injOn hinj] at this
  have : (good.card : ℤ) ≤ U.card := by exact_mod_cast this
  simp only [A, B] at hU
  have hmm : max c.q' (c.L Y) = c.L Y - min 0 (c.L Y - c.q') := by
    rcases le_total c.q' (c.L Y) with h | h
    · rw [max_eq_right h, min_eq_left (by omega)]; ring
    · rw [max_eq_left h, min_eq_right (by omega)]; ring
  linarith

end LiftCfg

end BridgePlan.HalfA

-- ===== GapExits =====

/-!
# Exits (HIGHGAP l.21–25, without vertex-disjoint paths)

An exit of `S` (the partner side) for the step set `H` is `x ∉ S` with `x + s ∈ S` for some `s ∈ H`.
`class_dich`: with `t = max H ∈ H` and `t`-aligned blocks `F1 = [f+t, f+2t)` (at most `|H| − 3` missing)
and `E1 = [e, e+t)`, every class `r < t` has an exit in `[e, f + 2t)` or `e + r ∈ S`.
-/

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

theorem class_dich (S H : Finset ℤ) {t f e r : ℤ} (ht1 : 1 ≤ t) (htH : t ∈ H) (hH : ∀ s ∈ H, 0 ≤ s ∧ s ≤ t)
    (hdiv : t ∣ f - e) (hef : e + t ≤ f) (hr0 : 0 ≤ r) (hr1 : r < t)
    (hC1 : ((Icc (f + t) (f + 2 * t - 1)).filter (· ∉ S)).card + 2 < H.card) :
    (∃ x, t ∣ x - e - r ∧ e ≤ x ∧ x < f + 2 * t ∧ x ∉ S ∧ ∃ s ∈ H, x + s ∈ S) ∨ e + r ∈ S := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, her⟩ := hcon
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, (J : ℤ) * t = f - e := by
    obtain ⟨m, hm⟩ := hdiv; exact ⟨m.toNat, by rw [Int.toNat_of_nonneg (by nlinarith)]; linarith⟩
  -- all positions of the class are missing through `F1`
  have hall : ∀ j : ℕ, j ≤ J + 1 → e + r + (j : ℤ) * t ∉ S := by
    intro j
    induction j with
    | zero => intro _; simpa using her
    | succ j ih =>
      intro hj hs
      have hj' : ((j : ℕ) : ℤ) + 1 ≤ J + 1 := by exact_mod_cast hj
      have := hA (e + r + (j : ℤ) * t) ⟨j, by ring⟩ (by nlinarith) (by nlinarith) (ih (by omega)) t htH
      push_cast at hs
      exact this (by rwa [show e + r + (j : ℤ) * t + t = e + r + ((j : ℤ) + 1) * t by ring])
  have hF2 : f + r ∉ S := by
    have := hall J (by omega); rwa [show e + r + (J : ℤ) * t = f + r by linarith] at this
  have hF1 : f + t + r ∉ S := by
    have := hall (J + 1) le_rfl; push_cast at this; rwa [show e + r + ((J : ℤ) + 1) * t = f + t + r by linarith] at this
  -- candidates in `F1`
  set y : ℤ → ℤ := fun s => if t ≤ r + s then f + r + s else f + t + r + s
  have hy : ∀ s ∈ H.erase 0 |>.erase t, y s ∈ (Icc (f + t) (f + 2 * t - 1)).filter (· ∉ S) := by
    intro s hs
    simp only [mem_erase] at hs
    obtain ⟨hst, hs0, hsH⟩ := hs
    have := hH s hsH
    have hs' : 0 < s ∧ s < t := ⟨by omega, by omega⟩
    simp only [mem_filter, mem_Icc]
    refine ⟨by simp only [y]; split_ifs <;> constructor <;> omega, fun hyS => ?_⟩
    have hx : y s - s ∉ S := by
      simp only [y]; split_ifs
      · rw [show f + r + s - s = f + r by ring]; exact hF2
      · rw [show f + t + r + s - s = f + t + r by ring]; exact hF1
    have hcls : t ∣ y s - s - e - r := by
      simp only [y]; split_ifs
      · exact ⟨J, by linarith⟩
      · exact ⟨J + 1, by linarith⟩
    have hlo : e ≤ y s - s := by simp only [y]; split_ifs <;> nlinarith
    have hhi : y s - s < f + 2 * t := by simp only [y]; split_ifs <;> omega
    exact hA (y s - s) hcls hlo hhi hx s hsH (by rwa [show y s - s + s = y s by ring])
  have hinj : Set.InjOn y ((H.erase 0).erase t : Set ℤ) := by
    intro a ha b hb hab
    simp only [coe_erase, Set.mem_diff, Set.mem_singleton_iff, mem_coe] at ha hb
    have := hH a ha.1.1; have := hH b hb.1.1
    simp only [y] at hab
    split_ifs at hab <;> omega
  have h1 := card_le_card (show ((H.erase 0).erase t).image y ⊆ _ from fun x hx => by
    simp only [mem_image] at hx; obtain ⟨s, hs, rfl⟩ := hx; exact hy s hs)
  rw [card_image_of_injOn hinj] at h1
  have h0H : t ≠ 0 := by omega
  have h2 : ((H.erase 0).erase t).card + 2 ≥ H.card := by
    have := card_erase_add_one (s := H.erase 0) (a := t)
    have := card_erase_le (s := H) (a := 0)
    by_cases h : t ∈ H.erase 0
    · have := Finset.card_erase_of_mem h
      by_cases h0 : (0 : ℤ) ∈ H
      · have := Finset.card_erase_of_mem h0; omega
      · rw [erase_eq_of_notMem h0] at this ⊢; omega
    · exact absurd (mem_erase.2 ⟨h0H, htH⟩) h
  omega

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- Every set of exits inside `I_{i+1}` costs distinct units of `d_i` (HIGHGAP l.19). -/
theorem exits_le_dd (i : Fin 3) (U : Finset ℤ)
    (hU : ∀ x ∈ U, x ∈ c.Imid N (i + 1) ∧ x ∉ c.S (i + 1) ∧ ∃ s ∈ c.defic i 0 N, x + s ∈ c.S (i + 1)) :
    (U.card : ℤ) ≤ c.dd N i := by
  classical
  have hm1 : c.m (i + 1) = c.q' - c.L (i + 1) := rfl
  have hm2 : c.m (i + 2) = c.q' - c.L (i + 2) := rfl
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  set Y1 := (c.S (i + 1)).filter (· ∈ c.Imid N (i + 1))
  set Z1 := ((c.S (i + 2)).filter (· ∈ c.Imid N (i + 2))).image (fun z => p + c.q - c.L i - z)
  have hZ1 : Z1.card = ((c.S (i + 2)).filter (· ∈ c.Imid N (i + 2))).card :=
    card_image_of_injective _ (fun a b h => by simpa using h)
  have hsub : Y1 ∪ Z1 ∪ U ⊆ c.Imid N (i + 1) := by
    intro x hx
    simp only [Y1, Z1, mem_union, mem_filter, mem_image] at hx
    rcases hx with (⟨_, h⟩ | ⟨z, ⟨_, hz⟩, rfl⟩) | h
    · exact h
    · simp only [Imid, mem_Icc] at hz ⊢
      rw [hm1]; rw [hm2] at hz; constructor <;> omega
    · exact (hU x h).1
  have d1 : Disjoint Y1 Z1 := by
    rw [disjoint_left]; intro x hx hx'
    simp only [Y1, Z1, mem_filter, mem_image] at hx hx'
    obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hx'
    exact c.avoid' i (c.L_mem i) hx.1 hz ⟨1, by ring⟩
  have d2 : Disjoint (Y1 ∪ Z1) U := by
    rw [disjoint_left]; intro x hx hxU
    obtain ⟨-, hxS, s, hs, hxs⟩ := hU x hxU
    rcases mem_union.1 hx with h | h
    · exact hxS (mem_filter.1 h).1
    · simp only [Z1, mem_image, mem_filter] at h
      obtain ⟨z, ⟨hz, _⟩, hzx⟩ := h
      simp only [defic, mem_filter, mem_image] at hs
      obtain ⟨⟨w, hwS, hw⟩, -⟩ := hs
      exact c.avoid' i hwS hxs hz ⟨1, by omega⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hZ1] at this
  have hY1 : Y1.card = ((c.S (i + 1)).filter (· ∈ c.Imid N (i + 1))).card := rfl
  unfold dd; omega

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

theorem eq_of_dvd_sub_small {t a b : ℤ} (h : t ∣ a - b) (ha : 0 ≤ a) (ha' : a < t) (hb : 0 ≤ b) (hb' : b < t) :
    a = b := by
  obtain ⟨k, hk⟩ := h
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · nlinarith
  · subst hk0; linarith
  · nlinarith

/-- HIGHGAP l.21–25 (case `h_X` large, finite form): `t` distinct exits in `[e − t, f + 2t)`, given
few missing points in `F1 = [f + t, f + 2t)` and few occupied points in `E1 = [e, e + t)`, `E2 = [e − t, e)`. -/
theorem many_exits (S H : Finset ℤ) {t f e : ℤ} (ht1 : 1 ≤ t) (htH : t ∈ H) (hH : ∀ s ∈ H, 0 ≤ s ∧ s ≤ t)
    (hdiv : t ∣ f - e) (hef : e + t ≤ f)
    (hC1 : ((Icc (f + t) (f + 2 * t - 1)).filter (· ∉ S)).card + 2 < H.card)
    (hC2 : ((Icc e (e + t - 1)).filter (· ∈ S)).card + ((Icc (e - t) (e - 1)).filter (· ∈ S)).card + 1
      ≤ H.card) :
    ∃ U : Finset ℤ, t ≤ (U.card : ℤ) ∧ ∀ x ∈ U, e - t ≤ x ∧ x < f + 2 * t ∧ x ∉ S ∧ ∃ s ∈ H, x + s ∈ S := by
  classical
  set Ex : ℤ → Prop := fun r => ∃ x, t ∣ x - e - r ∧ e ≤ x ∧ x < f + 2 * t ∧ x ∉ S ∧ ∃ s ∈ H, x + s ∈ S
  set R := Icc 0 (t - 1)
  set G := R.filter Ex
  set D := R.filter (fun r => ¬ Ex r)
  have hRc : (R.card : ℤ) = t := by simp only [R]; rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
  have hGD : (G.card : ℤ) + D.card = t := by
    have : G.card + D.card = R.card := card_filter_add_card_filter_not _
    omega
  have hDS : ∀ r ∈ D, e + r ∈ S := by
    intro r hr
    simp only [D, R, mem_filter, mem_Icc] at hr
    rcases class_dich S H ht1 htH hH hdiv hef hr.1.1 (by omega) hC1 with h | h
    · exact absurd h hr.2
    · exact h
  have hDc : D.card ≤ ((Icc e (e + t - 1)).filter (· ∈ S)).card := by
    have := card_le_card (show D.image (e + ·) ⊆ (Icc e (e + t - 1)).filter (· ∈ S) from by
      intro x hx
      simp only [mem_image] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have := hDS r hr
      simp only [D, R, mem_filter, mem_Icc] at hr
      exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, this⟩)
    rwa [card_image_of_injective _ (fun a b h => by simpa using h)] at this
  -- exits of the good classes
  have hG : ∀ r ∈ G, Ex r := fun r hr => (mem_filter.1 hr).2
  choose! g hg1 hg2 hg3 hg4 hg5 using hG
  set U1 := G.image g
  have hU1c : U1.card = G.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    have ha' := mem_Icc.1 (mem_filter.1 (mem_coe.1 ha)).1
    have hb' := mem_Icc.1 (mem_filter.1 (mem_coe.1 hb)).1
    have h1 := hg1 a ha; have h2 := hg1 b hb
    rw [hab] at h1
    exact eq_of_dvd_sub_small (t := t) (a := a) (b := b) (by have := dvd_sub h2 h1; rwa [show g b - e - b - (g b - e - a) = a - b by ring] at this)
      ha'.1 (by omega) hb'.1 (by omega)
  have hU1 : ∀ x ∈ U1, e ≤ x ∧ x < f + 2 * t ∧ x ∉ S ∧ ∃ s ∈ H, x + s ∈ S := by
    intro x hx
    simp only [U1, mem_image] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    exact ⟨hg2 r hr, hg3 r hr, hg4 r hr, hg5 r hr⟩
  -- exits below `e`
  obtain ⟨U2, hU2c, hU2⟩ : ∃ U2 : Finset ℤ, D.card ≤ U2.card ∧
      ∀ x ∈ U2, e - t ≤ x ∧ x < e ∧ x ∉ S ∧ ∃ s ∈ H, x + s ∈ S := by
    by_cases hA : ∀ r ∈ D, e - t + r ∉ S
    · refine ⟨D.image (e - t + ·), by rw [card_image_of_injective _ (fun a b h => by simpa using h)], ?_⟩
      intro x hx
      simp only [mem_image] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have := hDS r hr
      have hr' := (mem_filter.1 hr).1
      simp only [R, mem_Icc] at hr'
      exact ⟨by omega, by omega, hA r hr, t, htH, by rwa [show e - t + r + t = e + r by ring]⟩
    · push Not at hA
      obtain ⟨r1, hr1D, hr1S⟩ := hA
      have he1 := hDS r1 hr1D
      have hr1 := (mem_filter.1 hr1D).1
      simp only [R, mem_Icc] at hr1
      set cand : ℤ → ℤ := fun s => if r1 < s then e + r1 - s else e - t + r1 - s
      set V := (H.erase 0).image cand
      have hVc : V.card = (H.erase 0).card := by
        apply card_image_of_injOn
        intro a ha b hb hab
        simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at ha hb
        have := hH a ha.1; have := hH b hb.1
        simp only [cand] at hab
        split_ifs at hab <;> omega
      have hVr : ∀ x ∈ V, e - t ≤ x ∧ x < e ∧ ∃ s ∈ H, x + s ∈ S := by
        intro x hx
        simp only [V, mem_image, mem_erase] at hx
        obtain ⟨s, ⟨hs0, hs⟩, rfl⟩ := hx
        have := hH s hs
        simp only [cand]
        split_ifs with hh
        · exact ⟨by omega, by omega, s, hs, by rwa [show e + r1 - s + s = e + r1 by ring]⟩
        · exact ⟨by omega, by omega, s, hs, by rwa [show e - t + r1 - s + s = e - t + r1 by ring]⟩
      refine ⟨V.filter (· ∉ S), ?_, fun x hx => ?_⟩
      · have hsplit := card_filter_add_card_filter_not (s := V) (p := (· ∉ S))
        have hin : (V.filter (fun x => ¬ x ∉ S)).card ≤ ((Icc (e - t) (e - 1)).filter (· ∈ S)).card := by
          apply card_le_card
          intro x hx
          simp only [mem_filter, not_not] at hx
          have := hVr x hx.1
          exact mem_filter.2 ⟨mem_Icc.2 ⟨this.1, by omega⟩, hx.2⟩
        have h0 : (H.erase 0).card + 1 ≥ H.card := by
          have := card_le_card (show H ⊆ insert 0 (H.erase 0) from fun x hx => by
            by_cases h : x = 0
            · simp [h]
            · exact mem_insert_of_mem (mem_erase.2 ⟨h, hx⟩))
          have := card_insert_le (0 : ℤ) (H.erase 0)
          omega
        omega
      · have hx' := mem_filter.1 hx
        obtain ⟨h1, h2, h3⟩ := hVr x hx'.1
        exact ⟨h1, h2, hx'.2, h3⟩
  refine ⟨U1 ∪ U2, ?_, ?_⟩
  · have hdisj : Disjoint U1 U2 := by
      rw [disjoint_left]; intro x h1 h2
      have := (hU1 x h1).1; have := (hU2 x h2).2.1; omega
    rw [card_union_of_disjoint hdisj, hU1c]
    push_cast; omega
  · intro x hx
    rcases mem_union.1 hx with h | h
    · obtain ⟨a, b, c', d⟩ := hU1 x h; exact ⟨by omega, b, c', d⟩
    · obtain ⟨a, b, c', d⟩ := hU2 x h; exact ⟨a, by omega, c', d⟩

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- HIGHGAP l.21–25, large `h`: `d_i ≥ t` for `t = max H_i`, from blocks inside `I_{i+1}`. -/
theorem dd_ge_max (i : Fin 3) {t f e : ℤ} (ht1 : 1 ≤ t) (htH : t ∈ c.defic i 0 N)
    (hmax : ∀ s ∈ c.defic i 0 N, s ≤ t) (hdiv : t ∣ f - e) (hef : e + t ≤ f)
    (hlo : N - c.m (i + 1) + 1 ≤ e - t) (hhi : f + 2 * t - 1 ≤ c.L (i + 1) - N - 1)
    (hC1 : ((Icc (f + t) (f + 2 * t - 1)).filter (· ∉ c.S (i + 1))).card + 2 < (c.defic i 0 N).card)
    (hC2 : ((Icc e (e + t - 1)).filter (· ∈ c.S (i + 1))).card +
      ((Icc (e - t) (e - 1)).filter (· ∈ c.S (i + 1))).card + 1 ≤ (c.defic i 0 N).card) :
    t ≤ c.dd N i := by
  have hH : ∀ s ∈ c.defic i 0 N, 0 ≤ s ∧ s ≤ t := fun s hs => by
    refine ⟨?_, hmax s hs⟩
    simp only [defic, mem_filter] at hs; exact hs.2.1
  obtain ⟨U, hU, hUx⟩ := many_exits (c.S (i + 1)) (c.defic i 0 N) ht1 htH hH hdiv hef hC1 hC2
  refine hU.trans (exits_le_dd i U fun x hx => ?_)
  obtain ⟨h1, h2, h3, h4⟩ := hUx x hx
  exact ⟨by simp only [Imid, mem_Icc]; constructor <;> omega, h3, h4⟩

/-- HIGHGAP l.21–23, small `h`: every residue occupied at the top block `F` and missing at the bottom
block `E` gives an exit of step `t`: `d_i ≥ t − |F \ S| − |E ∩ S|`. -/
theorem dd_ge_good (i : Fin 3) {t f e : ℤ} (ht1 : 1 ≤ t) (htH : t ∈ c.defic i 0 N)
    (hdiv : t ∣ f - e) (hef : e + t ≤ f)
    (hlo : N - c.m (i + 1) + 1 ≤ e) (hhi : f + t - 1 ≤ c.L (i + 1) - N - 1) :
    t - ((Icc f (f + t - 1)).filter (· ∉ c.S (i + 1))).card -
      ((Icc e (e + t - 1)).filter (· ∈ c.S (i + 1))).card ≤ c.dd N i := by
  classical
  set Y := c.S (i + 1)
  set good := (Icc 0 (t - 1)).filter (fun r => f + r ∈ Y ∧ e + r ∉ Y)
  have hgood : t - ((Icc f (f + t - 1)).filter (· ∉ Y)).card -
      ((Icc e (e + t - 1)).filter (· ∈ Y)).card ≤ good.card := by
    have hcov : Icc 0 (t - 1) ⊆ good ∪ ((Icc f (f + t - 1)).filter (· ∉ Y)).image (fun x => x - f) ∪
        ((Icc e (e + t - 1)).filter (· ∈ Y)).image (fun x => x - e) := by
      intro r hr
      rw [mem_Icc] at hr
      by_cases h1 : f + r ∈ Y
      · by_cases h2 : e + r ∈ Y
        · exact mem_union_right _ (mem_image.2 ⟨e + r, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, h2⟩, by ring⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 hr, h1, h2⟩))
      · exact mem_union_left _ (mem_union_right _
          (mem_image.2 ⟨f + r, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, h1⟩, by ring⟩))
    have h1 := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have h2 := card_image_le (s := (Icc f (f + t - 1)).filter (· ∉ Y)) (f := fun x => x - f)
    have h3 := card_image_le (s := (Icc e (e + t - 1)).filter (· ∈ Y)) (f := fun x => x - e)
    have h4 : ((Icc (0 : ℤ) (t - 1)).card : ℤ) = t := by rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
    have : ((Icc (0 : ℤ) (t - 1)).card : ℤ) ≤ (good.card : ℤ) + ((Icc f (f + t - 1)).filter (· ∉ Y)).card +
        ((Icc e (e + t - 1)).filter (· ∈ Y)).card := by
      exact_mod_cast h1.trans (Nat.add_le_add (Nat.add_le_add_left h2 _) h3)
    omega
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, (J : ℤ) * t = f - e := by
    obtain ⟨m, hm⟩ := hdiv
    exact ⟨m.toNat, by rw [Int.toNat_of_nonneg (by nlinarith)]; linarith⟩
  have hexit : ∀ r ∈ good, ∃ h, (t ∣ h - e - r) ∧ e ≤ h ∧ h + t ≤ f + r ∧ h ∉ Y ∧ h + t ∈ Y := by
    intro r hr
    simp only [good, mem_filter, mem_Icc] at hr
    obtain ⟨⟨hr0, hr1⟩, hfy, hey⟩ := hr
    obtain ⟨j, hjJ, hj1, hj2⟩ := exit_exists Y t (f + r) J hfy (by rw [hJ]; rwa [show f + r - (f - e) = e + r by ring])
    have hjJ' : (j : ℤ) + 1 ≤ J := by exact_mod_cast hjJ
    refine ⟨f + r - ((j : ℤ) + 1) * t, ⟨(J : ℤ) - (j + 1), by linear_combination -hJ⟩,
      by nlinarith, by nlinarith, hj2, by rw [show f + r - ((j : ℤ) + 1) * t + t = f + r - (j : ℤ) * t by ring]; exact hj1⟩
  choose! g hg1 hg2 hg3 hg4 hg5 using hexit
  have hinj : Set.InjOn g good := by
    intro a ha b hb hab
    have ha' := mem_Icc.1 (mem_filter.1 (mem_coe.1 ha)).1
    have hb' := mem_Icc.1 (mem_filter.1 (mem_coe.1 hb)).1
    have h1 := hg1 a ha; have h2 := hg1 b hb
    rw [hab] at h1
    exact eq_of_dvd_sub_small (t := t) (a := a) (b := b)
      (by have := dvd_sub h2 h1; rwa [show g b - e - b - (g b - e - a) = a - b by ring] at this)
      ha'.1 (by omega) hb'.1 (by omega)
  have := exits_le_dd (N := N) i (good.image g) (fun x hx => by
    simp only [mem_image] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have hr' := mem_Icc.1 (mem_filter.1 hr).1
    have := hg3 r hr
    exact ⟨by simp only [Imid, mem_Icc]; constructor <;> [exact hlo.trans (hg2 r hr); omega],
      hg4 r hr, t, htH, hg5 r hr⟩)
  rw [card_image_of_injOn hinj] at this
  omega

end LiftCfg

end BridgePlan.HalfA

-- ===== SlackCover =====

/-!
# Slack of `d_i` seen from either partner side (HIGHGAP l.19, l.53)

`slack_cover`: for `{j, k} = {i+1, i+2}`, exits of `S_j` inside `I_j` (steps in `H_i`) are slack
positions of `d_i`, so `|U| ≤ d_i`; if `|U| ≥ d_i`, the reflected side `k` is determined on `I_j`:
`p + q − L_i − x ∈ S_k ↔ x ∉ S_j ∧ x ∉ U`.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem Imid_card (j : Fin 3) : (c.Imid N j).card = (c.q' - 2 * N - 1).toNat := by
  simp only [Imid, Int.card_Icc, m]; congr 1; ring

theorem slack_cover (i j k : Fin 3) (hjk : (j = i + 1 ∧ k = i + 2) ∨ (j = i + 2 ∧ k = i + 1))
    (U : Finset ℤ)
    (hU : ∀ x ∈ U, x ∈ c.Imid N j ∧ x ∉ c.S j ∧ ∃ s ∈ c.defic i 0 N, x + s ∈ c.S j) :
    (U.card : ℤ) ≤ c.dd N i ∧ (c.dd N i ≤ U.card → ∀ x ∈ c.Imid N j,
      (p + c.q - c.L i - x ∈ c.S k ↔ x ∉ c.S j ∧ x ∉ U)) := by
  classical
  have hmj : c.m j = c.q' - c.L j := rfl
  have hmk : c.m k = c.q' - c.L k := rfl
  have hq' : c.q' = c.L i + c.L j + c.L k - p - c.q := by
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (unfold q' P; fin_cases i <;> simp <;> ring)
  have hdd : c.dd N i = (c.Imid N j).card - ((c.S j).filter (· ∈ c.Imid N j)).card -
      ((c.S k).filter (· ∈ c.Imid N k)).card := by
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · unfold dd; rw [Imid_card (i + 1), Imid_card (i + 2)]; ring
  set Y1 := (c.S j).filter (· ∈ c.Imid N j)
  set Z1 := ((c.S k).filter (· ∈ c.Imid N k)).image (fun z => p + c.q - c.L i - z)
  have hZ1 : Z1.card = ((c.S k).filter (· ∈ c.Imid N k)).card :=
    card_image_of_injective _ (fun a b h => by simpa using h)
  have hsub : Y1 ∪ Z1 ∪ U ⊆ c.Imid N j := by
    intro x hx
    simp only [Y1, Z1, mem_union, mem_filter, mem_image] at hx
    rcases hx with (⟨_, h⟩ | ⟨z, ⟨_, hz⟩, rfl⟩) | h
    · exact h
    · simp only [Imid, mem_Icc] at hz ⊢
      rw [hmj]; rw [hmk] at hz; constructor <;> omega
    · exact (hU x h).1
  have d1 : Disjoint Y1 Z1 := by
    rw [disjoint_left]; intro x hx hx'
    simp only [Y1, Z1, mem_filter, mem_image] at hx hx'
    obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hx'
    exact avoid_pair i j k hjk (c.L_mem i) hx.1 hz (by ring)
  have d2 : Disjoint (Y1 ∪ Z1) U := by
    rw [disjoint_left]; intro x hx hxU
    obtain ⟨-, hxS, s, hs, hxs⟩ := hU x hxU
    rcases mem_union.1 hx with h | h
    · exact hxS (mem_filter.1 h).1
    · simp only [Z1, mem_image, mem_filter] at h
      obtain ⟨z, ⟨hz, _⟩, hzx⟩ := h
      simp only [defic, mem_filter, mem_image] at hs
      obtain ⟨⟨w, hwS, hw⟩, -⟩ := hs
      exact avoid_pair i j k hjk hwS hxs hz (by omega)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hZ1] at hcard
  have hY1 : Y1.card = ((c.S j).filter (· ∈ c.Imid N j)).card := rfl
  refine ⟨by omega, fun hle x hx => ?_⟩
  have heq : Y1 ∪ Z1 ∪ U = c.Imid N j := by
    apply eq_of_subset_of_card_le hsub
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hZ1]
    omega
  have hxZ : p + c.q - c.L i - x ∈ c.S k ↔ x ∈ Z1 := by
    constructor
    · intro h
      refine mem_image.2 ⟨p + c.q - c.L i - x, mem_filter.2 ⟨h, ?_⟩, by ring⟩
      simp only [Imid, mem_Icc] at hx ⊢
      rw [hmk]; rw [hmj] at hx; constructor <;> omega
    · intro h
      simp only [Z1, mem_image, mem_filter] at h
      obtain ⟨z, ⟨hz, _⟩, rfl⟩ := h
      rwa [show p + c.q - c.L i - (p + c.q - c.L i - z) = z by ring]
  rw [hxZ]
  have hxj : x ∈ Y1 ↔ x ∈ c.S j := by simp only [Y1, mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  rw [← hxj]
  constructor
  · intro h
    exact ⟨fun h' => disjoint_left.1 d1 h' h, fun h' => disjoint_left.1 d2 (mem_union_right _ h) h'⟩
  · rintro ⟨h1, h2⟩
    rw [← heq] at hx
    rcases mem_union.1 hx with h | h
    · rcases mem_union.1 h with h | h
      · exact absurd h h1
      · exact h
    · exact absurd h h2

end LiftCfg

end BridgePlan.HalfA

-- ===== GapRuns =====

/-!
# Two run starts inside `I_j` give `ε_i ≥ 1` (HIGHGAP l.63)

If `H_i = [0, h_i − 1]` (`h_i ≥ 2`), `H_j` is initial, `[0, N − m_j] ⊆ S_j` and `S_j` has at least four
run starts (`zruns (S j) 1 ≥ 4`, RUNTHREE through B2's `four_runs` and `runs_le_zruns`), then two run
starts `y` have `y − 1 ∈ I_j` (the others are `0` and the start `L_j − h_j + 1` of the top run). With a
point `y₁` of `S_j` preceded by `h_i − 1` missing positions of `I_j`, and another run start `y₀`, the
positions `y₁ − s` (`1 ≤ s < h_i`) and `y₀ − 1` are `h_i` distinct exits: `d_i ≥ h_i`.
-/

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem runstart_cases (j : Fin 3) (hIj : c.Init N j)
    (hfull : ∀ x, 0 ≤ x → x ≤ N - c.m j → x ∈ c.S j) {y : ℤ} (hy : y ∈ c.S j) (hy1 : y - 1 ∉ c.S j) :
    y = 0 ∨ y = c.L j - c.hc N j + 1 ∨ y - 1 ∈ c.Imid N j := by
  have hyr := c.sub j y hy
  by_cases h0 : y = 0
  · exact Or.inl h0
  have hlo : N - c.m j + 1 ≤ y - 1 := by
    by_contra h
    exact hy1 (hfull (y - 1) (by omega) (by omega))
  by_cases hhi : y - 1 ≤ c.L j - N - 1
  · exact Or.inr (Or.inr (by simp only [Imid, mem_Icc]; constructor <;> omega))
  · right; left
    have hmem : ∀ v, 0 ≤ v → v ≤ N → (v ∈ c.defic j 0 N ↔ c.L j - v ∈ c.S j) := by
      intro v h1 h2
      simp only [defic, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨x, hx, hxv⟩, -⟩; rwa [show c.L j - v = x by omega]
      · intro h; exact ⟨⟨c.L j - v, h, by ring⟩, h1, h2⟩
    have hv := (hmem (c.L j - y) (by omega) (by omega)).2 (by rwa [show c.L j - (c.L j - y) = y by ring])
    unfold Init at hIj
    rw [hIj, mem_Icc] at hv
    by_contra hne
    have hv1 : c.L j - y + 1 ∈ c.defic j 0 N := by rw [hIj, mem_Icc]; constructor <;> omega
    have hN' : c.L j - y + 1 ≤ N := by
      simp only [defic, mem_filter] at hv1; exact hv1.2.2
    exact hy1 (by have := (hmem _ (by omega) hN').1 hv1; rwa [show c.L j - (c.L j - y + 1) = y - 1 by ring] at this)

theorem gap_exits (i j k : Fin 3) (hjk : (j = i + 1 ∧ k = i + 2) ∨ (j = i + 2 ∧ k = i + 1))
    (hIi : c.Init N i) (h2 : 2 ≤ c.hc N i) (hIj : c.Init N j)
    (hfull : ∀ x, 0 ≤ x → x ≤ N - c.m j → x ∈ c.S j) (hruns : 4 ≤ zruns (c.S j) 1)
    {y₁ : ℤ} (hy₁ : y₁ ∈ c.S j)
    (hw : ∀ s, 1 ≤ s → s ≤ c.hc N i - 1 → y₁ - s ∉ c.S j ∧ y₁ - s ∈ c.Imid N j) :
    1 ≤ c.eps N i := by
  classical
  set RS := (c.S j).filter (fun y => y - 1 ∉ c.S j)
  set R' := RS.filter (fun y => y - 1 ∈ c.Imid N j)
  have hRS : 4 ≤ RS.card := hruns
  have hcov : RS ⊆ R' ∪ {0, c.L j - c.hc N j + 1} := by
    intro y hy
    have hy' := mem_filter.1 hy
    rcases runstart_cases j hIj hfull hy'.1 hy'.2 with h | h | h
    · simp [h]
    · simp [h]
    · exact mem_union_left _ (mem_filter.2 ⟨hy, h⟩)
  have hR' : 2 ≤ R'.card := by
    have := (card_le_card hcov).trans (card_union_le _ _)
    have := card_le_two (a := (0 : ℤ)) (b := c.L j - c.hc N j + 1)
    omega
  obtain ⟨y₀, hy₀, hne⟩ : ∃ y₀ ∈ R', y₀ ≠ y₁ := by
    by_contra h
    push Not at h
    have : R' ⊆ {y₁} := fun y hy => mem_singleton.2 (h y hy)
    have := card_le_card this
    simp at this; omega
  obtain ⟨⟨hy₀S, hy₀1⟩, hy₀I⟩ := mem_filter.1 hy₀ |>.imp_left mem_filter.1
  have hdef : ∀ s, 0 ≤ s → s ≤ c.hc N i - 1 → s ∈ c.defic i 0 N := fun s h1 h2' => by
    unfold Init at hIi; rw [hIi, mem_Icc]; exact ⟨h1, h2'⟩
  set U := insert (y₀ - 1) ((Icc 1 (c.hc N i - 1)).image (fun s => y₁ - s))
  have hnot : y₀ - 1 ∉ (Icc 1 (c.hc N i - 1)).image (fun s => y₁ - s) := by
    intro h
    simp only [mem_image, mem_Icc] at h
    obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := h
    by_cases hs : s = 1
    · subst hs; exact hne (by omega)
    · exact (hw (s - 1) (by omega) (by omega)).1 (by rwa [show y₁ - (s - 1) = y₀ by omega])
  have hUc : (U.card : ℤ) = c.hc N i := by
    rw [card_insert_of_notMem hnot, card_image_of_injective _ (fun a b h => by simpa using h),
      Int.card_Icc]
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]; ring
  have hU := (slack_cover (N := N) i j k hjk U (fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨hy₀I, hy₀1, 1, hdef 1 (by norm_num) (by omega), by rwa [show y₀ - 1 + 1 = y₀ by ring]⟩
    · simp only [mem_image, mem_Icc] at hx
      obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hx
      exact ⟨(hw s hs1 hs2).2, (hw s hs1 hs2).1, s, hdef s (by omega) hs2,
        by rwa [show y₁ - s + s = y₁ by ring]⟩)).1
  unfold eps; omega

end LiftCfg

end BridgePlan.HalfA

-- ===== GapWindow =====

/-!
# An empty window or many exits (HIGHGAP l.63, "each gap contributes its length truncated at `h − 1`")

In an interval `[a, b]` below a point `z` of `S`: either some point `y₁ ≤ z` of `S` has the `g` positions
below it missing and `≥ a`, or every missing position of `[a, b]` is followed by a point of `S` within
`g` steps.
-/

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

theorem window_or_many (S : Finset ℤ) {a b z g : ℤ} (hz : z ∈ S) (hbz : b < z) :
    (∃ y₁ ∈ S, y₁ ≤ z ∧ ∀ s, 1 ≤ s → s ≤ g → y₁ - s ∉ S ∧ a ≤ y₁ - s) ∨
      (∀ x ∈ Icc a b, x ∉ S → ∃ s, 1 ≤ s ∧ s ≤ g ∧ x + s ∈ S) := by
  classical
  by_cases h2 : ∀ x ∈ Icc a b, x ∉ S → ∃ s, 1 ≤ s ∧ s ≤ g ∧ x + s ∈ S
  · exact Or.inr h2
  left
  push Not at h2
  obtain ⟨x, hx, hxS, hgap⟩ := h2
  rw [mem_Icc] at hx
  have hne : (S.filter (fun y => x < y)).Nonempty := ⟨z, mem_filter.2 ⟨hz, by omega⟩⟩
  set y₁ := (S.filter (fun y => x < y)).min' hne
  have hy₁ : y₁ ∈ S ∧ x < y₁ := mem_filter.1 (min'_mem _ hne)
  have hmin : ∀ y ∈ S, x < y → y₁ ≤ y := fun y hy hxy => min'_le _ _ (mem_filter.2 ⟨hy, hxy⟩)
  have hfar : x + g < y₁ := by
    by_contra h
    push Not at h
    exact absurd (show x + (y₁ - x) ∈ S by rw [show x + (y₁ - x) = y₁ by ring]; exact hy₁.1)
      (hgap (y₁ - x) (by omega) (by omega))
  refine ⟨y₁, hy₁.1, hmin z hz (by omega), fun s hs1 hs2 => ⟨fun hm => ?_, by omega⟩⟩
  have := hmin _ hm (by omega); omega

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- Interval data of side `j` inside `I_j`: an essentially empty `[a, b]` (at most `b − a − 2N − 1`
points) below a point `z ≤ L_j − N − 1` of `S_j`. -/
def IntData (c : LiftCfg p) (N : ℤ) (j : Fin 3) (a b z : ℤ) : Prop :=
  N - c.m j + 1 ≤ a ∧ a ≤ b ∧ z ∈ c.S j ∧ b < z ∧ z ≤ c.L j - N - 1 ∧
    (((Icc a b).filter (· ∈ c.S j)).card : ℤ) + 2 * N + 2 ≤ b - a + 1

theorem hc_le (i : Fin 3) (hN0 : 0 ≤ N) : c.hc N i ≤ N + 1 := by
  have : c.defic i 0 N ⊆ Icc 0 N := fun v hv => by
    simp only [defic, mem_filter] at hv; exact mem_Icc.2 hv.2
  have h := card_le_card this
  rw [Int.card_Icc] at h
  have e : ((N + 1 - 0).toNat : ℤ) = N + 1 := by
    rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ N + 1 - 0)]; ring
  unfold hc
  have : ((c.defic i 0 N).card : ℤ) ≤ ((N + 1 - 0).toNat : ℤ) := by exact_mod_cast h
  omega

theorem missing_exits (i j k : Fin 3) (hjk : (j = i + 1 ∧ k = i + 2) ∨ (j = i + 2 ∧ k = i + 1))
    (hIi : c.Init N i) {a b z : ℤ} (hD : c.IntData N j a b z)
    (hall : ∀ x ∈ Icc a b, x ∉ c.S j → ∃ s, 1 ≤ s ∧ s ≤ c.hc N i - 1 ∧ x + s ∈ c.S j) :
    ∃ U : Finset ℤ, (∀ x ∈ U, x ∈ c.Imid N j ∧ x ∉ c.S j ∧ ∃ s ∈ c.defic i 0 N, x + s ∈ c.S j) ∧
      2 * N + 2 ≤ (U.card : ℤ) := by
  classical
  obtain ⟨ha, hab, hz, hbz, hzL, hcnt⟩ := hD
  refine ⟨(Icc a b).filter (· ∉ c.S j), fun x hx => ?_, ?_⟩
  · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨s, hs1, hs2, hs⟩ := hall x hx1 hx2
    rw [mem_Icc] at hx1
    refine ⟨by simp only [Imid, mem_Icc]; constructor <;> omega, hx2, s, ?_, hs⟩
    unfold Init at hIi; rw [hIi, mem_Icc]; constructor <;> omega
  · have := card_filter_add_card_filter_not (s := Icc a b) (· ∈ c.S j)
    have hI : ((Icc a b).card : ℤ) = b - a + 1 := by rw [Int.card_Icc]; omega
    omega

theorem exits_init (i j k : Fin 3) (hjk : (j = i + 1 ∧ k = i + 2) ∨ (j = i + 2 ∧ k = i + 1))
    (hN0 : 0 ≤ N) (hIi : c.Init N i) {a b z : ℤ} (hD : c.IntData N j a b z) :
    ∃ U : Finset ℤ, (∀ x ∈ U, x ∈ c.Imid N j ∧ x ∉ c.S j ∧ ∃ s ∈ c.defic i 0 N, x + s ∈ c.S j) ∧
      c.hc N i - 1 ≤ (U.card : ℤ) := by
  classical
  have hh := hc_le (c := c) (N := N) i hN0
  have hdef : ∀ s, 0 ≤ s → s ≤ c.hc N i - 1 → s ∈ c.defic i 0 N := fun s h1 h2' => by
    unfold Init at hIi; rw [hIi, mem_Icc]; exact ⟨h1, h2'⟩
  obtain ⟨ha, hab, hz, hbz, hzL, hcnt⟩ := hD
  rcases window_or_many (c.S j) (a := a) (g := c.hc N i - 1) hz hbz with ⟨y₁, hy₁, hy₁z, hw⟩ | hall
  · refine ⟨(Icc 1 (c.hc N i - 1)).image (fun s => y₁ - s), fun x hx => ?_, ?_⟩
    · simp only [mem_image, mem_Icc] at hx
      obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hx
      have := hw s hs1 hs2
      refine ⟨by simp only [Imid, mem_Icc]; constructor <;> omega, this.1, s, hdef s (by omega) hs2,
        by rwa [show y₁ - s + s = y₁ by ring]⟩
    · rw [card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]; omega
  · obtain ⟨U, hU, hUc⟩ := missing_exits i j k hjk hIi ⟨ha, hab, hz, hbz, hzL, hcnt⟩ hall
    exact ⟨U, hU, by omega⟩

theorem eps_of_window (i j k : Fin 3) (hjk : (j = i + 1 ∧ k = i + 2) ∨ (j = i + 2 ∧ k = i + 1))
    (hIi : c.Init N i) (h2 : 2 ≤ c.hc N i) (hIj : c.Init N j)
    (hfull : ∀ x, 0 ≤ x → x ≤ N - c.m j → x ∈ c.S j) (hruns : 4 ≤ zruns (c.S j) 1)
    (hN0 : 0 ≤ N) {a b z : ℤ} (hD : c.IntData N j a b z) : 1 ≤ c.eps N i := by
  have hh := hc_le (c := c) (N := N) i hN0
  obtain ⟨ha, hab, hz, hbz, hzL, hcnt⟩ := hD
  rcases window_or_many (c.S j) (a := a) (g := c.hc N i - 1) hz hbz with ⟨y₁, hy₁, hy₁z, hw⟩ | hall
  · exact gap_exits i j k hjk hIi h2 hIj hfull hruns hy₁ fun s h1 h2' => ⟨(hw s h1 h2').1,
      by have := hw s h1 h2'; simp only [Imid, mem_Icc]; constructor <;> omega⟩
  · obtain ⟨U, hU, hUc⟩ := missing_exits i j k hjk hIi ⟨ha, hab, hz, hbz, hzL, hcnt⟩ hall
    have := (slack_cover i j k hjk U hU).1
    unfold eps; omega

end LiftCfg

end BridgePlan.HalfA

-- ===== GapPosFinish =====

/-!
# HIGHGAP, positive `q`: the two other sides coincide (HIGHGAP l.53, finite form)

After `highgap_pos`: all `ε = 0`, all `H = [0, h − 1]`, equal diameters, `d = h − 1`. Seen from side
`i`, the `h − 1` exits of `S_i` fill the slack of both `d_{i+1}` and `d_{i+2}`, so the reflections of
`S_{i+1}` and `S_{i+2}` agree on `I_i`; with equal low parts and tips the two sides are equal,
excluded by the corrections (`E = 0`).
-/

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem sides_equal_int (hN : c.Cut N) (i : Fin 3) (hL : c.L (i + 1) = c.L (i + 2))
    (hs1 : c.sig (i + 1) = 0) (hs2 : c.sig (i + 2) = 0)
    (hlow : ∀ x, c.qp ≤ x → x ≤ N - c.m (i + 1) → (x ∈ c.S (i + 1) ↔ x ∈ c.S (i + 2)))
    (hhigh : c.defic (i + 1) 0 N = c.defic (i + 2) 0 N)
    (hint : ∀ x ∈ c.Imid N (i + 1), x ∈ c.S (i + 1) ↔ x ∈ c.S (i + 2)) : c.S (i + 1) = c.S (i + 2) := by
  have e11 := fin3_11 i; have e12 := fin3_12 i; have e21 := fin3_21 i; have e22 := fin3_22 i
  have hmem : ∀ j, ∀ x, c.L j - N ≤ x → x ≤ c.L j → (x ∈ c.S j ↔ c.L j - x ∈ c.defic j 0 N) := by
    intro j x h1 h2
    simp only [defic, mem_filter, mem_image]
    constructor
    · intro hx; exact ⟨⟨x, hx, rfl⟩, by omega, by omega⟩
    · rintro ⟨⟨y, hy, hyx⟩, -⟩; rwa [show x = y by omega]
  ext x
  by_cases hxr : x < 0 ∨ c.L (i + 1) < x
  · constructor
    · intro hx; have := c.sub _ x hx; omega
    · intro hx; have := c.sub _ x hx; omega
  push Not at hxr
  obtain ⟨hx0, hxL⟩ := hxr
  by_cases hxq : x ≤ c.q
  · have hq0 : 0 ≤ c.q := le_trans hx0 hxq
    have k2 := sig_zero_iff hq0 (i + 2) hs2 (c.q - x) (by omega) (by omega)
    have k1 := sig_zero_iff hq0 (i + 1) hs1 x hx0 hxq
    rw [e21, e22] at k2; rw [e11, e12] at k1
    rw [show c.q - (c.q - x) = x by ring] at k2
    rw [k1]; constructor
    · intro h1 h2; exact (k2.1 h2) h1
    · intro h1; by_contra h2; exact h1 ((k2.2 h2))
  · push Not at hxq
    have hqp : c.qp ≤ x := by unfold qp; omega
    by_cases hxlow : x ≤ N - c.m (i + 1)
    · exact hlow x hqp hxlow
    · push Not at hxlow
      by_cases hxhi : c.L (i + 1) - N ≤ x
      · rw [hmem (i + 1) x hxhi hxL, hmem (i + 2) x (by rw [← hL]; exact hxhi) (by rw [← hL]; exact hxL),
          hhigh, hL]
      · push Not at hxhi
        exact hint x (by simp only [Imid, mem_Icc]; constructor <;> omega)

theorem pos_interior (i : Fin 3) (hL : c.L (i + 1) = c.L (i + 2))
    (hH : c.defic (i + 1) 0 N = c.defic (i + 2) 0 N) (U : Finset ℤ)
    (hU : ∀ x ∈ U, x ∈ c.Imid N i ∧ x ∉ c.S i ∧ ∃ s ∈ c.defic (i + 1) 0 N, x + s ∈ c.S i)
    (h1 : c.dd N (i + 1) ≤ U.card) (h2 : c.dd N (i + 2) ≤ U.card) :
    ∀ y ∈ c.Imid N (i + 1), y ∈ c.S (i + 1) ↔ y ∈ c.S (i + 2) := by
  have A := (slack_cover (i + 1) i (i + 2) (Or.inr ⟨(fin3_12 i).symm, (fin3_11 i).symm⟩) U hU).2 h1
  have B := (slack_cover (i + 2) i (i + 1) (Or.inl ⟨(fin3_21 i).symm, (fin3_22 i).symm⟩) U
    (fun x hx => by rw [← hH]; exact hU x hx)).2 h2
  intro y hy
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  have hmi : c.m i = c.q' - c.L i := rfl
  have hm1 : c.m (i + 1) = c.q' - c.L (i + 1) := rfl
  have hx : p + c.q - c.L (i + 2) - y ∈ c.Imid N i := by
    simp only [Imid, mem_Icc] at hy ⊢; rw [hmi]; rw [hm1] at hy; constructor <;> omega
  have a := A _ hx; have b := B _ hx
  rw [show p + c.q - c.L (i + 2) - (p + c.q - c.L (i + 2) - y) = y by ring] at b
  rw [show p + c.q - c.L (i + 1) - (p + c.q - c.L (i + 2) - y) = y by rw [hL]; ring] at a
  rw [b, a]

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

open LowDensity Finset

/-- **HIGHGAP, positive `q`** (l.42–53, finite form): with an exact sparse cut, the path counts
`ε ≥ 0`, `ε ≥ 1` for non-initial tips, and interval data on every side, `q > 0` is impossible. -/
theorem highgap_pos_contra (hL3 : LossGeThreeStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C)
    (N : ℤ) (hN : c.Cut N) (hsp : c.Sparse N) (hq : 0 < c.q) (hpath : ∀ i, 0 ≤ c.eps N i)
    (hnc : ∀ i, ¬ c.Init N i → 1 ≤ c.eps N i) (hdata : ∀ j, ∃ a b z, c.IntData N j a b z) : False := by
  obtain ⟨-, hsig, hPp, -, hbg, -, -, hhc, hh2, hD⟩ := highgap_pos hL3 hE c hc hr N hN hsp hq hpath
  have hee := (odd_D_of_lift hE c hc (by omega)).2
  have b0 := hbg 0; have b1 := hbg 1; have b2 := hbg 2
  unfold LiftCfg.bg at b0 b1 b2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at b0 b1 b2
  have p0 := hpath 0; have p1 := hpath 1; have p2 := hpath 2
  have e0 := hee 0; have e1 := hee 1; have e2 := hee 2
  have heps : ∀ i, c.eps N i = 0 := by intro i; fin_cases i <;> simp <;> omega
  have hinit : ∀ i, c.Init N i := fun i => by
    by_contra h; have := hnc i h; have := heps i; omega
  have hN0 : 0 ≤ N := by have := hN.hDnn 0; have := hN.hD 0; have := LiftCfg.aa_nonneg (c := c); omega
  have hL : c.L 1 = c.L 2 := by
    have := hD 1; have := hD 2; unfold LiftCfg.D at *; omega
  have hH : c.defic 1 0 N = c.defic 2 0 N := by
    have h1 := hinit 1; have h2 := hinit 2
    unfold LiftCfg.Init at h1 h2; rw [h1, h2, hhc 1, hhc 2]
  have hdd : ∀ i, c.dd N i = c.hc N 0 - 1 := fun i => by
    have := heps i; have := hhc i; unfold LiftCfg.eps at *; omega
  obtain ⟨a, b, z, hdat⟩ := hdata 0
  obtain ⟨U, hU, hUc⟩ := LiftCfg.exits_init (N := N) 1 0 2 (Or.inr ⟨by decide, by decide⟩) hN0 (hinit 1) hdat
  have hint := LiftCfg.pos_interior (N := N) 0 hL hH U hU (by rw [hdd]; rw [hhc 1] at hUc; omega)
    (by rw [hdd]; rw [hhc 1] at hUc; omega)
  have full : ∀ j, ∀ x, c.qp ≤ x → x ≤ N - c.m j → x ∈ c.S j := by
    intro j x h1 h2; by_contra hx
    have := card_pos.2 ⟨x, (by simp only [mem_filter, mem_Icc]; exact ⟨⟨h1, h2⟩, hx⟩ :
      x ∈ (Icc c.qp (N - c.m j)).filter (· ∉ c.S j))⟩
    have h0 := hPp j
    unfold LiftCfg.Pp LiftCfg.holes at h0; omega
  have hm : c.m 1 = c.m 2 := by unfold LiftCfg.m; rw [hL]
  have hsame := LiftCfg.sides_equal_int hN 0 hL (hsig 1) (hsig 2)
    (fun x h1 h2 => ⟨fun _ => full 2 x h1 (by rw [← hm]; exact h2), fun _ => full 1 x h1 h2⟩) hH hint
  have ee : ∀ i, c.ee i = 0 := by intro i; fin_cases i <;> simp <;> omega
  exact corrections_contra hE c hc (by omega) 0 hsame (Or.inl ⟨ee 1, ee 2⟩)

end BridgePlan.HalfA

namespace BridgePlan.HalfA

open LowDensity Finset

/-- **HIGHGAP, negative `q`** (l.57–63, finite form): with an exact sparse cut, the path counts,
interval data and at least four run starts on every side, `q < 0` is impossible. -/
theorem highgap_neg_contra (hL3 : LossGeThreeStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C)
    (N : ℤ) (hN : c.Cut N) (hsp : c.Sparse N) (hq : c.q < 0) (hpath : ∀ i, 0 ≤ c.eps N i)
    (hnc : ∀ i, ¬ c.Init N i → 1 ≤ c.eps N i) (hdata : ∀ j, ∃ a b z, c.IntData N j a b z)
    (hruns : ∀ j, 4 ≤ zruns (c.S j) 1) : False := by
  have hen := (odd_D_of_lift hE c hc (by omega)).2
  obtain ⟨i0, hi0⟩ := LiftCfg.exists_max c
  have h3 := LiftCfg.Fs_ge_three hN i0 (lastHoleLift_proved hL3 p A B C c hE hc hr i0 hi0)
  have hN0 : 0 ≤ N := by have := hN.hDnn 0; have := hN.hD 0; have := LiftCfg.aa_nonneg (c := c); omega
  refine LiftCfg.highgap_neg_core hN hsp hq hpath hen ⟨i0, h3⟩ hnc (fun i j hji hIi h2 hIj hPj => ?_)
  have full : ∀ x, 0 ≤ x → x ≤ N - c.m j → x ∈ c.S j := by
    intro x h1 h2; by_contra hx
    have hqp : c.qp = 0 := by unfold LiftCfg.qp; omega
    have := card_pos.2 ⟨x, (by simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, h2⟩, hx⟩ :
      x ∈ (Icc c.qp (N - c.m j)).filter (· ∉ c.S j))⟩
    unfold LiftCfg.Pp LiftCfg.holes at hPj; omega
  obtain ⟨a, b, z, hdat⟩ := hdata j
  have hjk : (j = i + 1 ∧ i + 2 = i + 2) ∨ (j = i + 2 ∧ i + 1 = i + 1) ∨ j = i := by
    fin_cases i <;> fin_cases j <;> simp
  rcases hjk with ⟨h, -⟩ | ⟨h, -⟩ | h
  · exact LiftCfg.eps_of_window i j (i + 2) (Or.inl ⟨h, rfl⟩) hIi h2 hIj full (hruns j) hN0 hdat
  · exact LiftCfg.eps_of_window i j (i + 1) (Or.inr ⟨h, rfl⟩) hIi h2 hIj full (hruns j) hN0 hdat
  · exact absurd h hji

end BridgePlan.HalfA
