import P.Bridge.Finite.EO3b

/-!
# Prop E0 (b), odd case, two missing residues, `g₀ = gcd(δ, m) > 1`: classes (w4b l.861–864)

With the single end `s` and `α = s mod g₀`: every class modulo `g₀` other than `α` that meets `Λ` is
full (`EO.full_cls`, by the orbits of `+δ`), the class `α` is partial; with `h = m/g₀` (odd, `≥ 3`),
`f` full classes and `t` points in `α`: `a = f h + t`, so `g₀ = 2f + 1` (`EO.cls_count`). Two full
classes add into a class of `Λ`: otherwise their `2h − 1` integer sums in `h` residues outside `Λ`
exceed `β₂ ≤ 1` (`EO.FF`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace EO

variable {m a b : ℤ} {A B : Finset ℤ} (h : EO m a b A B)
include h

/-- Classes other than that of the end are full. -/
theorem full_cls {δ s : ℤ} (hδ : 0 < δ) (hs : ∀ e ∈ cends (resid (A ∪ B) m) m δ, e = s)
    {x : ℤ} (hx : x ∈ resid (A ∪ B) m)
    (hxs : x % (Int.gcd δ m : ℤ) ≠ s % (Int.gcd δ m : ℤ)) {y : ℤ} (hy0 : 0 ≤ y) (hym : y < m)
    (hyx : y % (Int.gcd δ m : ℤ) = x % (Int.gcd δ m : ℤ)) : y ∈ resid (A ∪ B) m := by
  have hm0 := h.mpos
  set g0 : ℤ := (Int.gcd δ m : ℤ)
  have hg0δ : g0 ∣ δ := Int.gcd_dvd_left _ _
  have hg0m : g0 ∣ m := Int.gcd_dvd_right _ _
  obtain ⟨j, hj⟩ := orbit_reach (d := δ) hm0 (show g0 ∣ y - x from Int.ModEq.dvd hyx.symm)
  rw [Int.emod_eq_of_lt hy0 hym] at hj
  rw [← hj]
  by_contra hc
  obtain ⟨i, -, hi⟩ := orbit_end hm0 (fun v hv => resid_bd hm0 hv) j x hx hc
  have hsi := hs _ hi
  apply hxs
  rw [← hsi, Int.emod_emod_of_dvd _ hg0m]
  obtain ⟨u, hu⟩ := hg0δ
  rw [hu, show x + (i : ℤ) * (g0 * u) = x + g0 * (i * u) by ring, Int.add_mul_emod_self_left]

variable {q q' : ℤ} (hqb : 0 ≤ q ∧ q < m) (hq'b : 0 ≤ q' ∧ q' < m) (hqq' : q ≠ q')
  (hq : q ∉ resid ((A ∪ B) + (A ∪ B)) m) (hq' : q' ∉ resid ((A ∪ B) + (A ∪ B)) m)
  (hD2 : ((resid ((A ∪ B) + (A ∪ B)) m).card : ℤ) = 2 * a - 1)
include hqb hq'b hqq' hq hq' hD2

/-- Two full classes add into a class of `Λ`. -/
theorem FF {g0 : ℤ} (hg0 : 0 < g0) (hg0m : g0 ∣ m) (h3 : 3 ≤ m / g0) {X Y : ℤ}
    (hX : X ∈ resid (A ∪ B) g0) (hY : Y ∈ resid (A ∪ B) g0)
    (hXf : (((resid (A ∪ B) m).filter (fun x => x % g0 = X)).card : ℤ) = m / g0)
    (hYf : (((resid (A ∪ B) m).filter (fun x => x % g0 = Y)).card : ℤ) = m / g0) :
    (X + Y) % g0 ∈ resid (A ∪ B) g0 := by
  have hm0 := h.mpos
  by_contra hc
  have b1 := betaOne (A := A ∪ B) (B := A ∪ B) hm0 hg0 hg0m (Int.emod_nonneg (X + Y) hg0.ne')
    (Int.emod_lt_of_pos _ hg0) hc hc
  have f1 := fibreT (A := A ∪ B) (B := A ∪ B) (n := m) hg0m hX hY
  rw [union_self] at b1
  have hcnt := h.count
  omega

set_option maxHeartbeats 1600000 in
/-- The class data: `h = m/g₀ ≥ 3`, full classes off `α`, `1 ≤ |Λ_α| < h`, `g₀ = 2f + 1`. -/
theorem cls_data {s : ℤ} (hs : ∀ e ∈ cends (resid (A ∪ B) m) m ((q' - q) % m), e = s)
    (hsΛ : s ∈ cends (resid (A ∪ B) m) m ((q' - q) % m))
    (hg2 : 2 ≤ (Int.gcd ((q' - q) % m) m : ℤ)) :
    3 ≤ m / (Int.gcd ((q' - q) % m) m : ℤ) ∧
    s % (Int.gcd ((q' - q) % m) m : ℤ) ∈ resid (A ∪ B) (Int.gcd ((q' - q) % m) m : ℤ) ∧
    (∀ X ∈ resid (A ∪ B) (Int.gcd ((q' - q) % m) m : ℤ),
      X ≠ s % (Int.gcd ((q' - q) % m) m : ℤ) →
      (((resid (A ∪ B) m).filter (fun x => x % (Int.gcd ((q' - q) % m) m : ℤ) = X)).card : ℤ) =
        m / (Int.gcd ((q' - q) % m) m : ℤ)) ∧
    (Int.gcd ((q' - q) % m) m : ℤ) =
      2 * (((resid (A ∪ B) (Int.gcd ((q' - q) % m) m : ℤ)).card : ℤ) - 1) + 1 := by
  have hm0 := h.mpos; have hm := h.hm
  set δ := (q' - q) % m with hδ
  have hδ0 : 0 < δ := h.δpos hqb hq'b hqq' hq hq' hD2
  have hδm : δ < m := Int.emod_lt_of_pos _ hm0
  set g0 : ℤ := (Int.gcd δ m : ℤ) with hg0
  have hg0pos : 0 < g0 := by omega
  have hg0m : g0 ∣ m := Int.gcd_dvd_right _ _
  have hg0δ : g0 ∣ δ := Int.gcd_dvd_left _ _
  have hg0le : g0 ≤ δ := Int.le_of_dvd hδ0 hg0δ
  obtain ⟨hh, hhh⟩ := hg0m
  have hh0 : 0 < hh := by
    rcases lt_trichotomy hh 0 with h' | h' | h'
    · nlinarith
    · rw [h', mul_zero] at hhh; omega
    · exact h'
  have hmh : m / g0 = hh := by rw [hhh]; exact Int.mul_ediv_cancel_left _ (by omega)
  have hh3 : 3 ≤ hh := by
    have hh2 : 2 ≤ hh := by
      by_contra hc; have : hh = 1 := by omega
      rw [this, mul_one] at hhh; omega
    by_contra hc; have : hh = 2 := by omega
    rw [this] at hhh; omega
  have hg0m : g0 ∣ m := ⟨hh, hhh⟩
  set Λ := resid (A ∪ B) m with hΛ
  have hΛb : ∀ x ∈ Λ, 0 ≤ x ∧ x < m := fun x hx => resid_bd hm0 hx
  have hU : resid Λ g0 = resid (A ∪ B) g0 := resid_resid _ hg0m
  set U := resid (A ∪ B) g0 with hUdef
  set α := s % g0 with hα
  have hsΛ' : s ∈ Λ := (mem_filter.1 hsΛ).1
  have hαU : α ∈ U := by rw [← hU]; exact mem_resid.2 ⟨s, hsΛ', rfl⟩
  have hcl := fun (c : ℤ) (hc0 : 0 ≤ c) (hc1 : c < g0) =>
    card_class (l := m) hg0pos hh0 hhh hc0 hc1
  -- full classes
  have hfull : ∀ X ∈ U, X ≠ α → ((Λ.filter (fun x => x % g0 = X)).card : ℤ) = hh := by
    intro X hX hXα
    rw [← hU] at hX
    obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
    have hsub : (Ico 0 m).filter (fun r => r % g0 = x % g0) ⊆ Λ.filter (fun z => z % g0 = x % g0) := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
      obtain ⟨h0', h1'⟩ := mem_Ico.1 hr1
      exact mem_filter.2 ⟨h.full_cls hδ0 hs hx hXα h0' h1' hr2, hr2⟩
    have hsub2 : Λ.filter (fun z => z % g0 = x % g0) ⊆ (Ico 0 m).filter (fun r => r % g0 = x % g0) :=
      fun z hz => mem_filter.2 ⟨mem_Ico.2 (hΛb z (mem_filter.1 hz).1), (mem_filter.1 hz).2⟩
    have c1 := card_le_card hsub; have c2 := card_le_card hsub2
    have := hcl (x % g0) (Int.emod_nonneg _ hg0pos.ne') (Int.emod_lt_of_pos _ hg0pos)
    omega
  -- the partial class
  have hαc : ((Λ.filter (fun x => x % g0 = α)).card : ℤ) ≤ hh - 1 := by
    have hn : (s + δ) % m ∉ Λ := (mem_filter.1 hsΛ).2
    have hnc : (s + δ) % m ∈ (Ico 0 m).filter (fun r => r % g0 = α) := by
      refine mem_filter.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩, ?_⟩
      rw [Int.emod_emod_of_dvd _ hg0m]
      obtain ⟨u, hu⟩ := hg0δ
      rw [hu, show s + g0 * u = s + g0 * u by ring, Int.add_mul_emod_self_left]
    have hsub : Λ.filter (fun x => x % g0 = α) ⊆ ((Ico 0 m).filter (fun r => r % g0 = α)).erase
        ((s + δ) % m) := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      exact mem_erase.2 ⟨fun e => hn (e ▸ hz1), mem_filter.2 ⟨mem_Ico.2 (hΛb z hz1), hz2⟩⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hnc] at this
    have := hcl α (Int.emod_nonneg _ hg0pos.ne') (Int.emod_lt_of_pos _ hg0pos)
    have : 1 ≤ ((Ico 0 m).filter (fun r => r % g0 = α)).card := card_pos.2 ⟨_, hnc⟩
    push_cast at *; omega
  have hα1 : 1 ≤ ((Λ.filter (fun x => x % g0 = α)).card : ℤ) := by
    have : 0 < (Λ.filter (fun x => x % g0 = α)).card := card_pos.2 ⟨s, mem_filter.2 ⟨hsΛ', rfl⟩⟩
    omega
  -- the count `a = (|U| − 1) h + t`
  have hsum : (Λ.card : ℤ) = ∑ c ∈ U, ((Λ.filter (fun x => x % g0 = c)).card : ℤ) := by
    have := card_eq_sum_card_fiberwise (s := Λ) (t := U) (f := fun x => x % g0)
      (fun x hx => by rw [← hU]; exact mem_resid.2 ⟨x, hx, rfl⟩)
    exact_mod_cast this
  rw [← sum_erase_add _ _ hαU, sum_congr rfl (fun c hc => hfull c (mem_of_mem_erase hc)
    (ne_of_mem_erase hc)), sum_const, nsmul_eq_mul, card_erase_of_mem hαU] at hsum
  have hU1 : 1 ≤ U.card := card_pos.2 ⟨α, hαU⟩
  push_cast [Nat.cast_sub hU1] at hsum
  have hΛc := h.Λcard
  refine ⟨by rw [hmh]; exact hh3, hαU, fun X hX hXα => by rw [hmh]; exact hfull X hX hXα, ?_⟩
  -- `(g₀ − 2(|U| − 1)) h = 2t + 1`
  set t := ((Λ.filter (fun x => x % g0 = α)).card : ℤ)
  set c := g0 - 2 * ((U.card : ℤ) - 1)
  have hct : c * hh = 2 * t + 1 := by
    have : g0 * hh = 2 * (((U.card : ℤ) - 1) * hh + t) + 1 := by rw [← hhh]; linarith
    simp only [c]; nlinarith
  have hc1 : c = 1 := by
    rcases lt_trichotomy c 1 with h' | h' | h'
    · have : c * hh ≤ 0 * hh := mul_le_mul_of_nonneg_right (by omega) hh0.le
      omega
    · exact h'
    · have : 2 * hh ≤ c * hh := mul_le_mul_of_nonneg_right (by omega) hh0.le
      omega
  simp only [c] at hc1; omega

end EO

end BridgePlan.Finite
