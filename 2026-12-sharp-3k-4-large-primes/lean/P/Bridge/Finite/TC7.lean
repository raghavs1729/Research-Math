import P.Bridge.Finite.TC6

/-!
# THRESHOLD's integer consequence: the critical aperiodic case, `h = 2` (w4.tex `lem:thcrit`)

When two full classes add outside `U`, `h = 2`; then `k = m/2 ≥ u + 1 ≥ 2|U|`, so `|2U| = 2|U| − 1 < k`.
Kemperman's theorem on `(U, U)` in `ℤ/k` (critical, `2α` uniquely represented): an elementary pair is a
progression (positions; types (III), (IV) are excluded by `|2U| < k` and the uniqueness); a
quasi-period `k₂` has its exceptional class at `α` (else `2α = (α + k₂) + (α − k₂)`), so `P` is full
modulo `k₂` outside one class and the quotient test (`qtest`, `η = 0`) gives a height (`TK.h2case`).
`TC.crit`: `|D| ≠ 2u − 1`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace TK

variable {m a k α : ℤ} {A : Finset ℤ} (h : TK m a k α A)
include h

theorem h0U : (0 : ℤ) ∈ resid A k := mem_resid.2 ⟨0, h.tc.h0, by simp⟩

theorem U2 : 2 ≤ (resid A k).card := by
  by_contra hc; push Not at hc
  have hz := le_one_zero h.h0U (by omega)
  have : k ∣ A.gcd id := Finset.dvd_gcd (fun x hx =>
    Int.dvd_of_emod_eq_zero (hz (x % k) (mem_resid.2 ⟨x, hx, rfl⟩)))
  rw [h.tc.hgcd] at this
  have := Int.le_of_dvd one_pos this; have := h.hk2; omega

set_option maxHeartbeats 1600000 in
/-- The case `h = 2`. -/
theorem h2case (hKem : KempermanHyp) (hQL : QuotLemmaHyp) (hTS : TwoSingHyp) (hh2 : m / k = 2) :
    False := by
  have hk0 := h.kpos; have hm0 := h.mpos; have hm2 := h.tc.hm2; have hPc := h.tc.Pcard
  have hαb := resid_bd hk0 h.hα
  have hαk : α % k = α := Int.emod_eq_of_lt hαb.1 hαb.2
  -- `u ≥ 2|(resid A k)| − 1`, so `|2U| < k`
  have hsumP : ((resid A m).card : ℤ) = ∑ X ∈ (resid A k), (((resid A m).filter (fun x => x % k = X)).card : ℤ) := by
    have := card_eq_sum_card_fiberwise (s := resid A m) (t := (resid A k)) (f := fun x => x % k)
      (fun x hx => by rw [← resid_resid A h.hkd]; exact mem_resid.2 ⟨x, hx, rfl⟩)
    exact_mod_cast this
  rw [← sum_erase_add _ _ h.hα, sum_congr rfl (fun X hX => by
    rw [h.fullX (mem_of_mem_erase hX) (ne_of_mem_erase hX), hh2]), sum_const, nsmul_eq_mul,
    card_erase_of_mem h.hα] at hsumP
  have hα1 : 1 ≤ (((resid A m).filter (fun x => x % k = α)).card : ℤ) := by
    have : α ∈ resid (resid A m) k := by rw [resid_resid A h.hkd]; exact h.hα
    obtain ⟨x, hx, e⟩ := mem_resid.1 this
    have := card_pos.2 ⟨x, (by rw [mem_filter]; exact ⟨hx, e⟩ : x ∈ (resid A m).filter (fun x => x % k = α))⟩
    omega
  have hU1 : 1 ≤ (resid A k).card := card_pos.2 ⟨α, h.hα⟩
  push_cast [Nat.cast_sub hU1] at hsumP
  have hkm : m = 2 * k := by have := h.nk; rw [hh2] at this; exact this
  have hUk : 2 * ((resid A k).card : ℤ) ≤ k := by omega
  have hcr := h.hcr
  have hWk : ((resid ((resid A k) + (resid A k)) k).card : ℤ) < k := by omega
  have hU2 := h.U2
  have hsub : ∀ g, 2 ≤ g → g ∣ k → (∀ x ∈ (resid A k) ∪ (resid A k), x % g = 0) → False := by
    intro g hg hgk hall
    have : g ∣ A.gcd id := Finset.dvd_gcd (fun x hx => by
      have := hall (x % k) (mem_union.2 (Or.inl (mem_resid.2 ⟨x, hx, rfl⟩)))
      rw [Int.emod_emod_of_dvd _ hgk] at this
      exact Int.dvd_of_emod_eq_zero this)
    rw [h.tc.hgcd] at this
    have := Int.le_of_dvd one_pos this; omega
  rcases hKem k (resid A k) (resid A k) hk0 (fun x hx => resid_bd hk0 hx) (fun x hx => resid_bd hk0 hx) ⟨α, h.hα⟩
      ⟨α, h.hα⟩ (by omega) (Or.inr ⟨α, h.hα, α, h.hα, h.uqU⟩) with
    hE | ⟨k2, hk22, hk2k, hk2d, x0', hx0', y0', hy0', fU, fV, hcr2, huq2⟩
  · exact h.tc.noRes hk0 h.hkd (elem_gen hk0 (fun x hx => resid_bd hk0 hx)
      (fun x hx => resid_bd hk0 hx) h.h0U h.h0U hU2 hU2 hsub (by omega) hWk
      (fun ⟨_, h'⟩ => by
        obtain ⟨X', hX', Y', hY', hne, e⟩ := h' α h.hα α h.hα
        exact hne (h.uqU X' hX' Y' hY' e).1) hE)
  have hk20 : 0 < k2 := by omega
  have hk2m : k2 ∣ m := dvd_trans hk2d h.hkd
  -- the exceptional class is that of `α`
  have halign : ∀ z0 : ℤ, (∀ x ∈ (resid A k), x % k2 ≠ z0 % k2 → ∀ x', 0 ≤ x' → x' < k → x' % k2 = x % k2 →
      x' ∈ (resid A k)) → α % k2 = z0 % k2 := by
    intro z0 fZ
    by_contra hne
    set α1 := (α + k2) % k
    set α2 := (α - k2) % k
    have h1 : α1 ∈ (resid A k) := fZ α h.hα hne α1 (Int.emod_nonneg _ hk0.ne') (Int.emod_lt_of_pos _ hk0)
      (by rw [Int.emod_emod_of_dvd _ hk2d, Int.add_emod_right])
    have h2 : α2 ∈ (resid A k) := fZ α h.hα hne α2 (Int.emod_nonneg _ hk0.ne') (Int.emod_lt_of_pos _ hk0)
      (by rw [Int.emod_emod_of_dvd _ hk2d, Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod])
    have e : (α1 + α2) % k = (α + α) % k := by
      have : α1 + α2 ≡ α + α [ZMOD k] :=
        calc α1 + α2 ≡ (α + k2) + (α - k2) [ZMOD k] := (Int.mod_modEq _ k).add (Int.mod_modEq _ k)
          _ = α + α := by ring
      exact this
    have := (h.uqU α1 h1 α2 h2 e).1
    have hd : k ∣ k2 := by
      have e2 : α + k2 ≡ α [ZMOD k] := by
        show (α + k2) % k = α % k; rw [hαk]; exact this
      have := Int.ModEq.dvd e2.symm; simpa using this
    have := Int.le_of_dvd hk20 hd; omega
  have hax := halign x0' fU
  have hay := halign y0' fV
  -- full classes modulo `k₂`
  have hfull2 : ∀ (z0 : ℤ), α % k2 = z0 % k2 → (∀ x ∈ (resid A k), x % k2 ≠ z0 % k2 → ∀ x', 0 ≤ x' → x' < k →
      x' % k2 = x % k2 → x' ∈ (resid A k)) → ∀ X ∈ resid A k2, X ≠ z0 % k2 →
      m / k2 - (((resid A m).filter (fun x => x % k2 = X)).card : ℤ) ≤ 0 := by
    intro z0 hz0 fZ X hX hXz
    have hsub2 : (Ico 0 m).filter (fun r => r % k2 = X) ⊆ (resid A m).filter (fun x => x % k2 = X) := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
      obtain ⟨h0', h1'⟩ := mem_Ico.1 hr1
      refine mem_filter.2 ⟨?_, hr2⟩
      rw [← resid_resid A hk2d] at hX
      obtain ⟨w, hw, ew⟩ := mem_resid.1 hX
      have hrk : r % k ∈ (resid A k) := fZ w hw (by rw [ew]; exact hXz) (r % k) (Int.emod_nonneg _ hk0.ne')
        (Int.emod_lt_of_pos _ hk0) (by rw [Int.emod_emod_of_dvd _ hk2d, hr2, ew])
      rw [← resid_resid A h.hkd] at hrk
      obtain ⟨x, hx, ex⟩ := mem_resid.1 hrk
      apply h.hfull x hx _ r h0' h1' ex.symm
      intro hxα
      apply hXz
      rw [← hr2, ← Int.emod_emod_of_dvd r hk2d, ← ex, hxα, hz0]
    have hcl := card_class (l := m) hk20 (Int.ediv_pos_of_pos_of_dvd hm0 hk20.le hk2m)
      (Int.mul_ediv_cancel' hk2m).symm (resid_bd hk20 hX).1 (resid_bd hk20 hX).2
    have := card_le_card hsub2
    omega
  obtain ⟨q2, hq2⟩ := hk2d
  have hq22 : 2 ≤ q2 := by
    by_contra hc; push Not at hc
    have : k ≤ k2 := by
      rcases lt_trichotomy q2 1 with h' | h' | h'
      · have : q2 ≤ 0 := by omega
        nlinarith
      · rw [hq2, h', mul_one]
      · omega
    omega
  have hmk2 : m / k2 = 2 * q2 := by
    rw [hkm, hq2, show 2 * (k2 * q2) = k2 * (2 * q2) by ring]
    exact Int.mul_ediv_cancel_left _ (by omega)
  have hk2d : k2 ∣ k := ⟨q2, hq2⟩
  rw [resid_resid A hk2d, resid_add] at hcr2
  have h0P : (0 : ℤ) ∈ resid A m := (h.tc.memP).2 ⟨h.tc.h0, by omega⟩
  have hβ1 := h.β1
  have hR := qtest (A := A) (B := A) (n := m) (K := k2) (α := x0' % k2) (β' := y0' % k2)
    (ηA := 0) (ηB := 0) (k := 0) hQL hTS hm0 hk22 hk2m h0P h0P h.tc.hgenP
    (by rw [← resid_resid A hk2d]; exact mem_resid.2 ⟨x0', hx0', rfl⟩)
    (by rw [← resid_resid A hk2d]; exact mem_resid.2 ⟨y0', hy0', rfl⟩)
    (hfull2 x0' hax fU) (hfull2 y0' hay fV) hcr2
    (by
      intro X hX Y hY e
      rw [← resid_resid A hk2d] at hX hY
      obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
      obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
      exact huq2 x hx y hy (by rw [Int.add_emod, e, ← Int.add_emod]))
    (by rw [union_self]; omega) (by omega) le_rfl le_rfl (by rw [union_self]; omega)
    (by rw [union_self]; omega)
  exact h.tc.noRes hk20 hk2m hR

end TK

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

/-- **The critical aperiodic case** (`lem:thcrit`): `|D| ≠ 2u − 1`. -/
theorem crit (hK : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp) (hTS : TwoSingHyp)
    (hD : ((resid (A + A) m).card : ℤ) = 2 * a - 3) : False := by
  obtain ⟨k, α, hk⟩ := h.crit_data hK hKem hD
  by_cases hcl : ∀ X ∈ resid A k, X ≠ α → ∀ Y ∈ resid A k, Y ≠ α → (X + Y) % k ∈ resid A k
  · exact hk.LU hQL hcl
  · push Not at hcl
    obtain ⟨X, hX, hXα, Y, hY, hYα, hc⟩ := hcl
    exact hk.h2case hKem hQL hTS (hk.two_full hX hXα hY hYα hc)

end TC

end BridgePlan.Finite
