import P.Bridge.Finite.TC16

/-!
# THRESHOLD, `lem:th2uend`: the case `|2K| < k` (w4.tex l.1617–1627)

Kemperman's theorem on `(K, K)` in `ℤ/k` (critical, `2κ` uniquely represented). An elementary pair with
`|2K| < k` gives positions (`elem_gen`). A quasi-period `k₂`: both exceptional classes and `κ` lie in one
class `λ` modulo `k₂` (else `2κ` has a second representation), the fibres of `P` modulo `k₂` off `λ` miss
at most the point `α`, and `m/k₂ ≥ 4`: `star2` at level `k₂` (`TC.end_small`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

set_option maxHeartbeats 3200000 in
theorem end_small (hKem : KempermanHyp) (hQL : QuotLemmaHyp)
    (hD : ((resid (A + A) m).card : ℤ) = 2 * a - 2) {k κ α : ℤ} (hk2 : 2 ≤ k) (hkm : k < m)
    (hkd : k ∣ m) (h23 : m / k = 2 ∨ m / k = 3) (hκ : κ ∈ resid A k) (hαb : 0 ≤ α ∧ α < m)
    (hαP : α ∉ resid A m)
    (hfA : ∀ x ∈ insert α (resid A m), x % k ≠ κ → ∀ x', 0 ≤ x' → x' < m → x' % k = x % k →
      x' ∈ insert α (resid A m))
    (hcr : ((resid (resid A k + resid A k) k).card : ℤ) + 1 = 2 * (resid A k).card)
    (huq : UniqRep k (resid A k) (resid A k) κ κ)
    (hsmall : ((resid (resid A k + resid A k) k).card : ℤ) < k) : False := by
  have hk0 : 0 < k := by omega
  have hm0 := h.mpos
  have hβ0 := h.beta0 hD
  have hκb := resid_bd hk0 hκ
  have hκk : κ % k = κ := Int.emod_eq_of_lt hκb.1 hκb.2
  have h0U : (0 : ℤ) ∈ resid A k := mem_resid.2 ⟨0, h.h0, by simp⟩
  have hsub : ∀ g, 2 ≤ g → g ∣ k → (∀ x ∈ resid A k ∪ resid A k, x % g = 0) → False := by
    intro g hg hgk hall
    have : g ∣ A.gcd id := Finset.dvd_gcd (fun x hx => by
      have := hall (x % k) (mem_union.2 (Or.inl (mem_resid.2 ⟨x, hx, rfl⟩)))
      rw [Int.emod_emod_of_dvd _ hgk] at this
      exact Int.dvd_of_emod_eq_zero this)
    rw [h.hgcd] at this
    have := Int.le_of_dvd one_pos this; omega
  have hU2 : 2 ≤ (resid A k).card := by
    by_contra hc; push Not at hc
    have hz := le_one_zero h0U (by omega)
    exact hsub k hk2 (dvd_refl k) (fun x hx => by rw [union_self] at hx; rw [hz x hx]; simp)
  rcases hKem k (resid A k) (resid A k) hk0 (fun x hx => resid_bd hk0 hx)
      (fun x hx => resid_bd hk0 hx) ⟨κ, hκ⟩ ⟨κ, hκ⟩ (by omega) (Or.inr ⟨κ, hκ, κ, hκ, huq⟩) with
    hE | ⟨k2, hk22, hk2k, hk2d, x0, hx0, y0, hy0, fK, fK', hcr2, huq2⟩
  · exact h.noRes hk0 hkd (elem_gen hk0 (fun x hx => resid_bd hk0 hx)
      (fun x hx => resid_bd hk0 hx) h0U h0U hU2 hU2 hsub (by omega) hsmall
      (fun ⟨_, h'⟩ => by
        obtain ⟨X', hX', Y', hY', hne, e⟩ := h' κ hκ κ hκ
        exact hne (huq X' hX' Y' hY' e).1) hE)
  have hk20 : 0 < k2 := by omega
  have hk2m : k2 ∣ m := dvd_trans hk2d hkd
  -- `κ` lies in the exceptional classes
  have halign : ∀ z0 : ℤ, (∀ x ∈ resid A k, x % k2 ≠ z0 % k2 → ∀ x', 0 ≤ x' → x' < k →
      x' % k2 = x % k2 → x' ∈ resid A k) → κ % k2 = z0 % k2 := by
    intro z0 fZ
    by_contra hne
    set κ1 := (κ + k2) % k
    set κ2 := (κ - k2) % k
    have h1 : κ1 ∈ resid A k := fZ κ hκ hne κ1 (Int.emod_nonneg _ hk0.ne') (Int.emod_lt_of_pos _ hk0)
      (by rw [Int.emod_emod_of_dvd _ hk2d, Int.add_emod_right])
    have h2 : κ2 ∈ resid A k := fZ κ hκ hne κ2 (Int.emod_nonneg _ hk0.ne') (Int.emod_lt_of_pos _ hk0)
      (by rw [Int.emod_emod_of_dvd _ hk2d, Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod])
    have e : (κ1 + κ2) % k = (κ + κ) % k := by
      have : κ1 + κ2 ≡ κ + κ [ZMOD k] :=
        calc κ1 + κ2 ≡ (κ + k2) + (κ - k2) [ZMOD k] := (Int.mod_modEq _ k).add (Int.mod_modEq _ k)
          _ = κ + κ := by ring
      exact this
    have := (huq κ1 h1 κ2 h2 e).1
    have hd : k ∣ k2 := by
      have e2 : κ + k2 ≡ κ [ZMOD k] := by
        show (κ + k2) % k = κ % k; rw [hκk]; exact this
      have := Int.ModEq.dvd e2.symm; simpa using this
    have := Int.le_of_dvd hk20 hd; omega
  have hlx := halign x0 fK
  have hly := halign y0 fK'
  set lam := κ % k2 with hlam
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
  have hmk : m = (m / k) * k := (Int.ediv_mul_cancel hkd).symm
  have hmk2 : m / k2 = (m / k) * q2 := by
    have e : m = k2 * ((m / k) * q2) := by
      calc m = (m / k) * k := hmk
        _ = (m / k) * (k2 * q2) := by rw [← hq2]
        _ = k2 * ((m / k) * q2) := by ring
    calc m / k2 = (k2 * ((m / k) * q2)) / k2 := by rw [← e]
      _ = (m / k) * q2 := Int.mul_ediv_cancel_left _ (by omega)
  have hk2d : k2 ∣ k := ⟨q2, hq2⟩
  have h4 : 4 ≤ m / k2 := by rw [hmk2]; rcases h23 with e | e <;> rw [e] <;> nlinarith
  rw [resid_resid A hk2d] at hcr2
  have hlamK : lam ∈ resid A k2 := by
    rw [← resid_resid A hk2d]; exact mem_resid.2 ⟨κ, hκ, rfl⟩
  exact h.star2 hQL hβ0 hk22 (by omega) hk2m hlamK h4
    (by
      intro X hX hXl
      have hsub2 : (Ico 0 m).filter (fun r => r % k2 = X) ⊆
          insert α ((resid A m).filter (fun x => x % k2 = X)) := by
        intro r hr
        obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
        obtain ⟨h0', h1'⟩ := mem_Ico.1 hr1
        have hX' := hX
        rw [← resid_resid A hk2d] at hX'
        obtain ⟨w, hw, ew⟩ := mem_resid.1 hX'
        have hrk : r % k ∈ resid A k := fK w hw (by rw [ew, ← hlx]; exact hXl) (r % k)
          (Int.emod_nonneg _ hk0.ne') (Int.emod_lt_of_pos _ hk0)
          (by rw [Int.emod_emod_of_dvd _ hk2d, hr2, ew])
        have hrκ : r % k ≠ κ := by
          intro e; apply hXl; rw [← hr2, ← Int.emod_emod_of_dvd r hk2d, e]
        rw [← resid_resid A hkd] at hrk
        obtain ⟨p, hp, ep⟩ := mem_resid.1 hrk
        have := hfA p (mem_insert_of_mem hp) (by rw [ep]; exact hrκ) r h0' h1' ep.symm
        rcases mem_insert.1 this with e | h'
        · rw [e]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_filter.2 ⟨h', hr2⟩)
      have hcl := card_class (l := m) hk20 (Int.ediv_pos_of_pos_of_dvd hm0 hk20.le hk2m)
        (Int.mul_ediv_cancel' hk2m).symm (resid_bd hk20 hX).1 (resid_bd hk20 hX).2
      have := (card_le_card hsub2).trans (card_insert_le _ _)
      push_cast at this; omega)
    (by push_cast at hcr2 ⊢; omega)
    (by
      intro X hX Y hY e
      rw [← resid_resid A hk2d] at hX hY
      obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
      obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
      have := huq2 x hx y hy (by rw [Int.add_emod, e, Int.add_emod x0 y0, ← hlx, ← hly])
      exact ⟨this.1.trans hlx.symm, this.2.trans hly.symm⟩)

end TC

end BridgePlan.Finite
