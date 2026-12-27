import P.Bridge.Finite.TC5

/-!
# THRESHOLD's integer consequence: the critical aperiodic case, first part (w4.tex `lem:thcrit`)

With `|D| = 2u − 1` (so `β ≤ 1`), Kemperman's theorem on `(P, P)`: an elementary pair gives a height
(`TC.crit_elem`); a quasi-period `k` with exceptional classes `x₀, y₀`: as `P = Q`, `x₀ ≡ y₀` (else every
class is full and `D` is periodic), so `P` is full outside one class `α` and `2α` is represented only as
`α + α` (`TK`). `TK.two_full`: two full classes add into `U` unless `h = 2`. `TK.LU`: if `2F ⊆ U`
(`F = U ∖ {α}`), the quotient lemma on `(U, U)` gives a height.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The Kemperman data of the critical case. -/
structure TK (m a k α : ℤ) (A : Finset ℤ) : Prop where
  tc : TC m a A
  hD : ((resid (A + A) m).card : ℤ) = 2 * a - 3
  hk2 : 2 ≤ k
  hkm : k < m
  hkd : k ∣ m
  hα : α ∈ resid A k
  hfull : ∀ x ∈ resid A m, x % k ≠ α → ∀ x', 0 ≤ x' → x' < m → x' % k = x % k → x' ∈ resid A m
  huq : ∀ x ∈ resid A m, ∀ y ∈ resid A m, (x + y) % k = (α + α) % k → x % k = α ∧ y % k = α
  hcr : ((resid (resid A k + resid A k) k).card : ℤ) + 1 = 2 * (resid A k).card

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

theorem hgenP : (insert m (resid A m ∪ resid A m)).gcd id = 1 := by
  rw [union_self, h.Pe, insert_erase h.hmA]; exact h.hgcd

theorem subP (g : ℤ) (hg : 2 ≤ g) (hgm : g ∣ m) (hall : ∀ x ∈ resid A m ∪ resid A m, x % g = 0) :
    False := gen_sub h.hgenP hg hgm hall

/-- Kemperman on `(P, P)`: a height (excluded) or the data `TK`. -/
theorem crit_data (hK : KneserRes) (hKem : KempermanHyp)
    (hD : ((resid (A + A) m).card : ℤ) = 2 * a - 3) : ∃ k α, TK m a k α A := by
  have hm0 := h.mpos; have hPc := h.Pcard; have hm2 := h.hm2; have ha := h.ha
  have hap := h.aper hK
  rcases hKem m (resid A m) (resid A m) hm0 h.Pb h.Pb ⟨0, (h.memP).2 ⟨h.h0, by omega⟩⟩
      ⟨0, (h.memP).2 ⟨h.h0, by omega⟩⟩ (by rw [h.sumD]; omega)
      (Or.inl (by rw [h.sumD]; exact hap)) with
    hE | ⟨k, hk2, hkm, hkd, x0, hx0, y0, hy0, hfP, hfQ, hcr, huq⟩
  · exfalso
    exact h.noRes hm0 (dvd_refl m) (by
      rw [show resid A m = resid A m from rfl]
      exact elem_gen hm0 h.Pb h.Pb ((h.memP).2 ⟨h.h0, by omega⟩) ((h.memP).2 ⟨h.h0, by omega⟩)
        (by omega) (by omega) h.subP (by rw [h.sumD]; omega) (by rw [h.sumD]; omega)
        (fun h' => by rw [h.sumD] at h'; omega) hE)
  have hk0 : 0 < k := by omega
  -- the exceptional classes coincide
  have hxy : x0 % k = y0 % k := by
    by_contra hne
    have hst : ∀ x ∈ resid A m, (x + k) % m ∈ resid A m := by
      intro x hx
      have hxb := h.Pb x hx
      have hw : 0 ≤ (x + k) % m ∧ (x + k) % m < m := ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩
      have hwk : (x + k) % m % k = x % k := by
        rw [Int.emod_emod_of_dvd _ hkd, Int.add_emod_right]
      by_cases hx0' : x % k = x0 % k
      · exact hfQ x hx (by rw [hx0']; exact hne) _ hw.1 hw.2 hwk
      · exact hfP x hx hx0' _ hw.1 hw.2 hwk
    obtain ⟨s, hs, hs'⟩ := hap k hk0 hkm
    exact hs' (per_of_stable (A := A) (B := A) hm0 hst s hs)
  refine ⟨k, x0 % k, h, hD, hk2, hkm, hkd, ?_, hfP, ?_, ?_⟩
  · rw [← resid_resid A hkd]; exact mem_resid.2 ⟨x0, hx0, rfl⟩
  · intro x hx y hy e
    have := huq x hx y hy (by rw [e, Int.add_emod x0 y0, ← hxy])
    exact ⟨this.1, this.2.trans hxy.symm⟩
  · rw [resid_resid A hkd] at hcr; omega

end TC

namespace TK

variable {m a k α : ℤ} {A : Finset ℤ} (h : TK m a k α A)
include h

theorem kpos : 0 < k := by have := h.hk2; omega

theorem mpos : 0 < m := h.tc.mpos

theorem hpos : 0 < m / k := Int.ediv_pos_of_pos_of_dvd h.mpos h.kpos.le h.hkd

theorem nk : m = (m / k) * k := (Int.ediv_mul_cancel h.hkd).symm

theorem h2 : 2 ≤ m / k := by
  by_contra hc; push Not at hc
  have : (m / k) * k ≤ 1 * k := mul_le_mul_of_nonneg_right (by omega) h.kpos.le
  have := h.hkm; have := h.nk; omega

theorem β1 : betaR (A + A) m (resid A m) ≤ 1 := by
  have := h.tc.count; have := h.hD; omega

theorem fullX {X : ℤ} (hX : X ∈ resid A k) (hXα : X ≠ α) :
    (((resid A m).filter (fun x => x % k = X)).card : ℤ) = m / k := by
  have h1 := full_def h.mpos h.kpos h.hkd (x0 := α) (fun x hx hxα => h.hfull x hx
    (by rwa [show α % k = α from Int.emod_eq_of_lt (resid_bd h.kpos h.hα).1 (resid_bd h.kpos h.hα).2]
      at hxα))
    (X := X) (by rw [resid_resid A h.hkd]; exact hX)
    (by rwa [show α % k = α from Int.emod_eq_of_lt (resid_bd h.kpos h.hα).1 (resid_bd h.kpos h.hα).2])
  have h2 := class_le h.kpos h.hkd h.mpos (fun x hx => resid_bd h.mpos hx)
    (Xs := resid A m) (resid_bd h.kpos hX).1 (resid_bd h.kpos hX).2
  omega

/-- Class-level uniqueness of `2α`. -/
theorem uqU : UniqRep k (resid A k) (resid A k) α α := by
  intro X hX Y hY e
  rw [← resid_resid A h.hkd] at hX hY
  obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
  obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
  exact h.huq x hx y hy (by rw [Int.add_emod, e])

/-- Two full classes add into `U` unless `h = 2`. -/
theorem two_full {X Y : ℤ} (hX : X ∈ resid A k) (hXα : X ≠ α) (hY : Y ∈ resid A k) (hYα : Y ≠ α)
    (hc : (X + Y) % k ∉ resid A k) : m / k = 2 := by
  have b1 := betaOne (A := A) (B := A) h.mpos h.kpos h.hkd (Int.emod_nonneg (X + Y) h.kpos.ne')
    (Int.emod_lt_of_pos _ h.kpos) hc hc
  rw [union_self] at b1
  have f1 := fibreT (A := A) (B := A) (n := m) h.hkd hX hY
  rw [h.fullX hX hXα, h.fullX hY hYα] at f1
  have := h.β1; have := h.h2
  omega

/-- If `2F ⊆ U`, the quotient lemma gives a height: impossible. -/
theorem LU (hQL : QuotLemmaHyp)
    (hcl : ∀ X ∈ resid A k, X ≠ α → ∀ Y ∈ resid A k, Y ≠ α → (X + Y) % k ∈ resid A k) : False := by
  have hk0 := h.kpos
  have h0U : (0 : ℤ) ∈ resid A k := mem_resid.2 ⟨0, h.tc.h0, by simp⟩
  have hU2 : 2 ≤ (resid A k).card := by
    by_contra hc; push Not at hc
    have hz := le_one_zero h0U (by omega)
    have : k ∣ A.gcd id := Finset.dvd_gcd (fun x hx =>
      Int.dvd_of_emod_eq_zero (hz (x % k) (mem_resid.2 ⟨x, hx, rfl⟩)))
    rw [h.tc.hgcd] at this
    have := Int.le_of_dvd one_pos this; have := h.hk2; omega
  exact h.tc.noRes hk0 h.hkd (hQL k (resid A k) (resid A k) hk0 (fun x hx => resid_bd hk0 hx)
    (fun x hx => resid_bd hk0 hx) hU2 (card_pos.2 ⟨0, h0U⟩) h0U (by have := h.hcr; push_cast; omega)
    (Or.inr (Or.inr ⟨α, h.hα, α, h.hα, h.uqU, hcl⟩)))

end TK

end BridgePlan.Finite
