import P.Bridge.Finite.TC9

/-!
# THRESHOLD, `lem:th2u`, cases (a) and (b) (w4.tex l.1565–1580)

Here `|D| = 2u`, `D` aperiodic, `m ≥ 2a + 1`, so `β = 0`. `TC.caseA`: quasi-periodic decompositions of
`(P, P)` (Kemperman's or Grynkiewicz's) have the same exceptional class (else `P` and `D` are periodic),
and (∗) applies. `TC.caseB`: if `P ∪ {x}` (`x ∉ P`) has `(P ∪ {x}) + P = 2P`, Kemperman's theorem on
`(P ∪ {x}, P)`: a progression gives positions on `P`; a quasi-period has the class of `x` in the image of
`P` (else `P` is periodic), so both images coincide, the exceptional classes coincide, and (∗) applies.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

theorem beta0 (hD : ((resid (A + A) m).card : ℤ) = 2 * a - 2) :
    betaR (A + A) m (resid A m) = 0 := by
  have := h.count; have := betaR_nonneg' (A + A) m (resid A m); omega

/-- If `P` is full outside one class modulo a proper `k` and has no point there, `D` is periodic. -/
theorem stable_of {k c : ℤ} (hk : 0 < k) (hkm : k < m) (hkd : k ∣ m)
    (hfull : ∀ x ∈ resid A m, x % k ≠ c → ∀ x', 0 ≤ x' → x' < m → x' % k = x % k → x' ∈ resid A m)
    (hc : ∀ x ∈ resid A m, x % k = c → ∀ x', 0 ≤ x' → x' < m → x' % k = c → x' ∈ resid A m)
    (hap : Aper m (resid (A + A) m)) : False := by
  have hm0 := h.mpos
  have hst : ∀ x ∈ resid A m, (x + k) % m ∈ resid A m := by
    intro x hx
    have hw : 0 ≤ (x + k) % m ∧ (x + k) % m < m :=
      ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩
    have hwk : (x + k) % m % k = x % k := by rw [Int.emod_emod_of_dvd _ hkd, Int.add_emod_right]
    by_cases hxc : x % k = c
    · exact hc x hx hxc _ hw.1 hw.2 (by rw [hwk, hxc])
    · exact hfull x hx hxc _ hw.1 hw.2 hwk
  obtain ⟨s, hs, hs'⟩ := hap k hk hkm
  exact hs' (per_of_stable (A := A) (B := A) hm0 hst s hs)

/-- Case (a): a quasi-periodic decomposition of `(P, P)`. -/
theorem caseA (hQL : QuotLemmaHyp) (hD : ((resid (A + A) m).card : ℤ) = 2 * a - 2)
    (hap : Aper m (resid (A + A) m)) {k x0 y0 : ℤ} (hk2 : 2 ≤ k) (hkm : k < m) (hkd : k ∣ m)
    (hx0 : x0 ∈ resid A m) (hy0 : y0 ∈ resid A m)
    (hfP : ∀ x ∈ resid A m, x % k ≠ x0 % k → ∀ x', 0 ≤ x' → x' < m → x' % k = x % k →
      x' ∈ resid A m)
    (hfQ : ∀ y ∈ resid A m, y % k ≠ y0 % k → ∀ y', 0 ≤ y' → y' < m → y' % k = y % k →
      y' ∈ resid A m)
    (hcr : ((resid (resid (resid A m) k + resid (resid A m) k) k).card : ℤ) + 1 =
      (resid (resid A m) k).card + (resid (resid A m) k).card)
    (huq : ∀ x ∈ resid A m, ∀ y ∈ resid A m, (x + y) % k = (x0 + y0) % k →
      x % k = x0 % k ∧ y % k = y0 % k) : False := by
  have hk0 : 0 < k := by omega
  have hxy : x0 % k = y0 % k := by
    by_contra hne
    exact h.stable_of hk0 hkm hkd hfP (fun x hx hxc x' h0 h1 hx' =>
      hfQ x hx (by rw [hxc]; exact hne) x' h0 h1 (by rw [hx', hxc])) hap
  rw [resid_resid A hkd] at hcr
  have hκ : x0 % k ∈ resid A k := by
    rw [← resid_resid A hkd]; exact mem_resid.2 ⟨x0, hx0, rfl⟩
  have hκk : x0 % k % k = x0 % k := Int.emod_emod_of_dvd _ (dvd_refl k)
  exact h.star hQL (h.beta0 hD) hk2 hkm hkd hκ (fun x hx hxκ => hfP x hx hxκ)
    (by push_cast at hcr ⊢; omega)
    (by
      intro X hX Y hY e
      rw [← resid_resid A hkd] at hX hY
      obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
      obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
      have := huq x hx y hy (by rw [Int.add_emod, e, Int.add_emod x0 y0, hxy])
      exact ⟨this.1, this.2.trans hxy.symm⟩)

set_option maxHeartbeats 1600000 in
/-- Case (b): `P` is extendible. -/
theorem caseB (hQL : QuotLemmaHyp) (hKem : KempermanHyp)
    (hD : ((resid (A + A) m).card : ℤ) = 2 * a - 2) (hap : Aper m (resid (A + A) m))
    (hm3 : 2 * a + 1 ≤ m) {x : ℤ} (hxb : 0 ≤ x ∧ x < m) (hxP : x ∉ resid A m)
    (hext : resid (insert x (resid A m) + resid A m) m = resid (A + A) m) : False := by
  have hm0 := h.mpos; have hPc := h.Pcard; have ha := h.ha
  have h0P : (0 : ℤ) ∈ resid A m := (h.memP).2 ⟨h.h0, by omega⟩
  have hP'b : ∀ y ∈ insert x (resid A m), 0 ≤ y ∧ y < m := by
    intro y hy; rcases mem_insert.1 hy with rfl | hy
    · exact hxb
    · exact h.Pb y hy
  have hP'c : ((insert x (resid A m)).card : ℤ) = a := by
    rw [card_insert_of_notMem hxP]; push_cast; omega
  rcases hKem m (insert x (resid A m)) (resid A m) hm0 hP'b h.Pb ⟨x, mem_insert_self _ _⟩
      ⟨0, h0P⟩ (by rw [hext]; omega) (Or.inl (by rw [hext]; exact hap)) with
    hE | ⟨k, hk2, hkm, hkd, x0', hx0', y0, hy0, hfP', hfP, hcr, huq⟩
  · rcases hE with h1 | h1 | ⟨g, g', d, hP1, hP2, -⟩ | h1 | ⟨h1, -⟩
    · omega
    · omega
    · -- progressions
      by_cases hg : Int.gcd d m = 1
      · set d' := Int.gcdA d m
        have hd' : d * d' ≡ 1 [ZMOD m] := by
          have hb := Int.gcd_eq_gcd_ab d m
          rw [hg] at hb
          show (d * d') % m = 1 % m
          rw [show d * d' = 1 + m * (-(Int.gcdB d m)) by push_cast at hb; linarith,
            Int.add_mul_emod_self_left]
        set P' := insert x (resid A m) with hP'
        have hmem : ∀ e ∈ cends P' m d, e = (g + ((P'.card - 1 : ℕ) : ℤ) * d) % m := by
          intro e he
          obtain ⟨he1, he2⟩ := mem_filter.1 he
          rw [hP1] at he1
          obtain ⟨i, hi, rfl⟩ := mem_image.1 he1
          rw [mem_range] at hi
          by_contra hne
          have hi' : i + 1 < P'.card := by
            by_contra hc'; apply hne; congr 3; omega
          apply he2
          rw [hP1]
          refine mem_image.2 ⟨i + 1, mem_range.2 hi', ?_⟩
          have e1 : (g + (i : ℤ) * d) % m + d ≡ g + (i : ℤ) * d + d [ZMOD m] :=
            (Int.mod_modEq _ m).add_right d
          show (g + ((i + 1 : ℕ) : ℤ) * d) % m = ((g + (i : ℤ) * d) % m + d) % m
          rw [show ((g + (i : ℤ) * d) % m + d) % m = (g + (i : ℤ) * d + d) % m from e1]
          push_cast; ring_nf
        have hidx : ∀ y ∈ P', ((g + ((P'.card - 1 : ℕ) : ℤ) * d) % m - y) * d' % m < a := by
          intro y hy
          have := ap_index hm0 hP'b hg hd' hmem hy
          omega
        have hP2' : ∃ y ∈ resid A m, ∃ y' ∈ resid A m, y ≠ y' := by
          obtain ⟨y, hy, y', hy', hne⟩ := one_lt_card.1 (show 1 < (resid A m).card by omega)
          exact ⟨y, hy, y', hy', hne⟩
        exact h.noRes hm0 (dvd_refl m) (pos_height hm0 hd' hP'b hidx (by omega)
          (subset_insert _ _) (subset_insert _ _) hP2')
      · exfalso
        set g0 : ℤ := (Int.gcd d m : ℤ)
        have hg0d : g0 ∣ d := Int.gcd_dvd_left d m
        have hg0n : g0 ∣ m := Int.gcd_dvd_right d m
        have hg0 : 2 ≤ g0 := by
          have h1 : Int.gcd d m ≠ 0 := by intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
          have : (Int.gcd d m : ℤ) ≠ 1 := by exact_mod_cast hg
          omega
        have key : ∀ y ∈ resid A m, y % g0 = g' % g0 := by
          intro y hy
          rw [hP2] at hy
          obtain ⟨i, -, rfl⟩ := mem_image.1 hy
          rw [Int.emod_emod_of_dvd _ hg0n]
          obtain ⟨u, hu⟩ := hg0d
          rw [hu, show g' + (i : ℤ) * (g0 * u) = g' + g0 * (i * u) by ring, Int.add_mul_emod_self_left]
        exact h.subP g0 hg0 hg0n (fun y hy => by
          rw [union_self] at hy
          rw [key y hy, ← key 0 h0P]; simp)
    · rw [hext] at h1; omega
    · rw [hext] at h1; omega
  -- a quasi-period
  have hk0 : 0 < k := by omega
  -- the class of `x` meets `P`
  have hxK : x % k ∈ resid A k := by
    by_contra hxK
    have hnone : ∀ y ∈ resid A m, y % k ≠ x % k := by
      intro y hy e; apply hxK; rw [← e, ← resid_resid A hkd]; exact mem_resid.2 ⟨y, hy, rfl⟩
    have hx0 : x % k = x0' % k := by
      by_contra hne
      set y := (x + k) % m
      have hyb : 0 ≤ y ∧ y < m := ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩
      have hyk : y % k = x % k := by rw [Int.emod_emod_of_dvd _ hkd, Int.add_emod_right]
      have hy := hfP' x (mem_insert_self _ _) hne y hyb.1 hyb.2 hyk
      rcases mem_insert.1 hy with e | hyP
      · have : (x + k) % m = x := e
        have hd : m ∣ k := by
          have e2 : x + k ≡ x [ZMOD m] := by show (x + k) % m = x % m; rw [this, Int.emod_eq_of_lt hxb.1 hxb.2]
          have := Int.ModEq.dvd e2.symm; simpa using this
        have := Int.le_of_dvd hk0 hd; omega
      · exact hnone y hyP hyk
    exact h.stable_of (c := x % k) hk0 hkm hkd (fun y hy hyc y' h0 h1 hy' => by
        have := hfP' y (mem_insert_of_mem hy) (by rw [← hx0]; exact hyc) y' h0 h1 hy'
        rcases mem_insert.1 this with e | h'
        · exact absurd (by rw [← e, hy']) hyc
        · exact h')
      (fun y hy hyc => absurd hyc (hnone y hy)) hap
  have hKe : resid (insert x (resid A m)) k = resid A k := by
    rw [resid, image_insert, ← resid, resid_resid A hkd, insert_eq_of_mem hxK]
  rw [hKe, resid_resid A hkd] at hcr
  -- the exceptional classes coincide
  have hx0K : x0' % k ∈ resid A k := by rw [← hKe]; exact mem_resid.2 ⟨x0', hx0', rfl⟩
  rw [← resid_resid A hkd] at hx0K
  obtain ⟨p, hp, ep⟩ := mem_resid.1 hx0K
  have hyx : y0 % k = x0' % k :=
    (huq y0 (mem_insert_of_mem hy0) p hp (by rw [Int.add_emod, ep, ← Int.add_emod, add_comm])).1
  have hκ : y0 % k ∈ resid A k := by
    rw [← resid_resid A hkd]; exact mem_resid.2 ⟨y0, hy0, rfl⟩
  exact h.star hQL (h.beta0 hD) hk2 hkm hkd hκ (fun y hy hyκ => hfP y hy hyκ)
    (by push_cast at hcr ⊢; omega)
    (by
      intro X hX Y hY e
      rw [← resid_resid A hkd] at hX hY
      obtain ⟨y, hy, rfl⟩ := mem_resid.1 hX
      obtain ⟨z, hz, rfl⟩ := mem_resid.1 hY
      have := huq y (mem_insert_of_mem hy) z hz (by
        rw [Int.add_emod, e, Int.add_emod x0' y0, ← hyx])
      exact ⟨this.1.trans hyx.symm, this.2⟩)

end TC

end BridgePlan.Finite
