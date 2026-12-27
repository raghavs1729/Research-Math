import P.Bridge.Finite.TC14

/-!
# THRESHOLD, `lem:th2u`, case (c) with `S` aperiodic (w4.tex l.1597–1609)

Kemperman's theorem on `(A', B')` (critical, `S` aperiodic): a progression gives positions on `P`;
types (III), (IV) need `m ≤ 2u + 2`; a quasi-period: the classes of `α`, `β` meet `P` (else `P` is
periodic), so all images are `K`, the exceptional classes coincide (`κ`), and `ᾱ ≠ κ` forces `α = β`.
Either `ᾱ = β̄ = κ` and (∗) applies, or `α = β`, `ᾱ ≠ κ`: for `h ≥ 4` the step (∗) with one hole
(`star2`), for `h ∈ {2, 3}` `Th2uEndHyp`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

/-- A one-point extension of `P` that is full outside its exceptional class `c` meets `P` in the
class of the added point. -/
theorem ext_meets (hap : Aper m (resid (A + A) m)) {k z c : ℤ} (hk0 : 0 < k) (hkm : k < m)
    (hkd : k ∣ m) (hzb : 0 ≤ z ∧ z < m) (hzP : z ∉ resid A m)
    (hf : ∀ x ∈ insert z (resid A m), x % k ≠ c → ∀ x', 0 ≤ x' → x' < m → x' % k = x % k →
      x' ∈ insert z (resid A m)) : z % k ∈ resid A k := by
  have hm0 := h.mpos
  by_contra hzK
  have hnone : ∀ y ∈ resid A m, y % k ≠ z % k := by
    intro y hy e; apply hzK; rw [← e, ← resid_resid A hkd]; exact mem_resid.2 ⟨y, hy, rfl⟩
  have hzc : z % k = c := by
    by_contra hne
    set y := (z + k) % m
    have hyb : 0 ≤ y ∧ y < m := ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩
    have hyk : y % k = z % k := by rw [Int.emod_emod_of_dvd _ hkd, Int.add_emod_right]
    have hy := hf z (mem_insert_self _ _) hne y hyb.1 hyb.2 hyk
    rcases mem_insert.1 hy with e | hyP
    · have : (z + k) % m = z := e
      have hd : m ∣ k := by
        have e2 : z + k ≡ z [ZMOD m] := by
          show (z + k) % m = z % m; rw [this, Int.emod_eq_of_lt hzb.1 hzb.2]
        have := Int.ModEq.dvd e2.symm; simpa using this
      have := Int.le_of_dvd hk0 hd; omega
    · exact hnone y hyP hyk
  exact h.stable_of (c := z % k) hk0 hkm hkd (fun y hy hyc y' h0 h1 hy' => by
      have := hf y (mem_insert_of_mem hy) (by rw [← hzc]; exact hyc) y' h0 h1 hy'
      rcases mem_insert.1 this with e | h'
      · exact absurd (by rw [← e, hy']) hyc
      · exact h')
    (fun y hy hyc => absurd hyc (hnone y hy)) hap

set_option maxHeartbeats 3200000 in
/-- **Case (c), `S` aperiodic.** -/
theorem caseCaper (hKem : KempermanHyp) (hQL : QuotLemmaHyp) (hT2e : Th2uEndHyp)
    (hD : ((resid (A + A) m).card : ℤ) = 2 * a - 2) (hap : Aper m (resid (A + A) m))
    (hm3 : 2 * a + 1 ≤ m) {α β : ℤ} (hαb : 0 ≤ α ∧ α < m) (hβb : 0 ≤ β ∧ β < m)
    (hαP : α ∉ resid A m) (hβP : β ∉ resid A m)
    (hS : ((resid (insert α (resid A m) + insert β (resid A m)) m).card : ℤ) = 2 * a - 1)
    (hSap : Aper m (resid (insert α (resid A m) + insert β (resid A m)) m)) : False := by
  have hm0 := h.mpos; have hPc := h.Pcard; have ha := h.ha
  have hβ0 := h.beta0 hD
  have h0P : (0 : ℤ) ∈ resid A m := (h.memP).2 ⟨h.h0, by omega⟩
  have hA'b : ∀ x ∈ insert α (resid A m), 0 ≤ x ∧ x < m := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx; exact hαb; exact h.Pb x hx
  have hB'b : ∀ x ∈ insert β (resid A m), 0 ≤ x ∧ x < m := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx; exact hβb; exact h.Pb x hx
  have hA'c : ((insert α (resid A m)).card : ℤ) = a := by
    rw [card_insert_of_notMem hαP]; push_cast; omega
  have hB'c : ((insert β (resid A m)).card : ℤ) = a := by
    rw [card_insert_of_notMem hβP]; push_cast; omega
  rcases hKem m (insert α (resid A m)) (insert β (resid A m)) hm0 hA'b hB'b ⟨α, mem_insert_self _ _⟩
      ⟨β, mem_insert_self _ _⟩ (by omega) (Or.inl hSap) with
    hE | ⟨k, hk2, hkm, hkd, x0', hx0', y0', hy0', fA, fB, hcr, huq⟩
  · rcases hE with h1 | h1 | ⟨g, g', d, hP1, -, -⟩ | h1 | ⟨h1, -⟩
    · omega
    · omega
    · by_cases hg : Int.gcd d m = 1
      · set d' := Int.gcdA d m
        have hd' : d * d' ≡ 1 [ZMOD m] := by
          have hb := Int.gcd_eq_gcd_ab d m
          rw [hg] at hb
          show (d * d') % m = 1 % m
          rw [show d * d' = 1 + m * (-(Int.gcdB d m)) by push_cast at hb; linarith,
            Int.add_mul_emod_self_left]
        set P' := insert α (resid A m) with hP'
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
          have := ap_index hm0 hA'b hg hd' hmem hy
          omega
        have hP2' : ∃ y ∈ resid A m, ∃ y' ∈ resid A m, y ≠ y' := by
          obtain ⟨y, hy, y', hy', hne⟩ := one_lt_card.1 (show 1 < (resid A m).card by omega)
          exact ⟨y, hy, y', hy', hne⟩
        exact h.noRes hm0 (dvd_refl m) (pos_height hm0 hd' hA'b hidx (by omega)
          (subset_insert _ _) (subset_insert _ _) hP2')
      · exfalso
        set g0 : ℤ := (Int.gcd d m : ℤ)
        have hg0d : g0 ∣ d := Int.gcd_dvd_left d m
        have hg0n : g0 ∣ m := Int.gcd_dvd_right d m
        have hg0 : 2 ≤ g0 := by
          have h1 : Int.gcd d m ≠ 0 := by intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
          have : (Int.gcd d m : ℤ) ≠ 1 := by exact_mod_cast hg
          omega
        have key : ∀ y ∈ insert α (resid A m), y % g0 = g % g0 := by
          intro y hy
          rw [hP1] at hy
          obtain ⟨i, -, rfl⟩ := mem_image.1 hy
          rw [Int.emod_emod_of_dvd _ hg0n]
          obtain ⟨u, hu⟩ := hg0d
          rw [hu, show g + (i : ℤ) * (g0 * u) = g + g0 * (i * u) by ring, Int.add_mul_emod_self_left]
        exact h.subP g0 hg0 hg0n (fun y hy => by
          rw [union_self] at hy
          rw [key y (mem_insert_of_mem hy), ← key 0 (mem_insert_of_mem h0P)]; simp)
    · omega
    · omega
  have hk0 : 0 < k := by omega
  have hαK := h.ext_meets hap hk0 hkm hkd hαb hαP fA
  have hβK := h.ext_meets hap hk0 hkm hkd hβb hβP fB
  have hKA : resid (insert α (resid A m)) k = resid A k := by
    rw [resid, image_insert, ← resid, resid_resid A hkd, insert_eq_of_mem hαK]
  have hKB : resid (insert β (resid A m)) k = resid A k := by
    rw [resid, image_insert, ← resid, resid_resid A hkd, insert_eq_of_mem hβK]
  rw [hKA, hKB] at hcr
  -- the exceptional classes coincide
  have hx0K : x0' % k ∈ resid A k := by rw [← hKA]; exact mem_resid.2 ⟨x0', hx0', rfl⟩
  have hy0K : y0' % k ∈ resid A k := by rw [← hKB]; exact mem_resid.2 ⟨y0', hy0', rfl⟩
  have hx0K' := hx0K; rw [← resid_resid A hkd] at hx0K'
  have hy0K' := hy0K; rw [← resid_resid A hkd] at hy0K'
  obtain ⟨p, hp, ep⟩ := mem_resid.1 hx0K'
  obtain ⟨q, hq, eq⟩ := mem_resid.1 hy0K'
  have hκ : y0' % k = x0' % k := by
    have := (huq q (mem_insert_of_mem hq) p (mem_insert_of_mem hp)
      (by rw [Int.add_emod, ep, eq, ← Int.add_emod, add_comm])).1
    rw [← eq]; exact this
  set κ := x0' % k with hκdef
  have huqK : UniqRep k (resid A k) (resid A k) κ κ := by
    intro X hX Y hY e
    rw [← resid_resid A hkd] at hX hY
    obtain ⟨y, hy, rfl⟩ := mem_resid.1 hX
    obtain ⟨z, hz, rfl⟩ := mem_resid.1 hY
    have := huq y (mem_insert_of_mem hy) z (mem_insert_of_mem hz) (by
      rw [Int.add_emod, e, Int.add_emod x0' y0', hκ])
    exact ⟨this.1, this.2.trans hκ⟩
  have hκK : κ ∈ resid A k := hx0K
  -- `ᾱ ≠ κ` forces `α = β`
  have hαβ : α % k ≠ κ → α = β := by
    intro hne
    rw [← resid_resid A hkd] at hαK
    obtain ⟨z, hz, ez⟩ := mem_resid.1 hαK
    have := fB z (mem_insert_of_mem hz) (by rw [ez, hκ]; exact hne) α hαb.1 hαb.2 ez.symm
    rcases mem_insert.1 this with e | h'
    · exact e
    · exact absurd h' hαP
  have hβα : β % k ≠ κ → α = β := by
    intro hne
    rw [← resid_resid A hkd] at hβK
    obtain ⟨z, hz, ez⟩ := mem_resid.1 hβK
    have := fA z (mem_insert_of_mem hz) (by rw [ez]; exact hne) β hβb.1 hβb.2 ez.symm
    rcases mem_insert.1 this with e | h'
    · exact e.symm
    · exact absurd h' hβP
  have hcrK : ((resid (resid A k + resid A k) k).card : ℤ) + 1 = 2 * (resid A k).card := by
    push_cast at hcr ⊢; omega
  by_cases hακ : α % k = κ
  · have hβκ : β % k = κ := by
      by_contra hne; have := hβα hne; rw [← this] at hne; exact hne hακ
    exact h.star hQL hβ0 hk2 hkm hkd hκK (fun y hy hyκ y' h0 h1 hy' => by
        have := fA y (mem_insert_of_mem hy) hyκ y' h0 h1 hy'
        rcases mem_insert.1 this with e | h'
        · exact absurd (by rw [← hακ, ← e, hy']) hyκ
        · exact h') hcrK huqK
  have hαβ' := hαβ hακ
  subst hαβ'
  have hh2 : 2 ≤ m / k := by
    have hnk : m = (m / k) * k := (Int.ediv_mul_cancel hkd).symm
    by_contra hc; push Not at hc
    have : (m / k) * k ≤ 1 * k := mul_le_mul_of_nonneg_right (by omega) hk0.le
    omega
  by_cases h4 : 4 ≤ m / k
  · exact h.star2 hQL hβ0 hk2 hkm hkd hκK h4 (by
        intro X hX hXκ
        have hXA : X ∈ resid (insert α (resid A m)) k := by rw [hKA]; exact hX
        have hfull := full_def hm0 hk0 hkd (x0 := x0') fA hXA (by rw [show x0' % k = κ from rfl]; exact hXκ)
        have hsub : (insert α (resid A m)).filter (fun x => x % k = X) ⊆
            insert α ((resid A m).filter (fun x => x % k = X)) := by
          intro z hz
          obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
          rcases mem_insert.1 hz1 with e | h'
          · rw [e]; exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_filter.2 ⟨h', hz2⟩)
        have := (card_le_card hsub).trans (card_insert_le _ _)
        push_cast at this ⊢; omega) hcrK huqK
  · exact hT2e m a k κ α A h hD hm3 hap hk2 hkm hkd (by omega) hκK hαb.1 hαb.2 hαP hαK hακ
      (fun x hx hxκ => fA x hx hxκ) hcrK huqK hS hSap

end TC

end BridgePlan.Finite
