import P.Bridge.Finite.Wr2

/-!
# WRAP core: the aperiodic sum (w4.tex l.931–962)

If `D = P + Q` is aperiodic, Kneser gives `|D| = a + b − 2`, so `a = E + 2` and no class outside `P` is
doubled (`β = 0`). Kemperman's theorem (`KempermanHyp`): an elementary pair of type (II) carries
position heights; types (I), (III) are excluded by sizes; type (IV) is the missing class
`|D| = m − 1`; a proper quasi-period gives the partial-coset shape, where full fibres over a class
outside `U` would double a class outside `P`, so `(U ∖ α) + (V ∖ β) ⊆ U` and the quotient lemma (2)
applies. Conclusion `WD.aper`: `|D| = m − 1`, `a = E + 2`, `β = 0`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace WD

variable {m l a b E : ℤ} {A B : Finset ℤ} (h : WD m l a b E A B)
include h

/-- The aperiodic sizes. -/
theorem aper_sizes (hK : KneserRes) (hap : Aper m (resid (A + B) m)) :
    ((resid (A + B) m).card : ℤ) = a + b - 2 ∧ a = E + 2 ∧ betaR (A + B) m (resid A m) = 0 := by
  have hm := h.mpos
  obtain ⟨hk, hk0, hkn, -, hkcl, hkK⟩ := hK m (resid A m) (resid B m) hm ⟨0, h.zeroP⟩ ⟨0, h.zeroQ⟩
    h.P_bd h.Q_bd
  have e : (resid A m + resid B m).image (· % m) = resid (A + B) m := resid_add A B m
  rw [e] at hkcl hkK
  have hk1 : hk = 1 := by
    by_contra hk1
    obtain ⟨K, hK'⟩ := hkn
    have hKpos : 0 < K := by
      rcases lt_trichotomy K 0 with h' | h' | h'
      · nlinarith
      · rw [h', mul_zero] at hK'; omega
      · exact h'
    have hnK : m / hk = K := by rw [hK']; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hnK] at hkcl
    have hKn : K < m := by
      have : 2 ≤ hk := by omega
      rw [hK']; nlinarith
    obtain ⟨s, hs, hs'⟩ := hap K hKpos hKn
    exact hs' (hkcl s hs)
  rw [hk1] at hkK
  have := h.count; have := h.D_le; have := h.cardP; have := h.cardQ
  have := betaR_nonneg' (A + B) m (resid A m); have := h.haE
  refine ⟨by omega, by omega, by omega⟩

set_option maxHeartbeats 1600000 in
/-- **The aperiodic sum: the missing class.** -/
theorem aper (hK : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp)
    (hap : Aper m (resid (A + B) m)) :
    ((resid (A + B) m).card : ℤ) = m - 1 ∧ a = E + 2 ∧ betaR (A + B) m (resid A m) = 0 := by
  have hm := h.mpos
  obtain ⟨hD, haE, hβ⟩ := h.aper_sizes hK hap
  have hcP := h.cardP; have hcQ := h.cardQ; have hDlt := h.D_lt
  set P := resid A m with hPdef
  set Q := resid B m with hQdef
  have hsum : resid (P + Q) m = resid (A + B) m := resid_add A B m
  rcases hKem m P Q hm h.P_bd h.Q_bd ⟨0, h.zeroP⟩ ⟨0, h.zeroQ⟩ (by rw [hsum]; omega)
      (Or.inl (by rw [hsum]; exact hap)) with hE |
      ⟨k, hk2, hkm, hkd, x0, hx0, y0, hy0, hPf, hQf, hcrit, huniq⟩
  · rcases hE with h1 | h1 | ⟨g, g', d, hP1, hP2, -⟩ | h1 | ⟨h1, -⟩
    · have := h.ha4; omega
    · have := h.hb4; omega
    · -- progressions: position heights
      exfalso
      have hmem : ∀ (X : Finset ℤ) (g : ℤ),
          X = (range X.card).image (fun i : ℕ => (g + i * d) % m) →
          ∀ e ∈ cends X m d, e = (g + ((X.card - 1 : ℕ) : ℤ) * d) % m := by
        intro X g hX e he
        obtain ⟨he1, he2⟩ := mem_filter.1 he
        rw [hX] at he1
        obtain ⟨i, hi, rfl⟩ := mem_image.1 he1
        rw [mem_range] at hi
        by_contra hne
        have hi' : i + 1 < X.card := by
          by_contra hc'; apply hne; congr 3; omega
        apply he2
        rw [hX]
        refine mem_image.2 ⟨i + 1, mem_range.2 hi', ?_⟩
        have e1 : (g + (i : ℤ) * d) % m + d ≡ g + (i : ℤ) * d + d [ZMOD m] :=
          (Int.mod_modEq _ m).add_right d
        show (g + ((i + 1 : ℕ) : ℤ) * d) % m = ((g + (i : ℤ) * d) % m + d) % m
        rw [show ((g + (i : ℤ) * d) % m + d) % m = (g + (i : ℤ) * d + d) % m from e1]
        push_cast; ring_nf
      by_cases hg : Int.gcd d m = 1
      · set d' := Int.gcdA d m
        have hd' : d * d' ≡ 1 [ZMOD m] := by
          have hb := Int.gcd_eq_gcd_ab d m
          rw [hg] at hb
          show (d * d') % m = 1 % m
          rw [show d * d' = 1 + m * (-(Int.gcdB d m)) by push_cast at hb; linarith,
            Int.add_mul_emod_self_left]
        have hR := pos_res hm hd' (fun x hx => ap_index hm h.P_bd hg hd' (hmem _ g hP1) hx)
          (fun y hy => ap_index hm h.Q_bd hg hd' (hmem _ g' hP2) hy)
          (by show ((P.card : ℤ) + Q.card ≤ m); omega)
          (by show 2 ≤ P.card; have := h.ha4; omega) h.P_bd
        exact h.hnh m.toNat (by rw [Int.toNat_of_nonneg hm.le])
          (hasHeightMod_of_res (k := m.toNat) (by omega) (by
            rw [Int.toNat_of_nonneg hm.le]
            exact hR))
      · set g0 : ℤ := (Int.gcd d m : ℤ)
        have hg0d : g0 ∣ d := Int.gcd_dvd_left d m
        have hg0n : g0 ∣ m := Int.gcd_dvd_right d m
        have hg0 : 2 ≤ g0 := by
          have h1 : Int.gcd d m ≠ 0 := by intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
          have : (Int.gcd d m : ℤ) ≠ 1 := by exact_mod_cast hg
          omega
        have hcls : ∀ (X : Finset ℤ) (g : ℤ),
            X = (range X.card).image (fun i : ℕ => (g + i * d) % m) →
            (0 : ℤ) ∈ X → ∀ x ∈ X, x % g0 = 0 := by
          intro X g hX h0 x hx
          have key : ∀ y ∈ X, y % g0 = g % g0 := by
            intro y hy
            rw [hX] at hy
            obtain ⟨i, -, rfl⟩ := mem_image.1 hy
            rw [Int.emod_emod_of_dvd _ hg0n]
            obtain ⟨u, hu⟩ := hg0d
            rw [hu, show g + (i : ℤ) * (g0 * u) = g + g0 * (i * u) by ring,
              Int.add_mul_emod_self_left]
          rw [key x hx, ← key 0 h0]; simp
        exact gen_sub h.hgen hg0 hg0n (fun x hx => by
          rcases mem_union.1 hx with hx | hx
          · exact hcls _ g hP1 h.zeroP x hx
          · exact hcls _ g' hP2 h.zeroQ x hx)
    · rw [hsum] at h1; omega
    · rw [hsum] at h1; exact ⟨by omega, haE, hβ⟩
  · -- a proper quasi-period: the partial-coset shape
    exfalso
    have hk : 0 < k := by omega
    set U := resid P k with hUdef
    set V := resid Q k with hVdef
    have hUA : U = resid A k := resid_resid A hkd
    have hVB : V = resid B k := resid_resid B hkd
    have hUb : ∀ x ∈ U, 0 ≤ x ∧ x < k := fun x hx => resid_bd hk hx
    have hVb : ∀ x ∈ V, 0 ≤ x ∧ x < k := fun x hx => resid_bd hk hx
    set α := x0 % k
    set β := y0 % k
    have hαU : α ∈ U := mem_resid.2 ⟨x0, hx0, rfl⟩
    have hβV : β ∈ V := mem_resid.2 ⟨y0, hy0, rfl⟩
    have h0V : (0 : ℤ) ∈ V := mem_resid.2 ⟨0, h.zeroQ, by simp⟩
    have h0U : (0 : ℤ) ∈ U := mem_resid.2 ⟨0, h.zeroP, by simp⟩
    have huq : UniqRep k U V α β := by
      intro X hX Y hY e
      obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
      obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
      have : (x + y) % k = (x0 + y0) % k := by
        rw [Int.add_emod, e, ← Int.add_emod]
      exact huniq x hx y hy this
    have hnk : m = (m / k) * k := (Int.ediv_mul_cancel hkd).symm
    have hh2 : 2 ≤ m / k := by
      by_contra hc'; push Not at hc'
      have : (m / k) * k ≤ 1 * k := mul_le_mul_of_nonneg_right (by omega) hk.le
      omega
    -- full fibres add into `U`
    have hfull : ∀ X ∈ U, X ≠ α → ∀ Y ∈ V, Y ≠ β → (X + Y) % k ∈ U := by
      intro X hX hXa Y hY hYb
      by_contra hc
      obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
      obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
      have hfX : ∀ r, 0 ≤ r → r < m → r % k = x % k → r ∈ resid A m := hPf x hx hXa
      have hfY : ∀ r, 0 ≤ r → r < m → r % k = y % k → r ∈ resid B m := hQf y hy hYb
      have f1 := fibre_lower A hk (by omega) hnk (resid_bd hk (mem_resid.2 ⟨x, hx, rfl⟩) :
        0 ≤ x % k ∧ x % k < k) hfX
      have f2 := fibre_lower B hk (by omega) hnk (resid_bd hk (mem_resid.2 ⟨y, hy, rfl⟩) :
        0 ≤ y % k ∧ y % k < k) hfY
      have hne1 : (A.filter (fun x' => x' % k = x % k)).Nonempty := card_pos.1 (by omega)
      have hne2 : (B.filter (fun y' => y' % k = y % k)).Nonempty := card_pos.1 (by omega)
      have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hne1 hne2
      set c := (x % k + y % k) % k
      have hsub : A.filter (fun x' => x' % k = x % k) + B.filter (fun y' => y' % k = y % k) ⊆
          (A + B).filter (fun t => t % k = c) := by
        intro z hz
        obtain ⟨x', hx', y', hy', rfl⟩ := mem_add.1 hz
        obtain ⟨hx1, hx2⟩ := mem_filter.1 hx'
        obtain ⟨hy1, hy2⟩ := mem_filter.1 hy'
        exact mem_filter.2 ⟨add_mem_add hx1 hy1, by rw [Int.add_emod, hx2, hy2]⟩
      have hT := card_le_card hsub
      have hb := beta_ge (A + B) P {c} hm hk hkd
        (fun c' hc' => by
          rw [mem_singleton.1 hc']; exact ⟨Int.emod_nonneg _ hk.ne', Int.emod_lt_of_pos _ hk⟩)
        (fun c' hc' s hs e => by
          rw [mem_singleton.1 hc'] at e
          apply hc
          rw [← e]; exact mem_resid.2 ⟨s, hs, rfl⟩)
      rw [sum_singleton] at hb
      omega
    have hU2 : 2 ≤ U.card := by
      by_contra hc
      exact h.quot_single hk2 hkd (fun x hx => by
        rw [← hUA] at hx
        exact card_le_one.1 (by omega) x hx 0 h0U)
    have hR := hQL k U V hk hUb hVb hU2 (card_pos.2 ⟨0, h0V⟩) h0V hcrit
      (Or.inr (Or.inr ⟨α, hαU, β, hβV, huq, hfull⟩))
    rw [hUA, hVB] at hR
    exact h.noRes hk hkd hR

end WD

end BridgePlan.Finite
