import P.Bridge.Finite.E0Q

/-!
# Prop E0 (a): data, elementary pairs, the aperiodic sum with a large quasi-period (w4b l.760–768)

`ED n A B`: residues `P, Q` of `A, B` modulo `n`, `u = |P| ≥ 12`, `u ≤ v = |Q| ≤ u + 1`, `Λ = P ∪ Q`
generating, `k = |Λ| − u ≥ 1`, the budget `|D| + β ≤ u + v + 1 − k` (eq. `eq:w4b-E0budget`), and the
assumption `|D| ≤ u + v − 1` to be refuted (with `|D| ≤ n − 2`). Goal: a height modulo a divisor of `n`.

`elem_gen`: an elementary pair with a critical, non-full sum and no type (IV) gives a height (positions,
or a proper subgroup against generation). `ED.aper_sizes`: an aperiodic `D` has `|D| = u + v − 1`, so
`k ≤ 2`, `β ≤ 1`. `ED.quasi_big`: a quasi-period of order `h₁ = n/K ≥ 3` gives a height by the quotient
test with `η = 0`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The data of Prop E0 (a), residue form. -/
structure ED (n : ℤ) (A B : Finset ℤ) : Prop where
  hn : 3 ≤ n
  h0P : (0 : ℤ) ∈ resid A n
  h0Q : (0 : ℤ) ∈ resid B n
  hu : 12 ≤ (resid A n).card
  huv : (resid A n).card ≤ (resid B n).card
  hvu : (resid B n).card ≤ (resid A n).card + 1
  hgen : (insert n (resid A n ∪ resid B n)).gcd id = 1
  hk : (resid A n).card + 1 ≤ (resid A n ∪ resid B n).card
  hbud : ((resid (A + B) n).card : ℤ) + betaR (A + B) n (resid A n ∪ resid B n) ≤
    2 * (resid A n).card + (resid B n).card + 1 - (resid A n ∪ resid B n).card
  hsmall : ((resid (A + B) n).card : ℤ) ≤ (resid A n).card + (resid B n).card - 1
  hc : ((resid (A + B) n).card : ℤ) ≤ n - 2

/-- Elementary pairs with a critical, non-full sum and no type (IV) give a height. -/
theorem elem_gen {U V : Finset ℤ} {N : ℤ} (hN : 0 < N) (hUb : ∀ x ∈ U, 0 ≤ x ∧ x < N)
    (hVb : ∀ x ∈ V, 0 ≤ x ∧ x < N) (h0U : (0 : ℤ) ∈ U) (h0V : (0 : ℤ) ∈ V)
    (hU2 : 2 ≤ U.card) (hV2 : 2 ≤ V.card)
    (hsub : ∀ g, 2 ≤ g → g ∣ N → (∀ x ∈ U ∪ V, x % g = 0) → False)
    (hcrit : ((resid (U + V) N).card : ℤ) + 1 = U.card + V.card)
    (hfull : ((resid (U + V) N).card : ℤ) < N)
    (hIV : ¬ (((resid (U + V) N).card : ℤ) + 1 = N ∧
      ∀ x ∈ U, ∀ y ∈ V, ∃ x' ∈ U, ∃ y' ∈ V, x' ≠ x ∧ (x' + y') % N = (x + y) % N))
    (hE : ElemPair N U V) : ResHeight N U V := by
  rcases hE with h1 | h1 | ⟨g, g', d, hP1, hP2, -⟩ | h1 | h1
  · omega
  · omega
  · have hmem : ∀ (X : Finset ℤ) (g : ℤ), X = (range X.card).image (fun i : ℕ => (g + i * d) % N) →
        ∀ e ∈ cends X N d, e = (g + ((X.card - 1 : ℕ) : ℤ) * d) % N := by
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
      have e1 : (g + (i : ℤ) * d) % N + d ≡ g + (i : ℤ) * d + d [ZMOD N] :=
        (Int.mod_modEq _ N).add_right d
      show (g + ((i + 1 : ℕ) : ℤ) * d) % N = ((g + (i : ℤ) * d) % N + d) % N
      rw [show ((g + (i : ℤ) * d) % N + d) % N = (g + (i : ℤ) * d + d) % N from e1]
      push_cast; ring_nf
    by_cases hg : Int.gcd d N = 1
    · set d' := Int.gcdA d N
      have hd' : d * d' ≡ 1 [ZMOD N] := by
        have hb := Int.gcd_eq_gcd_ab d N
        rw [hg] at hb
        show (d * d') % N = 1 % N
        rw [show d * d' = 1 + N * (-(Int.gcdB d N)) by push_cast at hb; linarith,
          Int.add_mul_emod_self_left]
      exact pos_res hN hd' (fun x hx => ap_index hN hUb hg hd' (hmem _ g hP1) hx)
        (fun y hy => ap_index hN hVb hg hd' (hmem _ g' hP2) hy) (by omega) hU2 hUb
    · exfalso
      set g0 : ℤ := (Int.gcd d N : ℤ)
      have hg0d : g0 ∣ d := Int.gcd_dvd_left d N
      have hg0n : g0 ∣ N := Int.gcd_dvd_right d N
      have hg0 : 2 ≤ g0 := by
        have h1 : Int.gcd d N ≠ 0 := by intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
        have : (Int.gcd d N : ℤ) ≠ 1 := by exact_mod_cast hg
        omega
      have hcls : ∀ (X : Finset ℤ) (g : ℤ), X = (range X.card).image (fun i : ℕ => (g + i * d) % N) →
          (0 : ℤ) ∈ X → ∀ x ∈ X, x % g0 = 0 := by
        intro X g hX h0 x hx
        have key : ∀ y ∈ X, y % g0 = g % g0 := by
          intro y hy
          rw [hX] at hy
          obtain ⟨i, -, rfl⟩ := mem_image.1 hy
          rw [Int.emod_emod_of_dvd _ hg0n]
          obtain ⟨u, hu⟩ := hg0d
          rw [hu, show g + (i : ℤ) * (g0 * u) = g + g0 * (i * u) by ring, Int.add_mul_emod_self_left]
        rw [key x hx, ← key 0 h0]; simp
      exact hsub g0 hg0 hg0n (fun x hx => by
        rcases mem_union.1 hx with hx | hx
        · exact hcls _ g hP1 h0U x hx
        · exact hcls _ g' hP2 h0V x hx)
  · omega
  · exact (hIV h1).elim

/-- A full class: no missing points. -/
theorem full_def {P : Finset ℤ} {n k x0 X : ℤ} (hn : 0 < n) (hk : 0 < k) (hkd : k ∣ n)
    (hfull : ∀ x ∈ P, x % k ≠ x0 % k → ∀ x', 0 ≤ x' → x' < n → x' % k = x % k → x' ∈ P)
    (hX : X ∈ resid P k) (hXx : X ≠ x0 % k) :
    n / k - ((P.filter (fun x => x % k = X)).card : ℤ) ≤ 0 := by
  obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
  have hcl := card_class (l := n) hk (Int.ediv_pos_of_pos_of_dvd hn hk.le hkd)
    (Int.mul_ediv_cancel' hkd).symm (Int.emod_nonneg x hk.ne') (Int.emod_lt_of_pos x hk)
  have : (Ico 0 n).filter (fun r => r % k = x % k) ⊆ P.filter (fun z => z % k = x % k) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
    obtain ⟨h0, h1⟩ := mem_Ico.1 hr1
    exact mem_filter.2 ⟨hfull x hx hXx r h0 h1 hr2, hr2⟩
  have := card_le_card this
  omega

namespace ED

variable {n : ℤ} {A B : Finset ℤ} (h : ED n A B)
include h

theorem npos : 0 < n := by have := h.hn; omega

theorem Pb : ∀ x ∈ resid A n, 0 ≤ x ∧ x < n := fun x hx => resid_bd h.npos hx

theorem Qb : ∀ x ∈ resid B n, 0 ≤ x ∧ x < n := fun x hx => resid_bd h.npos hx

theorem sumD : resid (resid A n + resid B n) n = resid (A + B) n := resid_add A B n

theorem sub (g : ℤ) (hg : 2 ≤ g) (hgn : g ∣ n) (hall : ∀ x ∈ resid A n ∪ resid B n, x % g = 0) :
    False := gen_sub h.hgen hg hgn hall

/-- Aperiodic sum: the sizes. -/
theorem aper_sizes (hK : KneserRes) (hap : Aper n (resid (A + B) n)) :
    ((resid (A + B) n).card : ℤ) + 1 = (resid A n).card + (resid B n).card ∧
    betaR (A + B) n (resid A n ∪ resid B n) +
      (((resid A n ∪ resid B n).card : ℤ) - (resid A n).card) ≤ 2 := by
  have hn := h.npos
  obtain ⟨hk, hk0, hkn, -, hkcl, hkK⟩ := hK n (resid A n) (resid B n) hn ⟨0, h.h0P⟩ ⟨0, h.h0Q⟩
    h.Pb h.Qb
  have e : (resid A n + resid B n).image (· % n) = resid (A + B) n := h.sumD
  rw [e] at hkcl hkK
  have hk1 : hk = 1 := by
    by_contra hk1
    obtain ⟨K, hK⟩ := hkn
    have hKpos : 0 < K := by
      rcases lt_trichotomy K 0 with h' | h' | h'
      · nlinarith
      · rw [h', mul_zero] at hK; omega
      · exact h'
    have hnK : n / hk = K := by rw [hK]; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hnK] at hkcl
    have hKn : K < n := by
      have : 2 ≤ hk := by omega
      rw [hK]; nlinarith
    obtain ⟨s, hs, hs'⟩ := hap K hKpos hKn
    exact hs' (hkcl s hs)
  rw [hk1] at hkK
  have hβ := betaR_nonneg' (A + B) n (resid A n ∪ resid B n)
  have hb := h.hbud; have hs := h.hsmall
  refine ⟨by omega, by omega⟩

/-- Kemperman's output, quasi-period of order `n/K ≥ 3`: the quotient test with `η = 0`. -/
theorem quasi_big (hK : KneserRes) (hQL : QuotLemmaHyp) (hTS : TwoSingHyp)
    (hap : Aper n (resid (A + B) n)) {K x0 y0 : ℤ} (hK2 : 2 ≤ K) (hKd : K ∣ n)
    (h3 : 3 ≤ n / K) (hx0 : x0 ∈ resid A n) (hy0 : y0 ∈ resid B n)
    (hfP : ∀ x ∈ resid A n, x % K ≠ x0 % K → ∀ x', 0 ≤ x' → x' < n → x' % K = x % K →
      x' ∈ resid A n)
    (hfQ : ∀ y ∈ resid B n, y % K ≠ y0 % K → ∀ y', 0 ≤ y' → y' < n → y' % K = y % K →
      y' ∈ resid B n)
    (hcr : ((resid (resid (resid A n) K + resid (resid B n) K) K).card : ℤ) + 1 =
      (resid (resid A n) K).card + (resid (resid B n) K).card)
    (huq : ∀ x ∈ resid A n, ∀ y ∈ resid B n, (x + y) % K = (x0 + y0) % K →
      x % K = x0 % K ∧ y % K = y0 % K) :
    ∃ k' : ℕ, (k' : ℤ) ∣ n ∧ HasHeightMod A B k' := by
  have hn := h.npos
  have hK0 : 0 < K := by omega
  obtain ⟨-, hβk⟩ := h.aper_sizes hK hap
  have hβ0 := betaR_nonneg' (A + B) n (resid A n ∪ resid B n)
  have hkA := h.hk; have huv := h.huv
  rw [resid_resid A hKd, resid_resid B hKd, resid_add] at hcr
  have hR := qtest (A := A) (B := B) (k := ((resid A n ∪ resid B n).card : ℤ) - (resid A n).card)
    (ηA := 0) (ηB := 0) hQL hTS hn hK2 hKd h.h0P h.h0Q h.hgen
    (by rw [← resid_resid A hKd]; exact mem_resid.2 ⟨x0, hx0, rfl⟩)
    (by rw [← resid_resid B hKd]; exact mem_resid.2 ⟨y0, hy0, rfl⟩)
    (fun X hX hXα => full_def hn hK0 hKd hfP (by rw [resid_resid A hKd]; exact hX) hXα)
    (fun Y hY hYβ => full_def hn hK0 hKd hfQ (by rw [resid_resid B hKd]; exact hY) hYβ)
    hcr
    (by
      intro X hX Y hY e
      rw [← resid_resid A hKd] at hX; rw [← resid_resid B hKd] at hY
      obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
      obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
      apply huq x hx y hy
      rw [Int.add_emod, e, ← Int.add_emod])
    (by omega) (by omega) le_rfl le_rfl (by omega) (by omega)
  exact res_goal hK0 hKd hR

end ED

end BridgePlan.Finite
