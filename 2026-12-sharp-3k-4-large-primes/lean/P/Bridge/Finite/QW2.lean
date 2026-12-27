import P.Bridge.Finite.LPQ1

/-!
(Copy of `LPQ2` in namespace `W2`: Prop Q with the size condition `κ ≤ u, v` relaxed to `κ ≤ u, v` or `κ + 1 ≤ v` or `κ + 1 ≤ u`, for w9 `lem:w9-eqsize`.)

# Prop Q: data, the aperiodic sum, elementary pairs

`QD`: the hypotheses of `PropQHyp`. If `D = P + Q` is aperiodic, Kneser gives `|D| ≥ u + v − 1`, so
`β = 0`, `λ = κ + 1`, `|D| = u + v − 1` (`QD.aper_sizes`), and an elementary pair of Kemperman's theorem
gives a height (`QD.elem`): progressions of a common difference (positions, or a proper subgroup
against generation); types (I), (III), (IV) are excluded by sizes.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite.W2

set_option linter.unusedSectionVars false

/-- The hypotheses of Prop Q. -/
structure QD (n : ℤ) (A B : Finset ℤ) (κ : ℤ) : Prop where
  hn : 3 ≤ n
  h0P : (0 : ℤ) ∈ resid A n
  h0Q : (0 : ℤ) ∈ resid B n
  hu : 2 ≤ (resid A n).card
  hv : 2 ≤ (resid B n).card
  hgen : (insert n (resid A n ∪ resid B n)).gcd id = 1
  hκ : (κ ≤ (resid A n).card ∧ κ ≤ (resid B n).card) ∨ κ + 1 ≤ (resid B n).card ∨
    κ + 1 ≤ (resid A n).card
  ha : κ + 1 ≤ ((resid A n ∪ resid B n).card : ℤ)
  hb : ((resid (A + B) n).card : ℤ) + betaR (A + B) n (resid A n ∪ resid B n) ≤
      (resid A n).card + (resid B n).card - 1 - ((resid A n ∪ resid B n).card - κ - 1)
  hc : ((resid (A + B) n).card : ℤ) ≤ n - 2

namespace QD

variable {n κ : ℤ} {A B : Finset ℤ} (h : QD n A B κ)
include h

theorem npos : 0 < n := by have := h.hn; omega

theorem Pb : ∀ x ∈ resid A n, 0 ≤ x ∧ x < n := fun x hx => resid_bd h.npos hx

theorem Qb : ∀ x ∈ resid B n, 0 ≤ x ∧ x < n := fun x hx => resid_bd h.npos hx

theorem sumD : resid (resid A n + resid B n) n = resid (A + B) n := resid_add A B n

/-- Aperiodic sum: the sizes. -/
theorem aper_sizes (hK : KneserRes) (hap : Aper n (resid (A + B) n)) :
    betaR (A + B) n (resid A n ∪ resid B n) = 0 ∧
    ((resid A n ∪ resid B n).card : ℤ) = κ + 1 ∧
    ((resid (A + B) n).card : ℤ) = (resid A n).card + (resid B n).card - 1 := by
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
  have hb := h.hb; have ha := h.ha
  refine ⟨by omega, by omega, by omega⟩

/-- Elementary pairs give a height. -/
theorem elem (hK : KneserRes) (hap : Aper n (resid (A + B) n))
    (hE : ElemPair n (resid A n) (resid B n)) :
    ∃ k : ℕ, (k : ℤ) ∣ n ∧ HasHeightMod A B k := by
  have hn := h.npos
  obtain ⟨hβ, hlam, hD⟩ := h.aper_sizes hK hap
  have hu := h.hu; have hv := h.hv; have hc := h.hc
  rcases hE with h1 | h1 | ⟨g, g', d, hP1, hP2, -⟩ | h1 | ⟨h1, -⟩
  · omega
  · omega
  · -- progressions
    have hmem : ∀ (X : Finset ℤ) (g : ℤ), X = (range X.card).image (fun i : ℕ => (g + i * d) % n) →
        ∀ e ∈ cends X n d, e = (g + ((X.card - 1 : ℕ) : ℤ) * d) % n := by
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
      have e1 : (g + (i : ℤ) * d) % n + d ≡ g + (i : ℤ) * d + d [ZMOD n] :=
        (Int.mod_modEq _ n).add_right d
      show (g + ((i + 1 : ℕ) : ℤ) * d) % n = ((g + (i : ℤ) * d) % n + d) % n
      rw [show ((g + (i : ℤ) * d) % n + d) % n = (g + (i : ℤ) * d + d) % n from e1]
      push_cast; ring_nf
    by_cases hg : Int.gcd d n = 1
    · set d' := Int.gcdA d n
      have hd' : d * d' ≡ 1 [ZMOD n] := by
        have hb := Int.gcd_eq_gcd_ab d n
        rw [hg] at hb
        show (d * d') % n = 1 % n
        rw [show d * d' = 1 + n * (-(Int.gcdB d n)) by push_cast at hb; linarith,
          Int.add_mul_emod_self_left]
      have hR := pos_res hn hd' (fun x hx => ap_index hn h.Pb hg hd' (hmem _ g hP1) hx)
        (fun y hy => ap_index hn h.Qb hg hd' (hmem _ g' hP2) hy) (by omega) hu h.Pb
      exact res_goal hn (dvd_refl n) hR
    · exfalso
      set g0 : ℤ := (Int.gcd d n : ℤ)
      have hg0d : g0 ∣ d := Int.gcd_dvd_left d n
      have hg0n : g0 ∣ n := Int.gcd_dvd_right d n
      have hg0 : 2 ≤ g0 := by
        have h1 : Int.gcd d n ≠ 0 := by intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
        have : (Int.gcd d n : ℤ) ≠ 1 := by exact_mod_cast hg
        omega
      have hcls : ∀ (X : Finset ℤ) (g : ℤ), X = (range X.card).image (fun i : ℕ => (g + i * d) % n) →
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
      exact gen_sub h.hgen hg0 hg0n (fun x hx => by
        rcases mem_union.1 hx with hx | hx
        · exact hcls _ g hP1 h.h0P x hx
        · exact hcls _ g' hP2 h.h0Q x hx)
  · rw [h.sumD] at h1; omega
  · rw [h.sumD] at h1; omega

end QD

end BridgePlan.Finite.W2
