import P.Bridge.Finite.TW1
import P.Bridge.Finite.SmallH

/-!
(Copy of `TC3` in namespace `W`, for the weaker bound `2a − 1 ≤ m`.)

# THRESHOLD's integer consequence: no period, first part (w4.tex `lem:thperiodic`, l.1337–1366)

`TP`: `TC` with `K` the least period of `D` (`h = m/K ≥ 2`, `W = D mod K` aperiodic). `TP.kneser`:
`|W| ≥ 2n − 1` (`n = |U|`, `U = P mod K`). `TP.not2n`: `|W| ≥ 2n` is impossible (then `i = 0`,
`β = 0`, and a class of `W` outside `U` has `2h − 1` integer sums). `TP.small`: `n ≤ 3` is impossible
(`small_height` gives a height on `(U, U)`). `card_pairs`: `2·#{x ≤ y} = n² + n`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite.W

set_option linter.unusedSectionVars false

/-- The periodic data of `TC`. -/
structure TP (m a K : ℤ) (A : Finset ℤ) : Prop where
  tc : TC m a A
  hK2 : 2 ≤ K
  hKn : K < m
  hKd : K ∣ m
  hfullD : ∀ r, 0 ≤ r → r < m → r % K ∈ resid (A + A) K → r ∈ resid (A + A) m
  hDcard : ((resid (A + A) m).card : ℤ) = (m / K) * (resid (A + A) K).card
  hWaper : ∀ g, 0 < g → g < K → ∃ c ∈ resid (A + A) K, (c + g) % K ∉ resid (A + A) K

theorem card_pairs (U : Finset ℤ) :
    2 * ((U ×ˢ U).filter (fun p : ℤ × ℤ => p.1 ≤ p.2)).card = U.card * U.card + U.card := by
  set M := (U ×ˢ U).filter (fun p : ℤ × ℤ => p.1 ≤ p.2)
  set M' := (U ×ˢ U).filter (fun p : ℤ × ℤ => p.2 ≤ p.1)
  have hMM : M'.card = M.card := by
    apply card_bij (fun p _ => (p.2, p.1))
    · intro p hp; simp only [M, M', mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _ q _ e; simp only [Prod.mk.injEq] at e; exact Prod.ext e.2 e.1
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [M, M', mem_filter, mem_product] at hq ⊢; exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
  have hun : M ∪ M' = U ×ˢ U := by
    ext p; simp only [M, M', mem_union, mem_filter]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h; rcases le_total p.1 p.2 with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  have hint : M ∩ M' = (U.image (fun x => (x, x))) := by
    ext p; simp only [M, M', mem_inter, mem_filter, mem_product, mem_image]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, h3⟩, ⟨-, h4⟩⟩; exact ⟨p.1, h1, Prod.ext rfl (le_antisymm h3 h4)⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨⟨hx, hx⟩, le_rfl⟩, ⟨⟨hx, hx⟩, le_rfl⟩⟩
  have e := card_union_add_card_inter M M'
  rw [hun, hint, card_product, card_image_of_injective _ (fun x y h => by
    simp only [Prod.mk.injEq] at h; exact h.1), hMM] at e
  omega

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

theorem per (hap : ¬ Aper m (resid (A + A) m)) : ∃ K, TP m a K A := by
  have hm0 := h.mpos
  have hDb : ∀ z ∈ resid (A + A) m, 0 ≤ z ∧ z < m := fun z hz => resid_bd hm0 hz
  unfold Aper at hap
  push Not at hap
  obtain ⟨K, hK0, hKn, hKd, hcl, hmin⟩ := min_period hm0 hDb hap
  obtain ⟨hpre, hcard, haper⟩ := period_quot hm0 hDb hK0 hKd hcl hmin
  rw [show resid (resid (A + A) m) K = resid (A + A) K from resid_resid _ hKd] at hpre hcard haper
  have hK2 : 2 ≤ K := by
    by_contra hc
    have hK1 : K = 1 := by omega
    have h0 : (0 : ℤ) ∈ resid (A + A) K :=
      mem_resid.2 ⟨0 + 0, add_mem_add h.h0 h.h0, by rw [hK1]; simp⟩
    have hsub : Ico 0 m ⊆ resid (A + A) m := fun r hr => by
      obtain ⟨h0', h1'⟩ := mem_Ico.1 hr
      exact hpre r h0' h1' (by rw [hK1, Int.emod_one]; rw [hK1] at h0; exact h0)
    have := card_le_card hsub
    rw [Int.card_Ico] at this
    have := h.count; have := betaR_nonneg' (A + A) m (resid A m); have := h.hm2; omega
  exact ⟨K, h, hK2, hKn, hKd, hpre, hcard, haper⟩

end TC

namespace TP

variable {m a K : ℤ} {A : Finset ℤ} (h : TP m a K A)
include h

theorem Kpos : 0 < K := by have := h.hK2; omega

theorem mpos : 0 < m := h.tc.mpos

theorem hpos : 0 < m / K := Int.ediv_pos_of_pos_of_dvd h.mpos h.Kpos.le h.hKd

theorem nK : m = (m / K) * K := (Int.ediv_mul_cancel h.hKd).symm

theorem h2 : 2 ≤ m / K := by
  by_contra hc; push Not at hc
  have : (m / K) * K ≤ 1 * K := mul_le_mul_of_nonneg_right (by omega) h.Kpos.le
  have := h.hKn; have := h.nK; omega

theorem residAK : resid (resid A m) K = resid A K := resid_resid A h.hKd

theorem W_eq : resid (A + A) K = resid (resid A K + resid A K) K := (resid_add A A K).symm

theorem h0U : (0 : ℤ) ∈ resid A K := mem_resid.2 ⟨0, h.tc.h0, by simp⟩

theorem AU : ((resid A m).card : ℤ) ≤ (m / K) * (resid A K).card := by
  have := card_le_hk_mul (resid A m) K (m / K) m h.Kpos h.hpos (by rw [mul_comm]; exact h.nK)
    (fun x hx => resid_bd h.mpos hx)
  rwa [h.residAK] at this

theorem U2 : 2 ≤ (resid A K).card := by
  by_contra hc; push Not at hc
  have hz := le_one_zero h.h0U (by omega)
  have : K ∣ A.gcd id := Finset.dvd_gcd (fun x hx => by
    have := hz (x % K) (mem_resid.2 ⟨x, hx, rfl⟩)
    exact Int.dvd_of_emod_eq_zero this)
  rw [h.tc.hgcd] at this
  have := Int.le_of_dvd one_pos this; have := h.hK2; omega

/-- Kneser on the images. -/
theorem kneser (hK : KneserRes) :
    2 * ((resid A K).card : ℤ) - 1 ≤ (resid (A + A) K).card := by
  have hK0 := h.Kpos
  obtain ⟨hk, hk0, hkn, -, hkcl, hkK⟩ := hK K (resid A K) (resid A K) hK0 ⟨0, h.h0U⟩ ⟨0, h.h0U⟩
    (fun x hx => resid_bd hK0 hx) (fun x hx => resid_bd hK0 hx)
  have e : (resid A K + resid A K).image (· % K) = resid (A + A) K := h.W_eq.symm
  rw [e] at hkcl hkK
  have hk1 : hk = 1 := by
    by_contra hk1
    obtain ⟨K', hK'⟩ := hkn
    have hK'pos : 0 < K' := by
      rcases lt_trichotomy K' 0 with h' | h' | h'
      · nlinarith
      · rw [h', mul_zero] at hK'; omega
      · exact h'
    have hnK : K / hk = K' := by rw [hK']; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hnK] at hkcl
    have : K' < K := by have : 2 ≤ hk := by omega
                        rw [hK']; nlinarith
    obtain ⟨c, hc, hc'⟩ := h.hWaper K' hK'pos this
    exact hc' (hkcl c hc)
  rw [hk1] at hkK; push_cast at hkK; omega

theorem defA {X : ℤ} (hX : X ∈ resid A K) :
    m / K - ((resid A m).filter (fun x => x % K = X)).card ≤
      (m / K) * (resid A K).card - (resid A m).card := by
  have := def_le (Xs := resid A m) h.Kpos h.hKd h.mpos (fun x hx => resid_bd h.mpos hx)
    (c := X) (by rw [h.residAK]; exact hX)
  rwa [h.residAK] at this

theorem clA (X : ℤ) (h0 : 0 ≤ X) (h1 : X < K) :
    (((resid A m).filter (fun x => x % K = X)).card : ℤ) ≤ m / K :=
  class_le h.Kpos h.hKd h.mpos (fun x hx => resid_bd h.mpos hx) h0 h1

/-- `|W| ≥ 2n` is impossible. -/
theorem not2n (hK : KneserRes) : ((resid (A + A) K).card : ℤ) ≤ 2 * (resid A K).card - 1 := by
  by_contra hc; push Not at hc
  have hK0 := h.Kpos; have hh2 := h.h2; have hAU := h.AU
  have hcnt := h.tc.count; have hD := h.hDcard; have hPc := h.tc.Pcard
  have hβ := betaR_nonneg' (A + A) m (resid A m)
  have hW2 : (m / K) * (2 * ((resid A K).card : ℤ)) ≤ (m / K) * (resid (A + A) K).card :=
    mul_le_mul_of_nonneg_left (by omega) h.hpos.le
  have hi0 : (m / K) * ((resid A K).card : ℤ) - (resid A m).card = 0 := by nlinarith
  have hβ0 : betaR (A + A) m (resid A m) = 0 := by nlinarith
  -- a class of `W` outside `U`
  obtain ⟨z, hzW, hzU⟩ : ∃ z ∈ resid (A + A) K, z ∉ resid A K := by
    by_contra hno; push Not at hno
    have := card_le_card (show resid (A + A) K ⊆ resid A K from hno)
    have := h.U2; omega
  have hzW' := hzW
  rw [h.W_eq] at hzW'
  obtain ⟨t, ht, rfl⟩ := mem_resid.1 hzW'
  obtain ⟨X, hX, Y, hY, rfl⟩ := mem_add.1 ht
  have b1 := betaOne (A := A) (B := A) h.mpos hK0 h.hKd (Int.emod_nonneg (X + Y) hK0.ne')
    (Int.emod_lt_of_pos _ hK0) hzU hzU
  rw [union_self] at b1
  have f1 := fibreT (A := A) (B := A) (n := m) h.hKd hX hY
  have d1 := h.defA hX; have d2 := h.defA hY
  omega

/-- `n ≤ 3` is impossible. -/
theorem small (hK : KneserRes) (hn3 : (resid A K).card ≤ 3) : False := by
  have hK0 := h.Kpos
  have hW := h.not2n hK; have hW' := h.kneser hK
  have hU2 := h.U2
  have hp := card_pairs (resid A K)
  have hR := small_height (U := resid A K) (K := K) hK0 (fun x hx => resid_bd hK0 hx) (by
    have : resid (resid A K + resid A K) K = resid (A + A) K := resid_add A A K
    rw [this]
    have e : ((resid (A + A) K).card : ℤ) = 2 * (resid A K).card - 1 := by omega
    have hn : (resid A K).card = 2 ∨ (resid A K).card = 3 := by omega
    rcases hn with hn | hn <;> rw [hn] at hp e <;> omega)
  exact h.tc.noRes hK0 h.hKd hR

end TP

end BridgePlan.Finite.W
