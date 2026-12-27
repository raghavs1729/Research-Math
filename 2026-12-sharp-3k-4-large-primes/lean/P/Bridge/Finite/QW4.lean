import P.Bridge.Finite.QW2

/-!
(Copy of `LPQ4` in namespace `W2`: Prop Q with the size condition `κ ≤ u, v` relaxed to `κ ≤ u, v` or `κ + 1 ≤ v` or `κ + 1 ≤ u`, for w9 `lem:w9-eqsize`.)

# Prop Q: the periodic sum, setup (w4b l.700–712)

`QPer`: `D` is a union of classes modulo its least period `K` (`2 ≤ K < n`, `K ∣ n`), its image `W`
modulo `K` is aperiodic. Kneser on the images `U, V` gives `|W| = u' + v' − 1` and
`β + δ + i + j ≤ h − 1` (`h = n/K`, `i, j` the missing points, `δ = λ − κ − 1`) (`QPer.sizes`). Each
class of `U` misses at most `i` points of `P` (`QPer.defA`). `QD.swap`, `QPer.swap`: the hypotheses
are symmetric in `A`, `B`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite.W2

set_option linter.unusedSectionVars false

theorem hasHeightMod_swapQ {A B : Finset ℤ} {k : ℕ} (h : HasHeightMod A B k) : HasHeightMod B A k := by
  obtain ⟨f, g, hfg, hnc⟩ := h
  refine ⟨g, f, fun x hx x' hx' y hy y' hy' e => ?_, hnc.symm⟩
  have := hfg y hy y' hy' x hx x' hx' (by rw [add_comm (y : ℤ) x, add_comm (y' : ℤ) x']; exact e)
  linarith

namespace QD

variable {n κ : ℤ} {A B : Finset ℤ} (h : QD n A B κ)
include h

theorem swap : QD n B A κ := by
  have hb := h.hb
  rw [union_comm (resid A n), add_comm A B] at hb
  exact ⟨h.hn, h.h0Q, h.h0P, h.hv, h.hu, by rw [union_comm]; exact h.hgen, (h.hκ.elim (fun h1 => Or.inl ⟨h1.2, h1.1⟩)
      (fun h1 => h1.elim (fun h2 => Or.inr (Or.inr h2)) (fun h2 => Or.inr (Or.inl h2)))),
    by rw [union_comm]; exact h.ha, by omega, by rw [add_comm]; exact h.hc⟩

end QD

/-- A periodic sum in Prop Q. -/
structure QPer (n : ℤ) (A B : Finset ℤ) (κ K : ℤ) : Prop where
  qd : QD n A B κ
  hK2 : 2 ≤ K
  hKn : K < n
  hKd : K ∣ n
  hfullD : ∀ r, 0 ≤ r → r < n → r % K ∈ resid (A + B) K → r ∈ resid (A + B) n
  hDcard : ((resid (A + B) n).card : ℤ) = (n / K) * (resid (A + B) K).card
  hWaper : ∀ g, 0 < g → g < K → ∃ c ∈ resid (A + B) K, (c + g) % K ∉ resid (A + B) K

namespace QD

variable {n κ : ℤ} {A B : Finset ℤ} (h : QD n A B κ)
include h

/-- A periodic sum has the data `QPer`. -/
theorem per (hap : ¬ Aper n (resid (A + B) n)) : ∃ K, QPer n A B κ K := by
  have hn := h.npos
  have hDb : ∀ z ∈ resid (A + B) n, 0 ≤ z ∧ z < n := fun z hz => resid_bd hn hz
  unfold Aper at hap
  push Not at hap
  obtain ⟨K, hK0, hKn, hKd, hcl, hmin⟩ := min_period hn hDb hap
  obtain ⟨hpre, hcard, haper⟩ := period_quot hn hDb hK0 hKd hcl hmin
  have hmodK : ∀ t, t % n % K = t % K := fun t => Int.emod_emod_of_dvd t hKd
  rw [show resid (resid (A + B) n) K = resid (A + B) K from resid_resid _ hKd] at hpre hcard haper
  have hK2 : 2 ≤ K := by
    by_contra hc
    have hK1 : K = 1 := by omega
    have h0 : (0 : ℤ) ∈ resid (A + B) K := by
      obtain ⟨x, hx, -⟩ := mem_resid.1 h.h0P
      obtain ⟨y, hy, -⟩ := mem_resid.1 h.h0Q
      exact mem_resid.2 ⟨x + y, add_mem_add hx hy, by rw [hK1]; simp⟩
    have hsub : Ico 0 n ⊆ resid (A + B) n := fun r hr => by
      obtain ⟨h0', h1'⟩ := mem_Ico.1 hr
      exact hpre r h0' h1' (by rw [hK1, Int.emod_one]; rw [hK1] at h0; exact h0)
    have := card_le_card hsub
    rw [Int.card_Ico] at this
    have := h.hc; omega
  exact ⟨K, h, hK2, hKn, hKd, hpre, hcard, haper⟩

end QD

/-- A class has at most `n/K` residues. -/
theorem class_le {Xs : Finset ℤ} {n K c : ℤ} (hK : 0 < K) (hKd : K ∣ n) (hn : 0 < n)
    (hXb : ∀ x ∈ Xs, 0 ≤ x ∧ x < n) (hc0 : 0 ≤ c) (hc1 : c < K) :
    ((Xs.filter (fun x => x % K = c)).card : ℤ) ≤ n / K := by
  rw [← card_class (l := n) hK (Int.ediv_pos_of_pos_of_dvd hn hK.le hKd)
    (Int.mul_ediv_cancel' hKd).symm hc0 hc1]
  exact_mod_cast card_le_card (fun x hx => by
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_Ico.2 (hXb x hx1), hx2⟩)

/-- The missing points of one class are at most all the missing points. -/
theorem def_le {Xs : Finset ℤ} {n K c : ℤ} (hK : 0 < K) (hKd : K ∣ n) (hn : 0 < n)
    (hXb : ∀ x ∈ Xs, 0 ≤ x ∧ x < n) (hc : c ∈ resid Xs K) :
    n / K - (Xs.filter (fun x => x % K = c)).card ≤ (n / K) * (resid Xs K).card - Xs.card := by
  have hsum : Xs.card = ∑ d ∈ resid Xs K, (Xs.filter (fun x => x % K = d)).card :=
    card_eq_sum_card_fiberwise (fun x hx => mem_resid.2 ⟨x, hx, rfl⟩)
  have hX : (Xs.card : ℤ) = ∑ d ∈ resid Xs K, ((Xs.filter (fun x => x % K = d)).card : ℤ) := by
    exact_mod_cast hsum
  rw [← sum_erase_add _ _ hc] at hX
  have hrest : ∑ d ∈ (resid Xs K).erase c, ((Xs.filter (fun x => x % K = d)).card : ℤ) ≤
      ((resid Xs K).erase c).card * (n / K) := by
    have := sum_le_sum (s := (resid Xs K).erase c)
      (f := fun d => ((Xs.filter (fun x => x % K = d)).card : ℤ)) (g := fun _ => n / K)
      (fun d hd => by
        have := resid_bd hK (mem_of_mem_erase hd)
        exact class_le hK hKd hn hXb this.1 this.2)
    rwa [sum_const, nsmul_eq_mul] at this
  rw [card_erase_of_mem hc] at hrest
  have h1 : 1 ≤ (resid Xs K).card := card_pos.2 ⟨c, hc⟩
  push_cast [Nat.cast_sub h1] at hrest
  nlinarith

namespace QPer

variable {n κ K : ℤ} {A B : Finset ℤ} (h : QPer n A B κ K)
include h

theorem Kpos : 0 < K := by have := h.hK2; omega

theorem hpos : 0 < n / K := Int.ediv_pos_of_pos_of_dvd h.qd.npos h.Kpos.le h.hKd

theorem nK : n = (n / K) * K := (Int.ediv_mul_cancel h.hKd).symm

theorem h2 : 2 ≤ n / K := by
  by_contra hc; push Not at hc
  have : (n / K) * K ≤ 1 * K := mul_le_mul_of_nonneg_right (by omega) h.Kpos.le
  have := h.hKn; have := h.nK; omega

theorem swap : QPer n B A κ K := by
  have e : B + A = A + B := add_comm B A
  exact ⟨h.qd.swap, h.hK2, h.hKn, h.hKd, by rw [e]; exact h.hfullD, by rw [e]; exact h.hDcard,
    by rw [e]; exact h.hWaper⟩

theorem W_eq : resid (A + B) K = resid (resid A K + resid B K) K := (resid_add A B K).symm

/-- Kneser on the images and the budget. -/
theorem sizes (hK : KneserRes) :
    ((resid (A + B) K).card : ℤ) = (resid A K).card + (resid B K).card - 1 ∧
    (n / K) * ((resid A K).card + (resid B K).card) - (resid A n).card - (resid B n).card +
      betaR (A + B) n (resid A n ∪ resid B n) +
      (((resid A n ∪ resid B n).card : ℤ) - κ - 1) ≤ n / K - 1 := by
  have hK0 := h.Kpos; have hn := h.qd.npos
  have h0U : (0 : ℤ) ∈ resid A K := by
    obtain ⟨x, hx, ex⟩ := mem_resid.1 h.qd.h0P
    exact mem_resid.2 ⟨x, hx, by rw [← Int.emod_emod_of_dvd x h.hKd, ex]; simp⟩
  have h0V : (0 : ℤ) ∈ resid B K := by
    obtain ⟨x, hx, ex⟩ := mem_resid.1 h.qd.h0Q
    exact mem_resid.2 ⟨x, hx, by rw [← Int.emod_emod_of_dvd x h.hKd, ex]; simp⟩
  obtain ⟨hk, hk0, hkn, -, hkcl, hkK⟩ := hK K (resid A K) (resid B K) hK0 ⟨0, h0U⟩ ⟨0, h0V⟩
    (fun x hx => resid_bd hK0 hx) (fun x hx => resid_bd hK0 hx)
  have e : (resid A K + resid B K).image (· % K) = resid (A + B) K := h.W_eq.symm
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
  rw [hk1] at hkK
  have hAU : ((resid A n).card : ℤ) ≤ (n / K) * (resid A K).card := by
    have := card_le_hk_mul (resid A n) K (n / K) n hK0 h.hpos (by rw [mul_comm]; exact h.nK)
      (fun x hx => resid_bd hn hx)
    rwa [resid_resid A h.hKd] at this
  have hBV : ((resid B n).card : ℤ) ≤ (n / K) * (resid B K).card := by
    have := card_le_hk_mul (resid B n) K (n / K) n hK0 h.hpos (by rw [mul_comm]; exact h.nK)
      (fun x hx => resid_bd hn hx)
    rwa [resid_resid B h.hKd] at this
  have hb := h.qd.hb
  have hD := h.hDcard
  have hW : ((resid (A + B) K).card : ℤ) ≤ (resid A K).card + (resid B K).card - 1 := by
    by_contra hc; push Not at hc
    have : (n / K) * ((resid A K).card + (resid B K).card) ≤ (n / K) * (resid (A + B) K).card :=
      mul_le_mul_of_nonneg_left (by omega) h.hpos.le
    have := betaR_nonneg' (A + B) n (resid A n ∪ resid B n)
    have := h.qd.ha
    nlinarith
  refine ⟨by omega, ?_⟩
  have hWe : ((resid (A + B) K).card : ℤ) = (resid A K).card + (resid B K).card - 1 := by omega
  rw [hWe] at hD
  nlinarith

end QPer

end BridgePlan.Finite.W2
