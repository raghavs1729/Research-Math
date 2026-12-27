import P.Bridge.Finite.E0A2
import P.Bridge.Finite.LQL5
import P.Bridge.Finite.W4bNoHeight
import P.Bridge.Finite.RigAP
import P.Bridge.Finite.LNo1

/-!
# UNEQUAL (w4.tex `prop:unequal`, input (I5)): integer data and the common tools

`UD m l a b A B`: a normalized lift `A ⊆ [0, l]`, `B ⊆ [0, m]` (`0, m ∈ B`, `0 ∈ A`, `l < m`,
`gcd(A ∪ B) = 1`) with `a = |A| ≤ b = |B|`, `a ≥ 13`, `|A + B| ≤ 2a + b − 1` and `2a + 2b − 1 ≤ 2m`
(eq. `uneq1`), rigid. Residues: `P = A mod m = A`, `Q = B mod m` (`|Q| = b − 1`), `D = (A + B) mod m`.
`β = betaR (A + B) m A` counts the extra representatives of classes outside `P` (eq. `uneq2`):
`|D| + β ≤ a + b − 1` (`budget`).

* `noheight`: a residue height modulo a divisor of `m` contradicts rigidity (Lemma `lem:minheights`(c));
* `two_pts`: modulo a proper divisor both images have two points ("vary the other side");
* `fib_le`: two fibres over classes `x, y` modulo `K` whose sum class misses `P` cost `|P_x| + |Q_y| − 1 − m/K`
  extra representatives (Lemma `w4c:fibre`, with `lem:intequal`);
* `engine`: the quotient lemma `lem:qlemma`(2) in the form used throughout.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Uq

set_option linter.unusedSectionVars false

theorem rigid_symm {A B : Finset ℤ} (h : Rigid A B) : Rigid B A := by
  intro f g hfg
  obtain ⟨c, μ, ν, h1, h2⟩ := h g f (fun x hx x' hx' y hy y' hy' e => by
    have := hfg y hy y' hy' x hx x' hx' (by linarith)
    linarith)
  exact ⟨c, ν, μ, h2, h1⟩

/-- Integer data of the unequal-diameter case. -/
structure UD (m l a b : ℤ) (A B : Finset ℤ) : Prop where
  bA : InIcc A l
  bB : InIcc B m
  h0A : (0 : ℤ) ∈ A
  h0B : (0 : ℤ) ∈ B
  hmB : m ∈ B
  hlm : l < m
  hgcd : (A ∪ B).gcd id = 1
  cA : (A.card : ℤ) = a
  cB : (B.card : ℤ) = b
  hab : a ≤ b
  ha : 13 ≤ a
  hT : ((A + B).card : ℤ) ≤ 2 * a + b - 1
  hm2 : 2 * a + 2 * b - 1 ≤ 2 * m
  rig : Rigid A B

namespace UD

variable {m l a b : ℤ} {A B : Finset ℤ} (h : UD m l a b A B)
include h

theorem m_ge : a + b ≤ m := by have := h.hm2; omega

theorem mpos : 0 < m := by have := h.m_ge; have := h.ha; have := h.hab; omega

theorem Ab : ∀ x ∈ A, 0 ≤ x ∧ x < m := fun x hx => by
  have := h.bA x hx; have := h.hlm; omega

theorem residA : resid A m = A := by
  ext s
  rw [mem_resid]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Int.emod_eq_of_lt (h.Ab x hx).1 (h.Ab x hx).2]; exact hx
  · intro hs
    exact ⟨s, hs, Int.emod_eq_of_lt (h.Ab s hs).1 (h.Ab s hs).2⟩

theorem Qb : ∀ y ∈ resid B m, 0 ≤ y ∧ y < m := fun y hy => resid_bd h.mpos hy

theorem cQ : ((resid B m).card : ℤ) = b - 1 := by
  rw [card_resid_erase B m h.mpos h.h0B h.hmB, h.cB]
  intro x hx y hy e
  simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at hx hy
  have hx' := h.bB x hx.1; have hy' := h.bB y hy.1
  simp only at e
  rwa [Int.emod_eq_of_lt hx'.1 (by omega), Int.emod_eq_of_lt hy'.1 (by omega)] at e

theorem h0Q : (0 : ℤ) ∈ resid B m := mem_resid.2 ⟨0, h.h0B, by simp⟩

theorem budget :
    ((resid (A + B) m).card : ℤ) + betaR (A + B) m A ≤ a + b - 1 := by
  have hsub : A ⊆ resid (A + B) m := fun x hx =>
    mem_resid.2 ⟨x + 0, add_mem_add hx h.h0B, by
      rw [add_zero, Int.emod_eq_of_lt (h.Ab x hx).1 (h.Ab x hx).2]⟩
  have h2 : ∀ s ∈ A, 2 ≤ (fib (A + B) m s).card := by
    intro s hs
    have hsm := h.Ab s hs
    have : ({s, s + m} : Finset ℤ) ⊆ fib (A + B) m s := by
      intro t ht
      rw [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact mem_filter.2 ⟨by simpa using add_mem_add hs h.h0B, Int.emod_eq_of_lt hsm.1 hsm.2⟩
      · refine mem_filter.2 ⟨add_mem_add hs h.hmB, ?_⟩
        rw [Int.add_emod_right, Int.emod_eq_of_lt hsm.1 hsm.2]
    have := card_le_card this
    rw [card_pair (by have := h.mpos; omega)] at this
    exact this
  have := card_ge_fibers (A + B) m A ∅ hsub h2 (empty_subset _) (by simp)
  simp only [card_empty, CharP.cast_eq_zero, add_zero] at this
  have := h.hT; have := h.cA
  omega

theorem beta_nonneg : 0 ≤ betaR (A + B) m A := betaR_nonneg' _ _ _

theorem D_lt : ((resid (A + B) m).card : ℤ) + 1 ≤ m := by
  have := h.budget; have := h.beta_nonneg; have := h.m_ge; omega

theorem Db : ∀ s ∈ resid (A + B) m, 0 ≤ s ∧ s < m := fun s hs => resid_bd h.mpos hs

theorem resid_Q {K : ℤ} (hKm : K ∣ m) : resid (resid B m) K = resid B K := resid_resid B hKm

/-- **No heights** (rigidity; Lemma `lem:minheights`(c)). -/
theorem noheight {k : ℤ} (hk : 0 < k) (hkm : k ∣ m) (hR : ResHeight k (resid A k) (resid B k)) :
    False := by
  obtain ⟨k', hk'm, hH⟩ := res_goal hk hkm hR
  exact lemmaNoHeight m B A k' h.mpos h.h0B h.hmB hk'm (rigid_symm h.rig) (hasHeightMod_swapQ hH)

/-- Modulo a divisor `k ≥ 2` both images have at least two points. -/
theorem two_pts {k : ℤ} (hk2 : 2 ≤ k) (hkm : k ∣ m) :
    2 ≤ (resid A k).card ∧ 2 ≤ (resid B k).card := by
  have hk : 0 < k := by omega
  have h0A' : (0 : ℤ) ∈ resid A k := mem_resid.2 ⟨0, h.h0A, by simp⟩
  have h0B' : (0 : ℤ) ∈ resid B k := mem_resid.2 ⟨0, h.h0B, by simp⟩
  have hbA : ∀ x ∈ resid A k, 0 ≤ x ∧ x < k := fun x hx => resid_bd hk hx
  have hbB : ∀ x ∈ resid B k, 0 ≤ x ∧ x < k := fun x hx => resid_bd hk hx
  have single : ∀ X : Finset ℤ, (0 : ℤ) ∈ resid X k → (resid X k).card < 2 →
      ∀ x ∈ resid X k, x = 0 := by
    intro X h0 hc x hx
    by_contra hne
    have : ({0, x} : Finset ℤ) ⊆ resid X k := by
      intro t ht; rw [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
    have := card_le_card this
    rw [card_pair (Ne.symm hne)] at this; omega
  have gen : ¬ ((resid A k).card < 2 ∧ (resid B k).card < 2) := by
    rintro ⟨hA, hB⟩
    have hall : ∀ x ∈ A ∪ B, k ∣ x := by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · exact Int.dvd_of_emod_eq_zero (single A h0A' hA _ (mem_resid.2 ⟨x, hx, rfl⟩))
      · exact Int.dvd_of_emod_eq_zero (single B h0B' hB _ (mem_resid.2 ⟨x, hx, rfl⟩))
    have : k ∣ (A ∪ B).gcd id := Finset.dvd_gcd (fun x hx => hall x hx)
    rw [h.hgcd] at this
    have := Int.le_of_dvd one_pos this; omega
  constructor
  · by_contra hc
    push Not at hc
    have hB2 : 2 ≤ (resid B k).card := by by_contra h'; exact gen ⟨hc, by omega⟩
    obtain ⟨y, hy, y', hy', hne⟩ := one_lt_card.1 (show 1 < (resid B k).card by omega)
    exact h.noheight hk hkm (single_res (single A h0A' hc) hbB ⟨y, hy, y', hy', hne⟩)
  · by_contra hc
    push Not at hc
    have hA2 : 2 ≤ (resid A k).card := by by_contra h'; exact gen ⟨by omega, hc⟩
    obtain ⟨x, hx, x', hx', hne⟩ := one_lt_card.1 (show 1 < (resid A k).card by omega)
    exact h.noheight hk hkm (resHeight_swap (single_res (single B h0B' hc) hbA ⟨x, hx, x', hx', hne⟩))

/-- The fibre of `A` (that is `P`) over a class modulo `K`. -/
abbrev fA (K X : ℤ) : Finset ℤ := A.filter (fun x => x % K = X)

/-- The fibre of `Q` over a class modulo `K`. -/
abbrev fQ (K Y : ℤ) : Finset ℤ := (resid B m).filter (fun y => y % K = Y)

theorem fA_le {K X : ℤ} (hK : 0 < K) (hKm : K ∣ m) (hX0 : 0 ≤ X) (hX1 : X < K) :
    ((A.filter (fun x => x % K = X)).card : ℤ) ≤ m / K :=
  class_le hK hKm h.mpos h.Ab hX0 hX1

theorem fQ_le {K Y : ℤ} (hK : 0 < K) (hKm : K ∣ m) (hY0 : 0 ≤ Y) (hY1 : Y < K) :
    (((resid B m).filter (fun y => y % K = Y)).card : ℤ) ≤ m / K :=
  class_le hK hKm h.mpos h.Qb hY0 hY1

/-- **Fibres** (Lemma `w4c:fibre`, counted). -/
theorem fib_le {K X Y : ℤ} (hK : 0 < K) (hKm : K ∣ m) (hX : 0 ≤ X ∧ X < K) (hY : 0 ≤ Y ∧ Y < K)
    (hout : ∀ s ∈ A, s % K ≠ (X + Y) % K) :
    ((A.filter (fun x => x % K = X)).card : ℤ) +
      ((resid B m).filter (fun y => y % K = Y)).card - 1 - m / K ≤ betaR (A + B) m A := by
  have hb0 := h.beta_nonneg
  have hAX := h.fA_le hK hKm hX.1 hX.2
  have hQY := h.fQ_le hK hKm hY.1 hY.2
  set c := (X + Y) % K with hc
  have hc0 : 0 ≤ c ∧ c < K := ⟨Int.emod_nonneg _ hK.ne', Int.emod_lt_of_pos _ hK⟩
  have hbeta := beta_ge (A + B) A {c} h.mpos hK hKm (by simpa using hc0)
    (fun c' hc' s hs e => by rw [mem_singleton] at hc'; subst hc'; exact hout s hs e)
  rw [sum_singleton] at hbeta
  have hQB : ((resid B m).filter (fun y => y % K = Y)).card ≤
      (B.filter (fun y => y % K = Y)).card := by
    refine le_trans (card_le_card (t := (B.filter (fun y => y % K = Y)).image (· % m)) ?_)
      card_image_le
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
    obtain ⟨y, hy, rfl⟩ := mem_resid.1 hq1
    refine mem_image.2 ⟨y, mem_filter.2 ⟨hy, ?_⟩, rfl⟩
    rw [← hq2, Int.emod_emod_of_dvd _ hKm]
  by_cases hne : (A.filter (fun x => x % K = X)).Nonempty ∧ (B.filter (fun y => y % K = Y)).Nonempty
  · have hcd := cd_int hne.1 hne.2
    have hsub : A.filter (fun x => x % K = X) + B.filter (fun y => y % K = Y) ⊆
        (A + B).filter (fun t => t % K = c) := by
      intro t ht
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨add_mem_add hx1 hy1, by rw [hc, Int.add_emod, hx2, hy2]⟩
    have := card_le_card hsub
    omega
  · rcases not_and_or.1 hne with h1 | h1
    · rw [not_nonempty_iff_eq_empty] at h1
      rw [h1, card_empty]; push_cast; omega
    · rw [not_nonempty_iff_eq_empty] at h1
      rw [h1, card_empty] at hQB
      have : ((resid B m).filter (fun y => y % K = Y)).card = 0 := by omega
      rw [this]; push_cast; omega

/-- **The quotient-lemma step** (Lemma `lem:qlemma`(2) with Lemma `w4c:fibre`). -/
theorem engine (hQL : QuotLemmaHyp) {K α β : ℤ} (hK2 : 2 ≤ K) (hKm : K ∣ m)
    (hcrit : ((resid (resid A K + resid B K) K).card : ℤ) + 1 = (resid A K).card + (resid B K).card)
    (hα : α ∈ resid A K) (hβ : β ∈ resid B K) (huq : UniqRep K (resid A K) (resid B K) α β)
    (hfib : ∀ x ∈ resid A K, x ≠ α → ∀ y ∈ resid B K, y ≠ β →
      m / K + 1 + betaR (A + B) m A <
        ((A.filter (fun z => z % K = x)).card : ℤ) + ((resid B m).filter (fun z => z % K = y)).card) :
    False := by
  have hK : 0 < K := by omega
  have h2 := h.two_pts hK2 hKm
  refine h.noheight hK hKm (hQL K (resid A K) (resid B K) hK (fun x hx => resid_bd hK hx)
    (fun x hx => resid_bd hK hx) h2.1 (by omega) (mem_resid.2 ⟨0, h.h0B, by simp⟩) hcrit
    (Or.inr (Or.inr ⟨α, hα, β, hβ, huq, fun x hx hxa y hy hyb => ?_⟩)))
  by_contra hc
  have := h.fib_le hK hKm (resid_bd hK hx) (resid_bd hK hy)
    (fun s hs e => hc (by rw [← e]; exact mem_resid.2 ⟨s, hs, rfl⟩))
  have := hfib x hx hxa y hy hyb
  omega

end UD

end Uq

end BridgePlan.Finite
