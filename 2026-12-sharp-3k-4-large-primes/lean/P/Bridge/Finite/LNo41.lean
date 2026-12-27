import P.Bridge.Finite.LNo4
import P.Bridge.Finite.LKneser
import P.Bridge.Finite.LNamed
import P.Bridge.Finite.W4bNoHeight
import P.Bridge.Finite.LCase3

/-!
# Lemma L, no neighbour, step (iv.1): `2, N ∈ B` (`N = l − 1`) (w4b l.1168–1179)

Reduce modulo `N`: `|A mod N| = a`, `|B mod N| = b − 2 = a − 2`, sizes adding to `N`. The pairs
`(z, z + N)`, `z ∈ A ∪ (A + 2)`, make the reduced sum lose `a + ρ₂(A) ≥ a + 4` points, so it has at
most `N − 3` elements: Kneser gives a period of order `h ≥ 3`; images of size `≤ 2` give heights
(excluded by rigidity, `B ∋ 0, N`), and otherwise the fibre count forces `h = 3`, `|B mod K| = 3`:
`ρ_K(B) ≤ 3` for `K = N/3`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

theorem rigid_swap' {A B : Finset ℤ} (h : Rigid A B) : Rigid B A := by
  intro f g hfg
  obtain ⟨c, μ, ν, hf, hg⟩ := h g f (fun x hx x' hx' y hy y' hy' e => by
    have := hfg y hy y' hy' x hx x' hx' (by linarith); linarith)
  exact ⟨c, ν, μ, hg, hf⟩

theorem hasHeightMod_swap' {A B : Finset ℤ} {k : ℕ} (h : HasHeightMod A B k) : HasHeightMod B A k := by
  obtain ⟨f, g, hfg, hnc⟩ := h
  refine ⟨g, f, fun x hx x' hx' y hy y' hy' e => ?_, hnc.symm⟩
  have := hfg y hy y' hy' x hx x' hx' (by rw [add_comm (y : ℤ) x, add_comm (y' : ℤ) x']; exact e)
  linarith

theorem resHeight_swap' {n : ℤ} {U V : Finset ℤ} (h : ResHeight n V U) : ResHeight n U V := by
  obtain ⟨f, g, hfg, hnc⟩ := h
  refine ⟨g, f, fun x hx x' hx' y hy y' hy' e => ?_, hnc.symm⟩
  have := hfg y hy y' hy' x hx x' hx' (by rwa [add_comm y x, add_comm y' x'])
  linarith

namespace N4

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : N4 l m a b p q A B)
include h

theorem case41 (hK : KneserRes) (hQL : QuotLemmaHyp) (h2B : (2 : ℤ) ∈ B) (hNB : l - 1 ∈ B)
    (hnf : ¬ FewRuns A B m) : False := by
  have hl := h.lpos; have hlm := h.nb.hl; have hm := h.nb.lq.ld.hm; have ha := h.nb.lq.ld.ha
  have hba := h.ba
  set N := l - 1 with hNdef
  have hNpos : 0 < N := by omega
  have hA1 := h.A1; have hAl1 : N ∉ A := h.Al1
  have hAb : ∀ x ∈ A, 0 ≤ x ∧ x ≤ l := fun x hx => h.nb.lq.ld.hA x hx
  have hBb : ∀ y ∈ B, 0 ≤ y ∧ y ≤ m := fun y hy => h.nb.lq.ld.hB y hy
  -- `|A mod N| = a`
  have hcA : ((resid A N).card : ℤ) = a := by
    rw [resid, card_image_of_injOn, h.nb.lq.ld.hcA]
    intro x hx y hy e
    have hx' := hAb x hx; have hy' := hAb y hy
    simp only at e
    have hd : N ∣ x - y := Int.ModEq.dvd e.symm
    obtain ⟨k, hk⟩ := hd
    have : k = 0 ∨ k = 1 ∨ k = -1 := by
      have : -1 ≤ k := by by_contra hc; push Not at hc; nlinarith
      have : k ≤ 1 := by by_contra hc; push Not at hc; nlinarith
      omega
    rcases this with rfl | rfl | rfl
    · linarith
    · exfalso
      rcases (show (x = N ∧ y = 0) ∨ (x = N + 1 ∧ y = 1) by omega) with ⟨e1, -⟩ | ⟨-, e2⟩
      · exact hAl1 (e1 ▸ hx)
      · exact hA1 (e2 ▸ hy)
    · exfalso
      rcases (show (y = N ∧ x = 0) ∨ (y = N + 1 ∧ x = 1) by omega) with ⟨e1, -⟩ | ⟨-, e2⟩
      · exact hAl1 (e1 ▸ hy)
      · exact hA1 (e2 ▸ hx)
  -- `|B mod N| = a − 2`
  have hm1B : m - 1 ∉ B := h.nb.hm1B
  have hcB : ((resid B N).card : ℤ) = a - 2 := by
    have hres : resid B N = (B.filter (· < N)).image (· % N) := by
      ext s; simp only [resid, mem_image, mem_filter]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have := hBb y hy
        by_cases hyN : y < N
        · exact ⟨y, ⟨hy, hyN⟩, rfl⟩
        · rcases (show y = N ∨ y = N + 1 ∨ y = N + 2 by omega) with e | e | e
          · exact ⟨0, ⟨h.nb.lq.ld.h0B, by omega⟩, by rw [e, Int.emod_self]; simp⟩
          · exact absurd (e ▸ hy) (by rw [show N + 1 = m - 1 by omega]; exact hm1B)
          · exact ⟨2, ⟨h2B, by omega⟩, by rw [e, show N + 2 = 2 + N * 1 by ring,
              Int.add_mul_emod_self_left]⟩
      · rintro ⟨y, ⟨hy, -⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    have hfc : ((B.filter (· < N)).card : ℤ) = a - 2 := by
      have : B.filter (· < N) = (B.erase N).erase m := by
        ext y; simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hy, hyN⟩; exact ⟨by omega, by omega, hy⟩
        · rintro ⟨hym, hyN, hy⟩
          refine ⟨hy, ?_⟩
          have := hBb y hy
          by_contra hc
          have : y = N + 1 := by omega
          exact hm1B (by rw [show m - 1 = y by omega]; exact hy)
      rw [this, card_erase_of_mem (mem_erase.2 ⟨by omega, h.nb.lq.ld.hmB⟩),
        card_erase_of_mem hNB]
      have := h.nb.lq.ld.hcB
      have : 2 ≤ B.card := by
        have := card_le_card (show ({N, m} : Finset ℤ) ⊆ B by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hNB
          · exact h.nb.lq.ld.hmB)
        rwa [card_pair (by omega)] at this
      omega
    rw [hres, card_image_of_injOn, hfc]
    intro x hx y hy e
    have hx' := hBb x (mem_filter.1 hx).1; have hy' := hBb y (mem_filter.1 hy).1
    have hxN := (mem_filter.1 hx).2; have hyN := (mem_filter.1 hy).2
    simp only at e
    rwa [Int.emod_eq_of_lt hx'.1 hxN, Int.emod_eq_of_lt hy'.1 hyN] at e
  -- the reduced sum has at most `N − 3` elements
  have hT : ((A + B).card : ℤ) = 3 * a - 1 := by rw [h.nb.lq.ld.hT, hm, hba]; ring
  have hF := shift_loss (A + B) (A ∪ A.image (· + 2)) N hNpos
    (union_subset (fun x hx => by simpa using h.nb.lq.ld.mem_T hx h.nb.lq.ld.h0B) (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz; exact h.nb.lq.ld.mem_T hx h2B))
    (fun z hz => by
      rcases mem_union.1 hz with hz | hz
      · exact h.nb.lq.ld.mem_T hz hNB
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        rw [show x + 2 + N = x + m by omega]; exact h.nb.lq.ld.mem_T hx h.nb.lq.ld.hmB)
  rw [card_union_shift] at hF
  have hr2 : 4 ≤ zruns A 2 := by
    by_contra hc
    exact hnf ⟨2, by norm_num, by omega, Or.inl (by omega)⟩
  have hS : ((resid (A + B) N).card : ℤ) ≤ N - 3 := by
    have := h.nb.lq.ld.hcA; push_cast at hF; omega
  -- Kneser structure
  rcases kneser_struct hK hNpos h.nb.lq.ld.h0A h.nb.lq.ld.h0B (by rw [hcA, hcB]; omega) with
    hbig | ⟨hk, K, hk2, hK0, hNK, hSc, hAeq, hBeq, hsum, hWc, hAfull, hBfull⟩
  · omega
  have hk3 : 3 ≤ hk := by omega
  have hKN : K ∣ N := ⟨hk, by rw [hNK]; ring⟩
  have h0U : (0 : ℤ) ∈ resid A K := mem_resid.2 ⟨0, h.nb.lq.ld.h0A, by simp⟩
  have h0V : (0 : ℤ) ∈ resid B K := mem_resid.2 ⟨0, h.nb.lq.ld.h0B, by simp⟩
  have hUb : ∀ x ∈ resid A K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have hVb : ∀ x ∈ resid B K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  have hcrit : ((resid (resid A K + resid B K) K).card : ℤ) + 1 =
      (resid A K).card + (resid B K).card := by rw [resid_add]; omega
  have hcU : 1 ≤ (resid A K).card := card_pos.2 ⟨0, h0U⟩
  have hcV : 1 ≤ (resid B K).card := card_pos.2 ⟨0, h0V⟩
  have hKnat : ((K.toNat : ℕ) : ℤ) = K := Int.toNat_of_nonneg hK0.le
  have noH : ¬ ResHeight K (resid A K) (resid B K) := by
    intro hH
    have := hasHeightMod_of_res (k := K.toNat) (by omega) (by rw [hKnat]; exact hH)
    exact lemmaNoHeight N B A K.toNat hNpos h.nb.lq.ld.h0B hNB (by rw [hKnat]; exact hKN)
      (rigid_swap' h.nb.lq.ld.hR) (hasHeightMod_swap' this)
  by_cases hsmall : (resid A K).card ≤ 2 ∨ (resid B K).card ≤ 2
  · by_cases hv2 : (resid B K).card ≤ 2
    · by_cases hu2 : 2 ≤ (resid A K).card
      · exact noH (hQL K _ _ hK0 hUb hVb hu2 hcV h0V hcrit (Or.inl hv2))
      · by_cases hv2' : 2 ≤ (resid B K).card
        · apply noH; apply resHeight_swap'
          exact hQL K _ _ hK0 hVb hUb hv2' hcU h0U (by rw [add_comm (resid B K)]; omega)
            (Or.inl (by omega))
        · have hu1 : (resid A K).card = 1 := by omega
          have hv1 : (resid B K).card = 1 := by omega
          rw [hu1] at hAeq; rw [hv1] at hBeq
          omega
    · have hu2 : (resid A K).card ≤ 2 := hsmall.resolve_right hv2
      apply noH; apply resHeight_swap'
      exact hQL K _ _ hK0 hVb hUb (by omega) hcU h0U (by rw [add_comm (resid B K)]; omega)
        (Or.inl hu2)
  push Not at hsmall
  obtain ⟨hu3, hv3⟩ := hsmall
  -- fibre count
  have hΛ : ∀ s ∈ resid A N, 2 ≤ (fib (A + B) N s).card := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := mem_resid.1 hs
    have hsub : ({x, x + N} : Finset ℤ) ⊆ fib (A + B) N (x % N) := by
      intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · exact mem_filter.2 ⟨by simpa using h.nb.lq.ld.mem_T hx h.nb.lq.ld.h0B, rfl⟩
      · rw [mem_singleton.1 hv]
        exact mem_filter.2 ⟨h.nb.lq.ld.mem_T hx hNB, Int.add_emod_right _ _⟩
    have := card_le_card hsub
    rwa [card_pair (by omega)] at this
  have hloss := fiber_loss (A + B) hK0 (by omega) hNK (resid A N) (resid (A + B) K \ resid A K)
    hΛ (fun c hc => resid_bd hK0 (mem_sdiff.1 hc).1)
    (fun s hs hc => (mem_sdiff.1 hc).2 (by
      rw [← resid_resid A hKN]; exact mem_resid.2 ⟨s, hs, rfl⟩))
    (fun c hc => by
      obtain ⟨hcW, -⟩ := mem_sdiff.1 hc
      obtain ⟨t, ht, rfl⟩ := mem_resid.1 hcW
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
      have hX := resid_bd hK0 (mem_resid.2 ⟨x, hx, rfl⟩)
      have hY := resid_bd hK0 (mem_resid.2 ⟨y, hy, rfl⟩)
      have := sum_fibre A B hK0 (by omega) hNK hX hY
        (fun r h0 h1 e => hAfull r h0 h1 (by rw [e]; exact mem_resid.2 ⟨x, hx, rfl⟩))
        (fun r h0 h1 e => hBfull r h0 h1 (by rw [e]; exact mem_resid.2 ⟨y, hy, rfl⟩))
      rwa [← Int.add_emod] at this)
  have hCc : ((resid B K).card : ℤ) - 1 ≤ (resid (A + B) K \ resid A K).card := by
    have := card_sdiff_add_card_inter (resid (A + B) K) (resid A K)
    have h2 := card_le_card (inter_subset_right (s₁ := resid (A + B) K) (s₂ := resid A K))
    omega
  have hC2 : (2 : ℤ) ≤ (resid (A + B) K \ resid A K).card := by
    have : (3 : ℤ) ≤ (resid B K).card := by exact_mod_cast hv3
    linarith
  have hprod : (2 : ℤ) * (hk - 1) ≤ (resid (A + B) K \ resid A K).card * (hk - 1) :=
    mul_le_mul_of_nonneg_right hC2 (by omega)
  have hk3' : hk = 3 := by
    clear * - hloss hprod hk3 hcA hT hSc hNdef hlm hm hba
    nlinarith
  have hv3' : (resid B K).card = 3 := by
    rw [hk3'] at hloss
    have : ((resid (A + B) K \ resid A K).card : ℤ) ≤ 2 := by
      clear * - hloss hcA hT hSc hNdef hlm hm hba hk3'
      rw [hk3'] at hSc; nlinarith
    omega
  -- `ρ_K(B) ≤ 3`
  apply hnf
  have hK3 : 3 ≤ K := by nlinarith
  refine ⟨K, by omega, by nlinarith, Or.inr ?_⟩
  have hBlow : ∀ r, 0 ≤ r → r < N → r ∈ resid B N → r ∈ B := by
    intro r h0 h1 hr
    obtain ⟨y, hy, e⟩ := mem_resid.1 hr
    have := hBb y hy
    by_cases hyN : y < N
    · rw [Int.emod_eq_of_lt this.1 hyN] at e; rwa [← e]
    · rcases (show y = N ∨ y = N + 1 ∨ y = N + 2 by omega) with e1 | e1 | e1
      · rw [e1, Int.emod_self] at e; rw [← e]; exact h.nb.lq.ld.h0B
      · exact absurd (e1 ▸ hy) (by rw [show N + 1 = m - 1 by omega]; exact hm1B)
      · rw [e1, show N + 2 = 2 + N * 1 by ring, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by norm_num) (by omega)] at e
        rw [← e]; exact h2B
  have := zruns_le_card_starts B (resid B K) K (fun y hy hyK => by
    have hyb := hBb y hy
    by_contra hnot
    apply hyK
    by_cases hyK' : y < K
    · exact absurd (mem_resid.2 ⟨y, hy, Int.emod_eq_of_lt hyb.1 hyK'⟩) hnot
    · have hyres : (y - K) % K ∈ resid B K := by
        rw [show y - K = y + K * (-1) by ring, Int.add_mul_emod_self_left]
        exact mem_resid.2 ⟨y, hy, rfl⟩
      have hyKN : y - K < N := by
        by_cases hyN : y < N
        · omega
        · rcases (show y = N ∨ y = N + 1 ∨ y = N + 2 by omega) with e1 | e1 | e1
          · omega
          · exact absurd (e1 ▸ hy) (by rw [show N + 1 = m - 1 by omega]; exact hm1B)
          · omega
      exact hBlow _ (by omega) hyKN (hBfull _ (by omega) hyKN hyres))
  omega

end N4

end BridgePlan.Finite
