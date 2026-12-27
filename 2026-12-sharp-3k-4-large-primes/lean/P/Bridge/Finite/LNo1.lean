import P.Bridge.Finite.LNoBasic
import P.Bridge.Finite.LClass
import P.Bridge.Finite.LNamed
import P.Bridge.Finite.E3Half
import P.Bridge.Finite.W4bNoHeight
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Lemma L, no neighbour, `l = m − 1`, step (i): `|D'| ≥ l − 1` (w4b l.1074–1086)

Kneser's theorem for `A' = A mod l`, `B' = B mod l`. A nontrivial period with `D'` proper makes
`A'`, `B'` unions of classes modulo `N = l / h`, with critical images `U`, `V`; if `|U| ≤ 2` or
`|V| ≤ 2` the quotient lemma gives a height, excluded by rigidity; otherwise each class of `U + V`
outside `V` loses `h − 1` points, which with the `b` pairs `(y, y + l)` gives `h = 2`, `b = a`,
against `h ∣ a − 1`, `h ∣ a`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

theorem resHeight_swap {n : ℤ} {U V : Finset ℤ} (h : ResHeight n V U) : ResHeight n U V := by
  obtain ⟨f, g, hfg, hnc⟩ := h
  refine ⟨g, f, fun x hx x' hx' y hy y' hy' e => ?_, hnc.symm⟩
  have := hfg y hy y' hy' x hx x' hx' (by rwa [add_comm y x, add_comm y' x'])
  linarith

theorem gcd_of_dvd {N l : ℤ} (hN : 0 < N) (h : N ∣ l) : (Int.gcd N l : ℤ) = N := by
  exact_mod_cast Int.gcd_eq_left hN.le h

namespace NB

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : NB l m a b p q A B)
include h

theorem big (hK : KneserRes) (hQL : QuotLemmaHyp) : l - 1 ≤ ((resid (A + B) l).card : ℤ) := by
  have hl := h.lpos
  have hab := h.lq.ld.hab; have hm := h.lq.ld.hm; have hlm := h.hl; have ha := h.lq.ld.ha
  have hcA := h.card_A'; have hcB := h.card_B'
  have hT : ((A + B).card : ℤ) = 2 * a + b - 1 := by rw [h.lq.ld.hT, hm]; ring
  have hD : resid (resid A l + resid B l) l = resid (A + B) l := resid_add A B l
  have hAb : ∀ x ∈ resid A l, 0 ≤ x ∧ x < l := fun x hx => resid_bd (by omega) hx
  have hBb : ∀ x ∈ resid B l, 0 ≤ x ∧ x < l := fun x hx => resid_bd (by omega) hx
  have h0A' : (0 : ℤ) ∈ resid A l := mem_resid.2 ⟨0, h.lq.ld.h0A, by simp⟩
  have h0B' : (0 : ℤ) ∈ resid B l := mem_resid.2 ⟨0, h.lq.ld.h0B, by simp⟩
  obtain ⟨hk, hk0, hkl, hkd0, hkcl0, hkK0⟩ := hK l (resid A l) (resid B l) (by omega) ⟨0, h0A'⟩
    ⟨0, h0B'⟩ hAb hBb
  have hkd : hk ∣ ((resid (A + B) l).card : ℤ) := by rw [← hD]; exact hkd0
  have hkcl : ∀ z ∈ resid (A + B) l, (z + l / hk) % l ∈ resid (A + B) l := by rw [← hD]; exact hkcl0
  have hkK : ((resid A l).card : ℤ) + (resid B l).card ≤ (resid (A + B) l).card + hk := by
    rw [← hD]; exact hkK0
  by_cases hk1 : hk = 1
  · rw [hk1] at hkK; omega
  have hDb : ∀ z ∈ resid (A + B) l, 0 ≤ z ∧ z < l := fun z hz => resid_bd (by omega) hz
  have hDle : ((resid (A + B) l).card : ℤ) ≤ l := by
    have := card_le_card (show resid (A + B) l ⊆ Ico 0 l from fun z hz => mem_Ico.2 (hDb z hz))
    rw [Int.card_Ico] at this; omega
  by_cases hfull : ((resid (A + B) l).card : ℤ) = l
  · omega
  exfalso
  obtain ⟨N, hN⟩ := hkl
  have hNpos : 0 < N := by
    rcases lt_trichotomy N 0 with hn | hn | hn
    · nlinarith
    · rw [hn] at hN; omega
    · exact hn
  have hlN : l / hk = N := by rw [hN]; exact Int.mul_ediv_cancel_left _ (by omega)
  have hNl : N ∣ l := ⟨hk, by rw [hN]; ring⟩
  rw [hlN] at hkcl
  -- `|D'| = l − hk`
  have hDc : ((resid (A + B) l).card : ℤ) = l - hk := by
    obtain ⟨j, hj⟩ := hkd
    have h1 : hk * (N - 1) ≤ hk * j := by rw [← hj]; nlinarith
    have h2 : hk * j < hk * N := by rw [← hj, ← hN]; omega
    have h3 : N - 1 ≤ j := le_of_mul_le_mul_left h1 hk0
    have h4 : j < N := lt_of_mul_lt_mul_left h2 hk0.le
    rw [hj, show j = N - 1 by omega, hN]; ring
  -- images modulo `N`
  have hU : resid (resid A l) N = resid A N := resid_resid A hNl
  have hV : resid (resid B l) N = resid B N := resid_resid B hNl
  have hW : resid (resid A N + resid B N) N = resid (A + B) N := resid_add A B N
  have hWD : resid (resid (A + B) l) N = resid (A + B) N := resid_resid (A + B) hNl
  have hUb : ∀ x ∈ resid A N, 0 ≤ x ∧ x < N := fun x hx => resid_bd hNpos hx
  have hVb : ∀ x ∈ resid B N, 0 ≤ x ∧ x < N := fun x hx => resid_bd hNpos hx
  have h0U : (0 : ℤ) ∈ resid A N := mem_resid.2 ⟨0, h.lq.ld.h0A, by simp⟩
  have h0V : (0 : ℤ) ∈ resid B N := mem_resid.2 ⟨0, h.lq.ld.h0B, by simp⟩
  -- `D'` is the preimage of `W`
  have hpre := closed_preimage hNpos (by omega) hNl hDb hkcl
  -- `|D'| = hk · |W|`
  have hDW : ((resid (A + B) l).card : ℤ) = hk * (resid (A + B) N).card := by
    have hcl' : ∀ i : ℤ, ∀ v ∈ resid (A + B) l, (v + i * N) % l ∈ resid (A + B) l := by
      have := closed_gcd (L := resid (A + B) l) (m := l) (d := N) (by omega) hDb hkcl
      rwa [gcd_of_dvd hNpos hNl] at this
    have hcc := card_closed hNpos hNl (by omega) hDb hcl'
    rw [show l / N = hk by rw [hN]; exact Int.mul_ediv_cancel _ hNpos.ne'] at hcc
    have hfeq : (resid (A + B) l).filter (· < N) = resid (A + B) N := by
      ext s
      constructor
      · intro hs
        obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
        have := hDb s hs1
        rw [← hWD]; exact mem_resid.2 ⟨s, hs1, Int.emod_eq_of_lt this.1 hs2⟩
      · intro hs
        have hsb := resid_bd hNpos hs
        refine mem_filter.2 ⟨hpre s hsb.1 (by nlinarith) ?_, hsb.2⟩
        rw [Int.emod_eq_of_lt hsb.1 hsb.2, hWD]; exact hs
    rw [hcc, hfeq]
  have hWc : ((resid (A + B) N).card : ℤ) = N - 1 := by
    have : hk * ((resid (A + B) N).card : ℤ) = hk * (N - 1) := by rw [← hDW, hDc, hN]; ring
    exact mul_left_cancel₀ hk0.ne' this
  -- Kneser in `ℤ/N`
  obtain ⟨hk3, hk30, hk3N, -, hk3cl0, hk3K0⟩ := hK N (resid A N) (resid B N) hNpos ⟨0, h0U⟩
    ⟨0, h0V⟩ hUb hVb
  have hk3cl : ∀ z ∈ resid (A + B) N, (z + N / hk3) % N ∈ resid (A + B) N := by
    rw [← hW]; exact hk3cl0
  have hk3K : ((resid A N).card : ℤ) + (resid B N).card ≤ (resid (A + B) N).card + hk3 := by
    rw [← hW]; exact hk3K0
  have hk31 : hk3 = 1 := by
    by_contra hne
    obtain ⟨g, hg⟩ := hk3N
    have hgpos : 0 < g := by
      rcases lt_trichotomy g 0 with hn | hn | hn
      · nlinarith
      · rw [hn] at hg; omega
      · exact hn
    have hNg : N / hk3 = g := by rw [hg]; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hNg] at hk3cl
    have hgl : g ∣ l := ⟨hk3 * hk, by rw [hN, hg]; ring⟩
    have hclg : ∀ z ∈ resid (A + B) l, (z + g) % l ∈ resid (A + B) l := by
      intro z hz
      have hzb := hDb z hz
      apply hpre _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))
      rw [Int.emod_emod_of_dvd _ hNl, hWD]
      have := hk3cl (z % N) (by rw [← hWD]; exact mem_resid.2 ⟨z, hz, rfl⟩)
      rwa [emod_add_emod'] at this
    have hcl' : ∀ i : ℤ, ∀ v ∈ resid (A + B) l, (v + i * g) % l ∈ resid (A + B) l := by
      have := closed_gcd (L := resid (A + B) l) (m := l) (d := g) (by omega) hDb hclg
      rwa [gcd_of_dvd hgpos hgl] at this
    have hcc := card_closed hgpos hgl (by omega) hDb hcl'
    have hlg : l / g = hk * hk3 := by
      rw [hN, hg, show hk * (hk3 * g) = (hk * hk3) * g by ring]
      exact Int.mul_ediv_cancel _ hgpos.ne'
    rw [hlg, hDc, hN, hg] at hcc
    -- `hk3 ∣ hk3·g − 1`
    have : hk3 ∣ 1 := by
      have e1 : hk * (hk3 * g) - hk = hk * (hk3 * g - 1) := by ring
      rw [e1, mul_assoc] at hcc
      have e2 := mul_left_cancel₀ hk0.ne' hcc
      have : hk3 ∣ hk3 * g - 1 := ⟨_, e2⟩
      have := dvd_sub (dvd_mul_right hk3 g) this
      simpa using this
    have := Int.le_of_dvd one_pos this
    omega
  rw [hk31] at hk3K
  -- fibre bounds
  have hfA := card_le_hk_mul (resid A l) N hk l hNpos hk0 (by rw [hN]; ring) hAb
  have hfB := card_le_hk_mul (resid B l) N hk l hNpos hk0 (by rw [hN]; ring) hBb
  rw [hU] at hfA; rw [hV] at hfB
  have hsum : ((resid A N).card : ℤ) + (resid B N).card = N := by nlinarith
  have hAeq : ((resid A l).card : ℤ) = hk * (resid A N).card := by nlinarith
  have hBeq : ((resid B l).card : ℤ) = hk * (resid B N).card := by nlinarith
  have hcrit : ((resid (resid A N + resid B N) N).card : ℤ) + 1 =
      (resid A N).card + (resid B N).card := by rw [hW]; omega
  have hcU : 1 ≤ (resid A N).card := card_pos.2 ⟨0, h0U⟩
  have hcV : 1 ≤ (resid B N).card := card_pos.2 ⟨0, h0V⟩
  have hNnat : ((N.toNat : ℕ) : ℤ) = N := Int.toNat_of_nonneg hNpos.le
  have noH : ¬ ResHeight N (resid A N) (resid B N) := by
    intro hH
    have := hasHeightMod_of_res (k := N.toNat) (by omega) (by rw [hNnat]; exact hH)
    exact lemmaNoHeight l A B N.toNat (by omega) h.lq.ld.h0A h.lq.ld.hlA (by rw [hNnat]; exact hNl)
      h.lq.ld.hR this
  by_cases hsmall : (resid A N).card ≤ 2 ∨ (resid B N).card ≤ 2
  · by_cases hv2 : (resid B N).card ≤ 2
    · by_cases hu2 : 2 ≤ (resid A N).card
      · exact noH (hQL N _ _ hNpos hUb hVb hu2 hcV h0V hcrit (Or.inl hv2))
      · by_cases hv2' : 2 ≤ (resid B N).card
        · apply noH; apply resHeight_swap
          exact hQL N _ _ hNpos hVb hUb hv2' hcU h0U (by rw [add_comm (resid B N)]; omega)
            (Or.inl (by omega))
        · have hu1 : (resid A N).card = 1 := by omega
          have hv1 : (resid B N).card = 1 := by omega
          rw [hu1] at hAeq; rw [hv1] at hBeq
          omega
    · have hu2 : (resid A N).card ≤ 2 := hsmall.resolve_right hv2
      apply noH; apply resHeight_swap
      exact hQL N _ _ hNpos hVb hUb (by omega) hcU h0U (by rw [add_comm (resid B N)]; omega)
        (Or.inl hu2)
  push Not at hsmall
  obtain ⟨hu3, hv3⟩ := hsmall
  -- full classes
  have hAfull := full_classes hNpos hk0 (by rw [hN]; ring) hAb (by rw [hU]; exact hAeq)
  have hBfull := full_classes hNpos hk0 (by rw [hN]; ring) hBb (by rw [hV]; exact hBeq)
  rw [hU] at hAfull; rw [hV] at hBfull
  -- the classes `C` of `U + V` outside `V`
  have hCc : ((resid A N).card : ℤ) - 1 ≤ (resid (A + B) N \ resid B N).card := by
    have := card_sdiff_add_card_inter (resid (A + B) N) (resid B N)
    have h2 := card_le_card (inter_subset_right (s₁ := resid (A + B) N) (s₂ := resid B N))
    omega
  set C := resid (A + B) N \ resid B N with hC
  -- each class of `C` carries `2hk − 1` points of `T`
  have hcls : ∀ c ∈ C, 2 * hk - 1 ≤ (((A + B).filter (fun t => t % N = c)).card : ℤ) := by
    intro c hc
    obtain ⟨hcW, -⟩ := mem_sdiff.1 hc
    obtain ⟨t, ht, htc⟩ := mem_resid.1 hcW
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
    have hX := resid_bd hNpos (mem_resid.2 ⟨x, hx, rfl⟩)
    have hY := resid_bd hNpos (mem_resid.2 ⟨y, hy, rfl⟩)
    have hAX : hk ≤ ((A.filter (fun x' => x' % N = x % N)).card : ℤ) := by
      have hsub : (Ico 0 l).filter (fun r => r % N = x % N) ⊆
          (A.filter (fun x' => x' % N = x % N)).image (· % l) := by
        intro r hr
        obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
        obtain ⟨hr0, hrl⟩ := mem_Ico.1 hr1
        have := hAfull r hr0 hrl (by rw [hr2]; exact mem_resid.2 ⟨x, hx, rfl⟩)
        obtain ⟨x', hx', e⟩ := mem_resid.1 this
        exact mem_image.2 ⟨x', mem_filter.2 ⟨hx', by rw [← Int.emod_emod_of_dvd x' hNl, e, hr2]⟩, e⟩
      have h1 := card_le_card hsub
      have h2 := card_image_le (s := A.filter (fun x' => x' % N = x % N)) (f := (· % l))
      have h3 := card_class (l := l) (c := x % N) hNpos hk0 (by rw [hN]; ring) hX.1 hX.2
      omega
    have hBY : hk ≤ ((B.filter (fun y' => y' % N = y % N)).card : ℤ) := by
      have hsub : (Ico 0 l).filter (fun r => r % N = y % N) ⊆
          (B.filter (fun y' => y' % N = y % N)).image (· % l) := by
        intro r hr
        obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
        obtain ⟨hr0, hrl⟩ := mem_Ico.1 hr1
        have := hBfull r hr0 hrl (by rw [hr2]; exact mem_resid.2 ⟨y, hy, rfl⟩)
        obtain ⟨y', hy', e⟩ := mem_resid.1 this
        exact mem_image.2 ⟨y', mem_filter.2 ⟨hy', by rw [← Int.emod_emod_of_dvd y' hNl, e, hr2]⟩, e⟩
      have h1 := card_le_card hsub
      have h2 := card_image_le (s := B.filter (fun y' => y' % N = y % N)) (f := (· % l))
      have h3 := card_class (l := l) (c := y % N) hNpos hk0 (by rw [hN]; ring) hY.1 hY.2
      omega
    have hne1 : (A.filter (fun x' => x' % N = x % N)).Nonempty := ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
    have hne2 : (B.filter (fun y' => y' % N = y % N)).Nonempty := ⟨y, mem_filter.2 ⟨hy, rfl⟩⟩
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hne1 hne2
    have hsub : A.filter (fun x' => x' % N = x % N) + B.filter (fun y' => y' % N = y % N) ⊆
        (A + B).filter (fun t => t % N = (x + y) % N) := by
      intro t ht
      obtain ⟨x', hx', y', hy', rfl⟩ := mem_add.1 ht
      obtain ⟨hx'1, hx'2⟩ := mem_filter.1 hx'
      obtain ⟨hy'1, hy'2⟩ := mem_filter.1 hy'
      exact mem_filter.2 ⟨add_mem_add hx'1 hy'1, by rw [Int.add_emod, hx'2, hy'2, ← Int.add_emod]⟩
    have := card_le_card hsub
    rw [← htc]
    have hc1 : 1 ≤ (A.filter (fun x' => x' % N = x % N)).card := card_pos.2 hne1
    omega
  -- splitting `T`
  set T := A + B with hTdef
  have hT1 : 2 * (b : ℤ) ≤ ((T.filter (fun t => t % l ∈ resid B l)).card : ℤ) := by
    have e := card_eq_sum_card_fiberwise (s := T.filter (fun t => t % l ∈ resid B l))
      (t := resid B l) (f := fun t => t % l) (fun t ht => (mem_filter.1 ht).2)
    have hle : ∑ s ∈ resid B l, 2 ≤ ∑ s ∈ resid B l,
        ((T.filter (fun t => t % l ∈ resid B l)).filter (fun t => t % l = s)).card := by
      apply sum_le_sum
      intro s hs
      have := h.fib_B' hs
      have e2 : (T.filter (fun t => t % l ∈ resid B l)).filter (fun t => t % l = s) = fib T l s := by
        ext t; simp only [mem_filter, fib]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hs⟩, h2⟩
      rw [e2]; exact this
    rw [sum_const, smul_eq_mul, ← e] at hle
    have := hcB
    push_cast at hle ⊢
    omega
  have hT2 : (C.card : ℤ) * (2 * hk - 1) ≤ ((T.filter (fun t => t % N ∈ C)).card : ℤ) := by
    have e := card_eq_sum_card_fiberwise (s := T.filter (fun t => t % N ∈ C))
      (t := C) (f := fun t => t % N) (fun t ht => (mem_filter.1 ht).2)
    have hle : ∑ c ∈ C, (2 * hk - 1) ≤ ∑ c ∈ C,
        (((T.filter (fun t => t % N ∈ C)).filter (fun t => t % N = c)).card : ℤ) := by
      apply sum_le_sum
      intro c hc
      have e2 : (T.filter (fun t => t % N ∈ C)).filter (fun t => t % N = c) =
          T.filter (fun t => t % N = c) := by
        ext t; simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hc⟩, h2⟩
      rw [e2]; exact hcls c hc
    rw [sum_const, nsmul_eq_mul] at hle
    rw [e]; push_cast; linarith
  set T3 := T.filter (fun t => t % l ∉ resid B l ∧ t % N ∉ C)
  have hsplit : (T.card : ℤ) = (T.filter (fun t => t % l ∈ resid B l)).card +
      (T.filter (fun t => t % N ∈ C)).card + T3.card := by
    have e1 := card_filter_add_card_filter_not (s := T) (p := fun t => t % l ∈ resid B l)
    have e2 := card_filter_add_card_filter_not (s := T.filter (fun t => t % l ∉ resid B l))
      (p := fun t => t % N ∈ C)
    have e3 : (T.filter (fun t => t % l ∉ resid B l)).filter (fun t => t % N ∈ C) =
        T.filter (fun t => t % N ∈ C) := by
      ext t; simp only [mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, fun hb => (mem_sdiff.1 h2).2 ?_⟩, h2⟩
        rw [← hV, ← Int.emod_emod_of_dvd t hNl]; exact mem_resid.2 ⟨_, hb, rfl⟩
    have e4 : (T.filter (fun t => t % l ∉ resid B l)).filter (fun t => ¬ t % N ∈ C) = T3 := by
      ext t; simp only [mem_filter, T3]; tauto
    rw [e3, e4] at e2
    push_cast; omega
  set R2 := (Ico 0 l).filter (fun r => r % N ∈ C)
  have hR2 : (R2.card : ℤ) = hk * C.card := by
    have e := card_eq_sum_card_fiberwise (s := R2) (t := C) (f := fun r => r % N)
      (fun r hr => (mem_filter.1 hr).2)
    have : ∀ c ∈ C, (R2.filter (fun r => r % N = c)).card = hk.toNat := by
      intro c hc
      have hcb := resid_bd hNpos (mem_sdiff.1 hc).1
      have e2 : R2.filter (fun r => r % N = c) = (Ico 0 l).filter (fun r => r % N = c) := by
        ext r; simp only [R2, mem_filter]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hc⟩, h2⟩
      rw [e2]
      have := card_class (l := l) hNpos hk0 (by rw [hN]; ring) hcb.1 hcb.2
      omega
    rw [e, sum_congr rfl this, sum_const, smul_eq_mul]
    push_cast; rw [Int.toNat_of_nonneg hk0.le]; ring
  have hDsub : resid T l ⊆ resid B l ∪ R2 ∪ resid T3 l := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_resid.1 hs
    by_cases h1 : t % l ∈ resid B l
    · exact mem_union_left _ (mem_union_left _ h1)
    · by_cases h2 : t % N ∈ C
      · refine mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _
          (by omega), Int.emod_lt_of_pos _ (by omega)⟩, ?_⟩))
        rw [Int.emod_emod_of_dvd t hNl]; exact h2
      · exact mem_union_right _ (mem_resid.2 ⟨t, mem_filter.2 ⟨ht, h1, h2⟩, rfl⟩)
  have hD3 : ((resid T l).card : ℤ) ≤ (resid B l).card + R2.card + (resid T3 l).card := by
    have h1 := card_le_card hDsub
    have h2 := card_union_le (resid B l ∪ R2) (resid T3 l)
    have h3 := card_union_le (resid B l) R2
    have : (resid T l).card ≤ (resid B l).card + R2.card + (resid T3 l).card := by omega
    exact_mod_cast this
  have hr3 : ((resid T3 l).card : ℤ) ≤ T3.card := by exact_mod_cast card_image_le
  have hT' : (T.card : ℤ) = 2 * a + b - 1 := hT
  have hDc' : ((resid T l).card : ℤ) = l - hk := hDc
  have e5 : (C.card : ℤ) * (2 * hk - 1) = 2 * (hk * C.card) - C.card := by ring
  have hkey : (a : ℤ) + hk ≥ b + (hk * C.card - C.card) := by
    rw [e5] at hT2
    linarith
  have hC2 : (2 : ℤ) ≤ C.card := by
    have : (3 : ℤ) ≤ (resid A N).card := by exact_mod_cast hu3
    linarith
  have hprod : (2 : ℤ) * (hk - 1) ≤ hk * C.card - C.card := by
    have : (2 : ℤ) * (hk - 1) ≤ C.card * (hk - 1) := mul_le_mul_of_nonneg_right hC2 (by omega)
    linarith
  have hk2' : hk ≤ 2 := by linarith
  have hk2 : hk = 2 := by clear * - hk1 hk0 hk2'; omega
  have hba : b = a := by
    rw [hk2] at hkey
    have : (b : ℤ) ≤ a := by linarith
    exact le_antisymm this hab
  rw [hk2] at hAeq hBeq
  clear * - hAeq hBeq hcA hcB hba
  omega

end NB

end BridgePlan.Finite
