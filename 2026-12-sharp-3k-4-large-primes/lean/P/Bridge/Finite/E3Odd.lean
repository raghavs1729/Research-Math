import P.Bridge.Finite.E3Half

/-!
# Lemma E3, case `q, q'` both odd (w4b.tex, proof of `lem:w4b-E3`, first case)

`Λ + d = Λ` (`d = q' − q`), so `Λ` is a union of classes modulo `g = gcd(d, m)`; `k = m/g ≥ 2`.
`k ≥ 3`: in each pair of classes the fibres of `P` and `Q` have `≥ k − 1` points, so `D` is closed under
`+g` and `k ∣ |D| = m − 2`, `k ∣ m`: impossible. `k = 2`: with `U = Λ mod a` (`n = a/2` classes), the
sumset `S = U + U` has `a − 1` classes (counting the two lifts of each class in `D`), `F + G₀ ⊆ U` for
the `n − 1` full classes of `P` and of `Q`, and Kneser's theorem in `ℤ/a` excludes both `|F + G₀| = n − 1`
and `|F + G₀| = n`. (The count of `S` replaces the source's "`D = Λ + Λ`".)
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace E3P

variable {m α β q q' : ℤ} {W : Finset ℤ} (h : E3P m α β q q' W)
include h

theorem both_odd (hK : KneserRes) (hq : q % 2 = 1) (hq' : q' % 2 = 1) : False := by
  obtain ⟨hLb, hcL, hinR⟩ := h.L_data
  have hm := h.hm; have hm0 := h.mpos; have hevm := h.even
  have hq0 := h.q0; have hq2 := h.q2; have hq'0 := h.q'0; have hq'2 := h.q'2
  have hα1 := h.α1; have hα2 := h.α2; have hβ1 := h.β1; have hβ2 := h.β2
  have hpb := h.pairs_bound
  rw [h.F_odd (.inl rfl) hq, h.F_odd (.inr rfl) hq', card_empty, Nat.sub_zero, Nat.sub_zero] at hpb
  set L := W.erase m with hL
  -- `Λ + d = Λ`
  have hclosed : ∀ v ∈ L, (v + (q' - q)) % m ∈ L := by
    have := eq_of_subset_of_card_le (filter_subset _ L) hpb
    intro v hv; rw [← this] at hv; exact (mem_filter.1 hv).2
  set g : ℤ := (Int.gcd (q' - q) m : ℤ) with hg
  have hcl := closed_gcd hm0 hLb hclosed
  rw [← hg] at hcl
  have hgpos : 0 < g := by
    rw [hg]; exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hm0.ne'
  have hgm : g ∣ m := by rw [hg]; exact Int.gcd_dvd_right _ _
  have hgd : g ∣ q' - q := by rw [hg]; exact Int.gcd_dvd_left _ _
  have hdne : q' - q ≠ 0 := sub_ne_zero.2 (Ne.symm h.qq')
  have hglt : g < m := by
    have := Int.le_of_dvd (abs_pos.2 hdne) ((dvd_abs _ _).2 hgd)
    rcases abs_cases (q' - q) with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  obtain ⟨k, hk⟩ := hgm
  have hk2 : 2 ≤ k := by nlinarith
  -- the cosets `x + ⟨g⟩` of residues
  have hD := h.hD
  set D := resid (W.erase α + W.erase β) m with hDdef
  have hDb : ∀ s ∈ D, 0 ≤ s ∧ s < m := by
    intro s hs; obtain ⟨t, -, rfl⟩ := mem_image.1 hs
    exact ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩
  by_cases hk3 : 3 ≤ k
  · -- `D` is closed under `+g`
    have hDcl : ∀ i : ℤ, ∀ s ∈ D, (s + i * g) % m ∈ D := by
      intro i s hs
      obtain ⟨x, hx, y, hy, hxy⟩ := h.D_sum hs
      set s' := (s + i * g) % m
      have hs'b : 0 ≤ s' ∧ s' < m := ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩
      set C := (range k.toNat).image (fun j : ℕ => (y + j * g) % m) with hC
      have hCc : C.card = k.toNat := by
        rw [hC, card_image_of_injOn]; · simp
        intro j hj j' hj' e
        simp only [coe_range, Set.mem_Iio] at hj hj'
        simp only at e
        have hyb := hLb y hy
        have : (j : ℤ) * g = j' * g := by
          have h1 := dvd_sub_emod m (y + j * g); have h2 := dvd_sub_emod m (y + j' * g)
          rw [e] at h1
          have h3 := dvd_sub h1 h2
          rw [show y + ↑j * g - (y + ↑j' * g) % m - (y + ↑j' * g - (y + ↑j' * g) % m) =
            (j - j') * g by ring] at h3
          obtain ⟨c, hc⟩ := h3
          have hj1 : (j : ℤ) < k := by omega
          have hj2 : (j' : ℤ) < k := by omega
          have : c = 0 := by
            rw [hk] at hc
            have hgk : (j - j' : ℤ) = k * c := by
              have := mul_right_cancel₀ hgpos.ne' (show (j - j' : ℤ) * g = (k * c) * g by linarith)
              exact this
            rcases lt_trichotomy c 0 with h' | h' | h'
            · nlinarith
            · exact h'
            · nlinarith
          rw [this, mul_zero] at hc; linarith
        exact_mod_cast mul_right_cancel₀ hgpos.ne' this
      have hCL : ∀ t ∈ C, t ∈ L ∧ ((s' - t) % m) ∈ L := by
        intro t ht
        obtain ⟨j, -, rfl⟩ := mem_image.1 ht
        refine ⟨hcl j y hy, ?_⟩
        have := hcl (i - j) x hx
        rwa [show (s' - (y + ↑j * g) % m) % m = (x + (i - ↑j) * g) % m by
          apply emod_eq_of_dvd (Int.emod_nonneg _ hm0.ne') (Int.emod_lt_of_pos _ hm0)
          have d1 := dvd_sub_emod m (s + i * g); have d2 := dvd_sub_emod m (y + j * g)
          have d3 := dvd_sub_emod m (x + (i - j) * g); have d4 := dvd_sub_emod m (x + y)
          rw [hxy] at d4
          have := dvd_add (dvd_sub (dvd_sub d1 d2) d3) d4
          rw [show s' - (y + ↑j * g) % m - (x + (i - ↑j) * g) % m =
            -((s + i * g - s') - (y + ↑j * g - (y + ↑j * g) % m) -
              (x + (i - ↑j) * g - (x + (i - ↑j) * g) % m) + (x + y - s)) by ring]
          exact dvd_neg.2 this]
      set C1 := C.erase β
      set C2 := C.filter (fun t => (s' - t) % m ≠ α)
      have hC1 : k.toNat - 1 ≤ C1.card := by rw [card_erase_eq_ite]; split_ifs <;> omega
      have hC2 : k.toNat - 1 ≤ C2.card := by
        have : (C.filter (fun t => (s' - t) % m = α)).card ≤ 1 := by
          apply card_le_one.2
          intro t ht t' ht' 
          simp only [mem_filter] at ht ht'
          have hb := (hLb t (hCL t ht.1).1); have hb' := (hLb t' (hCL t' ht'.1).1)
          apply eq_of_dvd_of_bounds hb.1 hb.2 hb'.1 hb'.2
          have d1 := dvd_sub_emod m (s' - t); have d2 := dvd_sub_emod m (s' - t')
          rw [ht.2] at d1; rw [ht'.2] at d2
          have := dvd_sub d2 d1
          rwa [show s' - t' - α - (s' - t - α) = t - t' by ring] at this
        have hsplit := card_filter_add_card_filter_not (s := C) (fun t => (s' - t) % m = α)
        have hC2e : C2.card = (C.filter (fun t => ¬ (s' - t) % m = α)).card := rfl
        omega
      have hint : (C1 ∩ C2).Nonempty := by
        rw [← card_pos]
        have := card_union_add_card_inter C1 C2
        have h1 : (C1 ∪ C2).card ≤ C.card := card_le_card (union_subset (erase_subset _ _)
          (filter_subset _ _))
        omega
      obtain ⟨t, ht⟩ := hint
      rw [mem_inter, mem_erase, mem_filter] at ht
      obtain ⟨⟨htβ, htC⟩, -, htα⟩ := ht
      obtain ⟨htL, huL⟩ := hCL t htC
      have hu := (mem_erase.1 huL).2; have htW := (mem_erase.1 htL).2
      refine mem_image.2 ⟨(s' - t) % m + t, add_mem_add (mem_erase.2 ⟨htα, hu⟩)
        (mem_erase.2 ⟨htβ, htW⟩), ?_⟩
      rw [emod_add_emod', show s' - t + t = s' by ring, Int.emod_eq_of_lt hs'b.1 hs'b.2]
    have h1 := card_closed hgpos ⟨k, hk⟩ hm0 hDb hDcl
    rw [hk, Int.mul_ediv_cancel_left _ hgpos.ne'] at h1
    have h2 : k ∣ m - 2 := ⟨_, by rw [← hD]; exact h1⟩
    have h3 : k ∣ 2 := by
      have := dvd_sub (show k ∣ m from ⟨g, by rw [hk]; ring⟩) h2
      rwa [show m - (m - 2) = 2 by ring] at this
    have := Int.le_of_dvd (by norm_num) h3
    omega
  -- `k = 2`: `g = m/2`
  exact h.half hK g (by nlinarith) hcl

end E3P

end BridgePlan.Finite
