/-
Inputs of the engine for an extremal failure (working note DENSITY (3) and SHELL (2)).
-/
import LowDensity.Loss
import LowDensity.Arcs

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

theorem chi_add (k x y : ZMod p) : chi k (x + y) = chi k x * chi k y := by
  unfold chi; rw [mul_add, AddChar.map_add_eq_mul]

theorem norm_chi (k x : ZMod p) : ‖chi k x‖ = 1 := by
  unfold chi; exact AddChar.norm_apply _ _

theorem re_mul_chi_le_one (ω : ℂ) (hω : ‖ω‖ = 1) (k z : ZMod p) : (ω * chi k z).re ≤ 1 :=
  (Complex.re_le_norm _).trans (by rw [norm_mul, hω, norm_chi, one_mul])

/-- If the weights `1 - Re(ω χ(z))` on `S ⊇ X + Y` sum to at most `δ < |Y|`, then `χ(X)` lies in
an arc of cosine `(|Y| - δ)/|Y|`. -/
theorem arc_of_sum (k : ZMod p) (X Y S : Finset (ZMod p)) (ω : ℂ) (hω : ‖ω‖ = 1) (δ : ℝ)
    (hsum : ∑ z ∈ S, (1 - (ω * chi k z).re) ≤ δ) (hsub : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ S)
    (hδ : δ < Y.card) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x ∈ X,
      ((Y.card : ℝ) - δ) / Y.card ≤ ((starRingEnd ℂ) u * chi k x).re := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact ⟨1, by simp, by simp⟩
  set Bh := ∑ y ∈ Y, chi k y with hBh
  have key : ∀ x ∈ X, (Y.card : ℝ) - δ ≤ (ω * Bh * chi k x).re := by
    intro x hx
    have h1 : ∑ y ∈ Y, (1 - (ω * chi k (x + y)).re) ≤ ∑ z ∈ S, (1 - (ω * chi k z).re) := by
      rw [← Finset.sum_image (f := fun z => 1 - (ω * chi k z).re) (g := fun y => x + y) (s := Y)
        (fun a _ b _ hab => add_left_cancel hab)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        exact hsub x hx y hy
      · intro z _ _
        linarith [re_mul_chi_le_one ω hω k z]
    have h2 : ∑ y ∈ Y, (1 - (ω * chi k (x + y)).re) = Y.card - (ω * Bh * chi k x).re := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Complex.re_sum]
      congr 2
      rw [hBh, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by rw [chi_add]; ring
    linarith
  have hBn : ‖Bh‖ ≤ Y.card := by
    calc ‖Bh‖ ≤ ∑ y ∈ Y, ‖chi k y‖ := norm_sum_le _ _
      _ = Y.card := by simp [norm_chi]
  have hpos : 0 < ‖Bh‖ := by
    have := key x0 hx0
    have h3 : (ω * Bh * chi k x0).re ≤ ‖Bh‖ :=
      (Complex.re_le_norm _).trans (by rw [norm_mul, norm_mul, hω, norm_chi]; simp)
    linarith
  refine ⟨(starRingEnd ℂ) (ω * Bh) / (‖Bh‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, RCLike.norm_conj, norm_mul, hω, one_mul, Complex.norm_real, norm_norm]
    exact div_self hpos.ne'
  · intro x hx
    have e : (starRingEnd ℂ) ((starRingEnd ℂ) (ω * Bh) / (‖Bh‖ : ℂ)) * chi k x =
        (ω * Bh * chi k x) / (‖Bh‖ : ℂ) := by
      rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal]; ring
    rw [e, Complex.div_ofReal_re]
    calc ((Y.card : ℝ) - δ) / Y.card ≤ ((Y.card : ℝ) - δ) / ‖Bh‖ :=
          div_le_div_of_nonneg_left (by linarith) hpos hBn
      _ ≤ _ := div_le_div_of_nonneg_right (key x hx) hpos.le

/-- DENSITY (3): the basic spectral bound `|Ŝ(χ)| ≤ s - a` for nontrivial `χ`, where `a ≤ b`.
(If `δ = s - |Ŝ| < a`, the inclusions `x + B ⊆ S`, `A + y ⊆ S` put `χ(A)`, `χ(B)` in arcs of
half-angles `< π/2`, contradicting `Extremal.no_arcs`.) -/
theorem Extremal.spectral_basic {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hab : A.card ≤ B.card) (k : ZMod p) (hk : k ≠ 0) :
    ‖∑ z ∈ A + B, chi k z‖ ≤ ((A + B).card : ℝ) - A.card := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  set T := ∑ z ∈ A + B, chi k z with hT
  have hAne : A.Nonempty := h.bad.1.1
  have hBne : B.Nonempty := h.bad.1.2.1
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hBne.card_pos
  have hab' : (A.card : ℝ) ≤ B.card := by exact_mod_cast hab
  have hsa : (A.card : ℝ) ≤ (A + B).card := by
    exact_mod_cast Finset.card_le_card_add_right hBne
  have hTpos : 0 < ‖T‖ := by linarith
  have hTs : ‖T‖ ≤ (A + B).card := by
    calc ‖T‖ ≤ ∑ z ∈ A + B, ‖chi k z‖ := norm_sum_le _ _
      _ = (A + B).card := by simp [norm_chi]
  set ω : ℂ := (starRingEnd ℂ) T / (‖T‖ : ℂ) with hωdef
  have hω : ‖ω‖ = 1 := by
    rw [hωdef, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
    exact div_self hTpos.ne'
  set δ : ℝ := (A + B).card - ‖T‖ with hδ
  have hωT : ω * T = (‖T‖ : ℂ) := by
    rw [hωdef, div_mul_eq_mul_div, Complex.conj_mul']
    have : (‖T‖ : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
    field_simp
  have hsum : ∑ z ∈ A + B, (1 - (ω * chi k z).re) ≤ δ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Complex.re_sum,
      ← Finset.mul_sum, ← hT, hωT, Complex.ofReal_re]
  obtain ⟨u, hu, hA⟩ := arc_of_sum k A B (A + B) ω hω δ hsum
    (fun x hx y hy => Finset.add_mem_add hx hy) (by linarith)
  obtain ⟨v, hv, hB⟩ := arc_of_sum k B A (A + B) ω hω δ hsum
    (fun y hy x hx => by rw [add_comm y x]; exact Finset.add_mem_add hx hy) (by linarith)
  have hcA0 : 0 < ((B.card : ℝ) - δ) / B.card := div_pos (by linarith) hb
  have hcB0 : 0 < ((A.card : ℝ) - δ) / A.card := div_pos (by linarith) ha
  have hcA1 : ((B.card : ℝ) - δ) / B.card ≤ 1 := by rw [div_le_one hb]; linarith
  have hcB1 : ((A.card : ℝ) - δ) / A.card ≤ 1 := by rw [div_le_one ha]; linarith
  have t1 := Real.arccos_lt_pi_div_two.mpr hcA0
  have t2 := Real.arccos_lt_pi_div_two.mpr hcB0
  refine h.no_arcs P k hk u v hu hv (Real.arccos (((B.card : ℝ) - δ) / B.card))
    (Real.arccos (((A.card : ℝ) - δ) / A.card)) (Real.arccos_nonneg _) (Real.arccos_nonneg _)
    (by linarith) ?_ ?_
  · intro x hx
    rw [Real.cos_arccos (by linarith) hcA1]
    exact hA x hx
  · intro y hy
    rw [Real.cos_arccos (by linarith) hcB1]
    exact hB y hy

/-- SHELL (2) with `k = 3`: for a pair `(Y, V)` of an extremal failure with `|V| ≤ |C|`, the number
of pairs `(z, z') ∈ S × S`, `S = Y + V`, with `z - z' ∈ V - V` is at least
`s + (|Y| - 3)(|V - V| - 1) + 2 |V| (|V| - 1)`. -/
theorem Extremal.pairs_ge {Y V C : Finset (ZMod p)} (h : Extremal Y V C) (P : Prop211 p)
    (hVC : V.card ≤ C.card) :
    ((Y + V).card : ℤ) + ((Y.card : ℤ) - 3) * (((V - V).card : ℤ) - 1)
        + 2 * (V.card : ℤ) * ((V.card : ℤ) - 1) ≤
      ((((Y + V) ×ˢ (Y + V)).filter (fun zz => zz.1 - zz.2 ∈ V - V)).card : ℤ) := by
  classical
  have hVne : V.Nonempty := h.bad.1.2.1
  have h0D : (0 : ZMod p) ∈ V - V := by
    obtain ⟨v, hv⟩ := hVne
    rw [← sub_self v]; exact Finset.sub_mem_sub hv hv
  have hsw : trioR V Y C = trioR Y V C := by unfold trioR; ring
  have hcard := h.card_add
  set F : ZMod p → Finset (ZMod p) := fun t => V ∩ V.image (fun x => x + t) with hF
  set N : ZMod p → Finset (ZMod p × ZMod p) :=
    fun t => ((Y + V) ×ˢ (Y + V)).filter (fun zz => zz.1 - zz.2 = t) with hN
  have hfib : (((Y + V) ×ˢ (Y + V)).filter (fun zz => zz.1 - zz.2 ∈ V - V)).card =
      ∑ t ∈ V - V, (N t).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun zz : ZMod p × ZMod p => zz.1 - zz.2)
      (s := ((Y + V) ×ˢ (Y + V)).filter (fun zz => zz.1 - zz.2 ∈ V - V))
      (t := V - V) (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
    rw [h1]
    refine Finset.sum_congr rfl fun t ht => ?_
    congr 1
    ext zz
    simp only [hN, Finset.mem_filter]
    constructor
    · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, b ▸ ht⟩, b⟩
  have hYF : ∀ t, (Y + F t).card ≤ (N t).card := by
    intro t
    apply Finset.card_le_card_of_injOn (fun z => (z, z - t))
    · intro z hz
      obtain ⟨y0, hy0, f0, hf0, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨hf1, hf2⟩ := Finset.mem_inter.mp hf0
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hf2
      simp only [hN, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product]
      refine ⟨⟨Finset.add_mem_add hy0 hf1, ?_⟩, by ring⟩
      have : y0 + (v' + t) - t = y0 + v' := by ring
      rw [this]; exact Finset.add_mem_add hy0 hv'
    · intro a _ b _ hab; exact (Prod.mk.inj hab).1
  have hVV : ∀ t, ((V ×ˢ V).filter (fun x => x.1 - x.2 = t)).card ≤ (F t).card := by
    intro t
    apply Finset.card_le_card_of_injOn (fun x => x.1)
    · intro x hx
      obtain ⟨hx1, hx3⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx1
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨h1, Finset.mem_image.mpr ⟨x.2, h2, by rw [← hx3]; ring⟩⟩)
    · intro a ha b hb hab
      have ha3 := (Finset.mem_filter.mp ha).2
      have hb3 := (Finset.mem_filter.mp hb).2
      have hab' : a.1 = b.1 := hab
      refine Prod.ext hab' ?_
      have : a.2 = a.1 - t := by rw [← ha3]; ring
      rw [this, hab', ← hb3]; ring
  have hsumF : (V.card : ℤ) ^ 2 ≤ ∑ t ∈ V - V, ((F t).card : ℤ) := by
    have h1 : (V ×ˢ V).card = ∑ t ∈ V - V, ((V ×ˢ V).filter (fun x => x.1 - x.2 = t)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun x : ZMod p × ZMod p => x.1 - x.2) (fun x hx => by
        obtain ⟨a, b⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx)
        exact Finset.mem_coe.mpr (Finset.sub_mem_sub a b))
    have h2 : ((V ×ˢ V).card : ℤ) = (V.card : ℤ) ^ 2 := by
      rw [Finset.card_product]; push_cast; ring
    rw [← h2, h1]; push_cast
    exact Finset.sum_le_sum fun t _ => by exact_mod_cast hVV t
  have hF0 : F 0 = V := by
    have : V.image (fun x => x + (0 : ZMod p)) = V := by
      ext x; simp
    simp only [hF, this, Finset.inter_self]
  have hterm : ∀ t ∈ V - V, (Y.card : ℤ) - 3 + 2 * ((F t).card : ℤ) +
      (if t = 0 then ((Y + V).card : ℤ) - Y.card - 2 * V.card + 3 else 0) ≤ ((N t).card : ℤ) := by
    intro t ht
    have hNt : ((Y + F t).card : ℤ) ≤ (N t).card := by exact_mod_cast hYF t
    by_cases h0 : t = 0
    · subst h0
      rw [ite_eq_left rfl]
      rw [hF0] at hNt ⊢
      linarith
    · rw [ite_eq_right h0]
      have hFne : (F t).Nonempty := by
        obtain ⟨v1, hv1, v2, hv2, rfl⟩ := Finset.mem_sub.mp ht
        exact ⟨v1, Finset.mem_inter.mpr ⟨hv1, Finset.mem_image.mpr ⟨v2, hv2, by ring⟩⟩⟩
      have hl := h.loss P (F t) Finset.inter_subset_left hFne
      have ho : ((F t).card : ℤ) ≤ trioR V Y C + 3 := h.swap.overlap_le P hVC t h0
      rw [hsw] at ho
      rcases max_cases (0 : ℤ) (trioR Y V C + 3 - (F t).card - 1) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        rw [hm] at hl <;> linarith
  have hfin := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
    Finset.sum_ite_eq', ite_eq_left h0D, nsmul_eq_mul] at hfin
  rw [hfib]
  push_cast
  nlinarith [hfin, hsumF]

end LowDensity

#print axioms LowDensity.Extremal.spectral_basic
#print axioms LowDensity.Extremal.pairs_ge
