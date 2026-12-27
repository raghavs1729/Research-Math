import P.QC.ShortApp4

/-!
# QC/ShortApp5 — two lists: the core applied, and the relation `c_i ⊗ p_j = p_i ⊗ c_j` (Q22)
-/

open Polynomial Finset Matrix
open scoped Kronecker

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QC

variable {k : Type*} [Field k] [CharZero k] [DecidableEq k] [Algebra ℂ k]

variable {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁] {m₁ : ℕ} (e₁ : ι₁ ≃ Fin m₁)
  {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] {m₂ : ℕ} (e₂ : ι₂ ≃ Fin m₂)
  {Q : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q Q) (hQ : 0 < Q)
  (B₁ E₁ : ι₁ → ℤ) (hBE₁ : ∀ a, B₁ a ≤ E₁ a) (hgap₁ : ∀ a a', e₁ a < e₁ a' → E₁ a + 1 < B₁ a')
  (hwrap₁ : ∀ a a', E₁ a' + 1 < B₁ a + Q)
  (B₂ E₂ : ι₂ → ℤ) (hBE₂ : ∀ a, B₂ a ≤ E₂ a) (hgap₂ : ∀ a a', e₂ a < e₂ a' → E₂ a + 1 < B₂ a')
  (hwrap₂ : ∀ a a', E₂ a' + 1 < B₂ a + Q)

include hq hQ hBE₁ hgap₁ hwrap₁ hBE₂ hgap₂ hwrap₂ in
theorem hk_ne_zero (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {R : ℕ} (hR₁ : ∑ a, (E₁ a - B₁ a).toNat = R)
    (hR₂ : ∑ a, (E₂ a - B₂ a).toNat = R) (s : ℕ) (hs1 : R ≤ s) (hs2 : s < Q) :
    hk (k := k) e₁ q B₁ E₁ s ≠ 0 ∧ hk (k := k) e₂ q B₂ E₂ s ≠ 0 := by
  have hφ : Function.Injective (algebraMap ℂ k) := (algebraMap ℂ k).injective
  constructor
  · intro h
    apply hv_ne_zero e₁ hq hQ B₁ E₁ hBE₁ hgap₁ hwrap₁ hm₁ (by rw [hR₁]; exact hs1) hs2
    funext j
    simp only [Pi.zero_apply]
    have := congrFun h (e₁.symm j)
    simp only [hk, Equiv.apply_symm_apply, Pi.zero_apply] at this
    exact hφ (by rw [this, map_zero])
  · intro h
    apply hv_ne_zero e₂ hq hQ B₂ E₂ hBE₂ hgap₂ hwrap₂ hm₂ (by rw [hR₂]; exact hs1) hs2
    funext j
    simp only [Pi.zero_apply]
    have := congrFun h (e₂.symm j)
    simp only [hk, Equiv.apply_symm_apply, Pi.zero_apply] at this
    exact hφ (by rw [this, map_zero])

include hq hQ hBE₁ hgap₁ hwrap₁ hBE₂ hgap₂ hwrap₂ in
/-- **the core for one pair of lists** -/
theorem pair_core (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {R : ℕ} (hR₁ : ∑ a, (E₁ a - B₁ a).toNat = R)
    (hR₂ : ∑ a, (E₂ a - B₂ a).toNat = R) (hQR : Q = 4 * R) {q₀ : ℕ} (hq₀ : 0 < q₀)
    (hB₁q : ∀ a, (q ^ B₁ a) ^ q₀ = 1) (hE₁q : ∀ a, (q ^ E₁ a) ^ q₀ = 1)
    (hB₂q : ∀ a, (q ^ B₂ a) ^ q₀ = 1) (hE₂q : ∀ a, (q ^ E₂ a) ^ q₀ = 1)
    (P0 : ι₁ × ι₂ → k[X]) (hP0 : P0 ≠ 0) {d J b : ℕ} (hb : b = m₁ * m₂)
    (hd : ∀ c, (P0 c).natDegree ≤ d)
    (hJ : b * (d + 2 * b) ≤ J) (hJQ : J + b + R < Q) (hJ4 : 4 * q₀ * J < Q)
    (hplan : ∀ s, R + 1 ≤ s → s ≤ Q → ∑ c : ι₁ × ι₂, (P0 c).eval
      (algebraMap ℂ k q ^ s) * Hf (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂ s c = 0) :
    ∃ L : Submodule k (ι₁ × ι₂ → k), L ≠ ⊤ ∧
      (∀ y ∈ L, (CBr e₁ q B₁ ⊗ₖ CBr e₂ q B₂).map (algebraMap ℂ k) *ᵥ y ∈ L) ∧
      (∀ y ∈ L, (CEr e₁ q E₁ ⊗ₖ CEr e₂ q E₂).map (algebraMap ℂ k) *ᵥ y ∈ L) ∧
      (∃ (u : ι₁ → k) (v : ι₂ → k), u ≠ 0 ∧ v ≠ 0 ∧ (fun c => u c.1 * v c.2) ∈ L) ∧
      ∀ y ∈ L, ∑ c, P0 c * C (y c) = 0 := by
  have hφ : Function.Injective (algebraMap ℂ k) := (algebraMap ℂ k).injective
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hcard : Fintype.card (ι₁ × ι₂) = b := by
    rw [hb, Fintype.card_prod, Fintype.card_congr e₁, Fintype.card_congr e₂, Fintype.card_fin, Fintype.card_fin]
  have hq' : IsPrimitiveRoot (algebraMap ℂ k q) Q := hq.map_of_injective hφ
  have hb1 : 1 ≤ b := by rw [hb]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hSc : ((Finset.Icc (R + 1) (Q - b)).image fun s => algebraMap ℂ k q ^ s).card = Q - b - R := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro s hs s' hs' h
      simp only [Finset.coe_Icc, Set.mem_Icc] at hs hs'
      exact hq'.pow_inj (by omega) (by omega) h
  have hmemS : ∀ t ∈ (Finset.Icc (R + 1) (Q - b)).image (fun s => algebraMap ℂ k q ^ s),
      ∃ s, R + 1 ≤ s ∧ s ≤ Q - b ∧ t = algebraMap ℂ k q ^ s := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.mem_Icc] at hs
    exact ⟨s, hs.1, hs.2, rfl⟩
  have hHs0 : ∀ s, R ≤ s → s < Q → Hf (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂ s ≠ 0 := by
    intro s hs1 hs2 h0
    obtain ⟨h1, h2⟩ := hk_ne_zero (k := k) e₁ e₂ hq hQ B₁ E₁ hBE₁ hgap₁ hwrap₁ B₂ E₂ hBE₂ hgap₂ hwrap₂
      hm₁ hm₂ hR₁ hR₂ s hs1 hs2
    obtain ⟨x, hx⟩ : ∃ x, hk (k := k) e₁ q B₁ E₁ s x ≠ 0 := by
      by_contra hc; push_neg at hc; exact h1 (funext hc)
    obtain ⟨y, hy⟩ : ∃ y, hk (k := k) e₂ q B₂ E₂ s y ≠ 0 := by
      by_contra hc; push_neg at hc; exact h2 (funext hc)
    exact mul_ne_zero hx hy (congrFun h0 (x, y))
  have hcc : cR (q := q) B₁ E₁ m₁ * cR (q := q) B₂ E₂ m₂ ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hq0)
  obtain ⟨κd, hκd, hdet⟩ := det_Nk (k := k) e₁ e₂ hq hQ B₁ E₁ hBE₁ hgap₁ hwrap₁ B₂ E₂ hBE₂ hgap₂ hwrap₂
    hm₁ hm₂ hR₁ hR₂
  have hH0 : ∀ t ∈ (Finset.Icc (R + 1) (Q - b)).image (fun s => algebraMap ℂ k q ^ s),
      Hk (Hf (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂) (algebraMap ℂ k q) Q t ≠ 0 := by
    intro t ht
    obtain ⟨s, hs1, hs2, rfl⟩ := hmemS t ht
    rw [Hk_pow _ hq' (by omega)]
    exact hHs0 s (by omega) (by omega)
  have hH : ∀ t ∈ (Finset.Icc (R + 1) (Q - b)).image (fun s => algebraMap ℂ k q ^ s),
      ∀ l < Fintype.card (ι₁ × ι₂), ∑ c, (rws (algebraMap ℂ k q) (Nk (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂)
        P0 l c).eval t * Hk (Hf (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂) (algebraMap ℂ k q) Q t c = 0 := by
    intro t ht l hl
    obtain ⟨s, hs1, hs2, rfl⟩ := hmemS t ht
    rw [Hk_pow _ hq' (by omega)]
    rw [rws_Hf (k := k) e₁ e₂ hq hQ B₁ E₁ hBE₁ hgap₁ hwrap₁ B₂ E₂ hBE₂ hgap₂ hwrap₂ hm₁ hm₂ P0 l s]
    rw [hcard] at hl
    rw [hplan (s + l) (by omega) (by omega), mul_zero]
  obtain ⟨L, hLtop, hinv, ⟨t, ht, hHt⟩, hkill⟩ := short_core (algebraMap ℂ k q) ((_root_.map_ne_zero _).2 hq0)
    (Nk (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂) P0 hP0 (d := d) (J := J) hd
    (fun c c' => (natDegree_mul_le).trans (Nat.add_le_add (NL_natDegree e₁ B₁ E₁ _ _)
      (NL_natDegree e₂ B₂ E₂ _ _)))
    (by rw [hcard]; exact hJ) _ (by rw [hSc]; omega) _ hH0 hH hq₀
    (pow_ne_zero _ ((_root_.map_ne_zero (algebraMap ℂ k)).2 hcc))
    (Nk_pow0 (k := k) e₁ e₂ hq hQ B₁ E₁ hBE₁ hgap₁ hwrap₁ B₂ E₂ hBE₂ hgap₂ hwrap₂ hB₁q hB₂q)
    (Nk_pow2 (k := k) e₁ e₂ hq hQ B₁ E₁ hBE₁ hgap₁ hwrap₁ B₂ E₂ hBE₂ hgap₂ hwrap₂ hE₁q hE₂q)
    hκd hdet
    (roots_k (k := k) e₁ e₂ hq hQ B₁ E₁ hBE₁ hgap₁ hwrap₁ B₂ E₂ hBE₂ hgap₂ hwrap₂ hR₁ hR₂ hQR hq₀ hJ4)
  refine ⟨L, hLtop, fun y hy => ?_, fun y hy => ?_, ?_, hkill⟩
  · have := hinv 0 y hy
    rwa [show ((Nk (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂).map fun p => p.coeff 0) =
        (Nk (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂).map (evalRingHom 0) by
      ext; simp [coeff_zero_eq_eval_zero], Nk_coeff0] at this
  · have := L.smul_mem (algebraMap ℂ k (cR (q := q) B₁ E₁ m₁ * cR (q := q) B₂ E₂ m₂))⁻¹ (hinv 2 y hy)
    rwa [Nk_coeff2, smul_mulVec, smul_smul, inv_mul_cancel₀ ((_root_.map_ne_zero _).2 hcc), one_smul] at this
  · obtain ⟨s, hs1, hs2, rfl⟩ := hmemS t ht
    rw [Hk_pow _ hq' (by omega)] at hHt
    obtain ⟨h1, h2⟩ := hk_ne_zero (k := k) e₁ e₂ hq hQ B₁ E₁ hBE₁ hgap₁ hwrap₁ B₂ E₂ hBE₂ hgap₂ hwrap₂
      hm₁ hm₂ hR₁ hR₂ s (by omega) (by omega)
    exact ⟨_, _, h1, h2, hHt⟩

omit [Fintype ι₂] in
theorem dotC_tensor {ι₂' : Type*} [Fintype ι₂'] [DecidableEq ι₂'] (c₁ : ι₁ → k[X]) (c₂ : ι₂' → k[X])
    (p₁ : ι₁ → k) (p₂ : ι₂' → k) (φm : Matrix ι₂' ι₁ ℂ) (a : ι₁ → k) :
    ∑ c : ι₁ × ι₂', (c₁ c.1 * C (p₂ c.2) - C (p₁ c.1) * c₂ c.2) *
        C (a c.1 * ((φm.map (algebraMap ℂ k)) *ᵥ a) c.2) =
      dotC c₁ a * dotC (fun x => C (∑ y, algebraMap ℂ k (φm y x) * p₂ y)) a -
        dotC (fun x => C (p₁ x)) a * dotC (fun x => ∑ y, c₂ y * C (algebraMap ℂ k (φm y x))) a := by
  set v : ι₂' → k := (φm.map (algebraMap ℂ k)) *ᵥ a
  have h1 : ∑ c : ι₁ × ι₂', (c₁ c.1 * C (p₂ c.2) - C (p₁ c.1) * c₂ c.2) * C (a c.1 * v c.2) =
      dotC c₁ a * (∑ y, C (p₂ y) * C (v y)) - dotC (fun x => C (p₁ x)) a * (∑ y, c₂ y * C (v y)) := by
    simp only [dotC, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [C_mul]; ring
  have h2 : ∑ y, C (p₂ y) * C (v y) = dotC (fun x => C (∑ y, algebraMap ℂ k (φm y x) * p₂ y)) a := by
    simp only [dotC, v, mulVec, dotProduct, Matrix.map_apply, map_sum, C_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have h3 : ∑ y, c₂ y * C (v y) = dotC (fun x => ∑ y, c₂ y * C (algebraMap ℂ k (φm y x))) a := by
    simp only [dotC, v, mulVec, dotProduct, Matrix.map_apply, map_sum, C_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [h1, h2, h3]

/-- **the factorization for one pair**: from `a ⊗ φ a ∈ L` and `P₀ L = 0` -/
theorem pair_final (c₁ : ι₁ → k[X]) (c₂ : ι₂ → k[X]) (p₁ : ι₁ → k) (p₂ : ι₂ → k)
    (φm : Matrix ι₂ ι₁ ℂ) (ψm : Matrix ι₁ ι₂ ℂ) (h2 : φm * ψm = 1)
    (hkill : ∀ a : ι₁ → k, ∑ c : ι₁ × ι₂, (c₁ c.1 * C (p₂ c.2) - C (p₁ c.1) * c₂ c.2) *
        C (a c.1 * ((φm.map (algebraMap ℂ k)) *ᵥ a) c.2) = 0)
    (x0 : ι₁) (hp0 : p₁ x0 ≠ 0)
    (hg : (∃ y0, p₁ x0 * (∑ y, algebraMap ℂ k (φm y y0) * p₂ y) -
            p₁ y0 * (∑ y, algebraMap ℂ k (φm y x0) * p₂ y) ≠ 0) ∨
          (Subsingleton ι₁ ∧ ∑ y, algebraMap ℂ k (φm y x0) * p₂ y ≠ 0)) :
    ∀ x y, c₁ x * C (p₂ y) = C (p₁ x) * c₂ y := by
  have hquad : ∀ a : ι₁ → k, dotC c₁ a * dotC (fun x => C (∑ y, algebraMap ℂ k (φm y x) * p₂ y)) a =
      dotC (fun x => C (p₁ x)) a * dotC (fun x => ∑ y, c₂ y * C (algebraMap ℂ k (φm y x))) a := by
    intro a
    have := hkill a
    rw [dotC_tensor] at this
    exact sub_eq_zero.1 this
  obtain ⟨g, hu, hz⟩ := rank2 c₁ _ p₁ _ hquad x0 hp0 hg
  have hc₂ : ∀ y, c₂ y = g * C (p₂ y) := by
    intro y0
    have key : ∀ x, ∑ y, (c₂ y - g * C (p₂ y)) * C (algebraMap ℂ k (φm y x)) = 0 := by
      intro x
      have := hz x
      simp only [map_sum, C_mul, Finset.mul_sum] at this
      simp only [sub_mul, Finset.sum_sub_distrib, this]
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun y _ => by ring
    have hsum : ∑ x, (∑ y, (c₂ y - g * C (p₂ y)) * C (algebraMap ℂ k (φm y x))) *
        C (algebraMap ℂ k (ψm x y0)) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [key x, zero_mul]
    simp only [Finset.sum_mul] at hsum
    rw [Finset.sum_comm] at hsum
    have hid : ∀ y, ∑ x, (c₂ y - g * C (p₂ y)) * C (algebraMap ℂ k (φm y x)) * C (algebraMap ℂ k (ψm x y0)) =
        (c₂ y - g * C (p₂ y)) * C (algebraMap ℂ k ((φm * ψm) y y0)) := by
      intro y
      rw [Matrix.mul_apply, map_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [map_mul, C_mul]; ring
    simp only [hid, h2, Matrix.one_apply] at hsum
    rw [Finset.sum_eq_single y0 (fun y _ hy => by simp [hy]) (by simp)] at hsum
    simp only [if_true, map_one, C_1, mul_one] at hsum
    exact sub_eq_zero.1 hsum
  intro x y
  rw [hu x, hc₂ y]; ring

include hq hQ hBE₁ hgap₁ hwrap₁ hBE₂ hgap₂ hwrap₂ in
/-- **prop:w3-short for one pair of lists** -/
theorem pair_rel (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {R : ℕ} (hR₁ : ∑ a, (E₁ a - B₁ a).toNat = R)
    (hR₂ : ∑ a, (E₂ a - B₂ a).toNat = R) (hQR : Q = 4 * R) {q₀ : ℕ} (hq₀ : 0 < q₀)
    (hB₁q : ∀ a, (q ^ B₁ a) ^ q₀ = 1) (hE₁q : ∀ a, (q ^ E₁ a) ^ q₀ = 1)
    (hB₂q : ∀ a, (q ^ B₂ a) ^ q₀ = 1) (hE₂q : ∀ a, (q ^ E₂ a) ^ q₀ = 1)
    (c₁ : ι₁ → k[X]) (c₂ : ι₂ → k[X]) (p₁ : ι₁ → k) (p₂ : ι₂ → k) {d J : ℕ}
    (hd₁ : ∀ x, (c₁ x).natDegree ≤ d) (hd₂ : ∀ y, (c₂ y).natDegree ≤ d)
    (hJ : m₁ * m₂ * (d + 2 * (m₁ * m₂)) ≤ J) (hJQ : J + m₁ * m₂ + R < Q) (hJ4 : 4 * q₀ * J < Q)
    (hplan : ∀ s, R + 1 ≤ s → s ≤ Q → ∑ c : ι₁ × ι₂, (c₁ c.1 * C (p₂ c.2) - C (p₁ c.1) * c₂ c.2).eval
      (algebraMap ℂ k q ^ s) * Hf (k := k) e₁ e₂ (q := q) B₁ E₁ B₂ E₂ s c = 0)
    (hgroup : GroupHyp k (CBr e₁ q B₁ ⊗ₖ CBr e₂ q B₂) (CEr e₁ q E₁ ⊗ₖ CEr e₂ q E₂))
    (hgen : ∀ (φm : Matrix ι₂ ι₁ ℂ) (ψm : Matrix ι₁ ι₂ ℂ), ψm * φm = 1 → φm * ψm = 1 →
      ∃ x0, p₁ x0 ≠ 0 ∧
        ((∃ y0, p₁ x0 * (∑ y, algebraMap ℂ k (φm y y0) * p₂ y) -
            p₁ y0 * (∑ y, algebraMap ℂ k (φm y x0) * p₂ y) ≠ 0) ∨
          (Subsingleton ι₁ ∧ ∑ y, algebraMap ℂ k (φm y x0) * p₂ y ≠ 0))) :
    ∀ x y, c₁ x * C (p₂ y) = C (p₁ x) * c₂ y := by
  by_cases hP0 : (fun c : ι₁ × ι₂ => c₁ c.1 * C (p₂ c.2) - C (p₁ c.1) * c₂ c.2) = 0
  · intro x y
    have := congrFun hP0 (x, y)
    simp only [Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  obtain ⟨L, hLtop, hinv0, hinvE, hpure, hkill⟩ := pair_core (k := k) e₁ e₂ hq hQ B₁ E₁ hBE₁ hgap₁ hwrap₁
    B₂ E₂ hBE₂ hgap₂ hwrap₂ hm₁ hm₂ hR₁ hR₂ hQR hq₀ hB₁q hE₁q hB₂q hE₂q _ hP0 (d := d) (J := J) rfl
    (fun c => (Polynomial.natDegree_sub_le _ _).trans (max_le
      ((natDegree_mul_le).trans (by rw [natDegree_C, add_zero]; exact hd₁ _))
      ((natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact hd₂ _)))) hJ hJQ hJ4 hplan
  rcases hgroup L hinv0 hinvE hpure with htop | ⟨φm, ψm, h1, h2, hall⟩
  · exact absurd htop hLtop
  obtain ⟨x0, hp0, hg⟩ := hgen φm ψm h1 h2
  exact pair_final c₁ c₂ p₁ p₂ φm ψm h2 (fun a => hkill _ (hall a)) x0 hp0 hg

end Circle.QC
