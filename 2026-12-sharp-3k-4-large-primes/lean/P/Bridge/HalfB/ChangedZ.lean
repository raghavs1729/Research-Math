import P.Bridge.HalfB.ChangedB

/-!
# Block `HalfB`: the changed trio as residue sets, and the outcome of Lemma w8b-cover

* `ZS`: the sides of `T^Δ` in `ZMod p` (the lift's direction `d`, translations `t`, the first one moved
  by `−4d`, so that `5 ∉ A^Δ + B^Δ + C^Δ` becomes `0 ∉`); `card_ZS`, `avoids_ZS`.
* `covered_int`: a progression cover of an affine image is a cover of the residues in direction
  `e d⁻¹`.
* `outcome`: for a solved changed trio (`ℓ_i = |X_i^Δ| + r' + 1`, `|X_k^Δ| ≥ r' + 3`), with
  `μ ∈ {±1, ±2}`: either all `u − u' ≤ ℓ_i − 1` (part (a)) or all `φ(u) − φ(u') ≤ ℓ_i − 1` together
  with the `φ`-sum relation on every pair (part (b)).
-/

open Finset LowDensity

namespace BridgePlan.HalfB.Qone

variable {p : ℕ} {K : Config p} {N : ℤ}

/-- The translation of side `i` of the changed trio. -/
def tt (d : ZMod p) (t : Fin 3 → ZMod p) (i : Fin 3) : ZMod p :=
  if i = 0 then t 0 - 4 * d else t i

/-- The sides of `T^Δ` as residues. -/
def ZS (K : Config p) (N : ℤ) (d : ZMod p) (t : Fin 3 → ZMod p) (del : Fin 3 → Bool) (i : Fin 3) :
    Finset (ZMod p) :=
  (chg K N i (del i)).image (fun z : ℤ => d * (z : ZMod p) + tt d t i)

theorem cast_inj_on {a b : ℤ} (ha0 : 0 ≤ a) (hap : a < p) (hb0 : 0 ≤ b) (hbp : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := Cover.eq_of_cast ha0 hap hb0 hbp h

theorem card_ZS [Fact p.Prime] (hQ : QCut K N) {d : ZMod p} (hd : d ≠ 0) (t : Fin 3 → ZMod p)
    (del : Fin 3 → Bool) (i : Fin 3) : (ZS K N d t del i).card = (chg K N i (del i)).card := by
  apply card_image_of_injOn
  intro a ha b hb h
  simp only at h
  have h' : (a : ZMod p) = b := mul_left_cancel₀ hd (add_right_cancel h)
  have ba := le_chg hQ (mem_coe.1 ha); have bb := le_chg hQ (mem_coe.1 hb)
  have := K.L_lt i; have := hQ.big; have := hQ.L_hi i; have := hQ.Np
  exact cast_inj_on ba.1 (by omega) bb.1 (by omega) h'

theorem avoids_ZS [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0) (t : Fin 3 → ZMod p)
    (ht : (1 : ZMod p) * d + t 0 + t 1 + t 2 = 0) (del : Fin 3 → Bool)
    (h5 : ∀ a ∈ chg K N 0 (del 0), ∀ b ∈ chg K N 1 (del 1), ∀ c ∈ chg K N 2 (del 2),
      ¬ ((p : ℤ) ∣ a + b + c - 5)) :
    Avoids (ZS K N d t del 0) (ZS K N d t del 1) (ZS K N d t del 2) := by
  intro x hx y hy z hz hs
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hz
  apply h5 a ha b hb c hc
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have key : d * (((a + b + c - 5 : ℤ)) : ZMod p) = 0 := by
    simp only [tt, Fin.isValue, if_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      if_false] at hs
    push_cast
    linear_combination hs - ht
  exact (mul_eq_zero.1 key).resolve_left hd

/-- A cover of an affine image is a cover of the residues. -/
theorem covered_int [Fact p.Prime] {d e τ : ZMod p} (hd : d ≠ 0) {L : ℤ} {U : Finset ℤ}
    (h : CoveredBy e L (U.image (fun z : ℤ => d * (z : ZMod p) + τ))) :
    CoveredBy (e * d⁻¹) L (U.image (fun z : ℤ => (z : ZMod p))) := by
  obtain ⟨a, n, hn, hs⟩ := h
  refine ⟨(a - τ) * d⁻¹, n, hn, ?_⟩
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
  have := hs (mem_image.2 ⟨u, hu, rfl⟩)
  obtain ⟨i, hi, he⟩ := mem_image.1 this
  refine mem_image.2 ⟨i, hi, ?_⟩
  have hdd : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
  have : (u : ZMod p) = (d * u + τ - τ) * d⁻¹ := by
    rw [add_sub_cancel_right, mul_comm d, mul_assoc, hdd, mul_one]
  rw [this, ← he]; ring

/-- The index function of a cover. -/
theorem index_of_cov [Fact p.Prime] {e : ZMod p} (he : e ≠ 0) {L : ℤ} {U : Finset ℤ}
    (h : CoveredBy e L (U.image (fun z : ℤ => (z : ZMod p)))) :
    ∃ c : ℤ → ℤ, (∀ u ∈ U, 0 ≤ c u ∧ c u ≤ L - 1) ∧
      ∀ u ∈ U, ∀ u' ∈ U, (((c u - c u' : ℤ)) : ZMod p) = ((u - u' : ℤ) : ZMod p) * e⁻¹ := by
  obtain ⟨a, n, hn, hs⟩ := h
  have hsub : ∀ u ∈ U, ∃ i : ℕ, i < n ∧ (u : ZMod p) = a + (i : ZMod p) * e := by
    intro u hu
    obtain ⟨i, hi, he⟩ := mem_image.1 (hs (mem_image.2 ⟨u, hu, rfl⟩))
    exact ⟨i, mem_range.1 hi, he.symm⟩
  obtain ⟨c, hc, hcong⟩ := Cover.index_cong he hsub
  exact ⟨c, fun u hu => ⟨(hc u hu).1, by have := (hc u hu).2; omega⟩, hcong⟩

/-- A side of a cut has at least `0.248p − 1` elements. -/
theorem card_S_ge (hQ : QCut K N) (i : Fin 3) : 248 * (p : ℤ) ≤ 1000 * (K.S i).card + 2000 := by
  have hb := hQ.big
  set a : ℤ := (p : ℤ) / 1000 + 1
  set b : ℤ := 249 * (p : ℤ) / 1000
  have hsub : Icc a b ⊆ K.S i := by
    intro x hx; rw [mem_Icc] at hx; exact hQ.full i x (by omega) (by omega)
  have hc := card_le_card hsub
  have : ((Icc a b).card : ℤ) = b + 1 - a := by
    rw [Int.card_Icc]; omega
  omega

/-- **The outcome of Lemma w8b-cover** for a solved changed trio. -/
theorem outcome [Fact p.Prime] (hQ : QCut K N) (del : Fin 3 → Bool) {e : ZMod p} (he : e ≠ 0)
    (r' : ℤ) (hr' : r' = p - ((chg K N 0 (del 0)).card + (chg K N 1 (del 1)).card +
      (chg K N 2 (del 2)).card : ℤ))
    (hcov : ∀ i, CoveredBy e ((chg K N i (del i)).card + r' + 1)
      ((chg K N i (del i)).image (fun z : ℤ => (z : ZMod p))))
    (hadm : ∀ k, r' + 3 ≤ (chg K N k (del k)).card) :
    (∀ i, ∀ u ∈ chg K N i (del i), ∀ u' ∈ chg K N i (del i),
      u - u' ≤ (chg K N i (del i)).card + r') ∨
    ((∀ i, ∀ u ∈ chg K N i (del i), ∀ u' ∈ chg K N i (del i),
      Cover.phi p u - Cover.phi p u' ≤ (chg K N i (del i)).card + r') ∧
     (∀ i j, i ≠ j → ∀ u ∈ chg K N i (del i), ∀ u' ∈ chg K N i (del i),
      ∀ v ∈ chg K N j (del j), ∀ v' ∈ chg K N j (del j), u + v = u' + v' →
        Cover.phi p u + Cover.phi p v = Cover.phi p u' + Cover.phi p v')) := by
  have hb := hQ.big
  set ℓ : Fin 3 → ℤ := fun i => (chg K N i (del i)).card + r' + 1 with hℓ
  -- the lengths
  have cS := card_S_ge hQ; have cC := card_chg hQ
  have hge : ∀ i, (K.S i).card ≤ ((chg K N i (del i)).card : ℤ) := by
    intro i; have := cC i (del i); split_ifs at this <;> omega
  have hL : ∀ i, 2 * ℓ i ≤ p + 2 * ((p : ℤ) / 100) := by
    intro i
    have h0 := hge 0; have h1 := hge 1; have h2 := hge 2
    have s0 := cS 0; have s1 := cS 1; have s2 := cS 2
    simp only [hℓ]
    fin_cases i <;> simp <;> omega
  have hLL : ∀ i j, i ≠ j → ℓ i + ℓ j ≤ p - 1 := by
    intro i j hij
    have a0 := hadm 0; have a1 := hadm 1; have a2 := hadm 2
    simp only [hℓ]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  -- index functions
  have hidx := fun i => index_of_cov he (hcov i)
  choose c hc hcong using hidx
  -- `μ`
  obtain ⟨ν, hν, hνe⟩ := Cover.cover_mu (p := p) (γ := (p : ℤ) / 100) (L := ℓ 0) (by omega)
    (by omega) (by omega) (hL 0) (int_chg hQ 0 (del 0)) he (hcov 0)
  rcases hν with rfl | rfl | rfl | rfl
  · left
    intro i u hu u' hu'
    have := Cover.len_one (hc i) (Or.inl rfl) (Cover.cover_one (by omega) (hL i) (shape_chg hQ i _)
      (mid_chg hQ i _) (c i) (hc i) (hcong i) (Or.inl rfl) hνe) u hu u' hu'
    linarith [show ℓ i = (chg K N i (del i)).card + r' + 1 from rfl]
  · left
    intro i u hu u' hu'
    have := Cover.len_one (hc i) (Or.inr rfl) (Cover.cover_one (by omega) (hL i) (shape_chg hQ i _)
      (mid_chg hQ i _) (c i) (hc i) (hcong i) (Or.inr rfl) hνe) u hu u' hu'
    linarith [show ℓ i = (chg K N i (del i)).card + r' + 1 from rfl]
  · right
    have h2 := fun i => Cover.cover_two (by omega) (hL i) (shape_chg hQ i _) (mid_chg hQ i _) (c i)
      (hc i) (hcong i) (ε := 1) (Or.inl rfl) (by simpa using hνe)
    refine ⟨fun i u hu u' hu' => ?_, fun i j hij u hu u' hu' v hv v' hv' hs => ?_⟩
    · have := Cover.len_two (hc i) (Or.inl rfl) (h2 i) u hu u' hu'
      linarith [show ℓ i = (chg K N i (del i)).card + r' + 1 from rfl]
    · exact Cover.sum_two (hc i) (hc j) (hLL i j hij) (hcong i) (hcong j) (Or.inl rfl) (h2 i) (h2 j)
        hu hu' hv hv' hs
  · right
    have h2 := fun i => Cover.cover_two (by omega) (hL i) (shape_chg hQ i _) (mid_chg hQ i _) (c i)
      (hc i) (hcong i) (ε := -1) (Or.inr rfl) (by simpa using hνe)
    refine ⟨fun i u hu u' hu' => ?_, fun i j hij u hu u' hu' v hv v' hv' hs => ?_⟩
    · have := Cover.len_two (hc i) (Or.inr rfl) (h2 i) u hu u' hu'
      linarith [show ℓ i = (chg K N i (del i)).card + r' + 1 from rfl]
    · exact Cover.sum_two (hc i) (hc j) (hLL i j hij) (hcong i) (hcong j) (Or.inr rfl) (h2 i) (h2 j)
        hu hu' hv hv' hs

end BridgePlan.HalfB.Qone
