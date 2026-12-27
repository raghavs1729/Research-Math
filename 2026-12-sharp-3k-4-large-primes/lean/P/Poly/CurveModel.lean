import P.Poly.CoverCount

/-!
# B4.13: the curve facts (one named hypothesis) and the counting lemmas

mathlib has no smooth projective curves over `ℂ` with points, divisors and principal divisors in usable form.
`CurveFunctionField F Pt` is the ONE named hypothesis of B4.13: `F` is the function field of a smooth connected
projective curve `C` over `ℂ`, `Pt` its set of points, and `divisor f = Σ_P ord_P(f) P`. Its fields are the
standard facts spectralcover.md l.1–141 uses (all hold for every such curve):

* `divisor_mul`, `divisor_algebraMap`: `div (fg) = div f + div g`, nonzero constants have divisor `0`;
* `deg_divisor`: a principal divisor has degree `0`;
* `eq_algebraMap_of_divisor_eq_zero`: a function without zeros or poles is constant;
* `adjoin_eq_top_of_divisor`: a function with one simple zero and one simple pole has degree one, so it
  identifies `C` with `P¹` (`F = ℂ(w)`), l.139–140.

The counting lemmas below (`card_fract_eq_zero_le`, `card_exceptional_le`, `card_fiber_le`, `card_residue_le`,
`card_good_le`) are the `O(1)` bounds of l.121–137.
-/

open Finset

namespace CirclePlan.Poly

/-- **Named hypothesis (curve theory)**: `F` is the function field of a smooth connected projective curve
over `ℂ` with point set `Pt`; `divisor f P = ord_P f` for `f ≠ 0`. -/
structure CurveFunctionField (F : Type*) [Field F] [Algebra ℂ F] (Pt : Type*) where
  divisor : F → Pt →₀ ℤ
  divisor_mul : ∀ f g : F, f ≠ 0 → g ≠ 0 → divisor (f * g) = divisor f + divisor g
  divisor_algebraMap : ∀ c : ℂ, c ≠ 0 → divisor (algebraMap ℂ F c) = 0
  deg_divisor : ∀ f : F, f ≠ 0 → (divisor f).sum (fun _ n => n) = 0
  eq_algebraMap_of_divisor_eq_zero : ∀ f : F, f ≠ 0 → divisor f = 0 → ∃ c : ℂ, f = algebraMap ℂ F c
  adjoin_eq_top_of_divisor : ∀ (w : F) (P₀ P₁ : Pt), P₀ ≠ P₁ →
    divisor w = Finsupp.single P₀ 1 - Finsupp.single P₁ 1 → IntermediateField.adjoin ℂ {w} = ⊤

namespace CurveFunctionField

variable {F Pt : Type*} [Field F] [Algebra ℂ F] (C : CurveFunctionField F Pt)

theorem divisor_one : C.divisor 1 = 0 := by
  simpa using C.divisor_algebraMap 1 one_ne_zero

theorem divisor_inv {f : F} (hf : f ≠ 0) : C.divisor f⁻¹ = -C.divisor f := by
  have h := C.divisor_mul f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, divisor_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem divisor_div {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    C.divisor (f / g) = C.divisor f - C.divisor g := by
  rw [div_eq_mul_inv, C.divisor_mul _ _ hf (inv_ne_zero hg), C.divisor_inv hg, sub_eq_add_neg]

theorem divisor_pow {f : F} (hf : f ≠ 0) (n : ℕ) : C.divisor (f ^ n) = n • C.divisor f := by
  induction n with
  | zero => simp [divisor_one]
  | succ n ih => rw [pow_succ, C.divisor_mul _ _ (pow_ne_zero _ hf) hf, ih, succ_nsmul]

theorem divisor_zpow {f : F} (hf : f ≠ 0) (n : ℤ) : C.divisor (f ^ n) = n • C.divisor f := by
  cases n with
  | ofNat n => simp [C.divisor_pow hf]
  | negSucc n =>
    rw [zpow_negSucc, C.divisor_inv (pow_ne_zero _ hf), C.divisor_pow hf, negSucc_zsmul]

theorem divisor_algebraMap_mul {c : ℂ} (hc : c ≠ 0) {f : F} (hf : f ≠ 0) :
    C.divisor (algebraMap ℂ F c * f) = C.divisor f := by
  rw [C.divisor_mul _ _ ((map_ne_zero _).mpr hc) hf, C.divisor_algebraMap c hc, zero_add]

theorem divisor_prod {ι : Type*} (s : Finset ι) (g : ι → F) (hg : ∀ i ∈ s, g i ≠ 0) :
    C.divisor (∏ i ∈ s, g i) = ∑ i ∈ s, C.divisor (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [divisor_one]
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, C.divisor_mul _ _ (hg i (mem_insert_self i s))
      (prod_ne_zero_iff.mpr fun j hj => hg j (mem_insert_of_mem hj)),
      ih fun j hj => hg j (mem_insert_of_mem hj)]

/-- the degree of a principal divisor, summed over any finite set containing its support -/
theorem sum_divisor_eq_zero {f : F} (hf : f ≠ 0) {S : Finset Pt} (hS : (C.divisor f).support ⊆ S) :
    ∑ P ∈ S, C.divisor f P = 0 := by
  rw [← C.deg_divisor f hf, Finsupp.sum_of_support_subset _ hS _ (fun _ _ => rfl)]

end CurveFunctionField

theorem dvd_of_fract_eq_zero {Q k : ℕ} (hQ : 0 < Q) {n : ℤ} (h : Int.fract ((k : ℝ) / Q * n) = 0) :
    (Q : ℤ) ∣ k * n := by
  obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp h
  refine ⟨m, ?_⟩
  have hQ' : (Q : ℝ) ≠ 0 := by positivity
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hQ'] at hm
  have : ((k : ℤ) : ℝ) * (n : ℝ) = ((Q : ℤ) : ℝ) * (m : ℝ) := by push_cast; rw [hm]; ring
  exact_mod_cast this

/-- at most `|n|` of the `k < Q` make `(k/Q) n` integral -/
theorem card_fract_eq_zero_le {Q : ℕ} (hQ : 0 < Q) {n : ℤ} (hn : n ≠ 0) :
    ((range Q).filter fun k : ℕ => Int.fract ((k : ℝ) / Q * n) = 0).card ≤ n.natAbs := by
  have hN : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have hdvd : ∀ k ∈ (range Q).filter (fun k : ℕ => Int.fract ((k : ℝ) / Q * n) = 0),
      Q ∣ k * n.natAbs := by
    intro k hk
    have := dvd_of_fract_eq_zero hQ (mem_filter.mp hk).2
    have h2 := Int.natAbs_dvd_natAbs.mpr this
    rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h2
  calc _ ≤ (range n.natAbs).card := by
        refine card_le_card_of_injOn (fun k => k * n.natAbs / Q) (fun k hk => ?_) (fun k hk k' hk' hkk => ?_)
        · have hk' := mem_range.mp (mem_filter.mp hk).1
          simp only [coe_range, Set.mem_Iio]
          rw [Nat.div_lt_iff_lt_mul hQ]
          calc k * n.natAbs < Q * n.natAbs := Nat.mul_lt_mul_of_pos_right hk' hN
            _ = n.natAbs * Q := mul_comm _ _
        · have e1 := Nat.div_mul_cancel (hdvd k hk)
          have e2 := Nat.div_mul_cancel (hdvd k' hk')
          have hkk' : k * n.natAbs / Q = k' * n.natAbs / Q := hkk
          have : k * n.natAbs = k' * n.natAbs := by rw [← e1, ← e2, hkk']
          exact Nat.eq_of_mul_eq_mul_right hN this
    _ = n.natAbs := card_range _

/-- the exceptional `k` (some `(k/Q) n_P` integral) are at most `Σ_P |n_P|` -/
theorem card_exceptional_le {ι : Type*} [Fintype ι] (n : ι → ℤ) (hn : ∀ P, n P ≠ 0) {Q : ℕ}
    (hQ : 0 < Q) :
    ((range Q).filter fun k : ℕ => ∃ P, Int.fract ((k : ℝ) / Q * n P) = 0).card ≤ ∑ P, (n P).natAbs := by
  classical
  calc _ ≤ (univ.biUnion fun P => (range Q).filter fun k : ℕ => Int.fract ((k : ℝ) / Q * n P) = 0).card := by
        apply card_le_card
        intro k hk
        obtain ⟨hkQ, P, hP⟩ := mem_filter.mp hk
        exact mem_biUnion.mpr ⟨P, mem_univ _, mem_filter.mpr ⟨hkQ, hP⟩⟩
    _ ≤ ∑ P, ((range Q).filter fun k : ℕ => Int.fract ((k : ℝ) / Q * n P) = 0).card := card_biUnion_le
    _ ≤ ∑ P, (n P).natAbs := sum_le_sum fun P _ => card_fract_eq_zero_le hQ (hn P)

/-- the `k < Q` with `⌊ek/Q⌋ = j` are at most `Q/e + 1` -/
theorem card_fiber_le (e Q j : ℕ) (hQ : 0 < Q) (s : Finset ℕ) (hs : ∀ k ∈ s, e * k / Q = j) :
    e * s.card ≤ Q + e := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  set a := s.min' hne
  set c := s.max' hne
  have hsub : s ⊆ Icc a c := fun k hk => mem_Icc.mpr ⟨s.min'_le k hk, s.le_max' k hk⟩
  have hcard : s.card ≤ c + 1 - a := by
    have := card_le_card hsub; rwa [Nat.card_Icc] at this
  have hac : a ≤ c := s.min'_le _ (s.max'_mem hne)
  have h1 : e * c < (j + 1) * Q := by
    rw [← Nat.div_lt_iff_lt_mul hQ, hs c (s.max'_mem hne)]; omega
  have h2 : j * Q ≤ e * a := by
    rw [← hs a (s.min'_mem hne)]; exact Nat.div_mul_le_self _ _
  have h3 : s.card + a ≤ c + 1 := by omega
  have h4 : e * s.card + e * a ≤ e * c + e := by
    rw [← mul_add, ← mul_add_one]; exact Nat.mul_le_mul_left _ h3
  nlinarith

/-- in a range of length `e`, with `m ∣ e`, one residue class mod `m` has `e/m` elements -/
theorem card_residue_le (e m j₀ : ℕ) (hm : 0 < m) (hme : m ∣ e) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j < e ∧ j % m = j₀ % m) : J.card ≤ e / m := by
  calc J.card ≤ (range (e / m)).card := by
        refine card_le_card_of_injOn (fun j => j / m) (fun j hj => ?_) (fun j hj j' hj' hjj => ?_)
        · simp only [coe_range, Set.mem_Iio]
          rw [Nat.div_lt_iff_lt_mul hm, Nat.div_mul_cancel hme]; exact (hJ j hj).1
        · have hjj' : j / m = j' / m := hjj
          rw [← Nat.div_add_mod j m, ← Nat.div_add_mod j' m, hjj', (hJ j hj).2, (hJ j' hj').2]
    _ = e / m := card_range _

/-- the final count of "The two endpoint fibers": if the nonintegral `ek/Q` of a set `G ⊆ [0, Q)` all have
`⌊ek/Q⌋` in one class mod `m ≥ 2`, `m ∣ e`, then `2|G| ≤ Q + 3e` -/
theorem card_good_le (e m Q j₀ : ℕ) (hQ : 0 < Q) (he : 0 < e) (hm : 2 ≤ m) (hme : m ∣ e)
    (G : Finset ℕ) (hG : G ⊆ range Q) (hres : ∀ k ∈ G, ¬ Q ∣ e * k → (e * k / Q) % m = j₀ % m) :
    2 * G.card ≤ Q + 3 * e := by
  classical
  set G1 := G.filter fun k => Q ∣ e * k
  set G2 := G.filter fun k => ¬ Q ∣ e * k
  have hsplit : G.card = G1.card + G2.card := (card_filter_add_card_filter_not _).symm
  have hlt : ∀ k ∈ G, e * k / Q < e := by
    intro k hk
    rw [Nat.div_lt_iff_lt_mul hQ]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp (hG hk)) he
  have hG1 : G1.card ≤ e := by
    calc G1.card ≤ (range e).card := by
          refine card_le_card_of_injOn (fun k => e * k / Q) (fun k hk => ?_) (fun k hk k' hk' hkk => ?_)
          · simp only [coe_range, Set.mem_Iio]; exact hlt k (mem_filter.mp hk).1
          · have e1 := Nat.div_mul_cancel (mem_filter.mp hk).2
            have e2 := Nat.div_mul_cancel (mem_filter.mp hk').2
            have hkk' : e * k / Q = e * k' / Q := hkk
            have : e * k = e * k' := by rw [← e1, ← e2, hkk']
            exact Nat.eq_of_mul_eq_mul_left he this
      _ = e := card_range _
  set t := G2.image fun k => e * k / Q
  have ht : t.card ≤ e / m := card_residue_le e m j₀ (by omega) hme t fun j hj => by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    exact ⟨hlt k (mem_filter.mp hk).1, hres k (mem_filter.mp hk).1 (mem_filter.mp hk).2⟩
  have hfib : G2.card = ∑ j ∈ t, (G2.filter fun k => e * k / Q = j).card :=
    card_eq_sum_card_fiberwise fun k hk => mem_image_of_mem _ hk
  have hG2 : e * G2.card ≤ e / m * (Q + e) := by
    rw [hfib, mul_sum]
    calc ∑ j ∈ t, e * (G2.filter fun k => e * k / Q = j).card ≤ ∑ _j ∈ t, (Q + e) :=
          sum_le_sum fun j _ => card_fiber_le e Q j hQ _ fun k hk => (mem_filter.mp hk).2
      _ = t.card * (Q + e) := by rw [sum_const, smul_eq_mul]
      _ ≤ e / m * (Q + e) := Nat.mul_le_mul_right _ ht
  have hG2' : m * G2.card ≤ Q + e := by
    have h1 : m * (e * G2.card) ≤ m * (e / m * (Q + e)) := Nat.mul_le_mul_left _ hG2
    rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' hme, mul_comm m e, mul_assoc] at h1
    exact Nat.le_of_mul_le_mul_left h1 he
  have : 2 * G2.card ≤ Q + e := le_trans (Nat.mul_le_mul_right _ hm) hG2'
  omega

end CirclePlan.Poly
