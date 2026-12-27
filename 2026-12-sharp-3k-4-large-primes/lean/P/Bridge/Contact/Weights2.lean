import P.Bridge.Contact.Base
import P.Duality.Farkas
import P.Bridge.QuarterStatements

-- ===== formerly `Contact/LP.lean` =====
/-!
# Contact weights from optimality (6.3; paper w5-contact.tex, Prop. weights)

Pure linear algebra. Endpoints are `Σ i : Fin 3, Fin (m i)`; a finite type `T` of contacts with
`p t i` the endpoint of side `i` used by `t`. If no `x` with nonpositive contact sums has all gain
coordinates positive (`Opt`), then there are weights `λ ≥ 0` on the contacts and `θ ≥ 0` with
`Σ θ ≤ 1`, `θ i = 0` on unconstrained sides, and every endpoint of side `i` carrying total weight
`1 + θ i` (`exists_weights`). One application of `Duality.farkas_ineq`.
-/

open Finset

namespace BridgePlan.Contact

variable {m : Fin 3 → ℕ} {T : Type*} [Fintype T] (p : T → (i : Fin 3) → Fin (m i))
  (C : Fin 3 → Prop)

/-- total of `x` over the endpoints of side `i` -/
def side (x : (Σ i, Fin (m i)) → ℝ) (i : Fin 3) : ℝ := ∑ j : Fin (m i), x ⟨i, j⟩

/-- the optimality condition delivered by local optimality and the motion lemma -/
def Opt : Prop :=
  ∀ x : (Σ i, Fin (m i)) → ℝ, (∀ t : T, ∑ i, x ⟨i, p t i⟩ ≤ 0) →
    ¬ (0 < ∑ i, side x i ∧ ∀ i, C i → 0 < ∑ i', side x i' + side x i)

lemma sum_sigma_eq (x : (Σ i, Fin (m i)) → ℝ) : ∑ y, x y = ∑ i, side x i := by
  rw [Fintype.sum_sigma]; rfl

open Classical in
/-- **Contact weights.** -/
theorem exists_weights (h : Opt p C) :
    ∃ (lam : T → ℝ) (θ : Fin 3 → ℝ), (∀ t, 0 ≤ lam t) ∧ (∀ i, 0 ≤ θ i) ∧ θ 0 + θ 1 + θ 2 ≤ 1 ∧
      (∀ i, ¬ C i → θ i = 0) ∧
      ∀ i (j : Fin (m i)), ∑ t ∈ univ.filter (fun t => p t i = j), lam t = 1 + θ i := by
  -- the constraint system
  let E := Σ i, Fin (m i)
  let ind : Fin 3 → E → ℝ := fun i y => if y.1 = i then 1 else 0
  let a : T ⊕ Option (Fin 3) → E → ℝ
    | Sum.inl t => fun y => if p t y.1 = y.2 then 1 else 0
    | Sum.inr none => fun _ => -1
    | Sum.inr (some i) => if C i then fun y => -(1 + ind i y) else 0
  let b : T ⊕ Option (Fin 3) → ℝ
    | Sum.inl _ => 0
    | Sum.inr none => -1
    | Sum.inr (some i) => if C i then -1 else 0
  have hdot_t : ∀ (t : T) (x : E → ℝ), a (Sum.inl t) ⬝ᵥ x = ∑ i, x ⟨i, p t i⟩ := by
    intro t x
    simp only [a, dotProduct, ite_mul, one_mul, zero_mul]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.sum_ite_eq]
  have hdot_n : ∀ x : E → ℝ, a (Sum.inr none) ⬝ᵥ x = -∑ i, side x i := by
    intro x
    simp only [a, dotProduct, neg_one_mul, Finset.sum_neg_distrib]
    rw [sum_sigma_eq]
  have hdot_s : ∀ i (x : E → ℝ), C i →
      a (Sum.inr (some i)) ⬝ᵥ x = -(∑ i', side x i' + side x i) := by
    intro i x hC
    simp only [a, if_pos hC, dotProduct, neg_mul, add_mul, one_mul, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, neg_inj]
    rw [sum_sigma_eq, Fintype.sum_sigma, add_right_inj,
      Fintype.sum_eq_single i (fun i' hi' => Finset.sum_eq_zero fun y _ => by simp [ind, hi'])]
    simp [side, ind]
  -- infeasibility
  have hinf : ¬ ∃ x : E → ℝ, ∀ t, a t ⬝ᵥ x ≤ b t := by
    rintro ⟨x, hx⟩
    apply h x (fun t => by have := hx (Sum.inl t); rwa [hdot_t] at this)
    constructor
    · have := hx (Sum.inr none); rw [hdot_n] at this; change _ ≤ -1 at this; linarith
    · intro i hC
      have := hx (Sum.inr (some i)); rw [hdot_s i x hC] at this
      change _ ≤ (if C i then -1 else 0) at this
      rw [if_pos hC] at this; linarith
  obtain ⟨lam, hlam, hsum, hneg⟩ := (Duality.farkas_ineq a b).1 hinf
  -- the normalizing mass
  set Mm := lam (Sum.inr none) + ∑ i, if C i then lam (Sum.inr (some i)) else 0 with hMm
  have hbsum : ∑ t, lam t * b t = -Mm := by
    rw [Fintype.sum_sum_type, Fintype.sum_option]
    simp only [b, mul_zero, Finset.sum_const_zero, zero_add, mul_neg, mul_one, mul_ite,
      hMm, neg_add_rev]
    rw [← Finset.sum_neg_distrib]
    simp only [neg_ite, neg_zero]
    ring
  have hMpos : 0 < Mm := by linarith
  refine ⟨fun t => lam (Sum.inl t) / Mm,
    fun i => if C i then lam (Sum.inr (some i)) / Mm else 0,
    fun t => div_nonneg (hlam _) hMpos.le, fun i => ?_, ?_, fun i hC => by simp [hC], ?_⟩
  · dsimp only
    split_ifs
    · exact div_nonneg (hlam _) hMpos.le
    · exact le_rfl
  · have e1 : ∀ i, (if C i then lam (Sum.inr (some i)) / Mm else 0) =
        (if C i then lam (Sum.inr (some i)) else 0) / Mm := fun i => by split_ifs <;> simp
    have : (∑ i : Fin 3, if C i then lam (Sum.inr (some i)) / Mm else 0) ≤ 1 := by
      simp only [e1]
      rw [← Finset.sum_div, div_le_one hMpos, hMm]
      linarith [hlam (Sum.inr none)]
    simpa [Fin.sum_univ_three] using this
  · intro i j
    have key : ∑ t ∈ univ.filter (fun t => p t i = j), lam (Sum.inl t) =
        Mm + (if C i then lam (Sum.inr (some i)) else 0) := by
      have hc := congrFun hsum ⟨i, j⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
      rw [Fintype.sum_sum_type, Fintype.sum_option, Fin.sum_univ_three] at hc
      rw [Finset.sum_filter, hMm, Fin.sum_univ_three]
      simp only [a, ind, ite_apply, Pi.zero_apply, mul_ite, mul_one, mul_zero] at hc
      fin_cases i <;> simp at hc ⊢ <;> split_ifs at hc ⊢ <;> linarith
    dsimp only
    rw [← Finset.sum_div, key, add_div, div_self hMpos.ne']
    split_ifs <;> simp

end BridgePlan.Contact

-- ===== formerly `Contact/Weights.lean` =====
/-!
# Contact weights of a circle model (6.2–6.3)

`opt_of_circleModel`: local optimality of a circle model together with the motion lemma gives the
optimality condition `Opt` for the right contacts of the sorted cores. `exists_contact_weights` is the
resulting contact measure (each right endpoint of core `i` carries weight `1 + θ i`), and
`contact_weights'` supplies the contact weights.
-/

open Set MeasureTheory Filter Topology Finset
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {F : FailSeq}

/-- right contacts of sorted data -/
def RContact {N : ℝ} (m : Fin 3 → ℕ) (e : Fin 3 → ℕ → ℝ) : Type :=
  {k : (i : Fin 3) → Fin (m i) // ((∑ i, e i (k i) : ℝ) : AddCircle N) = 0}

noncomputable instance {N : ℝ} (m : Fin 3 → ℕ) (e : Fin 3 → ℕ → ℝ) :
    Fintype (RContact (N := N) m e) := by
  classical
  unfold RContact; infer_instance

/-- **Optimality from local optimality and the motion lemma.** For sorted data `s, e` of the cores,
no endpoint velocity with nonpositive contact sums has all gain coordinates positive. -/
theorem opt_of_circleModel (M : CircleModel F) (s e : Fin 3 → ℕ → ℝ)
    (hs : ∀ i, Sorted M.N (M.cnt i) (s i) (e i))
    (hA : ∀ i, M.A i = sunion M.N (M.cnt i) (s i) (e i)) :
    Opt (T := RContact (N := M.N) M.cnt e) (fun t => t.1) (Constrained M.α) := by
  have : Fact (0 < M.N) := ⟨M.Npos⟩
  intro x hx ⟨hpos, hcon⟩
  let v : Fin 3 → ℕ → ℝ := fun i k => if hk : k < M.cnt i then x ⟨i, ⟨k, hk⟩⟩ else 0
  have hvx : ∀ i (k : Fin (M.cnt i)), v i k = x ⟨i, k⟩ := fun i k => by simp [v, k.2]
  have havoid : (0 : AddCircle M.N) ∉ sounion M.N (M.cnt 0) (s 0) (e 0) +
      sounion M.N (M.cnt 1) (s 1) (e 1) + sounion M.N (M.cnt 2) (s 2) (e 2) := by
    have h := M.avoid
    rwa [hA 0, hA 1, hA 2, (hs 0).interior_sunion, (hs 1).interior_sunion,
      (hs 2).interior_sunion] at h
  have hv : ∀ k : (i : Fin 3) → Fin (M.cnt i), ((∑ i, e i (k i) : ℝ) : AddCircle M.N) = 0 →
      ∑ i, v i (k i) ≤ 0 := by
    intro k hk
    have := hx ⟨k, hk⟩
    simpa only [hvx] using this
  obtain ⟨ρ, hρ, hopt⟩ := M.locallyOptimal
  set B : ℝ := ∑ i : Fin 3, ∑ k : Fin (M.cnt i), |v i k| + 1
  have hB : 0 < B := by positivity
  obtain ⟨τ, ⟨hsort, hav'⟩, hτ, hτB⟩ :=
    ((motion hs havoid v hv).and (ev_pos.and (ev_mul_lt (B := B) hρ))).exists
  set e' : Fin 3 → ℕ → ℝ := fun i k => e i k + τ * v i k
  apply hopt (fun i => sounion M.N (M.cnt i) (s i) (e' i)) (fun i => isOpen_sounion) hav'
  · intro i
    rw [hA i]
    refine (volume_symmDiff_le _ _ _).trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff hρ]
    have h1 : ∑ k : Fin (M.cnt i), |e' i k - e i k| = τ * ∑ k : Fin (M.cnt i), |v i k| := by
      simp only [e', add_sub_cancel_left, abs_mul, abs_of_pos hτ, Finset.mul_sum]
    rw [h1]
    have h2 : ∑ k : Fin (M.cnt i), |v i k| ≤ B := by
      have := Finset.single_le_sum (f := fun i : Fin 3 => ∑ k : Fin (M.cnt i), |v i k|)
        (fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ i)
      simp only [B]; linarith
    nlinarith
  · -- the gains are `τ` times the sides of `x`
    have hg : ∀ i, (@volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩)
        (sounion M.N (M.cnt i) (s i) (e' i))).toReal -
        (@volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩) (M.A i)).toReal = τ * side x i := by
      intro i
      rw [(hsort i).volume_sounion, hA i, (hs i).volume_sunion,
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => by linarith [(hsort i).lt_se k k.2]),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => by linarith [(hs i).lt_se k k.2]),
        ← Finset.sum_sub_distrib]
      simp only [side, Finset.mul_sum, ← hvx]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp only [hg]
    refine ⟨?_, fun i hi => ?_⟩
    · have := mul_pos hτ hpos
      simpa [Fin.sum_univ_three, mul_add] using this
    · have := mul_pos hτ (hcon i hi)
      simpa [Fin.sum_univ_three, mul_add] using this

/-- **Contact weights** in their full form: sorted cores and a nonnegative measure on the right
contacts under which every right endpoint of core `i` has mass `1 + θ i`. -/
theorem exists_contact_weights (M : CircleModel F) :
    ∃ (s e : Fin 3 → ℕ → ℝ), (∀ i, Sorted M.N (M.cnt i) (s i) (e i)) ∧
      (∀ i, M.A i = sunion M.N (M.cnt i) (s i) (e i)) ∧
      ∃ (lam : RContact (N := M.N) M.cnt e → ℝ) (θ : Fin 3 → ℝ), (∀ t, 0 ≤ lam t) ∧
        (∀ i, 0 ≤ θ i) ∧ θ 0 + θ 1 + θ 2 ≤ 1 ∧ (∀ i, ¬ Constrained M.α i → θ i = 0) ∧
        ∀ i (j : Fin (M.cnt i)),
          ∑ t ∈ univ.filter (fun t : RContact (N := M.N) M.cnt e => t.1 i = j), lam t = 1 + θ i := by
  choose s e hs hA using core_sorted M
  exact ⟨s, e, hs, hA, exists_weights _ _ (opt_of_circleModel M s e hs hA)⟩

/-- the total contact mass is `cnt i (1 + θ i)` for every side -/
lemma total_mass {m : Fin 3 → ℕ} {T : Type*} [Fintype T] (p : T → (i : Fin 3) → Fin (m i))
    (lam : T → ℝ) (θ : Fin 3 → ℝ)
    (h : ∀ i (j : Fin (m i)), ∑ t ∈ univ.filter (fun t => p t i = j), lam t = 1 + θ i) (i : Fin 3) :
    ∑ t, lam t = m i * (1 + θ i) := by
  classical
  rw [← Finset.sum_fiberwise univ (fun t => p t i) lam]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem contact_weights' (M : CircleModel F) :
    ∃ θ : Fin 3 → ℝ, (∀ i, 0 ≤ θ i) ∧ θ 0 + θ 1 + θ 2 ≤ 1 ∧ (M.α < 1 / 4 → θ 2 = 0) ∧
      (M.cnt 0 : ℝ) * (1 + θ 0) = (M.cnt 1 : ℝ) * (1 + θ 1) ∧
      (M.cnt 1 : ℝ) * (1 + θ 1) = (sumCount M : ℝ) * (1 + θ 2) := by
  obtain ⟨s, e, -, -, lam, θ, -, hθ, hsum, hC, hmarg⟩ := exists_contact_weights M
  have hm := total_mass _ lam θ hmarg
  refine ⟨θ, hθ, hsum, fun hα => hC 2 ?_, by rw [← hm 0, ← hm 1], ?_⟩
  · rintro (h | h)
    · exact h rfl
    · rw [h] at hα; norm_num at hα
  · rw [sumCount_eq, ← hm 1, ← hm 2]

end BridgePlan.Contact

-- ===== formerly `Contact/Transport.lean` =====
/-!
# From arcs on `ℝ/Nℤ` to windows of characters of the limit group

A multiplier `d > 0` putting `dil d (A i)` in an arc of length `ℓ` of `ℝ/Nℤ` gives the character
`d • χ` of `G` putting the core `i` in a window of length `ℓ / N` (`window_of_inArc`). Used for 6.5
(`above_four_of_ratio`) and for the transport `noSemicircles_of_windows` of B8.
-/

open Set MeasureTheory Filter Topology
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {F : FailSeq}

/-- `d • χ` is a nontrivial character of `G` for `d > 0`. -/
noncomputable def mulChar (M : CircleModel F) (d : ℕ) (hd : 0 < d) : Character M.L.G where
  χ := d • M.χ
  nontrivial := by
    obtain ⟨g, hg, hgχ⟩ := M.bij.surjOn (mem_univ (((1 / (2 * d) : ℝ)) : UnitAddCircle))
    refine ⟨g, hg, ?_⟩
    rw [IsSMulApply.smul_apply, hgχ, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    rw [Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have : (n : ℝ) = 1 / 2 := by
      rw [zsmul_eq_mul, mul_one] at hn
      rw [hn]; field_simp
    have h2 : (2 * n : ℝ) = 1 := by rw [this]; ring
    have : 2 * n = 1 := by exact_mod_cast h2
    omega

/-- transport of an arc of `ℝ/Nℤ` back to a window of `𝕋` -/
theorem window_of_inArc (M : CircleModel F) (d : ℕ) (hd : 0 < d) (S : Set Amb) (ℓ : ℝ)
    (h : InArc M.N (dil d (scaleTo M.N M.Npos.ne' '' (M.χ '' S))) ℓ) :
    InWindow ((mulChar M d hd).χ '' S) (ℓ / M.N) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c / M.N, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hmem : scaleTo M.N M.Npos.ne' ((mulChar M d hd).χ x) ∈ arc M.N c ℓ := by
    apply hc
    refine ⟨scaleTo M.N M.Npos.ne' (M.χ x), ⟨M.χ x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
    simp only [mulChar, IsSMulApply.smul_apply, map_nsmul]
  obtain ⟨z, hz, hzeq⟩ := hmem
  refine ⟨z / M.N, ⟨?_, ?_⟩, ?_⟩
  · exact div_le_div_of_nonneg_right hz.1 M.Npos.le
  · rw [← add_div]; exact div_le_div_of_nonneg_right hz.2 M.Npos.le
  · have : (mulChar M d hd).χ x = (scaleTo M.N M.Npos.ne').symm (z : AddCircle M.N) := by
      rw [hzeq, AddEquiv.symm_apply_apply]
    rw [this]
    simp [scaleTo, div_eq_mul_inv]

/-- **6.5 from 6.4.** With the circle theorem and the strict ratio, a circle model above four
puts both smaller cores in windows of length `2α` for some character. -/
theorem above_four_of_ratio (hC : CircleTheorem) (M : CircleModel F) (hα : M.α < 1 / 4)
    (hW : ∀ χ : Character M.L.G,
      ¬ (InWindow (χ.χ '' M.Cr.core 0) (2 * M.α) ∧ InWindow (χ.χ '' M.Cr.core 1) (2 * M.α)))
    (hratio : (sumCount M : ℝ) / M.cnt 0 + (sumCount M : ℝ) / M.cnt 1 < 3) : False := by
  obtain ⟨h4, h0, h1, hsum⟩ := circleTheorem_hyps' M hα
  have := hC M.N h4 (M.A 0) (M.A 1) (M.cnt 0) (M.cnt 1) (sumCount M) h0 h1 M.vol.1 M.vol.2.1
    hsum rfl hratio
  obtain ⟨d, hd, hA, hB⟩ := this
  have hlen : 2 / M.N = 2 * M.α := by
    have := M.hNα; field_simp [M.Npos.ne']; linarith
  apply hW (mulChar M d hd)
  refine ⟨?_, ?_⟩
  · rw [← hlen]; apply window_of_inArc; rwa [← M.hA 0]
  · rw [← hlen]; apply window_of_inArc; rwa [← M.hA 1]

end BridgePlan.Contact

-- ===== formerly `Contact/QTransport.lean` =====
/-!
# `noSemicircles_of_windows` (B8, transport of §4 to the circle at four)

`noSemicircles_of_windows'` transfers the window exclusion to the circle.
-/

open Set MeasureTheory Filter Topology
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {F : FailSeq}

theorem noSemicircles_of_windows' (M : CircleModel F) (hα : M.α = 1 / 4)
    (h : ∀ χ : Character M.L.G, ¬ ∀ i : Fin 3, InWindow (χ.χ '' M.Cr.core i) (1 / 2)) :
    NoSemicircles M := by
  intro d hd hall
  apply h (mulChar M d hd)
  intro i
  have hlen : M.N / 2 / M.N = 1 / 2 := by field_simp [M.Npos.ne']
  rw [← hlen]
  apply window_of_inArc
  rw [← M.hA i]
  exact hall i

end BridgePlan.Contact

-- ===== formerly `Contact/QAssembly.lean` =====
/-!
# 9.5: the assembly at four

`at_four_of`: a circle model at four is impossible given `QuarterTheoremSmall`, the rational
approximation (9.1, in this form), at least three arcs on every core (7.0–7.3) and the
exclusion of three translates (§8). `at_four` then follows from the B8 statements
(`at_four'`, glue).

Ingredients: volumes of disjoint arc unions; a list of `m` arcs whose union has `m` components is
pairwise disjoint; `QuarterTheoremSmall` without the ordering of the counts (by permuting the three
lists).
-/

open Set MeasureTheory Filter Topology
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ}

/-- a union of pairwise disjoint arcs of lengths in `[0, N)` has volume the sum of the lengths -/
lemma volume_iUnion_arc [Fact (0 < N)] {m : ℕ} (c ℓ : Fin m → ℝ) (h0 : ∀ i, 0 ≤ ℓ i)
    (hN : ∀ i, ℓ i < N) (hdis : Pairwise fun i j => Disjoint (arc N (c i) (ℓ i)) (arc N (c j) (ℓ j))) :
    volume (⋃ i, arc N (c i) (ℓ i)) = ENNReal.ofReal (∑ i, ℓ i) := by
  rw [measure_iUnion hdis (fun i => (isClosed_arc _ _).measurableSet), tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => h0 i)]
  exact Finset.sum_congr rfl fun i _ => CirclePlan.volume_arc _ _ (h0 i) (hN i)

/-- if the union of `m` arcs is also a union of `m` pairwise disjoint arcs, the given arcs are
pairwise disjoint -/
lemma disjoint_of_isArcUnion {m : ℕ} (c ℓ : Fin m → ℝ) (h0 : ∀ i, 0 ≤ ℓ i) {b : Bool}
    (h : IsArcUnion N (⋃ i, arc N (c i) (ℓ i)) m b) :
    Pairwise fun i j => Disjoint (arc N (c i) (ℓ i)) (arc N (c j) (ℓ j)) := by
  intro i j hij
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hpre : ∀ (c ℓ : ℝ), IsPreconnected (arc N c ℓ) := fun c ℓ =>
    isPreconnected_Icc.image _ (AddCircle.continuous_mk' N).continuousOn
  obtain ⟨c', ℓ', hℓ', hdis', heq⟩ := h
  have h1 := card_cc_lt (fun i => arc N (c i) (ℓ i)) (fun i => hpre _ _)
    (fun i => ⟨_, mem_arc_self _ _ (h0 i)⟩) hij (Set.nonempty_iff_ne_empty.2 hne)
  rw [heq, card_cc_of_disjoint (fun i => arc N (c' i) (ℓ' i)) (fun i => hpre _ _)
    (fun i => ⟨_, mem_arc_self _ _ (hℓ' i).1⟩) (fun i => isClosed_arc _ _) hdis'] at h1
  exact lt_irrefl _ h1

/-- three translates -/
def Tr3 (A B C : Set (AddCircle N)) : Prop :=
  (∃ t : AddCircle N, B = t +ᵥ A) ∧ ∃ t : AddCircle N, C = t +ᵥ A

lemma tr3_swap12 {A B C : Set (AddCircle N)} (h : Tr3 B A C) : Tr3 A B C := by
  obtain ⟨⟨t, ht⟩, ⟨u, hu⟩⟩ := h
  refine ⟨⟨-t, ?_⟩, ⟨u - t, ?_⟩⟩
  · rw [ht, vadd_vadd, neg_add_cancel, zero_vadd]
  · rw [hu, ht, vadd_vadd, sub_add_cancel]

lemma tr3_swap23 {A B C : Set (AddCircle N)} (h : Tr3 A C B) : Tr3 A B C :=
  ⟨h.2, h.1⟩

/-! ### `QuarterTheoremSmall` without ordering the counts -/

/-- the union of a list of arcs on `ℝ/4ℤ` -/
def U4 {m : ℕ} (c ℓ : Fin m → ℝ) : Set (AddCircle (4:ℝ)) := ⋃ i, arc (4:ℝ) (c i) (ℓ i)

/-- the hypotheses of `QuarterTheoremSmall` except the ordering of the counts -/
structure QHyp {m n l : ℕ} (cA ℓA : Fin m → ℝ) (cB ℓB : Fin n → ℝ) (cC ℓC : Fin l → ℝ) : Prop where
  arcA : IsArcUnion (4:ℝ) (U4 cA ℓA) m true
  arcB : IsArcUnion (4:ℝ) (U4 cB ℓB) n true
  arcC : IsArcUnion (4:ℝ) (U4 cC ℓC) l true
  posA : ∀ i, 0 < ℓA i
  posB : ∀ i, 0 < ℓB i
  posC : ∀ i, 0 < ℓC i
  volA : @volume _ (@AddCircle.measureSpace (4:ℝ) ⟨by norm_num⟩) (U4 cA ℓA) = 1
  volB : @volume _ (@AddCircle.measureSpace (4:ℝ) ⟨by norm_num⟩) (U4 cB ℓB) = 1
  volC : @volume _ (@AddCircle.measureSpace (4:ℝ) ⟨by norm_num⟩) (U4 cC ℓC) = 1
  avoid : (0 : AddCircle (4:ℝ)) ∉ openArcs (4:ℝ) cA ℓA + openArcs (4:ℝ) cB ℓB + openArcs (4:ℝ) cC ℓC
  aperA : ∀ t : AddCircle (4:ℝ), t +ᵥ U4 cA ℓA = U4 cA ℓA → t = 0
  aperB : ∀ t : AddCircle (4:ℝ), t +ᵥ U4 cB ℓB = U4 cB ℓB → t = 0
  aperC : ∀ t : AddCircle (4:ℝ), t +ᵥ U4 cC ℓC = U4 cC ℓC → t = 0
  rat : ∃ s₁ s₂ s₃ : ℝ, s₁ + s₂ + s₃ = 0 ∧
      (∀ i, (∃ q : ℚ, cA i + s₁ = q) ∧ ∃ q : ℚ, ℓA i = q) ∧
      (∀ i, (∃ q : ℚ, cB i + s₂ = q) ∧ ∃ q : ℚ, ℓB i = q) ∧
      (∀ i, (∃ q : ℚ, cC i + s₃ = q) ∧ ∃ q : ℚ, ℓC i = q)
  three : 3 ≤ m ∧ 3 ≤ n ∧ 3 ≤ l
  notr : m = 3 → n = 3 → l = 3 → ¬ Tr3 (U4 cA ℓA) (U4 cB ℓB) (U4 cC ℓC)

/-- the conclusion of `QuarterTheoremSmall` -/
def QConcl (A B C : Set (AddCircle (4:ℝ))) : Prop :=
  ∃ d : ℕ, 0 < d ∧ InArc (4:ℝ) (dil d A) 2 ∧ InArc (4:ℝ) (dil d B) 2 ∧ InArc (4:ℝ) (dil d C) 2

section perm

variable {m n l : ℕ} {cA ℓA : Fin m → ℝ} {cB ℓB : Fin n → ℝ} {cC ℓC : Fin l → ℝ}

lemma QHyp.swap12 (h : QHyp cA ℓA cB ℓB cC ℓC) : QHyp cB ℓB cA ℓA cC ℓC where
  arcA := h.arcB
  arcB := h.arcA
  arcC := h.arcC
  posA := h.posB
  posB := h.posA
  posC := h.posC
  volA := h.volB
  volB := h.volA
  volC := h.volC
  avoid := by have := h.avoid; rwa [add_comm (openArcs _ cA ℓA)] at this
  aperA := h.aperB
  aperB := h.aperA
  aperC := h.aperC
  rat := by
    obtain ⟨s₁, s₂, s₃, hs, h1, h2, h3⟩ := h.rat
    exact ⟨s₂, s₁, s₃, by linarith, h2, h1, h3⟩
  three := ⟨h.three.2.1, h.three.1, h.three.2.2⟩
  notr := fun h1 h2 h3 ht => h.notr h2 h1 h3 (tr3_swap12 ht)

lemma QHyp.swap23 (h : QHyp cA ℓA cB ℓB cC ℓC) : QHyp cA ℓA cC ℓC cB ℓB where
  arcA := h.arcA
  arcB := h.arcC
  arcC := h.arcB
  posA := h.posA
  posB := h.posC
  posC := h.posB
  volA := h.volA
  volB := h.volC
  volC := h.volB
  avoid := by have := h.avoid; rwa [add_assoc, add_comm (openArcs _ cB ℓB), ← add_assoc] at this
  aperA := h.aperA
  aperB := h.aperC
  aperC := h.aperB
  rat := by
    obtain ⟨s₁, s₂, s₃, hs, h1, h2, h3⟩ := h.rat
    exact ⟨s₁, s₃, s₂, by linarith, h1, h3, h2⟩
  three := ⟨h.three.1, h.three.2.2, h.three.2.1⟩
  notr := fun h1 h2 h3 ht => h.notr h1 h3 h2 (tr3_swap23 ht)

lemma qconcl_swap12 {A B C : Set (AddCircle (4:ℝ))} (h : QConcl B A C) : QConcl A B C := by
  obtain ⟨d, hd, h1, h2, h3⟩ := h; exact ⟨d, hd, h2, h1, h3⟩

lemma qconcl_swap23 {A B C : Set (AddCircle (4:ℝ))} (h : QConcl A C B) : QConcl A B C := by
  obtain ⟨d, hd, h1, h2, h3⟩ := h; exact ⟨d, hd, h1, h3, h2⟩

lemma qconcl_of_sorted (hQ : QuarterTheoremSmall) (h : QHyp cA ℓA cB ℓB cC ℓC) (hmn : m ≤ n)
    (hnl : n ≤ l) : QConcl (U4 cA ℓA) (U4 cB ℓB) (U4 cC ℓC) :=
  hQ m n l cA ℓA cB ℓB cC ℓC h.arcA h.arcB h.arcC h.posA h.posB h.posC h.volA h.volB h.volC
    h.avoid hmn hnl h.aperA h.aperB h.aperC h.rat h.three.1
    (fun h1 h3 => h.notr h1 (by omega) h3)

end perm

/-- `QuarterTheoremSmall` for lists in any order of counts -/
theorem qconcl_of_qhyp (hQ : QuarterTheoremSmall) {m n l : ℕ} {cA ℓA : Fin m → ℝ}
    {cB ℓB : Fin n → ℝ} {cC ℓC : Fin l → ℝ} (h : QHyp cA ℓA cB ℓB cC ℓC) :
    QConcl (U4 cA ℓA) (U4 cB ℓB) (U4 cC ℓC) := by
  rcases le_total m n with h1 | h1 <;> rcases le_total n l with h2 | h2
  · exact qconcl_of_sorted hQ h h1 h2
  · rcases le_total m l with h3 | h3
    · exact qconcl_swap23 (qconcl_of_sorted hQ h.swap23 h3 h2)
    · exact qconcl_swap23 (qconcl_swap12 (qconcl_of_sorted hQ h.swap23.swap12 h3 h1))
  · rcases le_total m l with h3 | h3
    · exact qconcl_swap12 (qconcl_of_sorted hQ h.swap12 h1 h3)
    · exact qconcl_swap12 (qconcl_swap23 (qconcl_of_sorted hQ h.swap12.swap23 h2 h3))
  · exact qconcl_swap23 (qconcl_swap12 (qconcl_swap23
      (qconcl_of_sorted hQ h.swap23.swap12.swap23 h2 h1)))

/-! ### The assembly -/

lemma oarc_subset_interior {m : ℕ} (c ℓ : Fin m → ℝ) (i : Fin m) :
    oarc N (c i) (ℓ i) ⊆ interior (⋃ i, arc N (c i) (ℓ i)) :=
  interior_maximal ((oarc_subset_arc _ _).trans (subset_iUnion (fun i => arc N (c i) (ℓ i)) i))
    (isOpen_oarc _ _)

lemma openArcs_subset_interior {m : ℕ} (c ℓ : Fin m → ℝ) :
    openArcs N c ℓ ⊆ interior (⋃ i, arc N (c i) (ℓ i)) :=
  iUnion_subset fun i => oarc_subset_interior c ℓ i

lemma sum_eq_one_of_volume [Fact (0 < N)] {m : ℕ} (c ℓ : Fin m → ℝ) (h0 : ∀ i, 0 < ℓ i)
    (hdis : Pairwise fun i j => Disjoint (arc N (c i) (ℓ i)) (arc N (c j) (ℓ j)))
    (hv : volume (⋃ i, arc N (c i) (ℓ i)) = 1) (hN : 1 < N) : ∑ i, ℓ i = 1 := by
  have hv' : volume (⋃ i, arc N (c i) (ℓ i)) < ENNReal.ofReal N := by
    rw [hv, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hN
  have hlt : ∀ i, ℓ i < N := fun i => arc_lt_of_volume hv' i
  rw [volume_iUnion_arc c ℓ (fun i => (h0 i).le) hlt hdis, ENNReal.ofReal_eq_one] at hv
  exact hv

lemma lt_four_of_sum {m : ℕ} {ℓ : Fin m → ℝ} (h0 : ∀ i, 0 < ℓ i) (hs : ∑ i, ℓ i = 1) (i : Fin m) :
    ℓ i < 4 := by
  have := Finset.single_le_sum (fun j _ => (h0 j).le) (Finset.mem_univ i)
  linarith

/-- the assembly at four, for lists on a circle of circumference `N = 4` -/
theorem at_four_core (hQ : QuarterTheoremSmall) (hR : rational_approxStatement)
    (N : ℝ) (hN4 : N = 4) {m n l : ℕ} (cA ℓA : Fin m → ℝ) (cB ℓB : Fin n → ℝ)
    (cC ℓC : Fin l → ℝ)
    (arcA : IsArcUnion N (⋃ i, arc N (cA i) (ℓA i)) m true)
    (arcB : IsArcUnion N (⋃ i, arc N (cB i) (ℓB i)) n true)
    (arcC : IsArcUnion N (⋃ i, arc N (cC i) (ℓC i)) l true)
    (posA : ∀ i, 0 < ℓA i) (posB : ∀ i, 0 < ℓB i) (posC : ∀ i, 0 < ℓC i)
    (disA : Pairwise fun i j => Disjoint (arc N (cA i) (ℓA i)) (arc N (cA j) (ℓA j)))
    (disB : Pairwise fun i j => Disjoint (arc N (cB i) (ℓB i)) (arc N (cB j) (ℓB j)))
    (disC : Pairwise fun i j => Disjoint (arc N (cC i) (ℓC i)) (arc N (cC j) (ℓC j)))
    (volA : @volume _ (@AddCircle.measureSpace N ⟨by linarith⟩) (⋃ i, arc N (cA i) (ℓA i)) = 1)
    (volB : @volume _ (@AddCircle.measureSpace N ⟨by linarith⟩) (⋃ i, arc N (cB i) (ℓB i)) = 1)
    (volC : @volume _ (@AddCircle.measureSpace N ⟨by linarith⟩) (⋃ i, arc N (cC i) (ℓC i)) = 1)
    (avoid : (0 : AddCircle N) ∉ interior (⋃ i, arc N (cA i) (ℓA i)) +
      interior (⋃ i, arc N (cB i) (ℓB i)) + interior (⋃ i, arc N (cC i) (ℓC i)))
    (aperA : ∀ t : AddCircle N, t +ᵥ (⋃ i, arc N (cA i) (ℓA i)) = (⋃ i, arc N (cA i) (ℓA i)) → t = 0)
    (aperB : ∀ t : AddCircle N, t +ᵥ (⋃ i, arc N (cB i) (ℓB i)) = (⋃ i, arc N (cB i) (ℓB i)) → t = 0)
    (aperC : ∀ t : AddCircle N, t +ᵥ (⋃ i, arc N (cC i) (ℓC i)) = (⋃ i, arc N (cC i) (ℓC i)) → t = 0)
    (three : 3 ≤ m ∧ 3 ≤ n ∧ 3 ≤ l)
    (notr : m = 3 → n = 3 → l = 3 → ¬ Tr3 (⋃ i, arc N (cA i) (ℓA i)) (⋃ i, arc N (cB i) (ℓB i))
      (⋃ i, arc N (cC i) (ℓC i)))
    (nosemi : ∀ d : ℕ, 0 < d → ¬ (InArc N (dil d (⋃ i, arc N (cA i) (ℓA i))) (N / 2) ∧
      InArc N (dil d (⋃ i, arc N (cB i) (ℓB i))) (N / 2) ∧
      InArc N (dil d (⋃ i, arc N (cC i) (ℓC i))) (N / 2))) : False := by
  subst hN4
  have : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩
  have h2 : (4:ℝ) / 2 = 2 := by norm_num
  rw [h2] at nosemi
  obtain ⟨cA', ℓA', cB', ℓB', cC', ℓC', rA, rB, rC, rpA, rpB, rpC, rsA, rsB, rsC, ravoid,
      raperA, raperB, raperC, rnotr, rnosemi⟩ :=
    hR m n l cA ℓA cB ℓB cC ℓC ⟨arcA, arcB, arcC, posA, posB, posC,
      sum_eq_one_of_volume cA ℓA posA disA volA (by norm_num),
      sum_eq_one_of_volume cB ℓB posB disB volB (by norm_num),
      sum_eq_one_of_volume cC ℓC posC disC volC (by norm_num),
      fun h0 => avoid (Set.add_subset_add (Set.add_subset_add (openArcs_subset_interior cA ℓA)
        (openArcs_subset_interior cB ℓB)) (openArcs_subset_interior cC ℓC) h0),
      aperA, aperB, aperC, three.1, three.2.1, three.2.2, notr,
      fun d hd h => nosemi d hd h⟩
  have hpA : ∀ i, 0 < (ℓA' i : ℝ) := fun i => by exact_mod_cast rpA i
  have hpB : ∀ i, 0 < (ℓB' i : ℝ) := fun i => by exact_mod_cast rpB i
  have hpC : ∀ i, 0 < (ℓC' i : ℝ) := fun i => by exact_mod_cast rpC i
  have hsA : ∑ i, (ℓA' i : ℝ) = 1 := by exact_mod_cast rsA
  have hsB : ∑ i, (ℓB' i : ℝ) = 1 := by exact_mod_cast rsB
  have hsC : ∑ i, (ℓC' i : ℝ) = 1 := by exact_mod_cast rsC
  have hvol : ∀ {k : ℕ} (c ℓ : Fin k → ℝ), (∀ i, 0 < ℓ i) → ∑ i, ℓ i = 1 →
      IsArcUnion (4:ℝ) (⋃ i, arc (4:ℝ) (c i) (ℓ i)) k true →
      @volume _ (@AddCircle.measureSpace (4:ℝ) ⟨by norm_num⟩) (U4 c ℓ) = 1 := by
    intro k c ℓ hp hs ha
    rw [U4, volume_iUnion_arc c ℓ (fun i => (hp i).le) (lt_four_of_sum hp hs)
      (disjoint_of_isArcUnion c ℓ (fun i => (hp i).le) ha), hs, ENNReal.ofReal_one]
  have hq : QHyp (fun i => (cA' i : ℝ)) (fun i => (ℓA' i : ℝ)) (fun i => (cB' i : ℝ))
      (fun i => (ℓB' i : ℝ)) (fun i => (cC' i : ℝ)) (fun i => (ℓC' i : ℝ)) :=
    { arcA := rA, arcB := rB, arcC := rC, posA := hpA, posB := hpB, posC := hpC
      volA := hvol _ _ hpA hsA rA, volB := hvol _ _ hpB hsB rB, volC := hvol _ _ hpC hsC rC
      avoid := ravoid, aperA := raperA, aperB := raperB, aperC := raperC
      rat := ⟨0, 0, 0, by norm_num, fun i => ⟨⟨cA' i, by simp⟩, ⟨ℓA' i, rfl⟩⟩,
        fun i => ⟨⟨cB' i, by simp⟩, ⟨ℓB' i, rfl⟩⟩, fun i => ⟨⟨cC' i, by simp⟩, ⟨ℓC' i, rfl⟩⟩⟩
      three := three
      notr := rnotr }
  obtain ⟨d, hd, h1, h2, h3⟩ := qconcl_of_qhyp hQ hq
  exact rnosemi d hd ⟨h1, h2, h3⟩

variable {F : FailSeq}

/-- **9.5** with its inputs as hypotheses: at least three arcs on every core, no three translates,
no semicircles, the rational approximation and `QuarterTheoremSmall` exclude a circle model at four. -/
theorem at_four_of (hQ : QuarterTheoremSmall) (hR : rational_approxStatement) (M : CircleModel F)
    (hα : M.α = 1 / 4) (h3 : ∀ i, 3 ≤ M.cnt i)
    (hT : ¬ (M.cnt 0 = 3 ∧ M.cnt 1 = 3 ∧ M.cnt 2 = 3 ∧
      (∃ t : AddCircle M.N, M.A 1 = t +ᵥ M.A 0) ∧ ∃ t : AddCircle M.N, M.A 2 = t +ᵥ M.A 0))
    (hS : NoSemicircles M) : False := by
  have hN4 := N_eq_four M hα
  have arc0 := M.arcs 0
  have arc1 := M.arcs 1
  have arc2 := M.arcs 2
  obtain ⟨cA, ℓA, pA, dA, eA⟩ := M.arcs 0
  obtain ⟨cB, ℓB, pB, dB, eB⟩ := M.arcs 1
  obtain ⟨cC, ℓC, pC, dC, eC⟩ := M.arcs 2
  have avoid := M.avoid
  rw [eA, eB, eC] at avoid
  rw [eA] at arc0
  rw [eB] at arc1
  rw [eC] at arc2
  have aper := M.aperiodicA
  have hsemi := hS
  unfold NoSemicircles at hsemi
  refine at_four_core hQ hR M.N hN4 cA ℓA cB ℓB cC ℓC arc0 arc1 arc2
    (fun i => (pA i).2 rfl) (fun i => (pB i).2 rfl) (fun i => (pC i).2 rfl) dA dB dC
    ?_ ?_ ?_ avoid (eA ▸ aper 0) (eB ▸ aper 1) (eC ▸ aper 2)
    ⟨h3 0, h3 1, h3 2⟩ ?_ ?_
  · rw [← eA]; have := M.vol.1; exact this
  · rw [← eB]; have := M.vol.2.1; exact this
  · rw [← eC]; have := M.vol.2.2; rw [this]
    have h1 : M.N - 3 = 1 := by rw [N_eq_four M hα]; norm_num
    rw [h1, ENNReal.ofReal_one]
  · intro h0 h1 h2 ht
    rw [← eA, ← eB, ← eC] at ht
    exact hT ⟨h0, h1, h2, ht⟩
  · intro d hd ⟨h0, h1, h2⟩
    apply hsemi d hd
    intro i
    match i with
    | 0 => rw [eA]; exact h0
    | 1 => rw [eB]; exact h1
    | 2 => rw [eC]; exact h2

end BridgePlan.Contact

-- ===== formerly `Contact/ArcAlg.lean` =====
/-!
# Algebra of arcs on `ℝ/Nℤ`

Sums and negatives of arcs, closures of open arcs, the complement of a sorted union, and the fact
that a connected set inside a finite disjoint union of closed sets lies in one of them.
-/

open Set MeasureTheory Filter Topology
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ}

lemma Icc_add_Icc_eq {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Icc a b + Icc c d = Icc (a + c) (b + d) := by
  apply (Set.Icc_add_Icc_subset a b c d).antisymm
  rintro z ⟨hz1, hz2⟩
  refine ⟨min b (z - c), ⟨le_min hab (by linarith), min_le_left _ _⟩, z - min b (z - c),
    ⟨?_, ?_⟩, by ring⟩
  · rcases le_total b (z - c) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · rcases le_total b (z - c) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

lemma arc_add_arc {a b ℓ ℓ' : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ') :
    arc N a ℓ + arc N b ℓ' = arc N (a + b) (ℓ + ℓ') := by
  simp only [arc]
  have e : Icc (a + b) (a + b + (ℓ + ℓ')) = Icc a (a + ℓ) + Icc b (b + ℓ') := by
    rw [Icc_add_Icc_eq (by linarith) (by linarith)]; congr 1; ring
  rw [e]
  exact (Set.image_add (QuotientAddGroup.mk' (AddSubgroup.zmultiples N))).symm

lemma neg_arc (a ℓ : ℝ) : -(arc N a ℓ) = arc N (-(a + ℓ)) ℓ := by
  ext x
  simp only [arc, Set.mem_neg, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨-y, ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩,
      by rw [AddCircle.coe_neg, hyx, neg_neg]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨-y, ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩, by rw [AddCircle.coe_neg]⟩

lemma neg_oarc (a ℓ : ℝ) : -(oarc N a ℓ) = oarc N (-(a + ℓ)) ℓ := by
  ext x
  simp only [oarc, Set.mem_neg, Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨-y, ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩,
      by rw [AddCircle.coe_neg, hyx, neg_neg]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨-y, ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩, by rw [AddCircle.coe_neg]⟩

lemma closure_oarc {a ℓ : ℝ} (hℓ : 0 < ℓ) : closure (oarc N a ℓ) = arc N a ℓ := by
  apply le_antisymm (closure_minimal (oarc_subset_arc _ _) (isClosed_arc _ _))
  rintro _ ⟨y, hy, rfl⟩
  apply image_closure_subset_closure_image (AddCircle.continuous_mk' N)
  exact ⟨y, by rwa [closure_Ioo (by linarith)], rfl⟩

lemma closure_sounion {m : ℕ} {s e : ℕ → ℝ} (h : Sorted N m s e) :
    closure (sounion N m s e) = sunion N m s e := by
  rw [sounion, closure_iUnion_of_finite]
  exact iUnion_congr fun k => closure_oarc (by linarith [h.lt_se k k.2])

/-- the complement of a sorted closed union is the union of its open gaps -/
lemma Sorted.compl_sunion {m : ℕ} {s e : ℕ → ℝ} (h : Sorted N m s e) :
    (sunion N m s e)ᶜ = sounion N m e (snext N m s) := by
  have hN := h.hN
  ext x
  simp only [mem_compl_iff]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    set y' := toIcoMod hN (s 0) y
    have hy' : ((y' : ℝ) : AddCircle N) = (y : AddCircle N) := coe_toIcoMod hN _ _
    rcases h.locate (toIcoMod_mem_Ico hN (s 0) y) with ⟨k, hk, h1, h2⟩ | ⟨k, hk, h1, h2⟩
    · exact absurd (mem_iUnion.2 ⟨⟨k, hk⟩, by rw [arc_sub]; exact ⟨y', ⟨h1, h2⟩, hy'⟩⟩) hx
    · exact mem_iUnion.2 ⟨⟨k, hk⟩, by rw [oarc_sub]; exact ⟨y', ⟨h1, h2⟩, hy'⟩⟩
  · intro hx hx'
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    rw [oarc_sub] at hk
    exact Set.disjoint_left.1 (h.ogap_disjoint k.2) hk hx'

/-- a preconnected set inside a finite union of pairwise disjoint closed sets lies in one -/
lemma subset_one_of_preconnected {X : Type*} [TopologicalSpace X] {n : ℕ} {K : Set X}
    (hK : IsPreconnected K) (hne : K.Nonempty) (H : Fin n → Set X) (hcl : ∀ q, IsClosed (H q))
    (hdis : Pairwise fun q r => Disjoint (H q) (H r)) (hsub : K ⊆ ⋃ q, H q) :
    ∃ q, K ⊆ H q := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨q, hq⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨q, ?_⟩
  have hv : IsClosed (⋃ r ∈ ({q}ᶜ : Set (Fin n)), H r) :=
    (Set.toFinite _).isClosed_biUnion fun r _ => hcl r
  have hcov : K ⊆ H q ∪ ⋃ r ∈ ({q}ᶜ : Set (Fin n)), H r := by
    intro y hy
    obtain ⟨r, hr⟩ := mem_iUnion.1 (hsub hy)
    by_cases hrq : r = q
    · left; rw [← hrq]; exact hr
    · right; exact mem_iUnion₂.2 ⟨r, hrq, hr⟩
  have hint : K ∩ (H q ∩ ⋃ r ∈ ({q}ᶜ : Set (Fin n)), H r) = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_iUnion, mem_empty_iff_false, iff_false, not_and]
    rintro - hyq ⟨r, hr, hyr⟩
    exact Set.disjoint_left.1 (hdis (Ne.symm hr)) hyq hyr
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hK) (H q) _ (hcl q) hv hcov hint with h | h
  · exact h
  · exfalso
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 (h hx)
    exact Set.disjoint_left.1 (hdis (Ne.symm hr)) hq hxr

lemma isPreconnected_arc (a ℓ : ℝ) : IsPreconnected (arc N a ℓ) :=
  isPreconnected_Icc.image _ (AddCircle.continuous_mk' N).continuousOn

/-- volume of a sorted gap union -/
lemma Sorted.sum_gaps [Fact (0 < N)] {m : ℕ} {s e : ℕ → ℝ} (h : Sorted N m s e) :
    ∑ k : Fin m, (snext N m s k - e k) = N - ∑ k : Fin m, (e k - s k) := by
  have h1 := h.gaps_sorted.volume_sunion
  have h2 : sunion N m e (snext N m s) = (sounion N m s e)ᶜ := by
    rw [h.compl_sounion]; rfl
  rw [h2, measure_compl isOpen_sounion.measurableSet (measure_ne_top _ _), AddCircle.measure_univ,
    h.volume_sounion, ← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun k _ => by
      linarith [h.lt_se k k.2])] at h1
  have hnn : 0 ≤ ∑ k : Fin m, (snext N m s k - e k) :=
    Finset.sum_nonneg fun k _ => by linarith [h.e_lt_snext k.2]
  have hpos : 0 < ∑ k : Fin m, (snext N m s k - e k) :=
    Finset.sum_pos (fun k _ => by linarith [h.e_lt_snext k.2]) ⟨⟨0, h.pos⟩, Finset.mem_univ _⟩
  have hnn' : 0 ≤ N - ∑ k : Fin m, (e k - s k) := by
    by_contra hneg
    rw [ENNReal.ofReal_of_nonpos (not_le.mp hneg).le, eq_comm, ENNReal.ofReal_eq_zero] at h1
    linarith
  exact (ENNReal.ofReal_eq_ofReal_iff hnn hnn').1 h1.symm

end BridgePlan.Contact

-- ===== formerly `Contact/Two.lean` =====
/-!
# 7.0: at four every core has at least two arcs (paper w6-c7.tex, Lemma w6-mtwo)

Only the closed sums are used. If a core `A` is a single arc (of length one), then each other core
has at least two arcs (two arcs of length one add to length two, not three) and at most two (each
component of `A + C` contains a cell of length `> 1`, and they total three); with two arcs on both,
the closed sum `B + C` would miss an open arc inside `T₄ ∖ (−int A)`.
-/

open Set MeasureTheory Filter Topology
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {F : FailSeq}

lemma vol_one (M : CircleModel F) (hα : M.α = 1 / 4) (i : Fin 3) :
    @volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩) (M.A i) = 1 := by
  obtain ⟨h0, h1, h2⟩ := M.vol
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => rw [h2, N_eq_four M hα]; norm_num

lemma vol_two (M : CircleModel F) (hα : M.α = 1 / 4) :
    @volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩) (M.A 2) = ENNReal.ofReal (M.N - 3) := M.vol.2.2

/-- a core with one arc is an arc of length one -/
lemma one_arc (M : CircleModel F) (hα : M.α = 1 / 4) (i : Fin 3) (h1 : M.cnt i = 1) :
    ∃ a : ℝ, M.A i = arc M.N a 1 := by
  have : Fact (0 < M.N) := ⟨M.Npos⟩
  obtain ⟨s, e, hs, hA⟩ := core_sorted M i
  rw [h1] at hs hA
  have hv := vol_one M hα i
  rw [hA, hs.volume_sunion] at hv
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, Finset.sum_singleton,
    ENNReal.ofReal_eq_one] at hv
  refine ⟨s 0, ?_⟩
  rw [hA, sunion]
  simp [hv, iUnion_const]

lemma volume_arc' (M : CircleModel F) {a ℓ : ℝ} (h0 : 0 ≤ ℓ) (hℓ : ℓ < M.N) :
    @volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩) (arc M.N a ℓ) = ENNReal.ofReal ℓ := by
  have : Fact (0 < M.N) := ⟨M.Npos⟩
  exact CirclePlan.volume_arc a ℓ h0 hℓ

/-- the volume of the sum of two cores at four is three -/
lemma vol_sum_four (M : CircleModel F) (hα : M.α = 1 / 4) (i j k : Fin 3) (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    @volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩) (M.A i + M.A j) = 3 := by
  apply volume_sum M i j k hij hjk hik
  rw [vol_one M hα k, N_eq_four M hα]; norm_num

/-- two single-arc cores are impossible -/
lemma not_two_single (M : CircleModel F) (hα : M.α = 1 / 4) (i j k : Fin 3) (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (hi : M.cnt i = 1) (hj : M.cnt j = 1) : False := by
  obtain ⟨a, ha⟩ := one_arc M hα i hi
  obtain ⟨b, hb⟩ := one_arc M hα j hj
  have h := vol_sum_four M hα i j k hij hjk hik
  rw [ha, hb, arc_add_arc zero_le_one zero_le_one, volume_arc' M (by norm_num)
    (by linarith [N_eq_four M hα])] at h
  norm_num at h

/-- if a core is one arc, every other core has at most two arcs -/
lemma le_two_of_single (M : CircleModel F) (hα : M.α = 1 / 4) (i j k : Fin 3) (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (hi : M.cnt i = 1) : M.cnt j ≤ 2 := by
  have hN4 := N_eq_four M hα
  have : Fact (0 < M.N) := ⟨M.Npos⟩
  obtain ⟨a, ha⟩ := one_arc M hα i hi
  obtain ⟨sB, eB, hB, hAB⟩ := core_sorted M j
  obtain ⟨sC, eC, hC, hAC⟩ := core_sorted M k
  -- the components of `A i + A k`: negated gaps of `A j`
  set H : Fin (M.cnt j) → Set (AddCircle M.N) := fun q =>
    -(arc M.N (eB q) (snext M.N (M.cnt j) sB q - eB q))
  have hsum : M.A i + M.A k = ⋃ q, H q := by
    rw [M.sumEq i k j hik hjk.symm hij, hAB, hB.interior_sunion, ← Set.compl_neg,
      hB.compl_sounion, Set.iUnion_neg]
  have hHcl : ∀ q, IsClosed (H q) := fun q => (isClosed_arc _ _).neg
  have hHdis : Pairwise fun q r => Disjoint (H q) (H r) := fun q r hqr => by
    simp only [H]
    rw [← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg]
    exact (Set.disjoint_image_iff neg_injective).2 (hB.gaps_sorted.disjoint_arcs hqr)
  -- the cells
  have hcells : M.A i + M.A k = ⋃ r : Fin (M.cnt k), arc M.N (a + sC r) (1 + (eC r - sC r)) := by
    rw [ha, hAC, sunion, Set.add_iUnion]
    exact iUnion_congr fun r => arc_add_arc zero_le_one (by linarith [hC.lt_se r r.2])
  have hlenC : ∀ r : Fin (M.cnt k), eC r - sC r ≤ 1 := by
    intro r
    have := Finset.single_le_sum (f := fun r : Fin (M.cnt k) => eC r - sC r)
      (fun r _ => by linarith [hC.lt_se r r.2]) (Finset.mem_univ r)
    have hv := vol_one M hα k
    rw [hAC, hC.volume_sunion, ENNReal.ofReal_eq_one] at hv
    linarith
  -- every gap is longer than one
  have hgap : ∀ q : Fin (M.cnt j), 1 < snext M.N (M.cnt j) sB q - eB q := by
    intro q
    have hne : (H q).Nonempty := Set.Nonempty.neg ⟨_, mem_arc_self _ _
      (by linarith [hB.e_lt_snext q.2])⟩
    obtain ⟨x, hx⟩ := hne
    have hx' : x ∈ ⋃ r : Fin (M.cnt k), arc M.N (a + sC r) (1 + (eC r - sC r)) := by
      rw [← hcells, hsum]; exact mem_iUnion.2 ⟨q, hx⟩
    obtain ⟨r, hr⟩ := mem_iUnion.1 hx'
    obtain ⟨q', hq'⟩ := subset_one_of_preconnected (isPreconnected_arc _ _) ⟨x, hr⟩ H hHcl hHdis
      (by rw [← hsum, hcells]; exact subset_iUnion (fun r : Fin (M.cnt k) =>
        arc M.N (a + sC r) (1 + (eC r - sC r))) r)
    have hqq : q' = q := by
      by_contra hne
      exact Set.disjoint_left.1 (hHdis hne) (hq' hr) hx
    subst hqq
    have hv := measure_mono (μ := @volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩)) hq'
    simp only [H] at hv
    rw [volume_neg, volume_arc' M (by linarith [hC.lt_se r r.2]) (by linarith [hlenC r]),
      volume_arc' M (by linarith [hB.e_lt_snext q'.2]) ?_,
      ENNReal.ofReal_le_ofReal_iff (by linarith [hB.e_lt_snext q'.2])] at hv
    · linarith [hC.lt_se r r.2]
    · linarith [hB.snext_le q'.2, hB.lt_se q' q'.2, hB.s0_le q'.2]
  -- the gaps total three
  have htot := hB.sum_gaps
  have hvB := vol_one M hα j
  rw [hAB, hB.volume_sunion, ENNReal.ofReal_eq_one] at hvB
  rw [hvB] at htot
  have : (M.cnt j : ℝ) < 3 := by
    calc (M.cnt j : ℝ) = ∑ q : Fin (M.cnt j), (1 : ℝ) := by simp
      _ < ∑ q : Fin (M.cnt j), (snext M.N (M.cnt j) sB q - eB q) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hB.pos⟩, Finset.mem_univ _⟩ fun q _ => hgap q
      _ = 3 := by rw [htot, hN4]; norm_num
  have : M.cnt j < 3 := by exact_mod_cast this
  omega

lemma closure_neg' {X : Type*} [TopologicalSpace X] [AddGroup X] [IsTopologicalAddGroup X]
    (s : Set X) : closure (-s) = -(closure s) := by
  rw [← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg]
  exact ((Homeomorph.neg X).image_closure s).symm

lemma iUnion_fin_two' {X : Type*} (f : Fin 2 → Set X) : (⋃ q, f q) = f 0 ∪ f 1 := by
  ext x; simp [Fin.exists_fin_two]

/-- the interior of an arc of positive length less than `N` -/
lemma interior_arc {N a ℓ : ℝ} (h0 : 0 < ℓ) (hN : ℓ < N) : interior (arc N a ℓ) = oarc N a ℓ := by
  have hS : Sorted N 1 (fun _ => a) (fun _ => a + ℓ) :=
    ⟨by norm_num, fun k _ => by simp; linarith, fun k hk => by omega, by simp; linarith⟩
  have h1 : sunion N 1 (fun _ => a) (fun _ => a + ℓ) = arc N a ℓ := by
    simp [sunion, iUnion_const]
  have h2 : sounion N 1 (fun _ => a) (fun _ => a + ℓ) = oarc N a ℓ := by
    simp [sounion, iUnion_const]
  rw [← h1, hS.interior_sunion, h2]

/-- the case where the two other cores have two arcs each -/
lemma single_contra (M : CircleModel F) (hα : M.α = 1 / 4) (i j k : Fin 3) (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (hi : M.cnt i = 1) (hj : M.cnt j = 2) (hk : M.cnt k = 2) :
    False := by
  have hN4 := N_eq_four M hα
  have : Fact (0 < M.N) := ⟨M.Npos⟩
  obtain ⟨a, ha⟩ := one_arc M hα i hi
  obtain ⟨sB, eB, hB, hAB⟩ := core_sorted M j
  rw [hj] at hB hAB
  obtain ⟨sC, eC, hC, hAC⟩ := core_sorted M k
  have h01 := hB.lt_se 0 (by norm_num)
  have h12 := hB.lt_es 0 (by norm_num)
  have h23 := hB.lt_se 1 (by norm_num)
  have hwr : eB 1 < sB 0 + M.N := hB.wrap
  have hvB := vol_one M hα j
  rw [hAB, hB.volume_sunion, ENNReal.ofReal_eq_one, Fin.sum_univ_two] at hvB
  simp only [Fin.val_zero, Fin.val_one] at hvB
  -- the two cells of `A i + A j`
  set K0 := arc M.N (a + sB 0) (1 + (eB 0 - sB 0))
  set K1 := arc M.N (a + sB 1) (1 + (eB 1 - sB 1))
  have hAB2 : M.A i + M.A j = K0 ∪ K1 := by
    rw [ha, hAB, sunion, Set.add_iUnion, iUnion_fin_two']
    simp only [Fin.val_zero, Fin.val_one, K0, K1]
    rw [arc_add_arc zero_le_one (by linarith), arc_add_arc zero_le_one (by linarith)]
  have hdisK : Disjoint K0 K1 := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hlt := card_cc_lt (fun q : Fin 2 => if q = 0 then K0 else K1)
      (fun q => by split_ifs <;> exact isPreconnected_arc _ _)
      (fun q => by split_ifs <;> exact ⟨_, mem_arc_self _ _ (by linarith)⟩)
      (i := 0) (j := 1) (by decide) (by simpa using Set.nonempty_iff_ne_empty.2 hne)
    have heq : (⋃ q : Fin 2, if q = 0 then K0 else K1) = M.A i + M.A j := by
      rw [iUnion_fin_two', hAB2]; simp
    rw [heq, card_cc_sum M i j k hij hjk hik, hk] at hlt
    exact lt_irrefl _ hlt
  -- the cells are sorted
  have hg0 : eB 0 + 1 < sB 1 := by
    by_contra hle
    have m0 : ((a + sB 1 : ℝ) : AddCircle M.N) ∈ K0 := ⟨a + sB 1, ⟨by linarith, by linarith⟩, rfl⟩
    have m1 : ((a + sB 1 : ℝ) : AddCircle M.N) ∈ K1 := mem_arc_self _ _ (by linarith)
    exact Set.disjoint_left.1 hdisK m0 m1
  have hg1 : eB 1 + 1 < sB 0 + M.N := by
    by_contra hle
    have m0 : ((a + sB 0 + M.N : ℝ) : AddCircle M.N) ∈ K0 := by
      rw [AddCircle.coe_add_period]; exact mem_arc_self _ _ (by linarith)
    have m1 : ((a + sB 0 + M.N : ℝ) : AddCircle M.N) ∈ K1 :=
      ⟨a + sB 0 + M.N, ⟨by linarith, by linarith⟩, rfl⟩
    exact Set.disjoint_left.1 hdisK m0 m1
  -- the sorted form of `A i + A j`
  set s' : ℕ → ℝ := fun q => a + sB q with hs'
  set e' : ℕ → ℝ := fun q => a + eB q + 1 with he'
  have hS' : Sorted M.N 2 s' e' := by
    refine ⟨by norm_num, fun q hq => ?_, fun q hq => ?_, ?_⟩
    · interval_cases q <;> simp only [s', e'] <;> linarith
    · obtain rfl : q = 0 := by omega
      simp only [s', e']; linarith
    · show a + eB 1 + 1 < a + sB 0 + M.N; linarith
  have hABs : M.A i + M.A j = sunion M.N 2 s' e' := by
    rw [hAB2, sunion, iUnion_fin_two']
    simp only [Fin.val_zero, Fin.val_one, s', e', K0, K1]
    congr 2 <;> ring
  -- the third core is the reflected closure of the gaps
  have hCint : interior (M.A k) = -(sounion M.N 2 e' (snext M.N 2 s')) := by
    have h := M.sumEq i j k hij hjk hik
    rw [hABs] at h
    have h2 : -(interior (M.A k)) = (sunion M.N 2 s' e')ᶜ := by rw [h, compl_compl]
    rw [← hS'.compl_sunion, ← h2, neg_neg]
  have hCeq : M.A k = -(sunion M.N 2 e' (snext M.N 2 s')) := by
    have h1 : M.A k = closure (interior (M.A k)) := by
      rw [hAC, hC.interior_sunion, closure_sounion hC]
    rw [h1, hCint, closure_neg', closure_sounion hS'.gaps_sorted]
  have hsn0 : snext M.N 2 s' 0 = a + sB 1 := by simp [snext, s']
  have hsn1 : snext M.N 2 s' 1 = a + sB 0 + M.N := by simp [snext, s']
  -- the closed sum `A j + A k`
  have hBC := M.sumEq j k i hjk hik.symm hij.symm
  rw [ha, interior_arc one_pos (by linarith)] at hBC
  -- the point
  set D := sB 1 - sB 0
  set E := eB 1 - eB 0
  set L := max (3 - E) (E - 1)
  set U := min (4 - D) D
  have hL1 : 3 - E ≤ L := le_max_left _ _
  have hL2 : E - 1 ≤ L := le_max_right _ _
  have hU1 : U ≤ 4 - D := min_le_left _ _
  have hU2 : U ≤ D := min_le_right _ _
  have hLU : L < U := max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  set t := (L + U) / 2
  have ht1 : L < t := by simp only [t]; linarith
  have ht2 : t < U := by simp only [t]; linarith
  set y := -a - 4 + t
  have hy : ((y : ℝ) : AddCircle M.N) ∈ M.A j + M.A k := by
    rw [hBC, Set.mem_compl_iff, Set.mem_neg, ← AddCircle.coe_neg]
    rintro ⟨z, hz, hzy⟩
    have := eq_of_coe_eq M.Npos hzy (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2])
    simp only [y] at this
    linarith [hz.1, hz.2]
  rw [hAB, hCeq] at hy
  obtain ⟨x1, hx1, x2, hx2, hsum⟩ := hy
  simp only [sunion, mem_iUnion, arc_sub] at hx1
  obtain ⟨q, u, hu, rfl⟩ := hx1
  rw [Set.mem_neg] at hx2
  simp only [sunion, mem_iUnion, arc_sub] at hx2
  obtain ⟨r, w, hw, hwx⟩ := hx2
  have hyv : ((y : ℝ) : AddCircle M.N) = ((u - w : ℝ) : AddCircle M.N) := by
    rw [← hsum, AddCircle.coe_sub, hwx, sub_neg_eq_add]
  have hN := hN4
  fin_cases q <;> fin_cases r
  · simp only [Fin.zero_eta, Fin.val_zero, e', hsn0] at hu hw
    have := eq_of_coe_eq M.Npos hyv (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hw.1, hw.2])
    linarith [hu.1, hu.2, hw.1, hw.2]
  · simp only [Fin.zero_eta, Fin.val_zero, Fin.mk_one, Fin.val_one, e', hsn1] at hu hw
    have := eq_of_coe_eq M.Npos hyv (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hw.1, hw.2])
    linarith [hu.1, hu.2, hw.1, hw.2]
  · simp only [Fin.zero_eta, Fin.val_zero, Fin.mk_one, Fin.val_one, e', hsn0] at hu hw
    have hyv' : ((y + M.N : ℝ) : AddCircle M.N) = ((u - w : ℝ) : AddCircle M.N) := by
      rw [AddCircle.coe_add_period]; exact hyv
    have := eq_of_coe_eq M.Npos hyv' (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hw.1, hw.2])
    linarith [hu.1, hu.2, hw.1, hw.2]
  · simp only [Fin.mk_one, Fin.val_one, e', hsn1] at hu hw
    have := eq_of_coe_eq M.Npos hyv (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hw.1, hw.2])
    linarith [hu.1, hu.2, hw.1, hw.2]

/-- **7.0** (paper Lemma w6-mtwo): at four every core has at least two arcs. Only the closed sums
are used; the hypothesis `hS` of the specified statement is not needed. -/
theorem cnt_ge_two' (M : CircleModel F) (hα : M.α = 1 / 4) (_hS : NoSemicircles M) (i : Fin 3) :
    2 ≤ M.cnt i := by
  have key : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → 2 ≤ M.cnt i := by
    intro i j k hij hjk hik
    by_contra h
    have h1 : M.cnt i = 1 := by have := cnt_pos M i; omega
    have hj2 : M.cnt j = 2 := by
      have := le_two_of_single M hα i j k hij hjk hik h1
      have := cnt_pos M j
      have : M.cnt j ≠ 1 := fun hj => not_two_single M hα i j k hij hjk hik h1 hj
      omega
    have hk2 : M.cnt k = 2 := by
      have := le_two_of_single M hα i k j hik hjk.symm hij h1
      have := cnt_pos M k
      have : M.cnt k ≠ 1 := fun hk => not_two_single M hα i k j hik hjk.symm hij h1 hk
      omega
    exact single_contra M hα i j k hij hjk hik h1 hj2 hk2
  match i with
  | 0 => exact key 0 1 2 (by decide) (by decide) (by decide)
  | 1 => exact key 1 0 2 (by decide) (by decide) (by decide)
  | 2 => exact key 2 0 1 (by decide) (by decide) (by decide)

end BridgePlan.Contact
