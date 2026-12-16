/-
First consequences of extremality (steps S0, S2, S3, S4 of PROOF-OUTLINE; source: the working note
DENSITY, "Extremality and overlaps").

Outside inputs: `Prop211` (see Extremal.lean) and `KnownSmallExcess`:
  the cases r = -1 and r = 0 of Conjecture 1.2, as recorded in arXiv:2402.15028v1, p. 6
  (r = -1: Vosper 1956; r = 0: Hamidoune–Rødseth 2000 together with Grynkiewicz's
  characterisation of |A+B| = |A|+|B|).
-/
import LowDensity.Extremal

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- PUBLISHED INPUT 2.  Conjecture 1.2 for excess `r ≤ 0` (pair form, exactly as in
`Statement.lean`), as asserted in arXiv:2402.15028v1, p. 6, paragraph "Small r":
r = -1 "holds without restriction" by Vosper's theorem; for r = 0, Hamidoune–Rødseth prove it
under 7 ≤ |A|+|B| = |A+B| ≤ p-4, and the paper states "Conjecture 1.2 is true without restriction
for r = 0", deriving it there from Theorem 4.1 of its reference on |A+B| = |A|+|B| (Grynkiewicz)
and Vosper duality.  The r = 0 case is thus a short derivation printed in the paper, not a
numbered theorem.

The case r = -1 is proved in `Vosper.lean`; the final theorems assume only the case r = 0
(`KnownExcessZero`). -/
def KnownSmallExcess (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ A B : Finset (ZMod p), Hyp A B → excess A B ≤ 0 → Concl A B

/-- Cauchy–Davenport: an avoiding trio of nonempty sets has `r ≥ -1`. -/
theorem trioR_ge_neg_one {A B C : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) (h : Avoids A B C) : -1 ≤ trioR A B C := by
  classical
  have hp := (Fact.out : p.Prime)
  have cd := ZMod.cauchy_davenport hp hA hB
  have hdisj : Disjoint (A + B) (C.image (fun x => -x)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨c, hc, hcx⟩ := Finset.mem_image.mp hx'
    exact h a ha b hb c hc (by linear_combination -hcx)
  have hcard : (A + B).card + C.card ≤ p := by
    have h1 := Finset.card_le_univ ((A + B) ∪ C.image (fun x => -x))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ neg_injective,
      ZMod.card] at h1
    exact h1
  have hCpos := hC.card_pos
  have hApos := hA.card_pos
  unfold trioR
  rcases min_le_iff.mp cd with h1 | h1 <;> omega

/-- S2: every member of an extremal failure is saturated: nothing can be added to `A`. -/
theorem Extremal.saturated {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (x : ZMod p) (hx : x ∉ A) : ∃ b ∈ B, ∃ c ∈ C, x + b + c = 0 := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨⟨hA, hB, hC, hav, cA, cB, cC⟩, hns⟩ := h.bad
  have hcard : ((insert x A).card : ℤ) = A.card + 1 := by
    rw [Finset.card_insert_of_notMem hx]; push_cast; ring
  have hr : trioR (insert x A) B C = trioR A B C - 1 := by
    unfold trioR; rw [hcard]; ring
  have bad : Bad (insert x A) B C := by
    refine ⟨⟨Finset.insert_nonempty _ _, hB, hC, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a ha b hb c hc
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hno b hb c hc
      · exact hav a ha b hb c hc
    · have := delta_le_one (trioR (insert x A) B C) (insert x A) B C
      have := delta_nonneg (trioR A B C) A B C
      linarith
    · have := delta_le_one (trioR (insert x A) B C) B (insert x A) C
      have := delta_nonneg (trioR A B C) B A C
      linarith
    · have := delta_le_one (trioR (insert x A) B C) C (insert x A) B
      have := delta_nonneg (trioR A B C) C A B
      linarith
    · intro s
      apply hns
      rw [hr] at s
      obtain ⟨d, hd, ⟨a, n, hn, ha⟩, ⟨b, m, hm, hb⟩, ⟨c, k, hk, hc⟩⟩ := s
      exact ⟨d, hd, ⟨a, n, by linarith, (Finset.subset_insert x A).trans ha⟩,
        ⟨b, m, by linarith, hb⟩, ⟨c, k, by linarith, hc⟩⟩
  have := h.least _ _ _ bad
  linarith

/-- In an extremal failure `A + B = -Cᶜ`, i.e. `C = negCompl A B`. -/
theorem Extremal.eq_negCompl {A B C : Finset (ZMod p)} (h : Extremal A B C) :
    C = negCompl A B := by
  classical
  have hav := h.bad.1.2.2.2.1
  apply Finset.Subset.antisymm
  · intro c hc
    unfold negCompl
    rw [Finset.mem_image]
    refine ⟨-c, ?_, neg_neg c⟩
    rw [Finset.mem_compl]
    intro hx
    obtain ⟨a, ha, b, hb, e⟩ := Finset.mem_add.mp hx
    exact hav a ha b hb c hc (by linear_combination e)
  · intro x hx
    by_contra hxC
    obtain ⟨a, ha, b, hb, e⟩ := h.rotate.rotate.saturated x hxC
    unfold negCompl at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_compl] at hy
    apply hy
    have : a + b = y := by linear_combination e
    rw [← this]; exact Finset.add_mem_add ha hb

theorem Extremal.card_add {A B C : Finset (ZMod p)} (h : Extremal A B C) :
    ((A + B).card : ℤ) = A.card + B.card + trioR A B C := by
  have h1 := card_negCompl A B
  rw [← h.eq_negCompl] at h1
  unfold trioR
  linarith

theorem Extremal.one_le_trioR_aux {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (K : KnownSmallExcess p) (hle : B.card ≤ A.card) : 1 ≤ trioR A B C := by
  by_contra hlt
  push Not at hlt
  have hC := h.eq_negCompl
  have hcard := h.card_add
  obtain ⟨⟨hA, hB, hCne, hav, cA, cB, cC⟩, hns⟩ := h.bad
  have hex : excess A B = trioR A B C := by unfold excess; rw [hcard]; ring
  have hcn := card_negCompl A B
  rw [← hC] at hcn
  have hyp : Hyp A B := by
    refine ⟨hA, hB, ?_, hle, ?_, ?_⟩
    · intro hu
      rw [hC] at hCne; unfold negCompl at hCne; rw [hu] at hCne; simp at hCne
    · rw [hex, ← hC, hcard]; linarith
    · rw [hex, ← hC]
      linarith
  have := K A B hyp (by rw [hex]; linarith)
  apply hns
  unfold Concl at this
  rw [hex, ← hC] at this
  exact this

/-- S0: an extremal failure has `r ≥ 1`. -/
theorem Extremal.one_le_trioR {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (K : KnownSmallExcess p) : 1 ≤ trioR A B C := by
  rcases le_total B.card A.card with hle | hle
  · exact h.one_le_trioR_aux K hle
  · have := h.swap.one_le_trioR_aux K hle
    have hr : trioR B A C = trioR A B C := by unfold trioR; ring
    rwa [hr] at this

/-- A nonempty set invariant under a nonzero translation is everything (`p` prime). -/
theorem eq_univ_of_image_add_eq {W : Finset (ZMod p)} {t : ZMod p} (ht : t ≠ 0)
    (hW : W.image (fun x => x + t) = W) (hne : W.Nonempty) : W = Finset.univ := by
  classical
  obtain ⟨w, hw⟩ := hne
  have key : ∀ k : ℕ, w + k * t ∈ W := by
    intro k
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      rw [← hW]
      exact Finset.mem_image.mpr ⟨w + k * t, ih, by push_cast; ring⟩
  ext y
  simp only [Finset.mem_univ, iff_true]
  have := key ((y - w) / t).val
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ht] at this
  simpa using this

theorem card_inter_image_lt {W : Finset (ZMod p)} {t : ZMod p} (ht : t ≠ 0)
    (hne : W.Nonempty) (hu : W ≠ Finset.univ) :
    (W ∩ W.image (fun x => x + t)).card < W.card := by
  classical
  apply Finset.card_lt_card
  refine Finset.inter_subset_left.ssubset_of_ne (fun heq => hu ?_)
  have hsub : W ⊆ W.image (fun x => x + t) := Finset.inter_eq_left.mp heq
  have hc : (W.image (fun x => x + t)).card = W.card :=
    Finset.card_image_of_injective _ (add_left_injective t)
  exact eq_univ_of_image_add_eq ht (Finset.eq_of_subset_of_card_le hsub hc.le).symm hne

theorem card_union_image_sub (Z : Finset (ZMod p)) (t : ZMod p) :
    ((Z ∪ Z.image (fun x => x - t)).card : ℤ) =
      2 * Z.card - (Z ∩ Z.image (fun x => x + t)).card := by
  classical
  have h1 := Finset.card_union_add_card_inter Z (Z.image (fun x => x - t))
  have h2 : (Z.image (fun x => x - t)).card = Z.card :=
    Finset.card_image_of_injective _ (sub_left_injective)
  have h3 : (Z ∩ Z.image (fun x => x - t)).image (fun x => x + t) =
      Z ∩ Z.image (fun x => x + t) := by
    rw [Finset.image_inter _ _ (add_left_injective t), Finset.image_image, Finset.inter_comm]
    congr 1
    simp [Function.comp_def]
  have h4 : (Z ∩ Z.image (fun x => x + t)).card = (Z ∩ Z.image (fun x => x - t)).card := by
    rw [← h3]; exact Finset.card_image_of_injective _ (add_left_injective t)
  rw [h2, ← h4] at h1
  have h5 : ((Z ∪ Z.image (fun x => x - t)).card : ℤ) + (Z ∩ Z.image (fun x => x + t)).card =
      Z.card + Z.card := by exact_mod_cast h1
  linarith

theorem ne_univ_of_avoids {X Y Z : Finset (ZMod p)} (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hav : Avoids X Y Z) : X ≠ Finset.univ := by
  obtain ⟨y, hy⟩ := hY
  obtain ⟨z, hz⟩ := hZ
  intro hu
  exact hav (-(y + z)) (by rw [hu]; exact Finset.mem_univ _) y hy z hz (by ring)

theorem overlap_exchange {X Y Z : Finset (ZMod p)} {t : ZMod p} (ht : t ≠ 0)
    (hX : X.Nonempty) (hXu : X ≠ Finset.univ) (hav : Avoids X Y Z)
    (hS : (X ∩ X.image (fun x => x + t)).Nonempty) :
    Exchange X Y Z (X ∩ X.image (fun x => x + t)) Y (Z ∪ Z.image (fun x => x - t)) := by
  classical
  refine ⟨Finset.inter_subset_left, ?_, hS, Finset.Subset.refl _, Finset.subset_union_left, ?_⟩
  · intro heq
    have := card_inter_image_lt ht hX hXu
    rw [heq] at this
    exact lt_irrefl _ this
  · intro s hs y hy v hv
    rw [Finset.mem_inter, Finset.mem_image] at hs
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hav s hs.1 y hy v hv
    · obtain ⟨x, hx, rfl⟩ := hs.2
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
      intro h0
      exact hav x hx y hy z hz (by linear_combination h0)

/-- S3, DENSITY (1): if `|X| ≤ |Z|` then every nontrivial self-overlap of `X` is at most `R = r+3`. -/
theorem Extremal.overlap_le {X Y Z : Finset (ZMod p)} (h : Extremal X Y Z) (P : Prop211 p)
    (hxz : X.card ≤ Z.card) (t : ZMod p) (ht : t ≠ 0) :
    ((X ∩ X.image (fun x => x + t)).card : ℤ) ≤ trioR X Y Z + 3 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hX, hY, hZ, hav, cX, cY, cZ⟩ := h.bad.1
  have hr := trioR_ge_neg_one hX hY hZ hav
  have hXu : X ≠ Finset.univ := ne_univ_of_avoids hY hZ hav
  have hav2 : Avoids Z Y X := fun z hz y hy x hx h0 =>
    hav x hx y hy z hz (by linear_combination h0)
  have hZu : Z ≠ Finset.univ := ne_univ_of_avoids hY hX hav2
  have cV := card_union_image_sub Z t
  have cU := card_union_image_sub X t
  have ltX := card_inter_image_lt ht hX hXu
  have ltZ := card_inter_image_lt ht hZ hZu
  have hrr : trioR X Y Z = (p : ℤ) - X.card - Y.card - Z.card := rfl
  generalize hS : X ∩ X.image (fun x => x + t) = S at *
  generalize hS' : Z ∩ Z.image (fun x => x + t) = S' at *
  generalize hV : Z ∪ Z.image (fun x => x - t) = V at *
  generalize hU : X ∪ X.image (fun x => x - t) = U at *
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have e1 : Exchange X Y Z S Y V := by
    have := overlap_exchange ht hX hXu hav (by rw [hS]; exact hSne)
    rwa [hS, hV] at this
  have g1 := h.exchange P e1
  have hmax : max 1 (trioR X Y Z + 3 - S.card) = 1 := max_eq_left (by linarith)
  rw [hmax] at g1
  unfold gain at g1
  have h2 : Extremal Z Y X := h.rotate.swap
  have hr2 : trioR Z Y X = trioR X Y Z := by unfold trioR; ring
  have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
  have e2 : Exchange Z Y X S' Y U := by
    have := overlap_exchange ht hZ hZu hav2 (by rw [hS']; exact hS'ne)
    rwa [hS', hU] at this
  have g2 := h2.exchange P e2
  rw [hr2] at g2
  have hmax2 : max 1 (trioR X Y Z + 3 - S'.card) = 1 := max_eq_left (by omega)
  rw [hmax2] at g2
  unfold gain at g2
  have hv : (X.card : ℤ) - S.card = Z.card - S'.card := by linarith
  have hv1 : (1 : ℤ) ≤ X.card - S.card := by omega
  have hrS : trioR S Y V = trioR X Y Z := by unfold trioR; linarith
  have bad : Bad S Y V := by
    refine ⟨⟨hSne, hY, hZ.mono e1.right, e1.avoid, ?_, ?_, ?_⟩, ?_⟩
    · have := delta_le_one (trioR S Y V) S Y V
      linarith
    · rw [hrS]
      have d1 := delta_le_one (trioR X Y Z) Y S V
      have d0 := delta_nonneg (trioR X Y Z) Y X Z
      rcases delta_cases (trioR X Y Z) Y S V with h0 | ⟨_, t | t⟩ | ⟨_, _, u, v⟩
      · rw [h0]; linarith
      · have := t.card_eq
        omega
      · have := t.card_eq
        omega
      · omega
    · have := delta_le_one (trioR S Y V) V S Y
      omega
    · intro s
      apply h.bad.2
      rw [hrS] at s
      obtain ⟨d, hd, _, ⟨a, n, hn, hy⟩, ⟨b, m, hm, hv⟩⟩ := s
      exact P X Y Z h.bad.1 ⟨d, hd, a, b, n, m, by omega, hy, e1.right.trans hv⟩
  have hg := h.greatest S Y V bad hrS
  unfold squares at hg
  have hxz' : (X.card : ℤ) ≤ Z.card := by exact_mod_cast hxz
  have eS : (S.card : ℤ) = X.card - (X.card - S.card) := by ring
  have eV : (V.card : ℤ) = Z.card + (X.card - S.card) := by linarith
  generalize (X.card : ℤ) - S.card = v at *
  rw [eS, eV] at hg
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ v) (by linarith : (0 : ℤ) ≤ (Z.card : ℤ) - X.card),
    mul_pos (by linarith : (0 : ℤ) < v) (by linarith : (0 : ℤ) < v)]

theorem addEnergy_le_of_overlap {A B : Finset (ZMod p)} (R : ℤ)
    (hR : ∀ t : ZMod p, t ≠ 0 → ((B ∩ B.image (fun x => x + t)).card : ℤ) ≤ R) :
    (Finset.addEnergy A B : ℤ) ≤ A.card * B.card + A.card * (A.card - 1) * R := by
  classical
  have h1 : Finset.addEnergy A B =
      ∑ x ∈ A ×ˢ A, ((B ×ˢ B).filter (fun y => x.1 + y.1 = x.2 + y.2)).card := by
    unfold Finset.addEnergy
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]
  have h2 : ∀ x ∈ A ×ˢ A, (((B ×ˢ B).filter (fun y => x.1 + y.1 = x.2 + y.2)).card : ℤ) ≤
      if x.1 = x.2 then (B.card : ℤ) else R := by
    intro x _
    split_ifs with hx
    · have hsub : (B ×ˢ B).filter (fun y => x.1 + y.1 = x.2 + y.2) ⊆
          B.image (fun b => (b, b)) := by
        intro y hy
        rw [Finset.mem_filter, Finset.mem_product] at hy
        rw [Finset.mem_image]
        refine ⟨y.1, hy.1.1, ?_⟩
        have e : y.1 = y.2 := by
          have := hy.2
          rw [hx] at this
          exact add_left_cancel this
        exact Prod.ext rfl e
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    · refine le_trans ?_ (hR (x.1 - x.2) (sub_ne_zero.mpr hx))
      have : ((B ×ˢ B).filter (fun y => x.1 + y.1 = x.2 + y.2)).card ≤
          (B ∩ B.image (fun b => b + (x.1 - x.2))).card := by
        apply Finset.card_le_card_of_injOn (fun y => y.2)
        · intro y hy
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hy
          rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_image]
          exact ⟨hy.1.2, y.1, hy.1.1, by linear_combination hy.2⟩
        · intro y hy y' hy' e
          rw [Finset.mem_coe, Finset.mem_filter] at hy hy'
          have e' : y.2 = y'.2 := e
          have e1 : y.1 = y'.1 := by linear_combination hy.2 - hy'.2 + e'
          exact Prod.ext e1 e'
      exact_mod_cast this
  have h3 : (∑ x ∈ A ×ˢ A, if x.1 = x.2 then (B.card : ℤ) else R) =
      A.card * B.card + A.card * (A.card - 1) * R := by
    rw [Finset.sum_product]
    have inner : ∀ a1 ∈ A, (∑ a2 ∈ A, if a1 = a2 then (B.card : ℤ) else R) =
        A.card * R + (B.card - R) := by
      intro a1 ha1
      have : ∀ a2 ∈ A, (if a1 = a2 then (B.card : ℤ) else R) =
          R + if a1 = a2 then (B.card : ℤ) - R else 0 := by
        intro a2 _; split_ifs <;> ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left ha1,
        Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl inner, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h1]
  push_cast
  rw [← h3]
  exact Finset.sum_le_sum h2

/-- S4, DENSITY (2): with `a ≤ b ≤ c`,  `b² ≤ R (a + b + r) + 2 b`. -/
theorem Extremal.sq_le {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hr : 0 ≤ trioR A B C) (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) :
    (B.card : ℤ) ^ 2 ≤
      (trioR A B C + 3) * (A.card + B.card + trioR A B C) + 2 * B.card := by
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h.bad.1
  have hsw : trioR B A C = trioR A B C := by unfold trioR; ring
  have hov : ∀ t : ZMod p, t ≠ 0 →
      ((B ∩ B.image (fun x => x + t)).card : ℤ) ≤ trioR A B C + 3 := fun t ht => by
    have := h.swap.overlap_le P hbc t ht
    rwa [hsw] at this
  have hE := addEnergy_le_of_overlap (A := A) (trioR A B C + 3) hov
  have hcs := Finset.le_card_add_mul_addEnergy A B
  have hadd := h.card_add
  have hcs' : (A.card : ℤ) ^ 2 * (B.card : ℤ) ^ 2 ≤
      ((A + B).card : ℤ) * (Finset.addEnergy A B : ℤ) := by exact_mod_cast hcs
  rw [hadd] at hcs'
  have d0 := delta_nonneg (trioR A B C) A B C
  have hb0 : (0 : ℤ) ≤ B.card := Int.natCast_nonneg _
  generalize (A.card : ℤ) = a at *
  generalize (B.card : ℤ) = b at *
  generalize trioR A B C = r at *
  generalize (Finset.addEnergy A B : ℤ) = E at *
  have ha3 : 3 ≤ a := by linarith
  have s0 : 0 ≤ a + b + r := by linarith
  have k1 : a ^ 2 * b ^ 2 ≤ (a + b + r) * (a * b + a * (a - 1) * (r + 3)) :=
    hcs'.trans (mul_le_mul_of_nonneg_left hE s0)
  have k2 : a * b ^ 2 ≤ (a + b + r) * (b + (a - 1) * (r + 3)) := by
    apply le_of_mul_le_mul_left (a := a) _ (by linarith)
    linarith
  have k3 : (a + r) * b ≤ 2 * (a - 1) * b :=
    mul_le_mul_of_nonneg_right (by linarith) hb0
  apply le_of_mul_le_mul_left (a := a - 1) _ (by linarith)
  linarith

theorem Extremal.card_le_two_mul {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hr : 0 ≤ trioR A B C) (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) :
    B.card ≤ 2 * A.card := by
  by_contra hcon
  push Not at hcon
  have hsq := h.sq_le P hr hab hbc
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h.bad.1
  have d0 := delta_nonneg (trioR A B C) A B C
  have hcon' : 2 * (A.card : ℤ) + 1 ≤ B.card := by exact_mod_cast hcon
  generalize (A.card : ℤ) = a at *
  generalize (B.card : ℤ) = b at *
  generalize trioR A B C = r at *
  have k1 : (r + 3) * (a + b + r) ≤ a * (a + b + r) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have k2 : a * (a + b + r) ≤ a * (a + b + (a - 3)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k3 : (2 * a + 1) * (b - a - 2) ≤ b * (b - a - 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have k4 : (2 * a + 1) * (a - 1) ≤ (2 * a + 1) * (b - a - 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

theorem Extremal.card_lt_three_mul {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hr : 0 ≤ trioR A B C) (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) :
    (B.card : ℤ) < 3 * (trioR A B C + 3) := by
  by_contra hcon
  push Not at hcon
  have hsq := h.sq_le P hr hab hbc
  have hab' : (A.card : ℤ) ≤ B.card := by exact_mod_cast hab
  generalize (A.card : ℤ) = a at *
  generalize (B.card : ℤ) = b at *
  generalize trioR A B C = r at *
  have k1 : (r + 3) * (a + b + r) ≤ (r + 3) * (b + b + r) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k2 : 3 * (r + 3) * b ≤ b * b :=
    mul_le_mul_of_nonneg_right hcon (by linarith)
  have k3 : (r + 1) * (3 * (r + 3)) ≤ (r + 1) * b :=
    mul_le_mul_of_nonneg_left hcon (by linarith)
  nlinarith

end LowDensity

#print axioms LowDensity.Extremal.overlap_le
#print axioms LowDensity.Extremal.sq_le
#print axioms LowDensity.Extremal.card_le_two_mul
#print axioms LowDensity.Extremal.card_lt_three_mul
#print axioms LowDensity.Extremal.one_le_trioR
