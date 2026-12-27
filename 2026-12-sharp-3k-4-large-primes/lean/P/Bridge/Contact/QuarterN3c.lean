import P.Bridge.Contact.QuarterN3b

/-!
# 7.1–7.3, Prop. n3 for a circle model

From a circle model at four with counts `2, n, l` (`n, l ≥ 3`) and the trace pair bound for the
two larger cores, build the normalized data `N3D` (the two-arc core translated to
`[0, a] ∪ [t, t + b]`, `Y = B + p`, `W = −C`) with its right and left contact measures (from
`exists_contact_weights` and `exists_left_contact_weights`, matched to the sorted representations
used), and conclude by `N3D.false_of_contacts`.
-/

open Set Finset MeasureTheory
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

set_option linter.unusedSectionVars false

variable {N : ℝ} [hN : Fact (0 < N)]

/-- the next index, cyclically -/
def nxt {m : ℕ} (hm : 0 < m) (k : Fin m) : Fin m := ⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩

lemma nxt_val {m : ℕ} (hm : 0 < m) (k : Fin m) :
    (nxt hm k).1 = if k.1 + 1 < m then k.1 + 1 else 0 := by
  simp only [nxt]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : k.1 + 1 = m := by omega
    rw [this, Nat.mod_self]

lemma nxt_bij {m : ℕ} (hm : 0 < m) : Function.Bijective (nxt hm) := by
  refine Finite.injective_iff_bijective.1 fun x y h => ?_
  have h' := congrArg Fin.val h
  rw [nxt_val, nxt_val] at h'
  have hx := x.2
  have hy := y.2
  ext
  split_ifs at h' <;> omega

lemma coe_snext_nxt {m : ℕ} {s e : ℕ → ℝ} (hs : Sorted N m s e) (k : Fin m) :
    ((snext N m s k : ℝ) : AddCircle N) = ((s (nxt hs.pos k) : ℝ) : AddCircle N) := by
  unfold snext
  rw [nxt_val]
  split_ifs with h
  · rfl
  · rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- the sorted representations of `X` and of `−X` match: the left ends of `−X` are the negated
right ends of `X`, and conversely -/
lemma neg_match {m : ℕ} {s e s' e' : ℕ → ℝ} (hs : Sorted N m s e) (hs' : Sorted N m s' e')
    (hX : -(sunion N m s e) = sunion N m s' e') (hlen : ∀ k : Fin m, 2 * (e k - s k) < N)
    (hlen' : ∀ k : Fin m, 2 * (e' k - s' k) < N) :
    ∃ σ : Fin m ≃ Fin m, ∀ y : Fin m, ((s' y : ℝ) : AddCircle N) = ((-(e (σ y)) : ℝ) : AddCircle N) ∧
      ((e' y : ℝ) : AddCircle N) = ((-(s (σ y)) : ℝ) : AddCircle N) := by
  have mt : ∀ y : Fin m, ∃ x : Fin m,
      arc N (s' y) (e' y - s' y) = -(arc N (s x) (e x - s x)) := by
    refine family_match _ _ (fun x => ⟨isPreconnected_arc _ _, ⟨_, mem_arc_self _ _
      (by linarith [hs'.lt_se x x.2])⟩, isClosed_arc _ _⟩) (fun y => by
        rw [neg_arc]; exact ⟨isPreconnected_arc _ _, ⟨_, mem_arc_self _ _
          (by linarith [hs.lt_se y y.2])⟩, isClosed_arc _ _⟩) hs'.disjoint_arcs
      (fun y y' hyy => by
        show Disjoint _ _
        rw [← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg]
        exact (Set.disjoint_image_iff neg_injective).2 (hs.disjoint_arcs hyy)) ?_
    have := hX
    rw [sunion, sunion] at this
    rw [← this, Set.iUnion_neg]
  choose σ hσ using mt
  have inj : Function.Injective σ :=
    match_inj (G := fun x : Fin m => -(arc N (s x) (e x - s x))) hσ
      (fun x => ⟨_, mem_arc_self _ _ (by linarith [hs'.lt_se x x.2])⟩) hs'.disjoint_arcs
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 inj), fun y => ?_⟩
  have h := hσ y
  rw [neg_arc] at h
  have l1 := hs'.lt_se y y.2
  have l2 := hs.lt_se (σ y) (σ y).2
  obtain ⟨hl, hst⟩ := arc_ext_eq (by linarith) (by linarith) (hlen' y) (hlen (σ y)) h
  refine ⟨by rw [hst]; show _ = ((-(e (σ y)) : ℝ) : AddCircle N); congr 1; ring, ?_⟩
  show ((e' y : ℝ) : AddCircle N) = ((-(s (σ y)) : ℝ) : AddCircle N)
  have : e' y = s' y + (e' y - s' y) := by ring
  rw [this, AddCircle.coe_add, hst, hl, ← AddCircle.coe_add]
  congr 1; ring

/-- **the two-arc core, normalized**: after a translation, `[0, a] ∪ [t, t + b]` with
`0 < b ≤ a`, `a + b = 1`, `a < t < N − b` -/
lemma two_shape {m : ℕ} (hm : m = 2) {s e : ℕ → ℝ} (hs : Sorted N m s e) (hlen : ∑ k : Fin m, (e k - s k) = 1)
    {X : Set (AddCircle N)} (hX : X = sunion N m s e) :
    ∃ (iL iS : ℕ) (p a b t : ℝ), iL < m ∧ iS < m ∧ iL ≠ iS ∧ (∀ x : ℕ, x < m → x = iL ∨ x = iS) ∧
      p = s iL ∧ a = e iL - s iL ∧ b = e iS - s iS ∧ 0 < b ∧ b ≤ a ∧ a + b = 1 ∧ a < t ∧ t < N - b ∧
      ((s iS : ℝ) : AddCircle N) = ((p + t : ℝ) : AddCircle N) ∧
      ((-p : ℝ) : AddCircle N) +ᵥ X = arc N 0 a ∪ arc N t b := by
  subst hm
  rw [hX, sunion_two]
  have h0 := hs.lt_se 0 (by norm_num)
  have h1 := hs.lt_se 1 (by norm_num)
  have h01 := hs.lt_es 0 (by norm_num)
  have hw := hs.wrap
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at hlen
  simp only [show (2 - 1 : ℕ) = 1 from rfl] at hw
  rcases le_total (e 1 - s 1) (e 0 - s 0) with hle | hle
  · refine ⟨0, 1, s 0, e 0 - s 0, e 1 - s 1, s 1 - s 0, by norm_num, by norm_num, by norm_num,
      fun x hx => by omega, rfl, rfl, rfl, by linarith, hle, by linarith, by linarith, by linarith,
      by congr 1; ring, ?_⟩
    rw [vadd_set_union, vadd_arc_coe, vadd_arc_coe]
    congr 1
    · congr 1; ring
    · congr 1; ring
  · refine ⟨1, 0, s 1, e 1 - s 1, e 0 - s 0, s 0 + N - s 1, by norm_num, by norm_num, by norm_num,
      fun x hx => by omega, rfl, rfl, rfl, by linarith, hle, by linarith, by linarith, by linarith,
      ?_, ?_⟩
    · rw [show s 1 + (s 0 + N - s 1) = s 0 + N by ring, AddCircle.coe_add, AddCircle.coe_period,
        add_zero]
    · rw [vadd_set_union, vadd_arc_coe, vadd_arc_coe, union_comm]
      congr 1
      · congr 1; ring
      · apply arc_eq_of_coe_eq
        exact coe_eq_of_shift (d := -N) (by rw [AddCircle.coe_neg, AddCircle.coe_period, neg_zero])
          (by ring)

variable {F : FailSeq}

lemma sum_len_one' (M : CircleModel F) (hα : M.α = 1 / 4) (i : Fin 3) {m : ℕ} {s e : ℕ → ℝ}
    (hs : Sorted M.N m s e) (hA : -M.A i = sunion M.N m s e) :
    ∑ k : Fin m, (e k - s k) = 1 := by
  haveI : Fact (0 < M.N) := ⟨M.Npos⟩
  have hv := vol_one M hα i
  rw [← volume_neg, hA, hs.volume_sunion, ENNReal.ofReal_eq_one] at hv
  exact hv

lemma len_lt_half {N : ℝ} {m : ℕ} {s e : ℕ → ℝ} (hN4 : N = 4) (hs : Sorted N m s e)
    (hl : ∑ k : Fin m, (e k - s k) = 1) (k : Fin m) : 2 * (e k - s k) < N := by
  have := Finset.single_le_sum (f := fun k : Fin m => e k - s k)
    (fun k _ => by linarith [hs.lt_se k k.2]) (Finset.mem_univ k)
  rw [hl] at this; linarith

/-- **Prop. n3** for a circle model at four: counts `2, n, l` with `n, l ≥ 3` are impossible, given
the trace pair bound for the two larger cores -/
theorem n3_false (M : CircleModel F) (hα : M.α = 1 / 4) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (hi : M.cnt i = 2) (hj : 3 ≤ M.cnt j) (hk : 3 ≤ M.cnt k) (hP : PairOne M j k) :
    False := by
  classical
  haveI : Fact (0 < M.N) := ⟨M.Npos⟩
  have hN4 := N_eq_four M hα
  obtain ⟨s, e, hs, hX, lam, θ, hlam, hθ, -, -, hmarg⟩ := exists_contact_weights M
  obtain ⟨s', e', hs', hX', lam', θ', hlam', hθ', -, -, hmarg'⟩ := exists_left_contact_weights M
  have lsum : ∀ i', ∑ x : Fin (M.cnt i'), (e i' x - s i' x) = 1 := fun i' =>
    sum_len_one M hα i' (hs i') (hX i')
  have lsum' : ∀ i', ∑ x : Fin (M.cnt i'), (e' i' x - s' i' x) = 1 := fun i' =>
    sum_len_one' M hα i' (hs' i') (hX' i')
  have mt : ∀ i', ∃ σ : Fin (M.cnt i') ≃ Fin (M.cnt i'), ∀ y : Fin (M.cnt i'),
      ((s' i' y : ℝ) : AddCircle M.N) = ((-(e i' (σ y)) : ℝ) : AddCircle M.N) ∧
      ((e' i' y : ℝ) : AddCircle M.N) = ((-(s i' (σ y)) : ℝ) : AddCircle M.N) := fun i' =>
    neg_match (hs i') (hs' i') (by rw [← hX i', hX' i']) (len_lt_half hN4 (hs i') (lsum i'))
      (len_lt_half hN4 (hs' i') (lsum' i'))
  choose σ hσ using mt
  obtain ⟨iL, iS, p, a, b, t, hiL, hiS, hLS, hcases, hp, ha, hb, hb0, hba, hab, ht1, ht2, hst, hA⟩ :=
    two_shape hi (hs i) (lsum i) (hX i)
  -- the contact sums
  have csum : ∀ c : RContact (N := M.N) M.cnt e,
      ((e i (c.1 i) + e j (c.1 j) + e k (c.1 k) : ℝ) : AddCircle M.N) = 0 := fun c => by
    have := c.2; rwa [sum_fin3_perm hij hjk hik] at this
  have csum' : ∀ c : RContact (N := M.N) M.cnt e',
      ((e' i (c.1 i) + e' j (c.1 j) + e' k (c.1 k) : ℝ) : AddCircle M.N) = 0 := fun c => by
    have := c.2; rwa [sum_fin3_perm hij hjk hik] at this
  -- the right end of a component of the two-arc core
  have endA : ∀ x : Fin (M.cnt i), ((e i x - p : ℝ) : AddCircle M.N) =
      ((if decide (x.1 = iL) then a else t + b : ℝ) : AddCircle M.N) := by
    intro x
    rcases hcases x.1 x.2 with h | h
    · simp only [h, decide_true, ↓reduceIte]; rw [ha, hp]
    · simp only [h, hLS.symm, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [show e i iS - p = (s i iS - p) + b by rw [hb]; ring, AddCircle.coe_add, AddCircle.coe_sub,
        hst, ← AddCircle.coe_sub, ← AddCircle.coe_add]
      congr 1; ring
  have startA : ∀ x : Fin (M.cnt i), ((s i x - p : ℝ) : AddCircle M.N) =
      ((if decide (x.1 = iL) then 0 else t : ℝ) : AddCircle M.N) := by
    intro x
    rcases hcases x.1 x.2 with h | h
    · simp only [h, decide_true, ↓reduceIte]; rw [hp, sub_self]
    · simp only [h, hLS.symm, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [AddCircle.coe_sub, hst, ← AddCircle.coe_sub]; congr 1; ring
  -- the normalized data
  let D : N3D M.N :=
    { A := ((-p : ℝ) : AddCircle M.N) +ᵥ M.A i
      Y := ((p : ℝ) : AddCircle M.N) +ᵥ M.A j
      W := -M.A k
      KY := ((p : ℝ) : AddCircle M.N) +ᵥ M.K j
      KW := -M.K k
      hN := hN4
      a := a
      b := b
      t := t
      hb := hb0
      hba := hba
      hab := hab
      ht1 := ht1
      ht2 := ht2
      hA := hA
      n := M.cnt j
      l := M.cnt k
      sY := fun x => s j x + p
      eY := fun x => e j x + p
      sW := s' k
      eW := e' k
      hsY := (hs j).shift p
      hsW := hs' k
      hY := by rw [sunion_shift, hX j]
      hW := hX' k
      lenY := by simp only [add_sub_add_right_eq_sub]; exact lsum j
      lenW := lsum' k
      n3 := hj
      l3 := hk
      R1 := by
        rw [vadd_add_vadd, ← AddCircle.coe_add, neg_add_cancel, AddCircle.coe_zero, zero_vadd,
          M.sumEq i j k hij hjk hik, interior_neg']
      R2 := by
        rw [sub_eq_add_neg, neg_vadd_set', AddCircle.coe_neg, neg_neg, add_vadd_comm, ← neg_add,
          M.sumEq k i j hik.symm hij hjk.symm, Set.compl_neg, neg_neg, interior_vadd, vadd_set_compl]
      KYA := by
        rw [vadd_add_vadd, ← AddCircle.coe_add, add_neg_cancel, AddCircle.coe_zero, zero_vadd,
          M.traceEq' j i k hij.symm hik hjk, interior_neg']
      KWA := by
        rw [sub_eq_add_neg, neg_vadd_set', AddCircle.coe_neg, neg_neg, add_vadd_comm, ← neg_add,
          M.traceEq' k i j hik.symm hij hjk.symm, Set.compl_neg, neg_neg, interior_vadd, vadd_set_compl]
      pair := by
        intro σ' τ ℓ₁ ℓ₂ h ⟨h1, h2⟩
        refine hP (-p + σ') (-(τ + ℓ₂)) ℓ₁ ℓ₂ h ⟨fun x hx => ?_, fun x hx => ?_⟩
        · have := h1 ⟨x, hx, rfl⟩
          rw [← vadd_arc_coe]
          refine ⟨_, this, ?_⟩
          show ((-p : ℝ) : AddCircle M.N) + (((p : ℝ) : AddCircle M.N) + x) = x
          rw [AddCircle.coe_neg]; abel
        · have := h2 (Set.mem_neg.2 (by rwa [neg_neg]) : -x ∈ -M.K k)
          rw [← neg_arc]
          exact Set.mem_neg.2 this
      aper := by
        intro s0 hs0
        have h := congrArg (fun S => -S) hs0
        simp only [neg_vadd_set', neg_neg] at h
        exact neg_eq_zero.1 (M.aperiodicA k (-s0) h)
      aperY := by
        intro s0 hs0
        apply M.aperiodicA j
        calc s0 +ᵥ M.A j = ((-p : ℝ) : AddCircle M.N) +ᵥ
              (s0 +ᵥ (((p : ℝ) : AddCircle M.N) +ᵥ M.A j)) := by
              rw [vadd_vadd, vadd_vadd, AddCircle.coe_neg]; congr 1; abel
          _ = M.A j := by rw [hs0, vadd_vadd, ← AddCircle.coe_add, neg_add_cancel, AddCircle.coe_zero,
              zero_vadd] }
  -- indices
  let nx : Fin (M.cnt k) ≃ Fin (M.cnt k) := Equiv.ofBijective (nxt (hs' k).pos) (nxt_bij _)
  let ρ : Fin (M.cnt k) → Fin (M.cnt k) := fun w => nx.symm ((σ k).symm w)
  have hρ : ∀ w, ((snext M.N (M.cnt k) (s' k) (ρ w) : ℝ) : AddCircle M.N) =
      ((-(e k w) : ℝ) : AddCircle M.N) := by
    intro w
    rw [coe_snext_nxt (hs' k)]
    have : nxt (hs' k).pos (ρ w) = (σ k).symm w := nx.apply_symm_apply _
    rw [this, (hσ k _).1, Equiv.apply_symm_apply]
  have hθ1 : ∀ i', 0 < 1 + θ i' := fun i' => by linarith [hθ i']
  have hθ1' : ∀ i', 0 < 1 + θ' i' := fun i' => by linarith [hθ' i']
  let iLf : Fin (M.cnt i) := ⟨iL, hiL⟩
  let iSf : Fin (M.cnt i) := ⟨iS, hiS⟩
  have hlong : ∀ x : Fin (M.cnt i), decide (x.1 = iL) = true ↔ x = iLf := fun x => by
    simp [iLf, Fin.ext_iff]
  have hshort : ∀ x : Fin (M.cnt i), decide (x.1 = iL) = false ↔ x = iSf := fun x => by
    rcases hcases x.1 x.2 with h | h
    · simp [h, iSf, Fin.ext_iff, hLS]
    · simp [h, iSf, Fin.ext_iff, hLS.symm]
  -- the right contacts
  let R : RC D :=
    { T := RContact (N := M.N) M.cnt e
      lam := lam
      nonneg := hlam
      μ := 1 + θ j
      μW := 1 + θ k
      ν := 1 + θ i
      μpos := hθ1 j
      hμ := by
        show ((M.cnt j : ℕ) : ℝ) * (1 + θ j) = (M.cnt k : ℝ) * (1 + θ k)
        rw [← total_mass _ lam θ hmarg j, total_mass _ lam θ hmarg k]
      pY := fun c => c.1 j
      pW := fun c => ρ (c.1 k)
      long := fun c => decide ((c.1 i).1 = iL)
      mY := fun x => hmarg j x
      mW := fun r => by
        rw [← hmarg k (σ k (nx r))]
        congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ρ, Equiv.symm_apply_eq]
      mL := by
        rw [← hmarg i iLf]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlong _
      mS := by
        rw [← hmarg i iSf]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hshort _
      end_eq := fun c => by
        show ((e j (c.1 j) + p + (if decide ((c.1 i).1 = iL) then a else t + b) : ℝ) : AddCircle M.N) =
          ((snext M.N (M.cnt k) (s' k) (ρ (c.1 k)) : ℝ) : AddCircle M.N)
        have h1 : ((e j (c.1 j) + p + (e i (c.1 i) - p) : ℝ) : AddCircle M.N) =
            ((-(e k (c.1 k)) : ℝ) : AddCircle M.N) := by
          rw [show e j (c.1 j) + p + (e i (c.1 i) - p) =
            (e i (c.1 i) + e j (c.1 j) + e k (c.1 k)) + -(e k (c.1 k)) by ring, AddCircle.coe_add,
            csum c, zero_add]
        rw [hρ, ← h1]
        simp only [AddCircle.coe_add]
        rw [endA] }
  -- the left contacts
  let L : LC D :=
    { T := RContact (N := M.N) M.cnt e'
      lam := lam'
      nonneg := hlam'
      μ := 1 + θ' j
      μW := 1 + θ' k
      ν := 1 + θ' i
      μpos := hθ1' j
      hμ := by
        show ((M.cnt j : ℕ) : ℝ) * (1 + θ' j) = (M.cnt k : ℝ) * (1 + θ' k)
        rw [← total_mass _ lam' θ' hmarg' j, total_mass _ lam' θ' hmarg' k]
      pY := fun c => σ j (c.1 j)
      pW := fun c => c.1 k
      long := fun c => decide ((σ i (c.1 i)).1 = iL)
      mY := fun x => by
        rw [← hmarg' j ((σ j).symm x)]; congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.eq_symm_apply]
      mW := fun r => hmarg' k r
      mL := by
        rw [← hmarg' i ((σ i).symm iLf)]; congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.eq_symm_apply]; exact hlong _
      mS := by
        rw [← hmarg' i ((σ i).symm iSf)]; congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.eq_symm_apply]; exact hshort _
      end_eq := fun c => by
        show ((s j (σ j (c.1 j)) + p + (if decide ((σ i (c.1 i)).1 = iL) then 0 else t) : ℝ) :
          AddCircle M.N) = ((e' k (c.1 k) : ℝ) : AddCircle M.N)
        have h1 : ((s j (σ j (c.1 j)) + p + (s i (σ i (c.1 i)) - p) : ℝ) : AddCircle M.N) =
            ((e' k (c.1 k) : ℝ) : AddCircle M.N) := by
          have c0 := csum' c
          have e1 := (hσ i (c.1 i)).2
          have e2 := (hσ j (c.1 j)).2
          rw [show s j (σ j (c.1 j)) + p + (s i (σ i (c.1 i)) - p) =
            -(-(s i (σ i (c.1 i)))) + -(-(s j (σ j (c.1 j)))) by ring]
          simp only [AddCircle.coe_add, AddCircle.coe_neg] at c0 e1 e2 ⊢
          rw [← e1, ← e2, eq_comm, ← sub_eq_zero,
            show ∀ A B C : AddCircle M.N, C - (-A + -B) = A + B + C from fun A B C => by abel]
          exact c0
        rw [← h1]
        simp only [AddCircle.coe_add]
        rw [startA] }
  exact D.false_of_contacts R L

/-- the ratio bound `l/m + l/n ≤ 3` for counts `2, 2, c`: `c ≤ 3` -/
lemma third_le_three (M : CircleModel F) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : M.cnt i = 2) (hj : M.cnt j = 2) : M.cnt k ≤ 3 := by
  obtain ⟨s, e, -, -, lam, θ, -, hθ, hsum, -, hmarg⟩ := exists_contact_weights M
  have hm := total_mass _ lam θ hmarg
  have h1 := (hm i).symm.trans (hm k)
  have h2 := (hm j).symm.trans (hm k)
  rw [hi] at h1
  rw [hj] at h2
  have hs : θ i + θ j + θ k ≤ 1 := by
    have := sum_fin3_perm (f := θ) hij hjk hik
    rw [Fin.sum_univ_three] at this; linarith
  have hk0 := hθ k
  have hc : (0 : ℝ) ≤ M.cnt k := Nat.cast_nonneg _
  have : (M.cnt k : ℝ) ≤ 3 := by
    push_cast at h1 h2
    nlinarith [mul_nonneg hc hk0, hθ i, hθ j]
  exact_mod_cast this

/-- **7.1–7.3** (`cnt_ne_two`): at four no core has exactly two arcs, given the trace pair bound
`PairOne` for every pair of distinct cores (finding 2) -/
theorem cnt_ne_two'' (M : CircleModel F) (hα : M.α = 1 / 4) (hS : NoSemicircles M)
    (hP : ∀ i j : Fin 3, i ≠ j → PairOne M i j) (i : Fin 3) : M.cnt i ≠ 2 := by
  intro hi
  obtain ⟨j, k, hij, hjk, hik⟩ : ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have gj := cnt_ge_two' M hα hS j
  have gk := cnt_ge_two' M hα hS k
  by_cases h3j : 3 ≤ M.cnt j
  · by_cases h3k : 3 ≤ M.cnt k
    · exact n3_false M hα hij hjk hik hi h3j h3k (hP j k hjk)
    · have hk2 : M.cnt k = 2 := by omega
      have hj3 : M.cnt j = 3 := by have := third_le_three M hik hjk.symm hij hi hk2; omega
      exact l3_false M hα hS hik hjk.symm hij hi hk2 hj3 (hP i k hik)
  · have hj2 : M.cnt j = 2 := by omega
    by_cases h3k : 3 ≤ M.cnt k
    · have hk3 : M.cnt k = 3 := by have := third_le_three M hij hjk hik hi hj2; omega
      exact l3_false M hα hS hij hjk hik hi hj2 hk3 (hP i j hij)
    · exact l2_false M hα hS hij hjk hik hi hj2 (by omega)

/-- **9.5** (`at_four`) from §8, with the trace pair bound for every pair (finding 2) -/
theorem at_four_pair (hQ : QuarterTheoremSmall) (M : CircleModel F) (hα : M.α = 1 / 4)
    (hS : NoSemicircles M) (hP : ∀ i j : Fin 3, i ≠ j → PairOne M i j)
    (hT : ¬ (M.cnt 0 = 3 ∧ M.cnt 1 = 3 ∧ M.cnt 2 = 3 ∧
      (∃ t : AddCircle M.N, M.A 1 = t +ᵥ M.A 0) ∧ ∃ t : AddCircle M.N, M.A 2 = t +ᵥ M.A 0)) :
    False :=
  at_four_of hQ rational_approx' M hα
    (fun i => by have := cnt_ge_two' M hα hS i; have := cnt_ne_two'' M hα hS hP i; omega) hT hS

end BridgePlan.Contact
