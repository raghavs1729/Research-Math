import P.S45.Cover
import P.Poly.ReducedWidth
import P.Linalg.MatchedMin

/-!
# S45/Lower — B5.2 = (8): `w(f_l) > 1 − 2a` for at least two lists

* `res l` restricts a polynomial to the variables of list `l`; `width_res` compares width
  with the one of the reduced-width lemma (`CirclePlan.Poly.ReducedWidth.one_sub_two_mul_lt_width`).
* `lower_width_list` — (8) for a list whose dilate by `d` fits no arc of length `1 − 2a`, from the
  corrected (6), (7).
* `two_lists_not_fit` — at least two lists qualify (rectification, hypothesis `RectLeast`, B1.4).
* `lower_width_of` — B5.2 from `CoverConclusion`.

`a < 1/3` is the scalar consequence PROOF.md l.163 (`4a − 1 ≤ a/2`).
-/

open MvPolynomial Set Pointwise
open CirclePlan CirclePlan.Poly.Window
open CirclePlan.Poly.ReducedWidth (xWeight wt)

noncomputable section

namespace Circle

/-! ### Cyclic permutation of the lists -/

namespace Trio

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

/-- `(A, B, C) ↦ (B, C, A)` -/
def cyc : Trio m₂ m₃ m₁ := ⟨T.B, T.C, T.A⟩

theorem cyc_strict (h : T.Strict) : T.cyc.Strict := by
  obtain ⟨⟨h1, h2, h3⟩, d1, d2, d3⟩ := h
  have e : ∀ X Y Z : Set 𝕋, Y + Z + X = X + Y + Z := fun X Y Z => by
    rw [add_comm (Y + Z) X, add_assoc]
  have hd : T.cyc.deficit = T.deficit := by simp only [deficit, cyc]; ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [cyc]; rw [e]; exact h3
  · simp only [cyc]; rw [e]; exact h1
  · simp only [cyc]; rw [e]; exact h2
  all_goals rwa [hd]

theorem good_of_cyc (h : T.cyc.Good) : T.Good := by
  have hd : T.cyc.deficit = T.deficit := by simp only [deficit, cyc]; ring
  obtain ⟨k, hk, h1, h2, h3⟩ := h
  rw [hd] at h1 h2 h3
  exact ⟨k, hk, h3, h1, h2⟩

end Trio

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- at least two lists do not fit an arc of length `1 − 2a` after dilation by `d` -/
theorem two_lists_not_fit (hrect : RectLeast) (MM : MatchedMinimum m₁ m₂ m₃) {d : ℕ} (hd : 0 < d) :
    ∃ l l' : Fin 3, l ≠ l' ∧ ¬ InArc (dil d (MM.T.listSet l)) (1 - 2 * MM.T.A.mass) ∧
      ¬ InArc (dil d (MM.T.listSet l')) (1 - 2 * MM.T.A.mass) := by
  obtain ⟨h₁, h₂, h₃, hS, hG, -⟩ := MM.minimal
  have hq := MM.quarter_lt
  have hlt : 1 - 2 * MM.T.A.mass + (1 - 2 * MM.T.A.mass) < 1 := by linarith
  have h01 := fun p q => hG (hrect MM.T h₁ h₂ hS d hd _ _ hlt p q)
  have h12 := fun p q => hG (MM.T.good_of_cyc
    (hrect MM.T.cyc h₂ h₃ (MM.T.cyc_strict hS) d hd _ _ hlt p q))
  have h20 := fun p q => hG (MM.T.good_of_cyc (MM.T.cyc.good_of_cyc
    (hrect MM.T.cyc.cyc h₃ h₁ (MM.T.cyc.cyc_strict (MM.T.cyc_strict hS)) d hd _ _ hlt p q)))
  by_cases c0 : InArc (dil d (MM.T.listSet 0)) (1 - 2 * MM.T.A.mass)
  · exact ⟨1, 2, by decide, h01 c0, fun h => h20 h c0⟩
  · by_cases c1 : InArc (dil d (MM.T.listSet 1)) (1 - 2 * MM.T.A.mass)
    · exact ⟨0, 2, by decide, c0, h12 c1⟩
    · exact ⟨0, 1, by decide, c0, c1⟩

/-- the points of list `l` in terms of the lifted endpoints -/
theorem mem_listSet (T : Trio m₁ m₂ m₃) {l : Fin 3} {x : 𝕋} (hx : x ∈ T.listSet l) :
    ∃ a : Idx m₁ m₂ m₃, listOf a = l ∧ ∃ s ∈ Icc (T.startOf a) (T.endOf a), (s : 𝕋) = x := by
  fin_cases l
  · obtain ⟨i, s, hs, h⟩ := mem_iUnion.1 (show x ∈ T.A.toSet from hx)
    exact ⟨Sum.inl i, rfl, s, hs, h⟩
  · obtain ⟨i, s, hs, h⟩ := mem_iUnion.1 (show x ∈ T.B.toSet from hx)
    exact ⟨Sum.inr (Sum.inl i), rfl, s, hs, h⟩
  · obtain ⟨i, s, hs, h⟩ := mem_iUnion.1 (show x ∈ T.C.toSet from hx)
    exact ⟨Sum.inr (Sum.inr i), rfl, s, hs, h⟩

/-- the indices of list `l` -/
abbrev LV (m₁ m₂ m₃ : ℕ) (l : Fin 3) := {a : Idx m₁ m₂ m₃ // listOf a = l}

theorem hfit_of_not_inArc (T : Trio m₁ m₂ m₃) (l : Fin 3) (d : ℕ) (L : ℝ)
    (h : ¬ InArc (dil d (T.listSet l)) L) (t : ℝ) (κ : LV m₁ m₂ m₃ l → ℤ) :
    ∃ v : LV m₁ m₂ m₃ l, ¬ (t ≤ κ v + d * T.startOf v ∧ κ v + d * T.endOf v ≤ t + L) := by
  by_contra hn
  push Not at hn
  apply h
  refine ⟨t, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, s, hs, rfl⟩ := mem_listSet T hx
  obtain ⟨h1, h2⟩ := hn ⟨a, ha⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨κ ⟨a, ha⟩ + d * s, ⟨?_, ?_⟩, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hs.1 hd0]
  · linarith [mul_le_mul_of_nonneg_left hs.2 hd0]
  · have : ((κ ⟨a, ha⟩ + d * s : ℝ) : 𝕋) = ((d • s + κ ⟨a, ha⟩ • (1 : ℝ) : ℝ) : 𝕋) := by
      congr 1; simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one]; ring
    show ((κ ⟨a, ha⟩ + d * s : ℝ) : 𝕋) = d • (s : 𝕋)
    rw [this, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero,
      AddCircle.coe_nsmul]

/-! ### Restriction to one list -/

open Classical in
/-- restriction of a polynomial in `x` to the variables of list `l` -/
def res0 (l : Fin 3) : MvPolynomial (Idx m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (LV m₁ m₂ m₃ l) ℂ :=
  aeval fun a => if h : listOf a = l then X ⟨a, h⟩ else 0

open Classical in
/-- restriction of a polynomial in `(w, x)` to `w` and the variables of list `l` -/
def res (l : Fin 3) : Pwx m₁ m₂ m₃ →ₐ[ℂ] MvPolynomial (Option (LV m₁ m₂ m₃ l)) ℂ :=
  aeval fun o => o.elim (X none) fun a => if h : listOf a = l then X (some ⟨a, h⟩) else 0

/-- the inclusion of variables -/
def inc (l : Fin 3) : Option (LV m₁ m₂ m₃ l) → ZX m₁ m₂ m₃ := Option.map Subtype.val

theorem inc_injective (l : Fin 3) : Function.Injective (inc (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) :=
  Option.map_injective Subtype.val_injective

theorem rename_res {l : Fin 3} {p : Pwx m₁ m₂ m₃} (h : OnlyList l p) :
    rename (inc l) (res l p) = p := by
  have := hom_congr_vars (f₁ := ((rename (inc l)).comp (res l)).toRingHom) (f₂ := RingHom.id _)
    (p₁ := p) (p₂ := p) (by ext; simp [res]) (fun i hi _ => by
      obtain ⟨s, hs, hsi⟩ := (mem_vars_iff_mem_support i).1 hi
      rcases i with _ | a
      · simp [res, inc]
      · have ha := h s hs a (Finsupp.mem_support_iff.1 hsi)
        simp [res, inc, ha]) rfl
  exact this

theorem atOne_res (l : Fin 3) (p : Pwx m₁ m₂ m₃) :
    CirclePlan.Poly.ReducedWidth.atOne (res l p) = res0 l (atOne p) := by
  rw [atOne_eq]
  induction p using MvPolynomial.induction_on with
  | C a => simp [res, res0, CirclePlan.Poly.ReducedWidth.atOne]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    have ho : CirclePlan.Poly.ReducedWidth.atOne (res l (X o : Pwx m₁ m₂ m₃)) =
        res0 l (CirclePlan.Poly.ReducedWidth.atOne (X o)) := by
      rcases o with _ | a
      · simp [res]
      · by_cases h : listOf a = l <;> simp [res, res0, h]
    rw [map_mul (res l), map_mul, map_mul CirclePlan.Poly.ReducedWidth.atOne p, map_mul (res0 l),
      hp, ho]

theorem res0_uPoly (l : Fin 3) :
    res0 l (uPoly l : MvPolynomial (Idx m₁ m₂ m₃) ℂ) = ∑ v : LV m₁ m₂ m₃ l, X v := by
  classical
  rw [uPoly, map_sum, Finset.sum_subtype (p := fun a => listOf a = l) _ (by simp)]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [res0, v.2]

theorem wt_inc (l : Fin 3) (d : ℕ) (p : Idx m₁ m₂ m₃ → ℝ) (o : Option (LV m₁ m₂ m₃ l)) :
    wt d p (inc l o) = wt d (fun v : LV m₁ m₂ m₃ l => p v) o := by
  rcases o with _ | v <;> rfl

theorem weight_mapDomain (l : Fin 3) (d : ℕ) (p : Idx m₁ m₂ m₃ → ℝ)
    (s : Option (LV m₁ m₂ m₃ l) →₀ ℕ) : Finsupp.weight (wt d p) (Finsupp.mapDomain (inc l) s) =
      Finsupp.weight (wt d fun v : LV m₁ m₂ m₃ l => p v) s := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj (inc_injective l)]
  simp only [wt_inc]

theorem width_res (T : Trio m₁ m₂ m₃) (d : ℕ) {l : Fin 3} {p : Pwx m₁ m₂ m₃} (h : OnlyList l p)
    (hp : p ≠ 0) : CirclePlan.Poly.ReducedWidth.width d (fun v : LV m₁ m₂ m₃ l => T.startOf v)
      (fun v : LV m₁ m₂ m₃ l => T.endOf v) (res l p) = width T d p := by
  classical
  have hr := rename_res h
  have hq : res l p ≠ 0 := fun h0 => hp (by rw [← hr, h0, map_zero])
  have hsup : ∀ s, s ∈ p.support ↔ ∃ t ∈ (res l p).support, s = Finsupp.mapDomain (inc l) t := by
    intro s
    conv_lhs => rw [← hr, support_rename_of_injective (inc_injective l)]
    simp [eq_comm]
  have key : ∀ w w', (∀ t : Option (LV m₁ m₂ m₃ l) →₀ ℕ,
      Finsupp.weight w (Finsupp.mapDomain (inc l) t) = Finsupp.weight w' t) →
      topWeight w p hp = topWeight w' (res l p) hq := by
    intro w w' hw
    apply le_antisymm
    · obtain ⟨s, hs, hse⟩ := exists_topWeight w hp
      obtain ⟨t, ht, rfl⟩ := (hsup s).1 hs
      rw [← hse, hw]; exact weight_le_topWeight w' hq ht
    · obtain ⟨t, ht, hte⟩ := exists_topWeight w' hq
      rw [← hte, ← hw]
      exact weight_le_topWeight w hp ((hsup _).2 ⟨t, ht, rfl⟩)
  rw [CirclePlan.Poly.ReducedWidth.width_of_ne_zero hq, width_eq T d hp, hi, lo, lowW, lowW,
    key _ _ (weight_mapDomain l d T.endOf), key (-wt d T.startOf)
      (-wt d fun v : LV m₁ m₂ m₃ l => T.startOf v) fun t => by
        rw [weight_neg, weight_neg, weight_mapDomain]]

theorem res_homog {l : Fin 3} {p : Pwx m₁ m₂ m₃} (h : OnlyList l p) (hh : HomogX p) :
    ∃ n, IsWeightedHomogeneous xWeight (res l p) n := by
  classical
  obtain ⟨n, hn⟩ := hh
  refine ⟨n, fun t ht => ?_⟩
  have hs : Finsupp.mapDomain (inc l) t ∈ p.support := by
    rw [← rename_res h, support_rename_of_injective (inc_injective l)]
    exact Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.2 ht)
  rw [← hn _ hs]
  have e : ∀ s : ZX m₁ m₂ m₃ →₀ ℕ, ∑ a, s (some a) = Finsupp.weight xWeight s := fun s => by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp), Fintype.sum_option]
    simp [xWeight]
  rw [e, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (inc_injective l)]
  refine Finsupp.sum_congr fun o _ => ?_
  rcases o with _ | v <;> rfl

theorem res0_ne_zero {l : Fin 3} {p : Pwx m₁ m₂ m₃} (h : OnlyList l p) (hp : atOne p ≠ 0) :
    res0 l (atOne p) ≠ 0 := by
  intro h0
  apply hp
  have : rename Subtype.val (res0 l (atOne p)) = atOne p := by
    have hs : SL l (atOne p) := atOne_onlyList h
    exact hom_congr_vars (f₁ := ((rename Subtype.val).comp (res0 l)).toRingHom) (f₂ := RingHom.id _)
      (p₁ := atOne p) (p₂ := atOne p) (by ext; simp [res0])
      (fun i hi _ => by simp [res0, hs.vars hi]) rfl
  rw [← this, h0, map_zero]

/-- **(8)** for one list -/
theorem lower_width_list (T : Trio m₁ m₂ m₃) {a : ℝ} (ha : a < 1 / 3) (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (h₃ : 0 < m₃) {d : ℕ} {l : Fin 3} (hfit : ¬ InArc (dil d (T.listSet l)) (1 - 2 * a))
    {F : Pwx m₁ m₂ m₃} (hF : OnlyList l F) (hFp : LaurentPrimitive F) (hFh : HomogX F)
    (hF0 : F ≠ 0) (h6 : Eq6 T a d l F) : 1 - 2 * a < width T d F := by
  classical
  obtain ⟨n, D, e, c, hc, hD, -, ⟨B, hB⟩, heq, hw⟩ := h6
  have hD0 : ∀ j, D j ≠ 0 := fun j => (hD j).2.1.ne_zero
  have hDP : OnlyList l (∏ j, D j) := by
    intro s hs v hv
    have hv' : some v ∈ (∏ j, D j).vars :=
      (mem_vars_iff_mem_support _).2 ⟨s, hs, Finsupp.mem_support_iff.2 hv⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (vars_prod D hv')
    obtain ⟨t, ht, htv⟩ := (mem_vars_iff_mem_support _).1 hj
    exact (hD j).1 t ht v (Finsupp.mem_support_iff.1 htv)
  obtain ⟨nF, hnF⟩ := res_homog hF hFh
  choose nD hnD using fun j => res_homog (hD j).1 (hD j).2.2.2
  have hu := uPoly_ne_zero h₁ h₂ h₃ l
  have hBD : B * ∏ j, atOne (D j) ^ (-e j).toNat = C c * ∏ j, atOne (D j) ^ (e j).toNat := by
    apply mul_left_cancel₀ hu
    rw [← mul_assoc, ← hB, heq, mul_assoc]
  rw [← width_res T d hF hF0]
  refine CirclePlan.Poly.ReducedWidth.one_sub_two_mul_lt_width d
    (fun v : LV m₁ m₂ m₃ l => T.startOf v) (fun v : LV m₁ m₂ m₃ l => T.endOf v)
    (fun v => start_le_end T v) a ha (hfit_of_not_inArc T l d _ hfit) (res l F)
    (fun j => res l (D j)) e c (res0 l B) nF nD hnF hnD ?_ ?_ ?_ ?_ ?_
  · rw [atOne_res]; exact res0_ne_zero hF (atOne_ne_zero hFp)
  · intro j; rw [atOne_res]; exact res0_ne_zero (hD j).1 (atOne_ne_zero (hD j).2.2.1)
  · rw [atOne_res, hB, map_mul, res0_uPoly]
  · have hC : res0 l (C c : MvPolynomial (Idx m₁ m₂ m₃) ℂ) = C c := by simp [res0]
    have := congrArg (res0 l) hBD
    simpa only [map_mul, map_prod, map_pow, hC, atOne_res] using this
  · rw [← map_prod, width_res T d hDP (Finset.prod_ne_zero_iff.2 fun j _ => hD0 j)]
    exact hw

/-- **B5.2 = (8)** from the conclusion of B4.13–B4.18 and rectification (B1.4) -/
theorem lower_width_of (hrect : RectLeast) (MM : MatchedMinimum m₁ m₂ m₃) (ha : MM.T.A.mass < 1 / 3)
    {f : Fin 3 → Pwx m₁ m₂ m₃} {d : ℕ} (hc : CoverConclusion MM.T MM.T.A.mass f d) :
    ∃ l l' : Fin 3, l ≠ l' ∧ 1 - 2 * MM.T.A.mass < width MM.T 1 (f l) ∧
      1 - 2 * MM.T.A.mass < width MM.T 1 (f l') := by
  obtain ⟨h₁, h₂, h₃, -⟩ := MM.minimal
  obtain ⟨hd, hF⟩ := hc
  obtain ⟨l, l', hll, hl, hl'⟩ := two_lists_not_fit hrect MM hd
  have key : ∀ l, ¬ InArc (dil d (MM.T.listSet l)) (1 - 2 * MM.T.A.mass) →
      1 - 2 * MM.T.A.mass < width MM.T 1 (f l) := fun l hl => by
    obtain ⟨F, h1, h2, h3, h4, -, h5, h6⟩ := hF l
    rw [← h5]
    exact lower_width_list MM.T ha h₁ h₂ h₃ hl h1 h3 h4 h2.ne_zero h6
  exact ⟨l, l', hll, key l hl, key l' hl'⟩

end S45

end Circle
