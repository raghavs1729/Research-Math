import P.S45.SepHInv
import P.S45.Separate
import P.S45.CoverGrid

/-!
# S45/SepHSingle — prop:w2-sep (c): no factor of `S_*` involves two lists

Source: w2-a7.tex l.771–778 (`prop:w2-sep` (c) and its proof). B4.16 is proved in `S45/Separate.lean` for the
`CoverData`. Its proof uses only the fields collected in **`SplitData`** below: `S(1,x) = u₀u₁u₂` (`spec`),
`𝒲(∏ D_j) < a`, single-list `F_l`, irreducible pairwise distinct `D_j` with nonzero exponents. The proof is copied
here verbatim for `SplitData` (`SplitData.exists_list`).

**`singleListAt_of`**: `SingleListAt inp` from `SepInputs` with `NormGridHyp` and the three section-4 inputs
(`TangentGraphInput`, `ActiveGraphInput`, `PolarE`). For a lowest-terms representation, `SplitData` is built from the
irreducible factors involving `x` of `Num₁·Den`:
* `spec` from `ChartAtOne`;
* `𝒲 < a` from `sepBQ_of` and `width_lt_of_sepBQ`.
-/

open MvPolynomial Finsupp
open CirclePlan.Poly CirclePlan.Poly.Window CirclePlan.Poly.ReducedWidth UniqueFactorizationMonoid

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

/-- the fields of `CoverData` used by B4.16 -/
structure SplitData (T : Trio m₁ m₂ m₃) (a : ℝ) where
  d : ℕ
  F : Fin 3 → Pwx m₁ m₂ m₃
  F_list : ∀ l, OnlyList l (F l)
  F_prim : ∀ l, LaurentPrimitive (F l)
  n : ℕ
  D : Fin n → Pwx m₁ m₂ m₃
  e : Fin n → ℤ
  e_ne : ∀ j, e j ≠ 0
  D_irr : ∀ j, Irreducible (D j)
  D_prim : ∀ j, LaurentPrimitive (D j)
  D_ne : ∀ j j', j ≠ j' → ¬ Associated (D j) (D j')
  spec : ∃ c : ℂ, c ≠ 0 ∧ (∏ l, atOne (F l)) * ∏ j, atOne (D j) ^ (e j).toNat =
    C c * (∏ l, uPoly l) * ∏ j, atOne (D j) ^ (-e j).toNat
  D_width : width T d (∏ j, D j) < a

variable {T : Trio m₁ m₂ m₃} {a : ℝ} (cd : SplitData T a)

/-- `M' = D² ∂_u∂_v log S` -/
def SplitData.M (u v : Idx m₁ m₂ m₃) : Pwx m₁ m₂ m₃ :=
  ∑ j, (cd.e j : Pwx m₁ m₂ m₃) * (∏ i ∈ Finset.univ.erase j, cd.D i) ^ 2 *
    hir (some u) (some v) (cd.D j)

theorem SplitData.D_ne_zero (j : Fin cd.n) : cd.D j ≠ 0 := (cd.D_irr j).ne_zero

/-- `M'(1, x) = 0` -/
theorem SplitData.atOne_M (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) {u v : Idx m₁ m₂ m₃}
    (huv : listOf u ≠ listOf v) : atOne (cd.M u v) = 0 := by
  set Db := fun j => atOne (cd.D j)
  have hDb : ∀ j, Db j ≠ 0 := fun j => atOne_ne_zero (cd.D_prim j)
  have hFb : ∀ l, atOne (cd.F l) ≠ 0 := fun l => atOne_ne_zero (cd.F_prim l)
  have hu := uPoly_ne_zero h₁ h₂ h₃
  obtain ⟨c, hc, hspec⟩ := cd.spec
  have h1 := congrArg (hlog u v) hspec
  rw [hlog_mul u v (Finset.prod_ne_zero_iff.2 fun l _ => hFb l)
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hDb j)),
    hlog_mul u v (mul_ne_zero (C_ne_zero.2 hc) (Finset.prod_ne_zero_iff.2 fun l _ => hu l))
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hDb j)),
    hlog_mul u v (C_ne_zero.2 hc) (Finset.prod_ne_zero_iff.2 fun l _ => hu l),
    hlog_prod u v _ _ (fun l _ => hFb l), hlog_prod u v _ _ (fun l _ => hu l),
    hlog_prod u v _ _ (fun j _ => pow_ne_zero _ (hDb j)),
    hlog_prod u v _ _ (fun j _ => pow_ne_zero _ (hDb j)),
    Finset.sum_eq_zero fun l _ => hlog_of_hir (hir_onlyList (atOne_onlyList (cd.F_list l)) huv),
    Finset.sum_eq_zero fun l _ => hlog_of_hir (hir_onlyList (uPoly_onlyList l) huv),
    hlog_of_hir (p := C c) (by simp [hir])] at h1
  simp only [zero_add] at h1
  have h2 : ∑ j, (cd.e j : FractionRing (MvPolynomial (Idx m₁ m₂ m₃) ℂ)) * hlog u v (Db j) = 0 := by
    have : ∀ j, (cd.e j : FractionRing (MvPolynomial (Idx m₁ m₂ m₃) ℂ)) * hlog u v (Db j) =
        hlog u v (Db j ^ (cd.e j).toNat) - hlog u v (Db j ^ (-cd.e j).toNat) := fun j => by
      rw [hlog_pow u v (hDb j), hlog_pow u v (hDb j), ← sub_mul]
      congr 1
      have := Int.toNat_sub_toNat_neg (cd.e j)
      exact_mod_cast congrArg (Int.cast (R := FractionRing (MvPolynomial (Idx m₁ m₂ m₃) ℂ))) this.symm
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib, h1, sub_self]
  apply (IsFractionRing.to_map_eq_zero_iff
    (K := FractionRing (MvPolynomial (Idx m₁ m₂ m₃) ℂ))).1
  have h3 : ∀ j, algebraMap _ (FractionRing (MvPolynomial (Idx m₁ m₂ m₃) ℂ))
      (atOne ((cd.e j : Pwx m₁ m₂ m₃) * (∏ i ∈ Finset.univ.erase j, cd.D i) ^ 2 *
        hir (some u) (some v) (cd.D j))) =
      algebraMap _ _ (∏ i, Db i) ^ 2 * ((cd.e j : FractionRing _) * hlog u v (Db j)) := fun j => by
    have hj := algMap_ne (hDb j)
    have e1 : atOne ((cd.e j : Pwx m₁ m₂ m₃) * (∏ i ∈ Finset.univ.erase j, cd.D i) ^ 2 *
        hir (some u) (some v) (cd.D j)) = (cd.e j : MvPolynomial _ ℂ) *
        (∏ i ∈ Finset.univ.erase j, Db i) ^ 2 * hir u v (Db j) := by
      rw [← atOne_hir]
      simp only [atOne_eq, map_mul, map_pow, map_prod, map_intCast, Db]
    rw [e1, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), hlog]
    simp only [map_mul, map_pow, map_intCast]
    field_simp
  have h4 : atOne (cd.M u v) = ∑ j, atOne ((cd.e j : Pwx m₁ m₂ m₃) *
      (∏ i ∈ Finset.univ.erase j, cd.D i) ^ 2 * hir (some u) (some v) (cd.D j)) := by
    simp only [atOne_eq, SplitData.M, map_sum]
  rw [h4, map_sum, Finset.sum_congr rfl fun j _ => h3 j, ← Finset.mul_sum, h2, mul_zero]

/-- `M' = 0` -/
theorem SplitData.M_eq_zero (ha : a ≤ 1 / 2) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    {u v : Idx m₁ m₂ m₃} (huv : listOf u ≠ listOf v) : cd.M u v = 0 := by
  classical
  have hne : u ≠ v := fun h => huv (h ▸ rfl)
  have hD0 : ∏ j, cd.D j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => cd.D_ne_zero j
  set l := lowW (lo T cd.d) _ hD0
  set h := topWeight (hi T cd.d) _ hD0
  have hw : h - l < a := by rw [← width_eq T cd.d hD0]; exact cd.D_width
  have hwin : InWin (lo T cd.d) (hi T cd.d) (l + l) (h + h)
      (X (some u) * X (some v) * cd.M u v) := by
    rw [SplitData.M, Finset.mul_sum]
    refine inWin_sum _ _ fun j _ => ?_
    have hE0 : ∏ i ∈ Finset.univ.erase j, cd.D i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => cd.D_ne_zero i
    have hp := Finset.prod_erase_mul Finset.univ cd.D (Finset.mem_univ j)
    have wE := inWin_self (lo := lo T cd.d) (hi := hi T cd.d) hE0
    have wD := inWin_hir T cd.d hne (inWin_self (lo := lo T cd.d) (hi := hi T cd.d) (cd.D_ne_zero j))
    have w1 := ((wE.mul wE).mul wD).C_mul (cd.e j : ℂ)
    have hl : l = lowW (lo T cd.d) _ hE0 + lowW (lo T cd.d) _ (cd.D_ne_zero j) := by
      rw [← lowW_mul]; exact lowW_congr hp.symm _ _
    have hh : h = topWeight (hi T cd.d) _ hE0 + topWeight (hi T cd.d) _ (cd.D_ne_zero j) := by
      rw [← topWeight_mul]
      have key : ∀ (q : Pwx m₁ m₂ m₃) (hq : q ≠ 0), q = ∏ i, cd.D i →
          h = topWeight (hi T cd.d) q hq := by rintro _ _ rfl; rfl
      exact key _ _ hp
    have hc : (C (cd.e j : ℂ) : Pwx m₁ m₂ m₃) = (cd.e j : Pwx m₁ m₂ m₃) := by simp
    rw [hc] at w1
    have heq : X (some u) * X (some v) * ((cd.e j : Pwx m₁ m₂ m₃) *
        (∏ i ∈ Finset.univ.erase j, cd.D i) ^ 2 * hir (some u) (some v) (cd.D j)) =
        (cd.e j : Pwx m₁ m₂ m₃) * ((∏ i ∈ Finset.univ.erase j, cd.D i) *
          (∏ i ∈ Finset.univ.erase j, cd.D i) *
          (X (some u) * X (some v) * hir (some u) (some v) (cd.D j))) := by ring
    rw [heq]
    exact w1.mono (by rw [hl]; linarith) (by rw [hh]; linarith)
  have h0 := eq_zero_of_inWin T cd.d hwin (by linarith) (by
    rw [atOne_eq, map_mul, ← atOne_eq, ← atOne_eq, cd.atOne_M h₁ h₂ h₃ huv, mul_zero])
  exact (mul_eq_zero.1 h0).resolve_left (mul_ne_zero (X_ne_zero _) (X_ne_zero _))

/-- **B4.16**: no factor of `S` involves two lists -/
theorem SplitData.not_two_lists (ha : a ≤ 1 / 2) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    {u v : Idx m₁ m₂ m₃} (huv : listOf u ≠ listOf v) (k : Fin cd.n)
    (hu : ∃ s ∈ (cd.D k).support, s (some u) ≠ 0) (hv : ∃ s ∈ (cd.D k).support, s (some v) ≠ 0) :
    False := by
  classical
  have hprime : Prime (cd.D k) := UniqueFactorizationMonoid.irreducible_iff_prime.1 (cd.D_irr k)
  have hM := cd.M_eq_zero ha h₁ h₂ h₃ huv
  rw [SplitData.M, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hM
  have hrest : cd.D k ∣ ∑ j ∈ Finset.univ.erase k, (cd.e j : Pwx m₁ m₂ m₃) *
      (∏ i ∈ Finset.univ.erase j, cd.D i) ^ 2 * hir (some u) (some v) (cd.D j) := by
    refine Finset.dvd_sum fun j hj => ?_
    have : cd.D k ∣ ∏ i ∈ Finset.univ.erase j, cd.D i := Finset.dvd_prod_of_mem _
      (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hj).1.symm, Finset.mem_univ k⟩)
    exact ((this.pow two_ne_zero).trans (pow_dvd_pow_of_dvd dvd_rfl 2) |>.mul_left _ |>.mul_right _)
  have hk : cd.D k ∣ (cd.e k : Pwx m₁ m₂ m₃) * (∏ i ∈ Finset.univ.erase k, cd.D i) ^ 2 *
      hir (some u) (some v) (cd.D k) := (dvd_add_left hrest).1 (hM ▸ dvd_zero _)
  have hint : ¬ cd.D k ∣ (cd.e k : Pwx m₁ m₂ m₃) := fun h => by
    have hun : IsUnit (cd.e k : Pwx m₁ m₂ m₃) := by
      have : (cd.e k : Pwx m₁ m₂ m₃) = C (cd.e k : ℂ) := by simp
      rw [this]
      exact (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 (cd.e_ne k))).map C
    exact hprime.not_isUnit (isUnit_of_dvd_unit h hun)
  rcases hprime.dvd_or_dvd hk with h | h
  · rcases hprime.dvd_or_dvd h with h | h
    · exact hint h
    · obtain ⟨i, hi, hdi⟩ := hprime.exists_mem_finset_dvd (hprime.dvd_of_dvd_pow h)
      exact cd.D_ne k i (Finset.mem_erase.1 hi).1.symm ((cd.D_irr k).associated_of_dvd (cd.D_irr i) hdi)
  · have h' : cd.D k ∣ pderiv (some u) (cd.D k) * pderiv (some v) (cd.D k) := by
      rw [hir] at h
      exact (dvd_sub_right (dvd_mul_right _ _)).1 h
    rcases hprime.dvd_or_dvd h' with h | h
    · exact not_dvd_pderiv hu h
    · exact not_dvd_pderiv hv h

/-- **B4.16**: every factor of `S` lies in one list -/
theorem SplitData.exists_list (ha : a ≤ 1 / 2) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (k : Fin cd.n) : ∃ l, OnlyList l (cd.D k) := by
  by_cases h : ∃ u : Idx m₁ m₂ m₃, ∃ s ∈ (cd.D k).support, s (some u) ≠ 0
  · obtain ⟨u, hu⟩ := h
    refine ⟨listOf u, fun s hs v hv => ?_⟩
    by_contra hne
    exact cd.not_two_lists ha h₁ h₂ h₃ (Ne.symm hne) k hu ⟨s, hs, hv⟩
  · push Not at h
    exact ⟨0, fun s hs v hv => absurd (h v s hs) hv⟩


/-! ### Building `SplitData` from a lowest-terms representation of `S_*` -/

theorem onlyList_mul_unit {l : Fin 3} {r u : Pwx m₁ m₂ m₃} (hr : OnlyList l r) (hu : IsUnit u) :
    OnlyList l (r * u) := by
  obtain ⟨c, -, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hu
  intro s hs a ha
  refine hr s ?_ a ha
  rw [MvPolynomial.mem_support_iff, mul_comm, MvPolynomial.coeff_C_mul] at hs
  exact MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hs)

theorem onlyList_of_assoc {l : Fin 3} {q r : Pwx m₁ m₂ m₃} (hqr : Associated r q) (hr : OnlyList l r) :
    OnlyList l q := by
  obtain ⟨u, rfl⟩ := hqr
  exact onlyList_mul_unit hr u.isUnit

theorem onlyList_of_not_involvesX {q : Pwx m₁ m₂ m₃} (hq : ¬ InvolvesX q) (l : Fin 3) : OnlyList l q := by
  intro s hs a ha
  exact absurd ⟨a, (mem_vars_iff_mem_support _).2 ⟨s, hs, Finsupp.mem_support_iff.2 ha⟩⟩ hq

/-- a polynomial in `w` alone is a constant at `w = 1` -/
theorem atOne_const {K : Pwx m₁ m₂ m₃} (hK : ∀ o ∈ K.vars, o = none) : ∃ k : ℂ, atOne K = C k := by
  classical
  refine ⟨∑ s ∈ K.support, K.coeff s, ?_⟩
  conv_lhs => rw [K.as_sum]
  rw [atOne_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs0 : s.some = 0 := by
    ext a
    simp only [Finsupp.some_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_contra ha
    have := hK (some a) ((mem_vars_iff_mem_support _).2 ⟨s, hs, Finsupp.mem_support_iff.2 ha⟩)
    exact Option.some_ne_none a this
  rw [atOne_monomial, hs0, monomial_zero']

theorem vars_prod_xfree (m : Multiset (Pwx m₁ m₂ m₃)) (hm : ∀ r ∈ m, ¬ InvolvesX r) :
    ∀ o ∈ m.prod.vars, o = none := by
  classical
  induction m using Multiset.induction_on with
  | empty => intro o ho; simp at ho
  | cons a m ih =>
    intro o ho
    rw [Multiset.prod_cons] at ho
    rcases Finset.mem_union.1 (vars_mul _ _ ho) with h | h
    · rcases o with _ | b
      · rfl
      · exact absurd ⟨b, h⟩ (hm a (Multiset.mem_cons_self a m))
    · exact ih (fun r hr => hm r (Multiset.mem_cons_of_mem hr)) o h

theorem prod_dvd_of_primes {S : Finset (Pwx m₁ m₂ m₃)} {N : Pwx m₁ m₂ m₃} (hp : ∀ r ∈ S, Prime r)
    (hna : ∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → ¬ Associated r r') (h : ∀ r ∈ S, r ∣ N) : ∏ r ∈ S, r ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert r T hrT ih =>
    rw [Finset.prod_insert hrT]
    have hT := ih (fun x hx => hp x (Finset.mem_insert_of_mem hx))
      (fun x hx y hy => hna x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      (fun x hx => h x (Finset.mem_insert_of_mem hx))
    obtain ⟨k, hk⟩ := hT
    have hrk : r ∣ (∏ x ∈ T, x) * k := hk ▸ h r (Finset.mem_insert_self r T)
    have hnd : ¬ r ∣ ∏ x ∈ T, x := by
      intro hd
      obtain ⟨y, hy, hry⟩ := (hp r (Finset.mem_insert_self r T)).exists_mem_finset_dvd hd
      have hry' := (hp r (Finset.mem_insert_self r T)).irreducible.associated_of_dvd
        (hp y (Finset.mem_insert_of_mem hy)).irreducible hry
      exact hna r (Finset.mem_insert_self r T) y (Finset.mem_insert_of_mem hy)
        (fun h => hrT (h ▸ hy)) hry'
    obtain ⟨k', hk'⟩ := ((hp r (Finset.mem_insert_self r T)).dvd_or_dvd hrk).resolve_left hnd
    exact ⟨k', by rw [hk, hk']; ring⟩

/-! ### (c) -/

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

theorem prod_reindex {β : Type*} [CommMonoid β] (S : Finset (Pwx m₁ m₂ m₃)) (g : Pwx m₁ m₂ m₃ → β) :
    ∏ j : Fin S.card, g (S.equivFin.symm j : Pwx m₁ m₂ m₃) = ∏ r ∈ S, g r := by
  rw [← Finset.prod_coe_sort S g]
  exact Equiv.prod_comp S.equivFin.symm (fun x : S => g x)

/-- **(c)**: `SingleListAt` -/
theorem singleListAt_of (hG : NormGridHyp) (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx)
    (hA : TangentGraphInput MM S3 ED Δ) (hL : ActiveGraphInput MM S3 ED Δ) (hP : PolarE MM S3 ED Δ)
    (inp : SepInputs MM S3 ED Δ Dx) : SingleListAt inp := by
  classical
  letI : NormalizationMonoid (Pwx m₁ m₂ m₃) := Classical.choice inferInstance
  intro Num Den hDen hrat hcop q hq hqd
  by_cases hqx : InvolvesX q
  swap
  · exact ⟨0, onlyList_of_not_involvesX hqx 0⟩
  obtain ⟨hwE, hw, hch⟩ := inp.w_spec
  have hF := sepF_spec (inp.hfac _ hwE hw hch)
  set F := sepF S3 inp.AF inp.w with hFdef
  have hpos : 0 < Δ.card := Finset.card_pos.2 ⟨inp.s₀, inp.hs₀⟩
  have hFl : ∀ l, OnlyList l (F l) := fun l =>
    onlyList_of_dvd_cover hpos (S3.hf l).2.1.ne_zero (S3.hf l).1.1 (hF l).2.1
  by_cases hqF : ∃ l, Associated q (F l)
  · obtain ⟨l, hl⟩ := hqF
    exact ⟨l, onlyList_of_assoc hl.symm (hFl l)⟩
  push_neg at hqF
  obtain ⟨Num₁, hNum, hN1⟩ := inp.hmult _ hwE hw hch _ hF Num Den hDen hrat hcop
  have hNum0 : Num ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hrat
    exact mul_ne_zero inp.hS (evw_ne_zero hpos hw hDen) hrat
  have hN10 : Num₁ ≠ 0 := fun h0 => hNum0 (by rw [hNum, h0, mul_zero])
  have hND : Num₁ * Den ≠ 0 := mul_ne_zero hN10 hDen
  have hN1Num : Num₁ ∣ Num := by rw [hNum]; exact dvd_mul_left _ _
  have hFNum : ∀ l, F l ∣ Num := fun l => by
    rw [hNum]; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ l)) _
  have hqND : q ∣ Num₁ * Den := by
    have hprime := hq.prime
    rw [hNum, mul_assoc] at hqd
    rcases hprime.dvd_or_dvd hqd with h | h
    · exfalso
      obtain ⟨l, -, hl⟩ := hprime.exists_mem_finset_dvd h
      exact hqF l (hq.associated_of_dvd (hF l).1 hl)
    · exact h
  set N1 := normalizedFactors Num₁
  set ND := normalizedFactors Den
  set S : Finset (Pwx m₁ m₂ m₃) := ((N1 + ND).toFinset).filter InvolvesX with hSdef
  have hmemS : ∀ r ∈ S, r ∈ N1 ∨ r ∈ ND := fun r hr =>
    Multiset.mem_add.1 (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hr).1)
  have hirrS : ∀ r ∈ S, Irreducible r := fun r hr => by
    rcases hmemS r hr with h | h <;> exact irreducible_of_normalized_factor r h
  have hnormS : ∀ r ∈ S, normalize r = r := fun r hr => by
    rcases hmemS r hr with h | h <;> exact normalize_normalized_factor r h
  have hxS : ∀ r ∈ S, InvolvesX r := fun r hr => (Finset.mem_filter.1 hr).2
  have hdvdS : ∀ r ∈ S, r ∣ Num * Den := fun r hr => by
    rcases hmemS r hr with h | h
    · exact (dvd_of_mem_normalizedFactors h).trans (hN1Num.trans (dvd_mul_right _ _))
    · exact (dvd_of_mem_normalizedFactors h).trans (dvd_mul_left _ _)
  have hdisj : ∀ r ∈ S, N1.count r = 0 ∨ ND.count r = 0 := by
    intro r hr
    by_contra h
    push_neg at h
    have h1 : r ∣ Num₁ := dvd_of_mem_normalizedFactors (Multiset.count_ne_zero.1 h.1)
    have h2 : r ∣ Den := dvd_of_mem_normalizedFactors (Multiset.count_ne_zero.1 h.2)
    exact hcop r (hirrS r hr) (h1.trans hN1Num) h2
  set e : Pwx m₁ m₂ m₃ → ℤ := fun r => (N1.count r : ℤ) - ND.count r with hedef
  have he : ∀ r ∈ S, e r ≠ 0 := by
    intro r hr
    have hpos' : 0 < N1.count r ∨ 0 < ND.count r := by
      rcases hmemS r hr with h | h
      · exact Or.inl (Multiset.count_pos.2 h)
      · exact Or.inr (Multiset.count_pos.2 h)
    rcases hdisj r hr with h | h <;> rcases hpos' with h' | h' <;> simp only [hedef] <;> omega
  have hetn : ∀ r ∈ S, (e r).toNat = N1.count r ∧ (-e r).toNat = ND.count r := by
    intro r hr
    rcases hdisj r hr with h | h <;> simp only [hedef, h] <;> omega
  -- the parts in `x`
  have hsplit : ∀ (P : Pwx m₁ m₂ m₃), P ≠ 0 → (normalizedFactors P).toFinset.filter InvolvesX ⊆ S →
      ∃ k : ℂ, atOne P = atOne (∏ r ∈ S, r ^ (normalizedFactors P).count r) * C k := by
    intro P hP hsub
    obtain ⟨u, hu⟩ := prod_normalizedFactors hP
    rw [← Multiset.prod_filter_mul_prod_filter_not InvolvesX] at hu
    have h1 : ((normalizedFactors P).filter InvolvesX).prod =
        ∏ r ∈ S, r ^ (normalizedFactors P).count r := by
      rw [Finset.prod_multiset_count_of_subset _ S (by
        intro r hr
        rw [Multiset.toFinset_filter] at hr
        exact hsub hr)]
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Multiset.count_filter_of_pos (hxS r hr)]
    obtain ⟨k, hk⟩ := atOne_const
      (K := ((normalizedFactors P).filter (fun r => ¬ InvolvesX r)).prod * (u : Pwx m₁ m₂ m₃))
      (by
        intro o ho
        obtain ⟨c, -, hc⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 u.isUnit
        rcases Finset.mem_union.1 (vars_mul _ _ ho) with h | h
        · exact vars_prod_xfree _ (fun r hr => (Multiset.mem_filter.1 hr).2) o h
        · rw [hc, vars_C] at h; simp at h)
    refine ⟨k, ?_⟩
    conv_lhs => rw [← hu, mul_assoc]
    rw [atOne_eq, map_mul, ← hk, h1, atOne_eq, atOne_eq]
  have hsubN1 : N1.toFinset.filter InvolvesX ⊆ S := fun r hr => by
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inl (Multiset.mem_toFinset.1 hr.1))), hr.2⟩
  have hsubND : ND.toFinset.filter InvolvesX ⊆ S := fun r hr => by
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inr (Multiset.mem_toFinset.1 hr.1))), hr.2⟩
  obtain ⟨k₁, hk₁⟩ := hsplit Num₁ hN10 hsubN1
  obtain ⟨k₂, hk₂⟩ := hsplit Den hDen hsubND
  obtain ⟨hD1, hN1', c, hc, hchart⟩ := hch Num Den hDen hrat hcop
  have hk₁0 : k₁ ≠ 0 := by
    intro h0
    apply hN1'
    rw [hNum, atOne_eq, map_mul]
    simp only [← atOne_eq]
    rw [hk₁, h0, C_0, mul_zero, mul_zero]
  have hk₂0 : k₂ ≠ 0 := by
    intro h0
    apply hD1
    rw [hk₂, h0, C_0, mul_zero]
  -- the width
  set inq := (inp.toPreE.toPre hΔ).toIn hDx
  obtain ⟨eτ, τ, hτw, hτc⟩ := exists_e_tau hΔ inq
  let src : SepSource MM S3 ED Δ Dx := ⟨inq.s₀, inq.hs₀, inq.AF, inq.hS, inq.hi, inq.hii, inq.hiii,
    inq.d, inq.hd, inq.w, inq.hw, eτ, τ, hτw, hτc, Num, Den, hDen, hrat, hcop, pol_of hΔ inq, inq.F,
    inq.sepA⟩
  set A' := ∏ r ∈ S, r with hA'
  have hA'0 : A' * 1 ≠ 0 := by
    rw [mul_one]; exact Finset.prod_ne_zero_iff.2 fun r hr => (hirrS r hr).ne_zero
  obtain ⟨sb⟩ := sepBQ_of hΔ hDx src A' 1 hA'0 fun p hp hpd => by
    rw [mul_one] at hpd
    obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd hpd
    have hass := hp.associated_of_dvd (hirrS r hr) hpr
    refine ⟨hpr.trans (hdvdS r hr), ?_, fun i hpF => ?_⟩
    · obtain ⟨a, ha⟩ := hxS r hr
      obtain ⟨u, hu⟩ := hass
      exact ⟨a, vars_subset_none_of_mul_unit u.isUnit (hu ▸ ha)⟩
    · have hFr : F i ∣ r := ((hp.associated_of_dvd (hF i).1 hpF).symm.trans hass).dvd
      rcases hmemS r hr with h | h
      · exact hN1 i (hFr.trans (dvd_of_mem_normalizedFactors h))
      · exact hcop _ (hF i).1 (hFNum i) (hFr.trans (dvd_of_mem_normalizedFactors h))
  have hE := tangentE_of MM S3 ED Δ hΔ hA hL hP
  have hw𝒟 := width_lt_of_sepBQ hG hΔ hE hpos sb
  have hA'𝒟 : A' ∣ sb.𝒟 := prod_dvd_of_primes (fun r hr => (hirrS r hr).prime)
    (fun r hr r' hr' hne hass => hne (hass.eq_of_normalized (hnormS r hr) (hnormS r' hr')))
    (fun r hr => sb.𝒟_fac r (hirrS r hr) (by rw [mul_one]; exact Finset.dvd_prod_of_mem _ hr))
  have hwA : width MM.T Δ.card A' < MM.T.A.mass :=
    lt_of_le_of_lt (width_le_of_dvd MM.T Δ.card sb.𝒟_ne hA'𝒟) hw𝒟
  -- `SplitData`
  have hspec : ∃ c' : ℂ, c' ≠ 0 ∧ (∏ l, atOne (F l)) *
      ∏ j : Fin S.card, atOne (S.equivFin.symm j : Pwx m₁ m₂ m₃) ^ (e (S.equivFin.symm j)).toNat =
      C c' * (∏ l, uPoly l) *
        ∏ j : Fin S.card, atOne (S.equivFin.symm j : Pwx m₁ m₂ m₃) ^ (-e (S.equivFin.symm j)).toNat := by
    have hr1 := prod_reindex S (fun r => atOne r ^ (e r).toNat)
    have hr2 := prod_reindex S (fun r => atOne r ^ (-e r).toNat)
    have hp1 : ∏ r ∈ S, atOne r ^ (e r).toNat = ∏ r ∈ S, atOne r ^ N1.count r :=
      Finset.prod_congr rfl fun r hr => by rw [(hetn r hr).1]
    have hp2 : ∏ r ∈ S, atOne r ^ (-e r).toNat = ∏ r ∈ S, atOne r ^ ND.count r :=
      Finset.prod_congr rfl fun r hr => by rw [(hetn r hr).2]
    rw [hr1, hr2, hp1, hp2]
    refine ⟨c * k₂ / k₁, div_ne_zero (mul_ne_zero hc hk₂0) hk₁0, ?_⟩
    have hat : ∀ (n : Pwx m₁ m₂ m₃ → ℕ), atOne (∏ r ∈ S, r ^ n r) = ∏ r ∈ S, atOne r ^ n r := by
      intro n; simp only [atOne_eq, map_prod, map_pow]
    rw [hNum, atOne_eq, map_mul] at hchart
    simp only [← atOne_eq] at hchart
    rw [hk₁, hk₂, hat, hat] at hchart
    have hk₁C : (C k₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ) * C k₁⁻¹ = 1 := by
      rw [← C_mul, mul_inv_cancel₀ hk₁0, C_1]
    rw [show (C (c * k₂ / k₁) : MvPolynomial (Idx m₁ m₂ m₃) ℂ) = C c * C k₂ * C k₁⁻¹ by
      rw [div_eq_mul_inv, C_mul, C_mul]]
    have hFp : atOne (∏ l, F l) = ∏ l, atOne (F l) := by simp only [atOne_eq, map_prod]
    rw [hFp] at hchart
    linear_combination (C k₁⁻¹ : MvPolynomial (Idx m₁ m₂ m₃) ℂ) * hchart -
      ((∏ l, atOne (F l)) * ∏ r ∈ S, atOne r ^ N1.count r) * hk₁C
  let sd : SplitData MM.T MM.T.A.mass :=
    { d := Δ.card
      F := F
      F_list := hFl
      F_prim := fun l => prim_of_dvd_cover hpos (S3.hf l).2.2.1 (hF l).1 (hF l).2.1
      n := S.card
      D := fun j => (S.equivFin.symm j : Pwx m₁ m₂ m₃)
      e := fun j => e (S.equivFin.symm j)
      e_ne := fun j => he _ (S.equivFin.symm j).2
      D_irr := fun j => hirrS _ (S.equivFin.symm j).2
      D_prim := fun j => laurentPrimitive_of_irreducible (hirrS _ (S.equivFin.symm j).2)
        (hxS _ (S.equivFin.symm j).2)
      D_ne := fun j j' hjj hass => hjj (S.equivFin.symm.injective (Subtype.ext
        (hass.eq_of_normalized (hnormS _ (S.equivFin.symm j).2) (hnormS _ (S.equivFin.symm j').2))))
      spec := hspec
      D_width := by
        show width MM.T Δ.card (∏ j : Fin S.card, (S.equivFin.symm j : Pwx m₁ m₂ m₃)) < MM.T.A.mass
        have hr3 := prod_reindex S (fun r : Pwx m₁ m₂ m₃ => r)
        rw [hr3]; exact hwA }
  -- `q` is a `D_j`
  obtain ⟨r, hrN, hqr⟩ := exists_mem_normalizedFactors_of_dvd hND hq hqND
  rw [normalizedFactors_mul hN10 hDen] at hrN
  have hrx : InvolvesX r := by
    obtain ⟨a, ha⟩ := hqx
    obtain ⟨u, hu⟩ := hqr.symm
    exact ⟨a, vars_subset_none_of_mul_unit u.isUnit (hu ▸ ha)⟩
  have hrS : r ∈ S := Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hrN, hrx⟩
  have ha : MM.T.A.mass ≤ 1 / 2 := by have := MM.le_third; linarith
  obtain ⟨h₁, h₂, h₃⟩ := MM.counts
  obtain ⟨l, hl⟩ := sd.exists_list ha (by omega) (by omega) (by omega) (S.equivFin ⟨r, hrS⟩)
  refine ⟨l, onlyList_of_assoc hqr.symm ?_⟩
  have : (S.equivFin.symm (S.equivFin ⟨r, hrS⟩) : Pwx m₁ m₂ m₃) = r := by
    rw [Equiv.symm_apply_apply]
  rw [← this]; exact hl

/-- **(P1) for `p = sepF`, discharged**: `LogDerOn ED s₀ w i (sepF …) (posFields 𝒰)` (body written out) for
every positive plane `𝒰` and every lowest-terms representation, from `SepInputs`, `NormGridHyp` and the section-4
inputs `TangentGraphInput`, `ActiveGraphInput`, `PolarE` (via (c) `singleListAt_of` and (d) `invAlongAt_of`) -/
theorem logDer_sepF_full (hG : NormGridHyp) (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx)
    (hA : TangentGraphInput MM S3 ED Δ) (hL : ActiveGraphInput MM S3 ED Δ) (hP : PolarE MM S3 ED Δ)
    (inp : SepInputs MM S3 ED Δ Dx) (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃))
    (h𝒰 : PosPlaneAt MM S3 ED Δ 𝒰) (i : Fin 3) {Num Den : Pwx m₁ m₂ m₃} (hDen : Den ≠ 0)
    (hrat : Sval (Kbar m₁ m₂ m₃) MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num)
    (hcop : ∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) :
    ∀ Y ∈ posFields 𝒰, ED.lam inp.s₀ (toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) *
        evw inp.w (sepF S3 inp.AF inp.w i) =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        evw inp.w (pderiv (some a) (sepF S3 inp.AF inp.w i)) * polyBar (Y a) := by
  have h𝒰H : 𝒰 ≤ Hgen MM.T := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h𝒰; exact h
  exact logDer_sepF_cd hΔ hDx inp i (posFields 𝒰) (fun Y hY => h𝒰H hY)
    (singleListAt_of hG hΔ hDx hA hL hP inp) (invAlongAt_of hΔ hDx hA hL inp 𝒰 h𝒰) hDen hrat hcop

end Sep

end S45

end Circle
