import P.S45.CoverCore
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# S45/CoverScalar — `CoverCore` from the distinguished scalar (the bookkeeping of "Proof of Step A:cover")

Source: w2-a7.tex, Proposition `prop:w2-sep` and "Proof of Step~A:cover" (end of §A7): over the power
cover `z = w^d`, `S_* = c(w) · F_0 F_1 F_2 · ∏ (other factors)^{±}` with `F_i` once in the numerator, all
factors multihomogeneous, `S_*(1,x) = ∏_i u_i(x_i)`; "unique factorization gives
`F_i(1,x_i) = u_i C_i ∏_j D_j(1,x_i)^{m_j}`" and `𝒲(∏_j D_j) ≤ 𝒲(𝒟) < a`.

`ScalarData T f` records what the source's propositions give about `S_* = (F_0F_1F_2 · A')/B` (`A'`, `B`
polynomials in `(w, x)`, the factor `c(w)` of the parameter alone removed); `ScalarData.toCore` builds the
`CoverCore` by unique factorization (the `D_j` are the normalized irreducible factors of `A'·B` whose
exponent in `S_*` is nonzero, `e_j` that exponent). `ScalarData.width_le`: `𝒲(∏_j D_j) ≤ 𝒲(𝒟)` for any
`𝒟 ≠ 0` divisible by every irreducible factor of `A'·B` (the source's "reduced product of all other
factors"), so the source's `𝒲(𝒟) < a` (main) resp. `≤ 1/4` (quarter) gives the width hypothesis of
`CoverCore.cover_lt` resp. `CoverCore.cover_le`.

Also: `laurentPrimitive_of_irreducible` (an irreducible polynomial involving `x` is Laurent-primitive).
-/

open MvPolynomial UniqueFactorizationMonoid

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- `p` involves some `x_a` -/
def InvolvesX (p : Pwx m₁ m₂ m₃) : Prop := ∃ a, some a ∈ p.vars

theorem vars_subset_none_of_mul_unit {p q : Pwx m₁ m₂ m₃} (hq : IsUnit q) :
    (p * q).vars ⊆ p.vars := by
  obtain ⟨c, -, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hq
  refine Finset.Subset.trans (vars_mul _ _) ?_
  rw [vars_C, Finset.union_empty]

/-- an irreducible polynomial involving `x` is Laurent-primitive -/
theorem laurentPrimitive_of_irreducible {p : Pwx m₁ m₂ m₃} (hp : Irreducible p) (hx : InvolvesX p) :
    LaurentPrimitive p := by
  obtain ⟨a, ha⟩ := hx
  have key : ∀ g : Pwx m₁ m₂ m₃, g.vars ⊆ {none} → ¬ IsUnit g → ¬ g ∣ p := by
    rintro g hg hgu ⟨q, rfl⟩
    rcases hp.isUnit_or_isUnit rfl with h | h
    · exact hgu h
    · exact absurd (hg (vars_subset_none_of_mul_unit h ha)) (by simp)
  refine ⟨key _ (by rw [vars_X]) (fun h => ?_), fun c _ => key _ ?_ (fun h => ?_)⟩
  · have := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 h
    obtain ⟨r, -, hr⟩ := this
    have := congrArg (fun g : Pwx m₁ m₂ m₃ => g.coeff (Finsupp.single none 1)) hr
    simp [coeff_X, coeff_C] at this
  · refine Finset.Subset.trans (vars_sub_subset (X none)) ?_
    rw [vars_X, vars_C, Finset.union_empty]
  · obtain ⟨r, -, hr⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 h
    have := congrArg (fun g : Pwx m₁ m₂ m₃ => g.coeff (Finsupp.single none 1)) hr
    simp [coeff_X, coeff_C] at this

/-- **What the source's propositions give about the distinguished scalar** `S_* = (∏_l F_l · A') / B`
over `ℂ(w, x)` (`z = w^d`): the distinguished factors with the fields of `CoverData` (B4.14 (ii), B4.17),
the numerator rest `A'` and the denominator `B` without factors of the parameter alone, all their
irreducible factors multihomogeneous (B4.14 (i)), and `S_*(1,x) = ∏_l u_l` (B4.14 (iii)). -/
structure ScalarData (T : Trio m₁ m₂ m₃) (f : Fin 3 → Pwx m₁ m₂ m₃) where
  d : ℕ
  hd : 0 < d
  F : Fin 3 → Pwx m₁ m₂ m₃
  F_list : ∀ l, OnlyList l (F l)
  F_irr : ∀ l, Irreducible (F l)
  F_prim : ∀ l, LaurentPrimitive (F l)
  F_hom : ∀ l, HomogX (F l)
  F_dvd : ∀ l, F l ∣ coverSubst d (f l)
  F_conj : ∀ l, ∀ i < d, ∀ j < d, i ≠ j →
    ¬ Associated (rot (zetaPow d i) (F l)) (rot (zetaPow d j) (F l))
  F_graph : ∀ l, uPoly l ∣ atOne (F l)
  A' : Pwx m₁ m₂ m₃
  B : Pwx m₁ m₂ m₃
  A'_ne : A' ≠ 0
  B_ne : B ≠ 0
  /-- no factor of the parameter alone (it is the factor `c(w)` of the source) -/
  fac_x : ∀ p, Irreducible p → p ∣ A' * B → InvolvesX p
  /-- all factors multihomogeneous (B4.14 (i)) -/
  fac_hom : ∀ p, Irreducible p → p ∣ A' * B → HomogX p
  /-- `S_*(1, x) = ∏ u_l` (B4.14 (iii)), with `B(1,x) ≠ 0` -/
  B_one : atOne B ≠ 0
  at_one : ∃ c : ℂ, c ≠ 0 ∧ atOne ((∏ l, F l) * A') = C c * (∏ l, uPoly l) * atOne B

namespace ScalarData

variable {T : Trio m₁ m₂ m₃} {f : Fin 3 → Pwx m₁ m₂ m₃} (sd : ScalarData T f)

attribute [local instance] UniqueFactorizationMonoid.strongNormalizationMonoid

open Classical in
/-- the normalized irreducible factors of `A'·B` -/
def facs : Finset (Pwx m₁ m₂ m₃) := (normalizedFactors (sd.A' * sd.B)).toFinset

open Classical in
/-- exponent of `p` in `S_*` -/
def ex (p : Pwx m₁ m₂ m₃) : ℤ :=
  ((normalizedFactors sd.A').count p : ℤ) - (normalizedFactors sd.B).count p

open Classical in
/-- the factors with nonzero exponent -/
def Dset : Finset (Pwx m₁ m₂ m₃) := sd.facs.filter fun p => sd.ex p ≠ 0

/-- the indexed other factors -/
def Dl (j : Fin sd.Dset.card) : Pwx m₁ m₂ m₃ := (sd.Dset.equivFin.symm j).1

theorem Dl_mem (j : Fin sd.Dset.card) : sd.Dl j ∈ sd.Dset := (sd.Dset.equivFin.symm j).2

theorem mem_facs {p : Pwx m₁ m₂ m₃} (hp : p ∈ sd.facs) :
    p ∈ normalizedFactors (sd.A' * sd.B) := by
  classical
  unfold facs at hp
  exact Multiset.mem_toFinset.1 (by convert hp)

theorem irr_of_mem {p : Pwx m₁ m₂ m₃} (hp : p ∈ sd.facs) : Irreducible p :=
  irreducible_of_normalized_factor _ (sd.mem_facs hp)

theorem dvd_of_mem {p : Pwx m₁ m₂ m₃} (hp : p ∈ sd.facs) : p ∣ sd.A' * sd.B :=
  dvd_of_mem_normalizedFactors (sd.mem_facs hp)

theorem normalized_of_mem {p : Pwx m₁ m₂ m₃} (hp : p ∈ sd.facs) : normalize p = p :=
  normalize_normalized_factor _ (sd.mem_facs hp)

theorem eq_of_assoc {p q : Pwx m₁ m₂ m₃} (hp : p ∈ sd.facs) (hq : q ∈ sd.facs)
    (h : Associated p q) : p = q := by
  rw [← sd.normalized_of_mem hp, ← sd.normalized_of_mem hq]
  exact normalize_eq_normalize h.dvd h.symm.dvd

open Classical in
/-- `A'` and `B` over the factor set, up to a constant -/
theorem eq_C_mul_prod {g : Pwx m₁ m₂ m₃} (hg : g ≠ 0)
    (hsub : (normalizedFactors g).toFinset ⊆ sd.facs) :
    ∃ c : ℂ, c ≠ 0 ∧ g = C c * ∏ p ∈ sd.facs, p ^ (normalizedFactors g).count p := by
  obtain ⟨u, hu⟩ := prod_normalizedFactors hg
  rw [Finset.prod_multiset_count_of_subset _ _ hsub] at hu
  obtain ⟨c, hc, hcu⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 u.isUnit
  refine ⟨c, hc.ne_zero, ?_⟩
  exact hu.symm.trans (by rw [hcu, mul_comm])

theorem sub_A' : (normalizedFactors sd.A').toFinset ⊆ sd.facs := by
  classical
  intro p hp
  unfold facs
  rw [normalizedFactors_mul sd.A'_ne sd.B_ne, Multiset.toFinset_add]
  exact Finset.mem_union_left _ (by convert hp)

theorem sub_B : (normalizedFactors sd.B).toFinset ⊆ sd.facs := by
  classical
  intro p hp
  unfold facs
  rw [normalizedFactors_mul sd.A'_ne sd.B_ne, Multiset.toFinset_add]
  exact Finset.mem_union_right _ (by convert hp)

theorem atOne_C (c : ℂ) : atOne (C c : Pwx m₁ m₂ m₃) = C c := by
  simp [atOne]

theorem atOne_mul' (p q : Pwx m₁ m₂ m₃) : atOne (p * q) = atOne p * atOne q := by
  simp [atOne]

theorem atOne_pow' (p : Pwx m₁ m₂ m₃) (k : ℕ) : atOne (p ^ k) = atOne p ^ k := by
  simp [atOne]

theorem atOne_prod' {ι : Type*} (s : Finset ι) (g : ι → Pwx m₁ m₂ m₃) :
    atOne (∏ i ∈ s, g i) = ∏ i ∈ s, atOne (g i) := by
  simp [atOne]

theorem atOne_ne_of_mem {p : Pwx m₁ m₂ m₃} (hp : p ∈ sd.facs) : atOne p ≠ 0 :=
  atOne_ne_zero (laurentPrimitive_of_irreducible (sd.irr_of_mem hp)
    (sd.fac_x p (sd.irr_of_mem hp) (sd.dvd_of_mem hp)))

theorem prod_Dl {M : Type*} [CommMonoid M] (g : Pwx m₁ m₂ m₃ → M) :
    ∏ j, g (sd.Dl j) = ∏ p ∈ sd.Dset, g p := by
  rw [← Finset.prod_coe_sort sd.Dset g]
  exact Equiv.prod_comp sd.Dset.equivFin.symm (fun p : sd.Dset => g p)

open Classical in
/-- the exponent split: `∏_{Dset} x^{e⁺} · ∏_{facs} x^{min} = ∏_{facs} x^{count_A'}` -/
theorem split_pow {M : Type*} [CommMonoid M] (x : Pwx m₁ m₂ m₃ → M) :
    (∏ p ∈ sd.Dset, x p ^ (sd.ex p).toNat) *
      ∏ p ∈ sd.facs, x p ^ min ((normalizedFactors sd.A').count p) ((normalizedFactors sd.B).count p)
      = ∏ p ∈ sd.facs, x p ^ (normalizedFactors sd.A').count p ∧
    (∏ p ∈ sd.Dset, x p ^ (-sd.ex p).toNat) *
      ∏ p ∈ sd.facs, x p ^ min ((normalizedFactors sd.A').count p) ((normalizedFactors sd.B).count p)
      = ∏ p ∈ sd.facs, x p ^ (normalizedFactors sd.B).count p := by
  have hsplit : ∀ g : Pwx m₁ m₂ m₃ → M, ∏ p ∈ sd.facs, g p =
      (∏ p ∈ sd.Dset, g p) * ∏ p ∈ sd.facs.filter (fun p => ¬ sd.ex p ≠ 0), g p := fun g =>
    (Finset.prod_filter_mul_prod_filter_not sd.facs (fun p => sd.ex p ≠ 0) g).symm
  constructor
  all_goals
    rw [hsplit, hsplit (fun p => x p ^ _), ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_add]; congr 1; simp only [ex]; omega
    · refine Finset.prod_congr rfl fun p hp => ?_
      have := (Finset.mem_filter.1 hp).2
      simp only [ex, ne_eq, not_not] at this
      congr 1; omega

/-- **`CoverCore` from the distinguished scalar** (unique factorization) -/
def toCore : CoverCore T f where
  d := sd.d
  hd := sd.hd
  F := sd.F
  F_list := sd.F_list
  F_irr := sd.F_irr
  F_prim := sd.F_prim
  F_hom := sd.F_hom
  F_dvd := sd.F_dvd
  F_conj := sd.F_conj
  F_graph := sd.F_graph
  n := sd.Dset.card
  D := sd.Dl
  e := fun j => sd.ex (sd.Dl j)
  e_ne := fun j => by classical exact (Finset.mem_filter.1 (sd.Dl_mem j)).2
  D_irr := fun j => sd.irr_of_mem (Finset.mem_filter.1 (sd.Dl_mem j)).1
  D_prim := fun j => laurentPrimitive_of_irreducible (sd.irr_of_mem (Finset.mem_filter.1 (sd.Dl_mem j)).1)
    (sd.fac_x _ (sd.irr_of_mem (Finset.mem_filter.1 (sd.Dl_mem j)).1)
      (sd.dvd_of_mem (Finset.mem_filter.1 (sd.Dl_mem j)).1))
  D_hom := fun j => sd.fac_hom _ (sd.irr_of_mem (Finset.mem_filter.1 (sd.Dl_mem j)).1)
      (sd.dvd_of_mem (Finset.mem_filter.1 (sd.Dl_mem j)).1)
  D_ne := fun j j' hjj' h => hjj' (sd.Dset.equivFin.symm.injective (Subtype.ext
    (sd.eq_of_assoc (Finset.mem_filter.1 (sd.Dl_mem j)).1 (Finset.mem_filter.1 (sd.Dl_mem j')).1 h)))
  spec := by
    classical
    obtain ⟨c, hc, hone⟩ := sd.at_one
    obtain ⟨cA, hcA, hA⟩ := sd.eq_C_mul_prod sd.A'_ne sd.sub_A'
    obtain ⟨cB, hcB, hB⟩ := sd.eq_C_mul_prod sd.B_ne sd.sub_B
    refine ⟨c * cB / cA, div_ne_zero (mul_ne_zero hc hcB) hcA, ?_⟩
    rw [sd.prod_Dl (fun p => atOne p ^ (sd.ex p).toNat),
      sd.prod_Dl (fun p => atOne p ^ (-sd.ex p).toNat)]
    obtain ⟨h1, h2⟩ := sd.split_pow (fun p => atOne p)
    set Mm := ∏ p ∈ sd.facs, atOne p ^
      min ((normalizedFactors sd.A').count p) ((normalizedFactors sd.B).count p)
    have hMm : Mm ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (sd.atOne_ne_of_mem hp)
    apply mul_right_cancel₀ hMm
    rw [hA, hB] at hone
    simp only [atOne_mul', atOne_prod', atOne_pow', atOne_C] at hone
    rw [mul_assoc, h1, mul_assoc, h2]
    have hcA' : (C cA : MvPolynomial (Idx m₁ m₂ m₃) ℂ) ≠ 0 := by simpa using hcA
    apply mul_left_cancel₀ hcA'
    have e : C cA * (C (c * cB / cA) : MvPolynomial (Idx m₁ m₂ m₃) ℂ) = C c * C cB := by
      rw [← map_mul, ← map_mul]; congr 1; field_simp
    calc C cA * ((∏ l, atOne (sd.F l)) * ∏ p ∈ sd.facs, atOne p ^ (normalizedFactors sd.A').count p)
        = (∏ l, atOne (sd.F l)) * (C cA * ∏ p ∈ sd.facs, atOne p ^ (normalizedFactors sd.A').count p) := by
          ring
      _ = C c * (∏ l, uPoly l) * (C cB * ∏ p ∈ sd.facs, atOne p ^ (normalizedFactors sd.B).count p) := hone
      _ = C cA * (C (c * cB / cA) * (∏ l, uPoly l) *
            ∏ p ∈ sd.facs, atOne p ^ (normalizedFactors sd.B).count p) := by
          rw [← mul_assoc (C cA), ← mul_assoc (C cA), e]; ring

/-- a product of pairwise distinct normalized factors, each dividing `m`, divides `m` -/
theorem prod_dvd_of_mem {s : Finset (Pwx m₁ m₂ m₃)} (hs : s ⊆ sd.facs) {m : Pwx m₁ m₂ m₃}
    (hm : ∀ p ∈ s, p ∣ m) : ∏ p ∈ s, p ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hs' : s ⊆ sd.facs := fun q hq => hs (Finset.mem_insert_of_mem hq)
    obtain ⟨k, hk⟩ := ih hs' fun q hq => hm q (Finset.mem_insert_of_mem hq)
    have hpm := hm p (Finset.mem_insert_self p s)
    have hpf := hs (Finset.mem_insert_self p s)
    have hprime : Prime p := prime_of_normalized_factor _ (sd.mem_facs hpf)
    rw [hk] at hpm
    rcases hprime.dvd_or_dvd hpm with h | h
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hprime _).1 h
      have hqf := hs' hq
      have hassoc : Associated p q :=
        ((sd.irr_of_mem hqf).dvd_iff.1 hpq).resolve_left hprime.not_unit |> fun h => h.symm
      exact absurd (sd.eq_of_assoc hpf hqf hassoc ▸ hq) hps
    · rw [hk, mul_comm p]; exact mul_dvd_mul_left _ h

/-- **width**: `𝒲(∏_j D_j) ≤ 𝒲(𝒟)` for every `𝒟 ≠ 0` divisible by every irreducible factor of `A'·B`
(the source's "reduced product of all other factors"; `𝒲(𝒟) < a` resp. `≤ 1/4` is B4.15 (v)) -/
theorem width_le {𝒟 : Pwx m₁ m₂ m₃} (h𝒟 : 𝒟 ≠ 0) (hdvd : ∀ p, Irreducible p → p ∣ sd.A' * sd.B → p ∣ 𝒟) :
    width T sd.toCore.d (∏ j, sd.toCore.D j) ≤ width T sd.d 𝒟 := by
  refine width_le_of_dvd T sd.d h𝒟 ?_
  change ∏ j : Fin sd.Dset.card, sd.Dl j ∣ 𝒟
  rw [sd.prod_Dl (fun p => p)]
  exact sd.prod_dvd_of_mem (Finset.filter_subset _ _) fun p hp =>
    hdvd p (sd.irr_of_mem (Finset.mem_filter.1 hp).1) (sd.dvd_of_mem (Finset.mem_filter.1 hp).1)

end ScalarData

/-! ## the two uses -/

variable {T : Trio m₁ m₂ m₃} {f : Fin 3 → Pwx m₁ m₂ m₃}

/-- the reduced product of the other factors with a width property `P` (B4.15 (v)) -/
def ScalarData.WidthBy (sd : ScalarData T f) (P : ℝ → Prop) : Prop :=
  ∃ 𝒟 : Pwx m₁ m₂ m₃, 𝒟 ≠ 0 ∧ (∀ p, Irreducible p → p ∣ sd.A' * sd.B → p ∣ 𝒟) ∧ P (width T sd.d 𝒟)

/-- **main theorem**: a `CoverData` at `a` from the scalar data and `𝒲(𝒟) < a` -/
theorem ScalarData.coverData_lt (sd : ScalarData T f) {a : ℝ} (hW : sd.WidthBy (· < a)) :
    Nonempty (CoverData T a f) := by
  obtain ⟨𝒟, h0, hd, hw⟩ := hW
  exact ⟨sd.toCore.toData a (lt_of_le_of_lt (sd.width_le h0 hd) hw)⟩

/-- **quarter**: a `CoverData` at `1/2` with `𝒲(∏ D_j) ≤ b` (the fields of the quarter block's
`QCoverData` for `b = 1/4`) from the scalar data and `𝒲(𝒟) ≤ b`, `b < 1/2` -/
theorem ScalarData.coverData_le (sd : ScalarData T f) {b : ℝ} (hb : b < 1 / 2)
    (hW : sd.WidthBy (· ≤ b)) :
    ∃ cd : CoverData T (1 / 2) f, width T cd.d (∏ j, cd.D j) ≤ b := by
  obtain ⟨𝒟, h0, hd, hw⟩ := hW
  have h := le_trans (sd.width_le h0 hd) hw
  exact ⟨sd.toCore.toData (1 / 2) (lt_of_le_of_lt h hb), h⟩

/-- **B4.13–B4.15 in the source's form (named input)**: the scalar data of the distinguished branch and
the norm count `𝒲(𝒟) < a` for every matched minimum -/
def ScalarInput : Prop :=
  UnitaryRankBound → StripTheorem → ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T),
    ∃ sd : ScalarData MM.T S3.f, sd.WidthBy (· < MM.T.A.mass)

/-- `ScalarInput` gives `CoverInput`, hence `cover_factorization`
(`cover_factorization_proof`) -/
theorem coverInput_of_scalar (h : ScalarInput) : CoverInput := by
  intro hU hstrip m₁ m₂ m₃ MM S3
  obtain ⟨sd, hW⟩ := h hU hstrip MM S3
  exact sd.coverData_lt hW

end S45

end Circle
