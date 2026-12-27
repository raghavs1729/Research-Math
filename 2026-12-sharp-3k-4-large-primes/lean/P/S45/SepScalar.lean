import P.S45.SepB

/-!
# S45/SepScalar — `ScalarSource'` and the hypothesis of `cover_field_grid` from the source statements

Source: w2-a7.tex l.794–805 (Proof of Step A:cover): "By `prop:w2-sep` (c), on list `i` the factors of `S_*` are
`F_i` (once, in the numerator) and factors `D_j` depending on list `i` alone …; together with a factor `c(w)` of the
parameter alone. All are primitive, so they specialize at `w = 1` to nonzero polynomials, and since
`S_*(1,x) = ∏_i u_i(x_i)` is finite and nonzero, `c` has order zero at `w = 1`. Unique factorization gives
`F_i(1,x_i) = u_i(x_i) C_i ∏_j D_j(1,x_i)^{m_j}`." The Lean field `at_one` of `ScalarSource'` is the product of these
identities over the three lists, so `prop:w2-sep` (c) is not needed for it.

`SepExtra src` — the source statements used besides those of `SepSource`:
* `F_irr`, `mult`, `mult_one` — `prop:w2-sep` (a): `F_i` irreducible, occurring once in the numerator of `S_*`;
* `F_dvd`, `F_conj` — `prop:w2-sep` (d) (l.762–765): `F_i ∣ f_i(w^d, x_i)`, the conjugates pairwise non-associate;
* `F_graph` — "`F_i(1,·)` vanishes on `u_i = 0` by the graph" (l.800–801);
* `hom` — "all are multihomogeneous" (l.744–745): `S_*` is a quotient of polynomials homogeneous in `x`;
* `chart` — "`S_*(1,x) = ∏_i u_i(x_i)` is finite and nonzero" (here up to a nonzero constant) (l.798–799; `prop:w2-cover`: the distinguished
  sheet lies over `w = 1`).

`scalarSource_of` builds `ScalarSource'` with `A'` (resp. `B`) the part of the numerator without the `F_i`
(resp. of the denominator) whose factors involve `x`; `cover_hyp_of` adds `SepBQ` for the same `d`, `A'`, `B`
(`sepBQ_of`); `cover_field_sep` is the field `cover` (`cover_field_grid`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-! ### Splitting off the factors free of `x` -/

theorem involvesX_of_assoc {p q : Pwx m₁ m₂ m₃} (h : Associated p q) (hq : InvolvesX q) : InvolvesX p := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨a, ha⟩ := hq
  exact ⟨a, vars_subset_none_of_mul_unit u.isUnit (hu ▸ ha)⟩

theorem vars_sub_none_of_not_involvesX {q : Pwx m₁ m₂ m₃} (hq : ¬ InvolvesX q) :
    q.vars ⊆ {none} := by
  intro o ho
  rcases o with _ | a
  · exact Finset.mem_singleton_self _
  · exact absurd ⟨a, ho⟩ hq

/-- `f = g · h` with `g` free of `x` and every irreducible factor of `h` involving `x` -/
theorem split_x {f : Pwx m₁ m₂ m₃} (hf : f ≠ 0) :
    ∃ g h : Pwx m₁ m₂ m₃, f = g * h ∧ g.vars ⊆ {none} ∧ ∀ q, Irreducible q → q ∣ h → InvolvesX q := by
  classical
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hf
  | h₂ x hu =>
    refine ⟨x, 1, (mul_one x).symm, ?_, fun q hq h => absurd (isUnit_of_dvd_one h) hq.not_isUnit⟩
    have := vars_subset_none_of_mul_unit (p := 1) hu
    rw [one_mul, vars_one] at this
    exact this.trans (Finset.empty_subset _)
  | h₃ a q ha hq ih =>
    obtain ⟨g, h, rfl, hg, hh⟩ := ih (right_ne_zero_of_mul hf)
    by_cases hqx : InvolvesX q
    · refine ⟨g, h * q, by ring, hg, fun r hr hrd => ?_⟩
      rcases hr.prime.dvd_or_dvd hrd with h1 | h1
      · exact hh r hr h1
      · exact involvesX_of_assoc (hr.associated_of_dvd hq.irreducible h1) hqx
    · refine ⟨g * q, h, by ring, (vars_mul g q).trans (Finset.union_subset hg
        (vars_sub_none_of_not_involvesX hqx)), hh⟩

theorem atOne_eq_atVal (f : Pwx m₁ m₂ m₃) : atOne f = atVal 1 f := by
  unfold atOne atVal
  refine congrArg (fun φ => aeval φ f) (funext fun o => ?_)
  rcases o with _ | a <;> simp

theorem atOne_mul_s (p q : Pwx m₁ m₂ m₃) : atOne (p * q) = atOne p * atOne q := by simp [atOne]

theorem atOne_add_s (p q : Pwx m₁ m₂ m₃) : atOne (p + q) = atOne p + atOne q := by simp [atOne]

theorem atOne_zero_s : atOne (0 : Pwx m₁ m₂ m₃) = 0 := by simp [atOne]

theorem atOne_rename_unit (q : MvPolynomial Unit ℂ) :
    ∃ c : ℂ, atOne (rename (fun _ : Unit => (none : ZX m₁ m₂ m₃)) q) = C c := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨c, by simp [atOne]⟩
  | add p r hp hr =>
    obtain ⟨c₁, h1⟩ := hp
    obtain ⟨c₂, h2⟩ := hr
    exact ⟨c₁ + c₂, by rw [map_add, atOne_add_s, h1, h2, C_add]⟩
  | mul_X p u hp =>
    obtain ⟨c, h⟩ := hp
    exact ⟨c, by rw [map_mul, atOne_mul_s, h]; simp [atOne]⟩

/-- a polynomial free of `x` is a constant at `w = 1` -/
theorem atOne_of_vars {g : Pwx m₁ m₂ m₃} (hg : g.vars ⊆ {none}) : ∃ c : ℂ, atOne g = C c := by
  have hv : (g.vars : Set (ZX m₁ m₂ m₃)) ⊆ Set.range (fun _ : Unit => (none : ZX m₁ m₂ m₃)) := by
    intro o ho
    have := hg ho
    rw [Finset.mem_singleton] at this
    exact ⟨(), this.symm⟩
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range g _ (fun _ _ _ => Subsingleton.elim _ _) hv
  exact atOne_rename_unit q

/-! ### The extra source statements -/

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **the source statements of `prop:w2-sep` (a), (d), the graph and the chart used besides `SepSource`** -/
structure SepExtra (src : SepSource MM S3 ED Δ Dx) where
  F_irr : ∀ l, Irreducible (src.F l)
  /-- (a): `F_l` occurs once in the numerator -/
  Num₁ : Pwx m₁ m₂ m₃
  mult : src.Num = (∏ l, src.F l) * Num₁
  mult_one : ∀ l, ¬ src.F l ∣ Num₁
  /-- (d) -/
  F_dvd : ∀ l, src.F l ∣ coverSubst src.d (S3.f l)
  F_conj : ∀ l, ∀ i < src.d, ∀ j < src.d, i ≠ j →
    ¬ Associated (rot (zetaPow src.d i) (src.F l)) (rot (zetaPow src.d j) (src.F l))
  /-- the graph -/
  F_graph : ∀ l, uPoly l ∣ atOne (src.F l)
  /-- multihomogeneity -/
  hom_num : HomogX src.Num
  hom_den : HomogX src.Den
  /-- `S_*(1, x) = ∏ u_l` (up to a nonzero constant), finite and nonzero -/
  chart_den : atOne src.Den ≠ 0
  chart_num : atOne src.Num ≠ 0
  chart : ∃ c : ℂ, c ≠ 0 ∧ atOne src.Num = C c * (∏ l, uPoly l) * atOne src.Den

/-- the parts of `Num₁`, `Den` whose factors involve `x` -/
theorem exists_AB (src : SepSource MM S3 ED Δ Dx) (ex : SepExtra src) :
    ∃ A' B g₁ g₂ : Pwx m₁ m₂ m₃, ex.Num₁ = g₁ * A' ∧ src.Den = g₂ * B ∧ g₁.vars ⊆ {none} ∧
      g₂.vars ⊆ {none} ∧ (∀ q, Irreducible q → q ∣ A' → InvolvesX q) ∧
      (∀ q, Irreducible q → q ∣ B → InvolvesX q) := by
  have hNum0 : src.Num ≠ 0 := fun h => ex.chart_num (by rw [h, atOne_zero_s])
  have hN1 : ex.Num₁ ≠ 0 := fun h => hNum0 (by rw [ex.mult, h, mul_zero])
  obtain ⟨g₁, A', h1, hg₁, hA'⟩ := split_x hN1
  obtain ⟨g₂, B, h2, hg₂, hB⟩ := split_x src.Den_ne
  exact ⟨A', B, g₁, g₂, h1, h2, hg₁, hg₂, hA', hB⟩

/-- **`ScalarSource'`** from the source statements -/
theorem scalarSource_of (src : SepSource MM S3 ED Δ Dx) (ex : SepExtra src) :
    ∃ ss : ScalarSource' MM.T S3.f, ss.d = src.d ∧
      (∀ p, Irreducible p → p ∣ ss.A' * ss.B →
        p ∣ src.Num * src.Den ∧ InvolvesX p ∧ ∀ i, ¬ p ∣ src.F i) ∧ ss.A' * ss.B ≠ 0 := by
  obtain ⟨A', B, g₁, g₂, h1, h2, hg₁, hg₂, hA', hB⟩ := exists_AB src ex
  have hNum0 : src.Num ≠ 0 := fun h => ex.chart_num (by rw [h, atOne_zero_s])
  have hN1 : ex.Num₁ ≠ 0 := fun h => hNum0 (by rw [ex.mult, h, mul_zero])
  have hA'0 : A' ≠ 0 := fun h => hN1 (by rw [h1, h, mul_zero])
  have hB0 : B ≠ 0 := fun h => src.Den_ne (by rw [h2, h, mul_zero])
  obtain ⟨c₁, hc₁⟩ := atOne_of_vars hg₁
  obtain ⟨c₂, hc₂⟩ := atOne_of_vars hg₂
  have hB1 : atOne B ≠ 0 := by rw [atOne_eq_atVal]; exact atVal_ne_of_factors hB0 hB 1
  -- the chart at `w = 1`
  obtain ⟨c₀, hc₀, hch⟩ := ex.chart
  rw [ex.mult, h1, h2] at hch
  simp only [atOne_mul_s] at hch
  rw [hc₁, hc₂] at hch
  have hc₁0 : c₁ ≠ 0 := by
    rintro rfl
    apply ex.chart_num
    rw [ex.mult, h1]; simp only [atOne_mul_s]; rw [hc₁, C_0, zero_mul, mul_zero]
  have hc₂0 : c₂ ≠ 0 := by
    rintro rfl
    apply ex.chart_den
    rw [h2]; simp only [atOne_mul_s]; rw [hc₂, C_0, zero_mul]
  have hat : atOne ((∏ l, src.F l) * A') = C (c₀ * c₂ / c₁) * (∏ l, uPoly l) * atOne B := by
    rw [atOne_mul_s]
    have hC1 : (C c₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ) ≠ 0 := C_ne_zero.2 hc₁0
    apply mul_left_cancel₀ hC1
    have e : (C c₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ) * C (c₀ * c₂ / c₁) = C c₀ * C c₂ := by
      rw [← C_mul, ← C_mul]; congr 1; field_simp
    calc C c₁ * (atOne (∏ l, src.F l) * atOne A')
        = atOne (∏ l, src.F l) * (C c₁ * atOne A') := by ring
      _ = C c₀ * (∏ l, uPoly l) * (C c₂ * atOne B) := hch
      _ = (C c₁ * C (c₀ * c₂ / c₁)) * ((∏ l, uPoly l) * atOne B) := by rw [e]; ring
      _ = C c₁ * (C (c₀ * c₂ / c₁) * (∏ l, uPoly l) * atOne B) := by ring
  refine ⟨⟨src.d, src.hd, src.F, ex.F_irr, ex.F_dvd, ex.F_conj, ex.F_graph, A', B, hA'0, hB0,
    homogX_of_dvd hNum0 ex.hom_num (by rw [ex.mult, h1]; exact ⟨(∏ l, src.F l) * g₁, by ring⟩),
    homogX_of_dvd src.Den_ne ex.hom_den (by rw [h2]; exact dvd_mul_left _ _),
    fun p hp hpd => (hp.prime.dvd_or_dvd hpd).elim (hA' p hp) (hB p hp), hB1,
    ⟨c₀ * c₂ / c₁, div_ne_zero (mul_ne_zero hc₀ hc₂0) hc₁0, hat⟩⟩, rfl, fun p hp hpd => ?_, mul_ne_zero hA'0 hB0⟩
  have hNumF : ∀ i, src.F i ∣ src.Num := fun i => by
    rw [ex.mult]; exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  rcases hp.prime.dvd_or_dvd hpd with hpA | hpB
  · have hpN : p ∣ src.Num := by rw [ex.mult, h1]; exact (hpA.mul_left _).mul_left _
    refine ⟨hpN.mul_right _, hA' p hp hpA, fun i hpF => ?_⟩
    have hass := hp.associated_of_dvd (ex.F_irr i) hpF
    exact ex.mult_one i (by rw [h1]; exact hass.symm.dvd.trans (hpA.mul_left _))
  · have hpD : p ∣ src.Den := by rw [h2]; exact hpB.mul_left _
    refine ⟨hpD.mul_left _, hB p hp hpB, fun i hpF => ?_⟩
    have hass := hp.associated_of_dvd (ex.F_irr i) hpF
    exact src.cop (src.F i) (ex.F_irr i) (hNumF i) (hass.symm.dvd.trans hpD)

/-- **the hypothesis of `cover_field_grid`** at one active orbit, from the source statements -/
theorem cover_hyp_of (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx) (src : SepSource MM S3 ED Δ Dx)
    (ex : SepExtra src) :
    ∃ ss : ScalarSource' MM.T S3.f, Nonempty (SepBQ MM S3 ED Δ ss.d ss.A' ss.B) := by
  obtain ⟨ss, hd, hfac, h0⟩ := scalarSource_of src ex
  refine ⟨ss, ?_⟩
  rw [hd]
  exact sepBQ_of hΔ hDx src ss.A' ss.B h0 hfac

/-- **the field `cover`** from `NormGridHyp`, the two graph inputs, `PolarE`, and the source statements
(`SepSource`, `SepExtra`) at every active orbit -/
theorem cover_field_sep (hG : NormGridHyp)
    (hA : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ)
    (hL : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → ActiveGraphInput MM S3 ED Δ)
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → PolarE MM S3 ED Δ)
    (hS : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
      ∃ Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃), PdExt Dx ∧
        ∃ src : SepSource MM S3 ED Δ Dx, Nonempty (SepExtra src)) :
    CoverFieldStmt :=
  cover_field_grid hG hA hL hP fun MM S3 ED Δ hΔ => by
    obtain ⟨Dx, hDx, src, ⟨ex⟩⟩ := hS MM S3 ED Δ hΔ
    exact cover_hyp_of hΔ hDx src ex

end Sep

end S45

end Circle
