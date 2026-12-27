import P.S45.Cover

/-!
# S45/CoverGen — the cover reduction (B4.16–B4.18) for a general comparison of the reduced width

`S45.Eq6` and `S45.CoverData` bound the reduced width strictly, `𝒲(∏ D_j) < a`. The quarter
(QUARTER.md l.186–198, quarter/mixednorm.md l.517–520, "strict versus
non-strict") gives only `𝒲(∏ D_j) ≤ 1/4`. The proof of `CoverData.eq6` uses the width bound in two
places only: `2𝒲 < 1` for the separation of the lists (`CoverData.exists_list`, via `a ≤ 1/2`), and
monotonicity at the end (`∏_{j ∈ list l} D_j ∣ ∏_j D_j`). So the factorization holds with the bound
"`≤ 𝒲(∏_j D_j)`" itself (`CoverData.eq6_le`), and then with any predicate `P` closed downwards and
satisfied by `𝒲(∏_j D_j)` (`CoverData.eq6With`).

* `Eq6With.mono` — `Eq6With` is monotone in the predicate.
* `eq6_iff` — `S45.Eq6 T a d l F ↔ Eq6With T d l F (· < a)` (form).
* `CoverData.eq6_le` — (6) with the bound `≤ 𝒲(∏_j D_j)`, for `a ≤ 1/2`.
* `CoverData.eq6With` — (6) for any downward closed `P` with `P (𝒲(∏_j D_j))`.
* `cover_factorization_with` — B4.16–B4.18 in form (powers of `w` on both sides of (7),
  `exp` written out), for any such `P`. Both uses are instances: `P = (· < a)` (`cover_factorization_lt`,
  `cover_factorization`) and `P = (· ≤ b)` (`cover_factorization_le`, the quarter's
  `quarter_cover` with `b = 1/4`, from a `CoverData` at `a = 1/2`).
* `cover_factorization_proof` — `cover_factorization`, word for word, from the named input
  `CoverInput` (B4.13–B4.15 deliver a `CoverData` at `a = mass`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- `Eq6With` is monotone in the predicate on the reduced width -/
theorem Eq6With.mono {T : Trio m₁ m₂ m₃} {d : ℕ} {l : Fin 3} {F : Pwx m₁ m₂ m₃} {P Q : ℝ → Prop}
    (h : Eq6With T d l F P) (hPQ : ∀ x, P x → Q x) : Eq6With T d l F Q := by
  obtain ⟨n, D, e, c, hc, hD, hne, hu, heq, hw⟩ := h
  exact ⟨n, D, e, c, hc, hD, hne, hu, heq, hPQ _ hw⟩

/-- the strict (6) is `Eq6With` at `(· < a)` -/
theorem eq6_iff {T : Trio m₁ m₂ m₃} {a : ℝ} {d : ℕ} {l : Fin 3} {F : Pwx m₁ m₂ m₃} :
    Eq6 T a d l F ↔ Eq6With T d l F (· < a) := Iff.rfl

/-- a predicate on widths closed downwards -/
def DownClosed (P : ℝ → Prop) : Prop := ∀ x y, x ≤ y → P y → P x

theorem downClosed_lt (a : ℝ) : DownClosed (· < a) := fun _ _ hxy hy => lt_of_le_of_lt hxy hy

theorem downClosed_le (a : ℝ) : DownClosed (· ≤ a) := fun _ _ hxy hy => le_trans hxy hy

variable {T : Trio m₁ m₂ m₃} {a : ℝ} {f : Fin 3 → Pwx m₁ m₂ m₃} (cd : CoverData T a f)

/-- **B4.18, (6)** with the bound `𝒲(∏_{list l} D_j) ≤ 𝒲(∏_j D_j)` (same proof as `CoverData.eq6`;
only the last step changes) -/
theorem CoverData.eq6_le (ha : a ≤ 1 / 2) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (l : Fin 3) :
    Eq6With T cd.d l (cd.F l) (· ≤ width T cd.d (∏ j, cd.D j)) := by
  classical
  choose lam hlam using cd.exists_list ha h₁ h₂ h₃
  have hDb : ∀ j, atOne (cd.D j) ≠ 0 := fun j => atOne_ne_zero (cd.D_prim j)
  obtain ⟨c, hc, hspec⟩ := cd.spec
  let G : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun l => atOne (cd.F l) *
    ∏ j ∈ Finset.univ.filter (fun j => lam j = l), atOne (cd.D j) ^ (cd.e j).toNat
  let H : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun l => uPoly l *
    ∏ j ∈ Finset.univ.filter (fun j => lam j = l), atOne (cd.D j) ^ (-cd.e j).toNat
  have hDs : ∀ l, ∀ j ∈ Finset.univ.filter (fun j => lam j = l), SL l (atOne (cd.D j)) := by
    intro l j hj
    have := (Finset.mem_filter.1 hj).2
    subst this
    exact atOne_onlyList (hlam j)
  have hfib : ∀ g : Fin cd.n → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
      ∏ l, ∏ j ∈ Finset.univ.filter (fun j => lam j = l), g j = ∏ j, g j := fun g =>
    Finset.prod_fiberwise Finset.univ lam g
  obtain ⟨c', hc', h⟩ := separate (G := G) (H := H)
    (fun l => (show SL l (atOne (cd.F l)) from atOne_onlyList (cd.F_list l)).mul
      (SL.prod _ fun j hj => (hDs l j hj).pow _))
    (fun l => (show SL l (uPoly l) from uPoly_onlyList l).mul
      (SL.prod _ fun j hj => (hDs l j hj).pow _))
    (fun l => mul_ne_zero (atOne_ne_zero (cd.F_prim l))
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hDb j)))
    (fun l => mul_ne_zero (uPoly_ne_zero h₁ h₂ h₃ l)
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hDb j))) hc (by
      simp only [G, H, Finset.prod_mul_distrib, hfib]
      rw [hspec, mul_assoc]) l
  let S := {j : Fin cd.n // lam j = l}
  let en : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have hre : ∀ {M : Type} [CommMonoid M] (g : Fin cd.n → M),
      ∏ i, g (en i) = ∏ j ∈ Finset.univ.filter (fun j => lam j = l), g j := fun g => by
    rw [Equiv.prod_comp en fun s : S => g s]
    exact (Finset.prod_subtype _ (by simp) g).symm
  refine ⟨Fintype.card S, fun i => cd.D (en i), fun i => -cd.e (en i), c', hc', fun i => ?_,
    fun i i' hii' => cd.D_ne _ _ fun h' => hii' (en.injective (Subtype.ext h')), cd.F_graph l, ?_, ?_⟩
  · refine ⟨?_, cd.D_irr _, cd.D_prim _, cd.D_hom _⟩
    have := hlam (en i)
    rwa [(en i).2] at this
  · simp only [neg_neg]
    rw [hre fun j => atOne (cd.D j) ^ (cd.e j).toNat, hre fun j => atOne (cd.D j) ^ (-cd.e j).toNat]
    refine h.trans ?_
    simp only [H]; ring
  · refine width_le_of_dvd T cd.d (Finset.prod_ne_zero_iff.2 fun j _ => cd.D_ne_zero j) ?_
    rw [hre cd.D]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

/-- **B4.18, (6)** for any downward closed comparison `P` satisfied by `𝒲(∏_j D_j)` -/
theorem CoverData.eq6With (ha : a ≤ 1 / 2) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    {P : ℝ → Prop} (hP : DownClosed P) (hW : P (width T cd.d (∏ j, cd.D j))) (l : Fin 3) :
    Eq6With T cd.d l (cd.F l) P :=
  Eq6With.mono (cd.eq6_le ha h₁ h₂ h₃ l) fun x hx => hP x _ hx hW

/-- **B4.16–B4.18 for a general comparison**, in form: (7) with powers of `w` on both
sides, the widths, and (6) with the bound `P`. -/
theorem cover_factorization_with (hf : ∀ l, Irreducible (f l)) (ha : a ≤ 1 / 2) (h₁ : 0 < m₁)
    (h₂ : 0 < m₂) (h₃ : 0 < m₃) {P : ℝ → Prop} (hP : DownClosed P)
    (hW : P (width T cd.d (∏ j, cd.D j))) :
    0 < cd.d ∧ ∀ l : Fin 3, ∃ F : Pwx m₁ m₂ m₃,
      OnlyList l F ∧ Irreducible F ∧ LaurentPrimitive F ∧ HomogX F ∧
      (∃ (c : ℂ) (r₁ r₂ : ℕ), c ≠ 0 ∧
        X none ^ r₁ * coverSubst cd.d (f l) =
          C c * X none ^ r₂ *
            ∏ j : Fin cd.d, rot (Complex.exp (2 * Real.pi * Complex.I * j / cd.d)) F) ∧
      width T cd.d F = width T 1 (f l) ∧
      Eq6With T cd.d l F P := by
  refine ⟨cd.hd, fun l => ?_⟩
  obtain ⟨c, hc, h7⟩ := cover_norm cd.hd (hf l) (cd.F_irr l) (cd.F_dvd l) (cd.F_conj l)
  refine ⟨cd.F l, cd.F_list l, cd.F_irr l, cd.F_prim l, cd.F_hom l, ⟨c, 0, 0, hc, ?_⟩,
    width_of_norm T cd.hd (hf l).ne_zero (cd.F_irr l).ne_zero hc h7,
    cd.eq6With ha h₁ h₂ h₃ hP hW l⟩
  simp only [pow_zero, one_mul, mul_one]
  exact h7

/-- the strict instance (`P = (· < a)`, `cover_factorization`) -/
theorem cover_factorization_lt (hf : ∀ l, Irreducible (f l)) (ha : a ≤ 1 / 2) (h₁ : 0 < m₁)
    (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    0 < cd.d ∧ ∀ l : Fin 3, ∃ F : Pwx m₁ m₂ m₃,
      OnlyList l F ∧ Irreducible F ∧ LaurentPrimitive F ∧ HomogX F ∧
      (∃ (c : ℂ) (r₁ r₂ : ℕ), c ≠ 0 ∧
        X none ^ r₁ * coverSubst cd.d (f l) =
          C c * X none ^ r₂ *
            ∏ j : Fin cd.d, rot (Complex.exp (2 * Real.pi * Complex.I * j / cd.d)) F) ∧
      width T cd.d F = width T 1 (f l) ∧
      Eq6With T cd.d l F (· < a) :=
  cover_factorization_with cd hf ha h₁ h₂ h₃ (downClosed_lt a) cd.D_width

/-- the non-strict instance (`P = (· ≤ b)`; the quarter's `quarter_cover` is `a = 1/2`, `b = 1/4`) -/
theorem cover_factorization_le (hf : ∀ l, Irreducible (f l)) (ha : a ≤ 1 / 2) (h₁ : 0 < m₁)
    (h₂ : 0 < m₂) (h₃ : 0 < m₃) {b : ℝ} (hb : width T cd.d (∏ j, cd.D j) ≤ b) :
    0 < cd.d ∧ ∀ l : Fin 3, ∃ F : Pwx m₁ m₂ m₃,
      OnlyList l F ∧ Irreducible F ∧ LaurentPrimitive F ∧ HomogX F ∧
      (∃ (c : ℂ) (r₁ r₂ : ℕ), c ≠ 0 ∧
        X none ^ r₁ * coverSubst cd.d (f l) =
          C c * X none ^ r₂ *
            ∏ j : Fin cd.d, rot (Complex.exp (2 * Real.pi * Complex.I * j / cd.d)) F) ∧
      width T cd.d F = width T 1 (f l) ∧
      Eq6With T cd.d l F (· ≤ b) :=
  cover_factorization_with cd hf ha h₁ h₂ h₃ (downClosed_le b) hb

/-- **B4.13–B4.15 (named input)**: for every matched minimum and its §3 data, the data of the
distinguished branch with `𝒲(∏ D_j) < a` (`a` the mass). -/
def CoverInput : Prop :=
  UnitaryRankBound → StripTheorem → ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T),
    Nonempty (CoverData MM.T MM.T.A.mass S3.f)

/-- **B4.13–B4.18**: `cover_factorization`, word for word, from `CoverInput` -/
theorem cover_factorization_proof (hC : CoverInput) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) :
    ∃ d : ℕ, 0 < d ∧ ∀ l : Fin 3, ∃ F : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      OnlyList l F ∧ Irreducible F ∧ LaurentPrimitive F ∧ HomogX F ∧
      (∃ (c : ℂ) (r₁ r₂ : ℕ), c ≠ 0 ∧
        X none ^ r₁ * coverSubst d (S3.f l) =
          C c * X none ^ r₂ *
            ∏ j : Fin d, rot (Complex.exp (2 * Real.pi * Complex.I * j / d)) F) ∧
      width MM.T d F = width MM.T 1 (S3.f l) ∧
      Eq6With MM.T d l F (· < MM.T.A.mass) := by
  obtain ⟨cd⟩ := hC hU hstrip MM S3
  have h₁ : 0 < m₁ := lt_of_lt_of_le (by norm_num) MM.counts.1
  have h₂ : 0 < m₂ := lt_of_lt_of_le (by norm_num) MM.counts.2.1
  have h₃ : 0 < m₃ := lt_of_lt_of_le (by norm_num) MM.counts.2.2
  have ha : MM.T.A.mass ≤ 1 / 2 := le_trans MM.le_third (by norm_num)
  exact ⟨cd.d, cover_factorization_lt cd (fun l => (S3.hf l).2.1) ha h₁ h₂ h₃⟩

end S45

end Circle
