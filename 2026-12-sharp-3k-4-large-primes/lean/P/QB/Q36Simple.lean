import P.QB.Q36Phases2

/-!
# QB/Q36Simple — simple and disjoint phases from simple roots of `P`

By (7), `T^a P̃ = c T^b ∏_j P̃_j` as polynomials (`P̃`, `P̃_j` the shifted `P`, `P_j`), so the multiplicity of a
nonzero root of `P̃` is the sum of its multiplicities in the phases. Hence, if the nonzero roots of `P` are
simple, the phases have simple nonzero roots and no common nonzero root (`phases_of_simple`). So `Q36PhaseSimple`
and `Q36PhaseDisjoint` follow from the single input `Q36RootSimple` (generic simple nonzero roots of
`P = f_l(T^Q, X(T))`; `hsimple`), with the generic nonvanishing of the phases (`phase_extremes`).
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- (7) evaluated at `w = t^{Q/d}`, `x = X(t)` -/
lemma cover_eval (T : Trio m₁ m₂ m₃) {Q d : ℕ} (hdQ : d ∣ Q) {f F : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    {c : ℂ} {r₁ r₂ : ℕ}
    (h : X none ^ r₁ * coverSubst d f =
      C c * X none ^ r₂ * ∏ j : Fin d, rot (Complex.exp (2 * Real.pi * Complex.I * j / d)) F)
    (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ) :
    (t ^ (Q / d)) ^ r₁ * evalAt T Q x t f = c * (t ^ (Q / d)) ^ r₂ * ∏ j, phaseVal T Q d F j x t := by
  set pt : ZX m₁ m₂ m₃ → ℂ := fun o => Option.elim o (t ^ (Q / d)) (evalArr T Q x t)
  have h' := congrArg (eval pt) h
  have hcov : eval pt (coverSubst d f) = evalAt T Q x t f := by
    rw [coverSubst, eval_aeval', evalAt]
    refine congrArg (fun g => eval g f) (funext fun o => ?_)
    rcases o with _ | a
    · simp only [Option.elim, pt, map_pow, eval_X]
      rw [← pow_mul, Nat.div_mul_cancel hdQ]
    · simp [pt]
  have hrot : ∀ j : Fin d, eval pt (rot (Complex.exp (2 * Real.pi * Complex.I * j / d)) F) =
      phaseVal T Q d F j x t := by
    intro j
    rw [rot, eval_aeval', phaseVal]
    refine congrArg (fun g => eval g F) (funext fun o => ?_)
    rcases o with _ | a
    · simp [pt, zetaD]
    · simp [pt]
  simp only [map_mul, map_pow, eval_X, eval_C, map_prod, hcov, hrot] at h'
  simpa [pt] using h'

/-- the polynomial form of (7) -/
lemma cover_poly (T : Trio m₁ m₂ m₃) {Q d : ℕ} (hdQ : d ∣ Q) {f F : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    {n nF : ℕ} (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n)
    (hF : ∀ c ∈ F.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = nF) {c : ℂ} {r₁ r₂ : ℕ}
    (h : X none ^ r₁ * coverSubst d f =
      C c * X none ^ r₂ * ∏ j : Fin d, rot (Complex.exp (2 * Real.pi * Complex.I * j / d)) F)
    (x : Idx m₁ m₂ m₃ → ℤ → ℂ) :
    Polynomial.X ^ (shiftN T Q * (d * nF) + Q / d * r₁) * rootPoly Q f (shiftFam T Q (shiftN T Q) x) =
      Polynomial.C c * Polynomial.X ^ (Q / d * r₂ + shiftN T Q * n) * ∏ j, phPoly T Q d F j x := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (fun t (ht : t ∈ ({0}ᶜ : Set ℂ)) => ?_)
    (Set.Finite.infinite_compl (Set.finite_singleton 0)))
  have ht0 : t ≠ 0 := ht
  simp only [Set.mem_setOf_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_prod, eval_rootPoly_shift T Q hn x ht0,
    eval_phPoly T Q d hF _ x ht0, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hc := cover_eval T hdQ h x t
  rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_mul, ← pow_mul (t ^ shiftN T Q) nF d]
  linear_combination ((t ^ shiftN T Q) ^ (d * nF) * (t ^ shiftN T Q) ^ n) * hc

lemma count_roots_X_pow_mul {p : Polynomial ℂ} (hp : p ≠ 0) (k : ℕ) {r : ℂ} (hr : r ≠ 0) :
    (Polynomial.X ^ k * p).roots.count r = p.roots.count r := by
  classical
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hp), Multiset.count_add,
    Polynomial.roots_X_pow, Multiset.count_nsmul, Multiset.count_singleton, if_neg hr, mul_zero, zero_add]

/-- multiplicities of nonzero roots: `P` versus the phases -/
lemma count_root_eq_sum (T : Trio m₁ m₂ m₃) {Q d : ℕ} (hdQ : d ∣ Q) {f F : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    {n nF : ℕ} (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n)
    (hF : ∀ c ∈ F.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = nF) {c : ℂ} {r₁ r₂ : ℕ} (hc : c ≠ 0)
    (h : X none ^ r₁ * coverSubst d f =
      C c * X none ^ r₂ * ∏ j : Fin d, rot (Complex.exp (2 * Real.pi * Complex.I * j / d)) F)
    (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (hne : ∀ j, phPoly T Q d F j x ≠ 0) {r : ℂ} (hr : r ≠ 0) :
    rootPoly Q f (shiftFam T Q (shiftN T Q) x) ≠ 0 ∧
      (rootPoly Q f (shiftFam T Q (shiftN T Q) x)).roots.count r =
        ∑ j, (phPoly T Q d F j x).roots.count r := by
  classical
  have hP := cover_poly T hdQ hn hF h x
  have hprod : ∏ j, phPoly T Q d F j x ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hne j
  have hB : Polynomial.X ^ (Q / d * r₂ + shiftN T Q * n) * ∏ j, phPoly T Q d F j x ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hprod
  have hP0 : rootPoly Q f (shiftFam T Q (shiftN T Q) x) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, mul_assoc] at hP
    exact mul_ne_zero (Polynomial.C_ne_zero.2 hc) hB hP.symm
  refine ⟨hP0, ?_⟩
  have h1 := congrArg (fun p : Polynomial ℂ => p.roots.count r) hP
  rw [count_roots_X_pow_mul hP0 _ hr, mul_assoc, Polynomial.roots_C_mul _ hc,
    count_roots_X_pow_mul hprod _ hr, Polynomial.roots_prod _ _ hprod, Multiset.count_bind] at h1
  rw [h1]
  rfl

/-- **simple and disjoint phases from simple roots of `P`** -/
theorem phases_of_simple (T : Trio m₁ m₂ m₃) {Q d : ℕ} (hdQ : d ∣ Q)
    {f F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {n nF : ℕ}
    (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n)
    (hF : ∀ c ∈ F.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = nF) (h7 : CoverRel d f F)
    (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (hne : ∀ j, phPoly T Q d F j x ≠ 0)
    (hsimp : ∀ r ∈ nzRoots (rootPoly Q f (shiftFam T Q (shiftN T Q) x)),
      (rootPoly Q f (shiftFam T Q (shiftN T Q) x)).rootMultiplicity r = 1) :
    (∀ j, ∀ r ∈ nzRoots (phPoly T Q d F j x), (phPoly T Q d F j x).rootMultiplicity r = 1) ∧
      ∀ j j' t, j ≠ j' → t ∈ phSet T Q d F j x → t ∉ phSet T Q d F j' x := by
  classical
  obtain ⟨c, r₁, r₂, hc, h⟩ := h7
  -- membership in a phase as a root count
  have hmem : ∀ j t, t ∈ phSet T Q d F j x → 1 ≤ (phPoly T Q d F j x).roots.count t := by
    intro j t ht
    obtain ⟨ht0, h0⟩ := ht
    rw [Polynomial.count_roots, Nat.one_le_iff_ne_zero, Ne, Polynomial.rootMultiplicity_eq_zero_iff]
    push Not
    refine ⟨?_, hne j⟩
    rw [Polynomial.IsRoot, eval_phPoly T Q d hF j x ht0, h0, mul_zero]
  have hmem' : ∀ j t, t ∈ nzRoots (phPoly T Q d F j x) → t ∈ phSet T Q d F j x := by
    intro j t ht
    obtain ⟨-, h1, h2⟩ := mem_nzRoots ht
    rw [eval_phPoly T Q d hF j x h2] at h1
    exact ⟨h2, (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ h2))⟩
  -- the total multiplicity at a phase root is one
  have htot : ∀ j t, t ∈ phSet T Q d F j x →
      ∑ j', (phPoly T Q d F j' x).roots.count t = 1 := by
    intro j t ht
    obtain ⟨hP0, hsum⟩ := count_root_eq_sum T hdQ hn hF hc h x hne ht.1
    rw [← hsum, Polynomial.count_roots]
    refine hsimp t ?_
    simp only [nzRoots, Finset.mem_filter, Multiset.mem_toFinset]
    refine ⟨?_, ht.1⟩
    have h1 := hmem j t ht
    have : 1 ≤ (rootPoly Q f (shiftFam T Q (shiftN T Q) x)).roots.count t := by
      rw [hsum]
      exact le_trans h1 (Finset.single_le_sum (f := fun j' => (phPoly T Q d F j' x).roots.count t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    exact Multiset.count_pos.1 this
  refine ⟨fun j r hr => ?_, fun j j' t hjj' ht ht' => ?_⟩
  · have ht := hmem' j r hr
    have h1 := hmem j r ht
    have h2 := htot j r ht
    have h3 : (phPoly T Q d F j x).roots.count r ≤ 1 :=
      h2 ▸ Finset.single_le_sum (f := fun j' => (phPoly T Q d F j' x).roots.count r)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [← Polynomial.count_roots]; omega
  · have h1 := hmem j t ht
    have h2 := hmem j' t ht'
    have h3 := htot j t ht
    have h4 : (phPoly T Q d F j x).roots.count t + (phPoly T Q d F j' x).roots.count t ≤ 1 := by
      rw [← Finset.sum_pair (f := fun j'' => (phPoly T Q d F j'' x).roots.count t) hjj', ← h3]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega

/-- **simple nonzero roots of `P = f_l(T^Q, X(T))`, generically** (`lem:w3-phases`; `hsimple`), in the
shifted polynomial form -/
def Q36RootSimple : Prop := GenericInput fun QM S3 l Q _d _F x =>
  ∀ r ∈ nzRoots (rootPoly Q (S3.f l) (shiftFam QM.T Q (shiftN QM.T Q) x)),
    (rootPoly Q (S3.f l) (shiftFam QM.T Q (shiftN QM.T Q) x)).rootMultiplicity r = 1

/-- both phase inputs from `Q36RootSimple` -/
theorem phaseInputs_of_root (h : Q36RootSimple) : GenericInput fun QM S3 l Q d F x =>
    (∀ j, ∀ r ∈ nzRoots (phPoly QM.T Q d F j x), (phPoly QM.T Q d F j x).rootMultiplicity r = 1) ∧
    ∀ j j' t, j ≠ j' → t ∈ phSet QM.T Q d F j x → t ∉ phSet QM.T Q d F j' x := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD
  obtain ⟨q₁, Q₁, hq₁, h1⟩ := h hQU QM S3 l hW d F hCD
  obtain ⟨hd, -, hFirr, -, hFhom, h7, -⟩ := hCD
  obtain ⟨nF, hnF⟩ := hFhom
  obtain ⟨n, hn⟩ := (S3.hf l).2.2.2
  have hFs : F.support.Nonempty := MvPolynomial.support_nonempty.2 hFirr.ne_zero
  set Q₄ := ∑ v : Idx m₁ m₂ m₃, ⌈1 / (QM.T.endOf v - QM.T.startOf v)⌉₊
  refine ⟨q₁, Q₁ + Q₄ + d, hq₁, fun Q hQ h4d hQ0 => ?_⟩
  have hdQ : d ∣ Q := dvd_trans (Dvd.intro_left 4 rfl) h4d
  have hQd : 0 < Q / d := Nat.div_pos (by omega) hd
  have hle : ∀ a, plN QM.T Q (shiftN QM.T Q) a ≤ puN QM.T Q (shiftN QM.T Q) a := by
    intro a
    have h3 : ⌈1 / (QM.T.endOf a - QM.T.startOf a)⌉₊ ≤ Q₄ :=
      Finset.single_le_sum (f := fun v => ⌈1 / (QM.T.endOf v - QM.T.startOf v)⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have h4 : (⌈1 / (QM.T.endOf a - QM.T.startOf a)⌉₊ : ℝ) ≤ Q := by exact_mod_cast (by omega : _ ≤ Q)
    have h5 := le_trans (Nat.le_ceil (1 / (QM.T.endOf a - QM.T.startOf a))) h4
    rw [div_le_iff₀ (arc_len_pos QM.T a)] at h5
    have hdig := exists_digit QM.T a (Q := Q) (by linarith)
    rw [fullDigits, Finset.mem_Icc] at hdig
    exact Int.toNat_le_toNat (by omega)
  refine ((h1 Q hQ h4d (by omega)).and
    (Generically.forall_fintype fun j => phase_extremes QM.T hQd hle F hFs j)).mono
    fun ξ ⟨hsim, hext⟩ => ?_
  refine phases_of_simple QM.T hdQ hn hnF h7 _ (fun j h0 => (hext j).1 ?_) hsim
  rw [h0, Polynomial.coeff_zero]

theorem q36PhaseSimple_of (h : Q36RootSimple) : Q36PhaseSimple := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD
  obtain ⟨q₀, Q₀, hq₀, h'⟩ := phaseInputs_of_root h hQU QM S3 l hW d F hCD
  exact ⟨q₀, Q₀, hq₀, fun Q hQ h4d hQ0 => (h' Q hQ h4d hQ0).mono fun _ hx => hx.1⟩

theorem q36PhaseDisjoint_of (h : Q36RootSimple) : Q36PhaseDisjoint := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD
  obtain ⟨q₀, Q₀, hq₀, h'⟩ := phaseInputs_of_root h hQU QM S3 l hW d F hCD
  exact ⟨q₀, Q₀, hq₀, fun Q hQ h4d hQ0 => (h' Q hQ h4d hQ0).mono fun _ hx => hx.2⟩

end Circle.QB
