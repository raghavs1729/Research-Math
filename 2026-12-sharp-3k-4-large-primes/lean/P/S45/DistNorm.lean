import P.Circle.NormStatements

/-!
# S45/DistNorm — B4.8, the norm count (`lem:w2-norm`, w2-a7.tex l.562–587)

**Statement finding (`normCount`, `Circle/NormStatements.lean`).** outline assumes
`L ∣ N^k` for a spanning family of **one** positive plane `𝒰` (`PosPlaneAt`, i.e. at one admissible
order `Q`, with no lower bound on `Q`). The source's proof substitutes `z = T^Q`, `x = G(T)ᵀp` "for a large
grid" and uses the divisibility for the positive fields **at that grid order**; it ends with
`Q w(L) + kεQ ≤ k a Q + O(1)` and lets `Q → ∞`. With the divisibility at a single `Q` the argument gives one
inequality with an unknown constant, not `w(L) < k a`. Corrected statement (`normCount_corrected`): the
divisibility is assumed for every positive plane at every large admissible order `Q`
(`∃ Q₁, ∀ Q ≥ Q₁, ∀ 𝒰` positive at `Q`, `∀` spanning `Y`, `DividesPow`). The source's two uses supply exactly
this: `prop:w2-mixed` ("ord `λ(Y)` ≥ 1" for every positive field, any large `Q`, `lem:w2-ram` (i)) and
`prop:w2-sep` (b) ("divides `ℓ(Y)` for every positive field `Y`"). I have no counterexample to the
form. (The same hidden quantifier is in the source's statement of `lem:w2-norm`: "`Y` a positive
field … suppose `Λ` divides `N^n`"; its proof and both applications use all large `Q`.)

**What is proved here** (compiles, standard axioms):
* `count_core` — the zero count on `ℙ¹`: if `Λ ∣ A^k W` with `W` coprime to `Λ`, and `A` vanishes on a finite
  set `Z` where `Λ` does not, then `deg Λ + k |Z| ≤ k deg A`;
* `natDegree_le_card` — at most simple poles at the points of `S` and regularity at `∞` give
  `deg A ≤ deg B ≤ |S|`;
* `lt_of_counts` — `Q w + kεQ ≤ k a Q + C` for arbitrarily large `Q` gives `w < k a`;
* `normCount_corrected` — the corrected B4.8 from the grid input `NormGrid` at every large admissible `Q`.

**The grid input `NormGrid`** (one statement per grid order `Q`, all from section 3 and the grid; exact form
below): for `p` generic and the combination coefficients of a generic global section of `𝓕` vanishing on the
band and at `⌊εQ⌋` further ordinary points (`lem:w2-posfields`: line degrees `≥ ηQ`), the substituted norm is
`N̂ = A/B` with `deg A ≤ deg B` (regular at `∞`), `B ∣ ∏_{s∈𝒮}(T − T_s)` (at most simple poles at the `T_s`,
`lem:w2-polar`; regular elsewhere by integrality), `|𝒮| ≤ aQ + C`; `A` vanishes at the `⌊εQ⌋` further points
`Z`, where the substituted `L̂` does not (`L̂`'s zeros depend on `p`: primitivity and `lem:w2-tangdiv` (c));
`deg L̂ ≥ Q w(L) − C` (`lem:w2-inputs` (a): extreme exponents `Q l(L) + O(1)`, `Q t(L) + O(1)`, not
cancelling); and `L ∣ N^k` specializes to `L̂ ∣ A^k W` with `W` (denominators of `R̂` and the `B^k`) coprime to
`L̂` (poles of `R̂` lie over poles of its `z`-coefficients, independent of `p`).
-/

open Polynomial

noncomputable section

namespace Circle

namespace S45

/-! ### Counting on `ℙ¹` -/

/-- **the zero count**: `deg Λ + k |Z| ≤ k deg A` -/
theorem count_core {A Λ W : ℂ[X]} {k : ℕ} (hA : A ≠ 0) (hdiv : Λ ∣ A ^ k * W) (hcop : IsCoprime Λ W)
    (Z : Finset ℂ) (hZ : ∀ t ∈ Z, A.eval t = 0) (hZΛ : ∀ t ∈ Z, Λ.eval t ≠ 0) :
    Λ.natDegree + k * Z.card ≤ k * A.natDegree := by
  classical
  have h1 : Λ ∣ A ^ k := hcop.dvd_of_dvd_mul_right hdiv
  set P : ℂ[X] := ∏ t ∈ Z, (X - C t) with hP
  have hPA : P ∣ A := by
    have hle : Z.val ≤ A.roots := by
      rw [Multiset.le_iff_subset Z.nodup]
      intro t ht
      exact (mem_roots hA).2 (hZ t ht)
    have := (Multiset.prod_X_sub_C_dvd_iff_le_roots hA Z.val).2 hle
    exact this
  have hcopP : IsCoprime Λ (P ^ k) := by
    refine IsCoprime.pow_right ?_
    rw [hP]
    refine IsCoprime.prod_right fun t ht => ?_
    refine (isCoprime_comm.1 ?_)
    exact (irreducible_X_sub_C t).coprime_iff_not_dvd.2 fun hd =>
      hZΛ t ht ((dvd_iff_isRoot).1 hd)
  have h2 : Λ * P ^ k ∣ A ^ k := hcopP.mul_dvd h1 (pow_dvd_pow_of_dvd hPA k)
  have hAk : A ^ k ≠ 0 := pow_ne_zero _ hA
  have h3 := natDegree_le_of_dvd h2 hAk
  have hΛ0 : Λ ≠ 0 := by
    rintro rfl
    exact hAk (zero_dvd_iff.1 h1)
  have hP0 : P ≠ 0 := by
    rw [hP]; exact Finset.prod_ne_zero_iff.2 fun t _ => X_sub_C_ne_zero t
  rw [natDegree_mul hΛ0 (pow_ne_zero _ hP0), natDegree_pow, natDegree_pow] at h3
  have hPdeg : P.natDegree = Z.card := by
    rw [hP, natDegree_prod _ _ fun t _ => X_sub_C_ne_zero t]
    simp
  rw [hPdeg] at h3
  exact h3

/-- **poles**: `deg A ≤ deg B ∣ ∏_{s∈S}(T − s)` gives `deg A ≤ |S|` -/
theorem natDegree_le_card {A B : ℂ[X]} (hAB : A.natDegree ≤ B.natDegree) (S : Finset ℂ)
    (hB : B ∣ ∏ s ∈ S, (X - C s)) : A.natDegree ≤ S.card := by
  have hP0 : (∏ s ∈ S, (X - C s)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => X_sub_C_ne_zero t
  have h := natDegree_le_of_dvd hB hP0
  rw [natDegree_prod _ _ fun t _ => X_sub_C_ne_zero t] at h
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at h
  exact hAB.trans h

/-- **`Q → ∞`**: `Q w + kεQ ≤ k a Q + C` for arbitrarily large `Q` gives `w < k a` -/
theorem lt_of_counts {w a ε C : ℝ} {k : ℕ} (hk : 0 < k) (hε : 0 < ε)
    (h : ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ (Q : ℝ) * w + k * ε * Q ≤ k * a * Q + C) : w < k * a := by
  by_contra hw
  push Not at hw
  have hkε : (0 : ℝ) < k * ε := mul_pos (Nat.cast_pos.2 hk) hε
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt (C / (k * ε))
  obtain ⟨Q, hQ, hQi⟩ := h Q₀
  have hQ' : C / (k * ε) < Q := lt_of_lt_of_le hQ₀ (Nat.cast_le.2 hQ)
  have h1 : (k * ε) * Q ≤ C := by nlinarith
  have h2 : C < (k * ε) * Q := by rwa [div_lt_iff₀ hkε, mul_comm] at hQ'
  linarith

/-! ### The corrected norm count -/

variable {m₁ m₂ m₃ : ℕ}

/-- `𝒰` is a positive plane at the order `Q` (`PosPlaneAt` with `Q` named) -/
def PosPlaneAtQ (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (Q : ℕ) [NeZero Q]
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) : Prop :=
  ∃ (dF L q₀ k : ℕ) (η : ℝ), 0 < η ∧ 0 < q₀ ∧ Admissible q₀ Q ∧ η * Q ≤ k ∧
    let cl : Fin 3 → Bool := ![true, true, false]
    𝒰 = MM.T.posPlane S3.Rsp Q cl L dF k ∧
    MM.T.GammaSpan S3.Rsp Q cl L dF (k - ⌈η * Q⌉₊) = MM.T.GammaSpan S3.Rsp Q cl L dF k ∧
    𝒰 ≠ ⊥ ∧ 𝒰 ≤ Hgen MM.T ∧ ED.active 𝒰 = ↑Δ

theorem PosPlaneAtQ.posPlaneAt {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} {Q : ℕ} [NeZero Q]
    {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (h : PosPlaneAtQ MM S3 ED Δ Q 𝒰) :
    PosPlaneAt MM S3 ED Δ 𝒰 := by
  obtain ⟨dF, L, q₀, k, η, h1, h2, h3, h4, h5⟩ := h
  exact ⟨dF, L, q₀, Q, k, η, inferInstance, h1, h2, h3, h4, h5⟩

/-- `L ∣ N^k` for every spanning family of every positive plane at the order `Q` -/
def DividesAtQ (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (k Q : ℕ) [NeZero Q] : Prop :=
  ∀ 𝒰, PosPlaneAtQ MM S3 ED Δ Q 𝒰 → ∀ {r : ℕ} (Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    SpansWith 𝒰 Y → DividesPow ED Δ Y L k

/-- **Grid input of B4.8 at the order `Q`** (`lem:w2-norm`, proof; see the module doc for the source of each
clause): for `L` Laurent-primitive with `L(1,·) ≢ 0` on `E` (used for "the zeros of `L̂` depend on `p`"), if
`L ∣ N^k` at the order `Q`, the substitution `z = T^Q`, `x = G(T)ᵀp` (generic `p`) along a generic
global section of `𝓕` vanishing on the band and at `⌊εQ⌋` further points gives `N̂ = A/B` and `L̂` with: -/
def NormGrid (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (k : ℕ) (ε κ : ℝ) (Q : ℕ) [NeZero Q] :
    Prop :=
  LaurentPrimitive L → MvPolynomial.aeval genE (atOne L) ≠ 0 → DividesAtQ MM S3 ED Δ L k Q →
    ∃ (A B Λ W : ℂ[X]) (S Z : Finset ℂ),
      A ≠ 0 ∧
      -- `N̂ = A/B`: regular at `∞`, at most simple poles at the `T_s` (`lem:w2-polar`), `|𝒮| ≤ aQ + C`
      A.natDegree ≤ B.natDegree ∧ B ∣ ∏ s ∈ S, (X - C s) ∧ (S.card : ℝ) ≤ MM.T.A.mass * Q + κ ∧
      -- vanishing at `⌊εQ⌋` further points, not zeros of `L̂` (`lem:w2-posfields`, genericity of `p`)
      ε * Q ≤ Z.card ∧ (∀ t ∈ Z, A.eval t = 0) ∧ (∀ t ∈ Z, Λ.eval t ≠ 0) ∧
      -- `L̂` has `Q w(L) + O(1)` zeros in `ℂ^×` (`lem:w2-inputs` (a))
      (Q : ℝ) * width MM.T 1 L ≤ Λ.natDegree + κ ∧
      -- `N^k = L R` specializes (`R̂` regular at the zeros of `L̂`)
      Λ ∣ A ^ k * W ∧ IsCoprime Λ W

/-- the count at one order `Q` -/
theorem count_at {A B Λ W : ℂ[X]} {S Z : Finset ℂ} {k Q : ℕ} {a ε C w : ℝ} (hA : A ≠ 0)
    (hAB : A.natDegree ≤ B.natDegree) (hB : B ∣ ∏ s ∈ S, (X - Polynomial.C s))
    (hS : (S.card : ℝ) ≤ a * Q + C) (hZc : ε * Q ≤ Z.card) (hZ : ∀ t ∈ Z, A.eval t = 0)
    (hZΛ : ∀ t ∈ Z, Λ.eval t ≠ 0) (hw : (Q : ℝ) * w ≤ Λ.natDegree + C) (hdiv : Λ ∣ A ^ k * W)
    (hcop : IsCoprime Λ W) :
    (Q : ℝ) * w + k * ε * Q ≤ k * a * Q + (k * C + C) := by
  have h1 := count_core hA hdiv hcop Z hZ hZΛ
  have h2 := natDegree_le_card hAB S hB
  have h3 : (Λ.natDegree : ℝ) + k * Z.card ≤ k * S.card := by
    have : Λ.natDegree + k * Z.card ≤ k * S.card := h1.trans (Nat.mul_le_mul_left k h2)
    exact_mod_cast this
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_left hZc hk0, mul_le_mul_of_nonneg_left hS hk0]

/-- **B4.8, corrected** (statement finding above): `normCount` with the divisibility at every
large admissible order, from the grid input at every large admissible order -/
theorem normCount_corrected (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hL : LaurentPrimitive L)
    (hLE : MvPolynomial.aeval genE (atOne L) ≠ 0) (k : ℕ) (hk : k = 1 ∨ k = 2)
    (hdiv : ∃ Q₁ : ℕ, ∀ Q ≥ Q₁, ∀ [NeZero Q], DividesAtQ MM S3 ED Δ L k Q)
    (hgrid : ∃ (q₀ : ℕ) (ε C : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L k ε C Q) :
    width MM.T 1 L < k * MM.T.A.mass := by
  obtain ⟨Q₁, hQ₁⟩ := hdiv
  obtain ⟨q₀, ε, C, Q₂, hq₀, hε, hg⟩ := hgrid
  have hk0 : 0 < k := by rcases hk with rfl | rfl <;> norm_num
  refine lt_of_counts (C := k * C + C) hk0 hε fun Q₀ => ?_
  set Q := q₀ * (Q₀ + Q₁ + Q₂ + 1) with hQdef
  have hQpos : 0 < Q := Nat.mul_pos hq₀ (Nat.succ_pos _)
  have : NeZero Q := ⟨hQpos.ne'⟩
  have hle : Q₀ + Q₁ + Q₂ + 1 ≤ Q := Nat.le_mul_of_pos_left _ hq₀
  have hadm : Admissible q₀ Q := ⟨hQpos, Dvd.intro _ rfl⟩
  obtain ⟨A, B, Λ, W, S, Z, hA, hAB, hB, hS, hZc, hZ, hZΛ, hw, hdv, hcop⟩ :=
    hg Q (by omega) hadm hL hLE (hQ₁ Q (by omega))
  exact ⟨Q, by omega, count_at hA hAB hB hS hZc hZ hZΛ hw hdv hcop⟩

end S45

end Circle
