import P.QD.QD3Section

/-!
# QD/QD3Poles — `QuarterPolesInput` from local statements at `0`, `∞`, `𝒮` and a pole count

`QuarterPolesInput` (P/QD/QD3Section) bundles three steps of the source (`w3-norm.tex` l.119–121, l.139–145). Here it is
split, with the counting proved:

* **`QuarterNormPolyInput`** (l.119–121, via `lem:w3-Zprops` (a)): `N = ∏_{s∈Δ} ℓ^ι_s(Y)` is `n / D₂(T)`, `n ∈ ℂ[T,x]`,
  `D₂ ≠ 0` with roots in `{0} ∪ 𝒮`;
* **`QuarterPolesZeroInf`** (l.139–142, the frames of `lem:w3-grid` (a) at `0` and `∞`; uses no orbit property of `Δ`
  beyond the kernel field): for generic `p₀`, `g = N(T, G(T)ᵗp₀)` is nonzero, regular at `T = 0`, and its pole order at
  `∞` is `≤ |Δ| εQ + K`;
* **`QuarterPolesSimple`** (l.143–145, `lem:w3-polar` (c)): for every `p₀` and `ξ ∈ 𝒮`, `g` has at most a simple pole at
  `ξ`.

Proved: **`ratDeg_le_of_local`** (a rational function whose denominator divides `X^N D₂`, regular at `0`, with at most
simple poles at `𝒮 = {ζ^k : k < Q/4}` and pole order `≤ K` at `∞` has `ratDeg ≤ Q/4 + K`), and
**`polesInput_of_split`**. (`𝒮` contains `T = 1`, `k = 0`, as in the tree's grid; `Q/4 = aQ` since `mass = 1/4`.)
-/


noncomputable section

namespace Circle.QD3

open QC QD QD2 Polynomial

/-- `g` is regular at `ξ` -/
def RegAt (g : RatFunc ℂ) (ξ : ℂ) : Prop :=
  ∃ a b : ℂ[X], b.eval ξ ≠ 0 ∧ g = algebraMap ℂ[X] (RatFunc ℂ) a / algebraMap ℂ[X] (RatFunc ℂ) b

theorem denom_eval_ne_of_regAt {g : RatFunc ℂ} {ξ : ℂ} (h : RegAt g ξ) : g.denom.eval ξ ≠ 0 := by
  obtain ⟨a, b, hb, rfl⟩ := h
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  obtain ⟨r, hr⟩ := (RatFunc.denom_dvd hb0).2 ⟨a, rfl⟩
  intro h0
  apply hb
  rw [hr, eval_mul, h0, zero_mul]

/-- at most a simple pole at `ξ`: `(X − ξ)² ∤ denom` -/
theorem not_sq_dvd_denom {g : RatFunc ℂ} {ξ : ℂ}
    (h : RegAt (algebraMap ℂ[X] (RatFunc ℂ) (X - C ξ) * g) ξ) : ¬ (X - C ξ) ^ 2 ∣ g.denom := by
  rintro ⟨r, hr⟩
  set h' := algebraMap ℂ[X] (RatFunc ℂ) (X - C ξ) * g
  have hd := denom_eval_ne_of_regAt h
  -- `(X − ξ) num · denom h' = num h' · denom`
  have e1 : algebraMap ℂ[X] (RatFunc ℂ) ((X - C ξ) * g.num * h'.denom) =
      algebraMap ℂ[X] (RatFunc ℂ) (h'.num * g.denom) := by
    have h1 := RatFunc.num_div_denom h'
    have h2 := RatFunc.num_div_denom g
    have hD : algebraMap ℂ[X] (RatFunc ℂ) h'.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have hD' : algebraMap ℂ[X] (RatFunc ℂ) g.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    rw [map_mul, map_mul, map_mul]
    rw [div_eq_iff hD] at h1
    rw [div_eq_iff hD'] at h2
    calc algebraMap ℂ[X] (RatFunc ℂ) (X - C ξ) * algebraMap ℂ[X] (RatFunc ℂ) g.num *
          algebraMap ℂ[X] (RatFunc ℂ) h'.denom
        = algebraMap ℂ[X] (RatFunc ℂ) (X - C ξ) * (g * algebraMap ℂ[X] (RatFunc ℂ) g.denom) *
          algebraMap ℂ[X] (RatFunc ℂ) h'.denom := by rw [← h2]
      _ = (h' * algebraMap ℂ[X] (RatFunc ℂ) h'.denom) * algebraMap ℂ[X] (RatFunc ℂ) g.denom := by ring
      _ = _ := by rw [← h1]
  have e2 := RatFunc.algebraMap_injective ℂ e1
  -- `(X − ξ)` divides `num · denom h'`
  have hdiv : (X - C ξ) ∣ g.num * h'.denom := by
    have : (X - C ξ) ^ 2 ∣ (X - C ξ) * (g.num * h'.denom) := by
      rw [← mul_assoc, e2, hr]; exact Dvd.dvd.mul_left (Dvd.intro _ rfl) _
    rw [pow_two] at this
    exact (mul_dvd_mul_iff_left (X_sub_C_ne_zero ξ)).1 this
  rcases (prime_X_sub_C ξ).dvd_or_dvd hdiv with h3 | h3
  · -- common factor of `num` and `denom`
    have h4 : (X - C ξ) ∣ g.denom := ⟨(X - C ξ) * r, by rw [hr]; ring⟩
    exact (prime_X_sub_C ξ).not_unit ((RatFunc.isCoprime_num_denom g).isUnit_of_dvd' h3 h4)
  · exact hd (by rw [← IsRoot.def, ← dvd_iff_isRoot]; exact h3)

/-- **the pole count** -/
theorem ratDeg_le_of_local (Q : ℕ) [NeZero Q] (g : RatFunc ℂ) (D : ℂ[X]) (hD : D ≠ 0)
    (hDr : ∀ t, D.IsRoot t → t = 0 ∨ ∃ k < Q / 4, t = zeta Q ^ k)
    (hdvd : g.denom ∣ D) (h0 : RegAt g 0)
    (hS : ∀ k < Q / 4, RegAt (algebraMap ℂ[X] (RatFunc ℂ) (X - C (zeta Q ^ k)) * g) (zeta Q ^ k))
    (K : ℕ) (hinf : g.num.natDegree ≤ g.denom.natDegree + K) :
    ratDeg g ≤ Q / 4 + K := by
  classical
  set d := g.denom with hdd
  have hd0 : d ≠ 0 := RatFunc.denom_ne_zero g
  -- the roots of `d` are simple and lie in `𝒮`
  have hroots : d.roots.toFinset ⊆ (Finset.range (Q / 4)).image (fun k => zeta Q ^ k) := by
    intro t ht
    rw [Multiset.mem_toFinset, mem_roots hd0] at ht
    have hDt : D.IsRoot t := by
      obtain ⟨r, hr⟩ := hdvd
      rw [IsRoot.def, hr, eval_mul, ht.eq_zero, zero_mul]
    rcases hDr t hDt with rfl | ⟨k, hk, rfl⟩
    · exact absurd ht.eq_zero (denom_eval_ne_of_regAt h0)
    · exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩
  have hnodup : d.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [count_roots]
    by_contra hlt
    push Not at hlt
    have h2 : (X - C t) ^ 2 ∣ d := (le_rootMultiplicity_iff hd0).1 hlt
    have hmem : t ∈ d.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hd0, ← dvd_iff_isRoot]
      exact (dvd_pow_self _ two_ne_zero).trans h2
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (hroots hmem)
    exact not_sq_dvd_denom (hS k (Finset.mem_range.1 hk)) h2
  have hdeg : d.natDegree ≤ Q / 4 := by
    rw [← IsAlgClosed.card_roots_eq_natDegree (k := ℂ), ← Multiset.toFinset_card_of_nodup hnodup]
    exact (Finset.card_le_card hroots).trans (Finset.card_image_le.trans (by simp))
  unfold ratDeg
  rw [← hdd]
  exact max_le (by omega) (by omega)

variable {m₁ m₂ m₃ : ℕ}

/-- **named input: `N ∈ ℂ(T)[p]`** (`w3-norm.tex` l.119–121, `lem:w3-Zprops` (a) after `z = T^Q`) -/
def QuarterNormPolyInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∀ ε : ℝ, 0 < ε → ∀ C : ℕ, ∀ Q : ℕ, ∀ [NeZero Q], (∀ l, ListGrid QM Q l) →
      let lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉
      let hi : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C
      ∀ c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        (∀ a u, (c a u).totalDegree ≤ C) →
        fieldXRange QM.T Q lo hi c ∈ quarterUQ ED Δ Q →
        ∀ ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsSubstLift Q ι →
        (∀ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c)) ≠ 0) →
        ∃ (n : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (D₂ : Polynomial ℂ), D₂ ≠ 0 ∧
          (∀ t : ℂ, D₂.IsRoot t → t = 0 ∨ ∃ k < Q / 4, t = zeta Q ^ k) ∧
          (∏ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c))) *
              polyBar (Polynomial.aeval (MvPolynomial.X none) D₂) = polyBar n

/-- **named input: poles of `N` at `0` and `∞`** (`w3-norm.tex` l.139–142): for generic `p₀`, `g = N(T, G(T)ᵗp₀)` is
nonzero, regular at `0`, with pole order `≤ |Δ| εQ + K` at `∞` (`K` depending on `ε`, `C` and the model) -/
def QuarterPolesZeroInf : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∀ ε : ℝ, 0 < ε → ∀ C : ℕ, ∃ K : ℕ, ∀ Q : ℕ, ∀ [NeZero Q], (∀ l, ListGrid QM Q l) →
      let lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉
      let hi : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C
      ∀ c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        (∀ a u, (c a u).totalDegree ≤ C) →
        fieldXRange QM.T Q lo hi c ∈ quarterUQ ED Δ Q →
        ∀ ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsSubstLift Q ι →
        (∀ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c)) ≠ 0) →
        ∀ (n : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (D₂ : Polynomial ℂ), D₂ ≠ 0 →
          (∏ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c))) *
              polyBar (Polynomial.aeval (MvPolynomial.X none) D₂) = polyBar n →
          ∃ c₀ : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c₀ ≠ 0 ∧ ∀ p₀ : Idx m₁ m₂ m₃ → ℂ, MvPolynomial.eval p₀ c₀ ≠ 0 →
            let g := toRat (specP p₀ (substX QM.T Q n)) / algebraMap (Polynomial ℂ) (RatFunc ℂ) D₂
            g ≠ 0 ∧ RegAt g 0 ∧ (g.num.natDegree : ℝ) ≤ g.denom.natDegree + Δ.card * ε * Q + K

/-- **named input: at most simple poles of `N` at `𝒮`** (`w3-norm.tex` l.143–145, `lem:w3-polar` (c)) -/
def QuarterPolesSimple : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∀ ε : ℝ, 0 < ε → ∀ C : ℕ, ∀ Q : ℕ, ∀ [NeZero Q], (∀ l, ListGrid QM Q l) →
      let lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉
      let hi : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C
      ∀ c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        (∀ a u, (c a u).totalDegree ≤ C) →
        fieldXRange QM.T Q lo hi c ∈ quarterUQ ED Δ Q →
        ∀ ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsSubstLift Q ι →
        (∀ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c)) ≠ 0) →
        ∀ (n : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (D₂ : Polynomial ℂ), D₂ ≠ 0 →
          (∏ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c))) *
              polyBar (Polynomial.aeval (MvPolynomial.X none) D₂) = polyBar n →
          ∀ p₀ : Idx m₁ m₂ m₃ → ℂ, ∀ k < Q / 4,
            RegAt (algebraMap ℂ[X] (RatFunc ℂ) (X - Polynomial.C (zeta Q ^ k)) *
              (toRat (specP p₀ (substX QM.T Q n)) / algebraMap (Polynomial ℂ) (RatFunc ℂ) D₂)) (zeta Q ^ k)

/-- the denominator of `n(T, G(T)ᵗp₀) / D₂` divides `X^N D₂` -/
theorem exists_denom_dvd (F : LaurentPolynomial ℂ) (D₂ : ℂ[X]) (hD₂ : D₂ ≠ 0) :
    ∃ N : ℕ, (toRat F / algebraMap ℂ[X] (RatFunc ℂ) D₂).denom ∣ X ^ N * D₂ := by
  obtain ⟨N, P, hP⟩ := LaurentPolynomial.exists_T_pow F
  refine ⟨N, (RatFunc.denom_dvd (mul_ne_zero (pow_ne_zero _ X_ne_zero) hD₂)).2 ⟨P, ?_⟩⟩
  have h1 := congrArg toRat hP
  rw [toRat_toLaurent, map_mul, toRat_T] at h1
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hD : algebraMap ℂ[X] (RatFunc ℂ) D₂ ≠ 0 := RatFunc.algebraMap_ne_zero hD₂
  rw [h1, map_mul, map_pow, RatFunc.algebraMap_X, zpow_natCast]
  field_simp

/-- **`QuarterPolesInput` from the three local statements** -/
theorem polesInput_of_split (hN : QuarterNormPolyInput) (hZ : QuarterPolesZeroInf) (hS : QuarterPolesSimple) :
    QuarterPolesInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ ε hε C
  obtain ⟨K, HK⟩ := hZ QM S3 ED Δ hΔ ε hε C
  refine ⟨(K : ℝ) + 1, fun Q _ hgrid c hc hU ι hι hnz => ?_⟩
  obtain ⟨n, D₂, hD₂, hD₂r, hn⟩ := hN QM S3 ED Δ hΔ ε hε C Q hgrid c hc hU ι hι hnz
  obtain ⟨c₀, hc₀, Hc₀⟩ := HK Q hgrid c hc hU ι hι hnz n D₂ hD₂ hn
  refine ⟨n, D₂, hD₂, hD₂r, hn, c₀, hc₀, fun p₀ hp₀ => ?_⟩
  obtain ⟨hg0, hreg, hinf⟩ := Hc₀ p₀ hp₀
  refine ⟨hg0, ?_⟩
  set g := toRat (specP p₀ (substX QM.T Q n)) / algebraMap (Polynomial ℂ) (RatFunc ℂ) D₂ with hg
  obtain ⟨N, hN'⟩ := exists_denom_dvd (specP p₀ (substX QM.T Q n)) D₂ hD₂
  have hD0 : X ^ N * D₂ ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hD₂
  have hDr : ∀ t, (X ^ N * D₂).IsRoot t → t = 0 ∨ ∃ k < Q / 4, t = zeta Q ^ k := by
    intro t ht
    rw [IsRoot.def, eval_mul, eval_pow, eval_X, mul_eq_zero] at ht
    rcases ht with h | h
    · exact Or.inl (pow_eq_zero_iff'.1 h).1
    · exact hD₂r t h
  -- the pole order at `∞`, rounded up
  set K' : ℕ := ⌈(Δ.card : ℝ) * ε * Q + K⌉₊
  have hinf' : g.num.natDegree ≤ g.denom.natDegree + K' := by
    have : (g.num.natDegree : ℝ) ≤ g.denom.natDegree + K' := hinf.trans (by
      have := Nat.le_ceil ((Δ.card : ℝ) * ε * Q + K); linarith)
    exact_mod_cast this
  have hcount := ratDeg_le_of_local Q g (X ^ N * D₂) hD0 hDr hN' hreg
    (fun k hk => hS QM S3 ED Δ hΔ ε hε C Q hgrid c hc hU ι hι hnz n D₂ hD₂ hn p₀ k hk) K' hinf'
  have hmass : QM.T.A.mass = 1 / 4 := QM.massA
  have h1 := Nat.cast_div_le (α := ℝ) (m := Q) (n := 4)
  push_cast at h1
  have h2 : (K' : ℝ) < (Δ.card : ℝ) * ε * Q + K + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (ratDeg g : ℝ) ≤ ((Q / 4 : ℕ) : ℝ) + K' := by exact_mod_cast hcount
  rw [hmass]
  linarith

end Circle.QD3
