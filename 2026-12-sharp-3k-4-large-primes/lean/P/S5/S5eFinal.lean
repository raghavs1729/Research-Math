import P.S5.S5dFinal
import P.S5.MonoS2

/-!
# S5/S5eFinal — the monodromy input reduced to the Galois group of the reduced generic polynomial

For a projected equation `f` of list `l` (`RootHyp`), a prime `Q > deg f` and windows near the digit
windows, `f(T^Q, X_ξ(T)) = T^L 𝒫̃` over `ℂ[ξ]` with `𝒫̃(0) ≠ 0`, `𝒫̃` separable, and
(S) (`monodromyTransfer_of_galoisSymmetric`, MonoS2) with Jordan (`galoisSymmetric_of`, MonoContent)
gives `MonodromyTransfer` from
* `GaloisHasSwap 𝒫̃` (a transposition in the Galois group; owner: the transposition block), and
* `GaloisTwoTransitive 𝒫̃` (double transitivity).

**Statement finding (field `monodromy` of the assembler).** The field asks for `MonodromyTransfer` at
every prime `Q`. For small `Q` a window `[lo a, hi a]` of `WindowNear … 1` can be one digit; if all windows
of list `i` are single digits with equal `lo`, `f(T^Q, X(T))` is `T^{·}` times a polynomial in `T^Q`, its
roots form `μ_Q`-orbits, and the Galois group is imprimitive (neither 2-transitive nor, in general,
`MonodromyTransfer`). Only large `Q` are used (`roots_independent_of_monodromy_large`,
`tangencyHyp'_of_large`). Corrected form (exact difference): `∀ i, ∃ Q₀, ∀ Q, Q.Prime → Q₀ ≤ Q → …` in place
of `∀ i Q, Q.Prime → …`; the two Galois inputs are taken in the same form (`no_matchedMinimum_s5e`).
-/

open Polynomial Finset

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- the Galois hypotheses on the reduced generic polynomial of `f`, in the exact form used -/
def GaloisSwapInput (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  ∀ (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]), genRoot Q lo hi f = X ^ L * P → P.coeff 0 ≠ 0 → GaloisHasSwap P

/-- double transitivity of the Galois group of the reduced generic polynomial of `f` -/
def GaloisTwoTransInput (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    Prop :=
  ∀ (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]), genRoot Q lo hi f = X ^ L * P → P.coeff 0 ≠ 0 →
    GaloisTwoTransitive P

/-- the reduced generic polynomial exists, with nonzero constant term and nonzero discriminant -/
theorem exists_reduced (T : Trio m₁ m₂ m₃) (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hf : RootHyp T l f) (Q : ℕ) [hQ : Fact Q.Prime] (hQf : f.totalDegree < Q) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (hW : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a) :
    ∃ (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]), genRoot Q lo hi f = X ^ L * P ∧ P.coeff 0 ≠ 0 ∧
      resultant P (derivative P) ≠ 0 := by
  classical
  obtain ⟨hOL, hLP, hirrf, hhom, -, -⟩ := id hf
  have hirr : Irreducible (substTQ Q f) := roots_count_irreducible hf hQf
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hirrf.ne_zero
  have hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a := fun c hc a ha =>
    hW a (hOL c hc a ha)
  set L := f.support.inf' hne (wt Q (fun a => (lo a).toNat))
  obtain ⟨hdvd, hcL⟩ := gRoot_bot Q lo hi f hw L (fun c hc => Finset.inf'_le _ hc)
  have hL0 : (genRoot Q lo hi f).coeff L ≠ 0 := by
    rw [hcL]
    obtain ⟨c, hc, hcw⟩ := Finset.exists_mem_eq_inf' hne (wt Q (fun a => (lo a).toNat))
    exact tie_ne_zero Q f hQ.out.pos lo L _ (filter_subset _ _) ⟨c, mem_filter.mpr ⟨hc, hcw.symm⟩⟩
      fun c hc => (mem_filter.mp hc).2
  obtain ⟨P, hP⟩ := hdvd
  have hP0 : P.coeff 0 ≠ 0 := by rwa [hP, coeff_X_pow_mul_self] at hL0
  exact ⟨L, P, hP, hP0, resultant_reduced_ne_zero lo hi f hirr hLP.1 hhom hw L P hP hP0⟩

/-- **`MonodromyTransfer` from the two Galois hypotheses** (`Q > deg f`) -/
theorem monodromyTransfer_of_galois (T : Trio m₁ m₂ m₃) (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hf : RootHyp T l f) (Q : ℕ) (hQp : Q.Prime) (hQf : f.totalDegree < Q)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (hW : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a)
    (hswap : GaloisSwapInput Q lo hi f) (h2 : GaloisTwoTransInput Q lo hi f) :
    MonodromyTransfer Q f lo hi := by
  have : Fact Q.Prime := ⟨hQp⟩
  obtain ⟨L, P, hP, hP0, hsep⟩ := exists_reduced T l f hf Q hQf lo hi hW
  exact monodromyTransfer_of_galoisSymmetric Q lo hi f L P hP hP0 hsep
    (galoisSymmetric_of P (h2 L P hP hP0) (hswap L P hP hP0))

/-- the corrected field `monodromy` (all large primes) from the Galois hypotheses (all large primes) -/
theorem monodromy_large_of_galois (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (h5 : ∀ l, ∃ B, atOne (S3.f l) = uPoly l * B ∧ ¬ uPoly l ∣ B)
    (hswap : ∀ i, ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q → ∀ lo hi, WindowNear MM.T Q i 1 lo hi →
      GaloisSwapInput Q lo hi (S3.f i))
    (h2 : ∀ i, ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q → ∀ lo hi, WindowNear MM.T Q i 1 lo hi →
      GaloisTwoTransInput Q lo hi (S3.f i)) :
    ∀ i, ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q → ∀ lo hi, WindowNear MM.T Q i 1 lo hi →
      MonodromyTransfer Q (S3.f i) lo hi := by
  intro i
  obtain ⟨Q₁, hQ₁⟩ := hswap i
  obtain ⟨Q₂, hQ₂⟩ := h2 i
  refine ⟨Q₁ + Q₂ + (S3.f i).totalDegree + 1, fun Q hQp hQ lo hi hW => ?_⟩
  have hne : ∃ a : Idx m₁ m₂ m₃, listOf a = i := by
    obtain ⟨hc₁, hc₂, hc₃⟩ := MM.counts
    fin_cases i
    · exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩
  exact monodromyTransfer_of_galois MM.T i (S3.f i) (rootHyp_of MM S3 i hne (h5 i)) Q hQp (by omega)
    lo hi (fun a ha => ⟨(hW a ha).1, (hW a ha).2.1⟩) (hQ₁ Q hQp (by omega) lo hi hW)
    (hQ₂ Q hQp (by omega) lo hi hW)

/-- **`no_matchedMinimum`** with the monodromy input reduced to the Galois group of the reduced generic
polynomial: `hswap` (a transposition) and `h2` (double transitivity), at all large primes `Q`. Other
named inputs as in `no_matchedMinimum_s5d'`. -/
theorem no_matchedMinimum_s5e (MM : MatchedMinimum m₁ m₂ m₃)
    (hpos : ∀ a, 0 ≤ MM.T.startOf a)
    (hL : ∃ Rsp : SeparatedResponse m₁ m₂ m₃, IsLineResponse MM.T Rsp)
    (hF : ∀ Rsp : SeparatedResponse m₁ m₂ m₃, IsLineResponse MM.T Rsp →
      Generically (σ := Idx m₁ m₂ m₃) (K := ℂ) fun x =>
        ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = projE' x ∧ IsFocalChart MM.T Rsp G)
    (hP : ∀ (Rsp : SeparatedResponse m₁ m₂ m₃), IsLineResponse MM.T Rsp →
      ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T Rsp G →
        ∃ f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∀ l,
          IsProjEq (G.graphPoints MM.T) l (f l) ∧ Irreducible (f l) ∧ LaurentPrimitive (f l) ∧
            HomogX (f l))
    (hlow : ∀ S3 : S3Data MM.T, ∃ l l' : Fin 3, l ≠ l' ∧
      1 - 2 * MM.T.A.mass < width MM.T 1 (S3.f l) ∧ 1 - 2 * MM.T.A.mass < width MM.T 1 (S3.f l'))
    (h1 : twoR MM.T = twoK MM.T + 2)
    (h5 : ∀ S3 : S3Data MM.T, ∀ l, ∃ B, atOne (S3.f l) = uPoly l * B ∧ ¬ uPoly l ∣ B)
    (hcharts : ∀ S3 : S3Data MM.T, ChartsHyp MM S3)
    (htang : ∀ S3 : S3Data MM.T, TangencyB39 MM S3)
    (hcyl : ∀ S3 : S3Data MM.T, ∀ i, CylinderRank' MM S3 i)
    (hswap : ∀ S3 : S3Data MM.T, ∀ i, ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q →
      ∀ lo hi, WindowNear MM.T Q i 1 lo hi → GaloisSwapInput Q lo hi (S3.f i))
    (h2 : ∀ S3 : S3Data MM.T, ∀ i, ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q →
      ∀ lo hi, WindowNear MM.T Q i 1 lo hi → GaloisTwoTransInput Q lo hi (S3.f i))
    (hsat : SaturatedSection') : False := by
  obtain ⟨S3⟩ := exists_S3Data MM hL hF hP
  exact no_matchedMinimum_of_widths MM S3 (hlow S3) (fun l => upper_width_of_good MM S3 l hpos
    (markedGood_of_large MM S3 hpos h1 (h5 S3) (hcharts S3) (htang S3) (hcyl S3)
      (monodromy_large_of_galois MM S3 (h5 S3) (hswap S3) (h2 S3)))
    (kernelSectionHyp_of MM hpos (by omega) hsat))

end Circle.S5c
