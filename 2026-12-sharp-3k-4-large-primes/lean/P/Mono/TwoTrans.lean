import P.Mono.SwapPoint
import P.Curve.GaloisFull

/-!
# Mono/TwoTrans — `GaloisTwoTransitive` from two irreducibilities (B5.5g1 in section 5 form)

`Circle.S5c.GaloisTwoTransitive P` from (i) `P̃` irreducible over `ℂ(ξ)` (section 5: `irreducible_reduced`) and
(ii) `P̃/(X − c)` irreducible over `ℂ(ξ)(c)` for each root `c` (the source's "the incidence of two ordered distinct
roots is irreducible", w2-a89 "Monodromy"), via `CirclePlan.Curve.two_transitive_of_irreducible`
(P/Curve/GaloisFull). Then `roots_independent_of_irreducible` gives B5.5 from (ii) and the simple tangency.
-/

open Polynomial IntermediateField

noncomputable section

namespace Circle.Mono

open Circle Circle.S5 Circle.S5c

variable {m₁ m₂ m₃ : ℕ}

/-- the source's second irreducibility: `P̃/(X − c)` over `ℂ(ξ)(c)` for every root `c` -/
def IrredSecond (P : (Rξ m₁ m₂ m₃)[X]) : Prop :=
  ∀ c ∈ (redK P).rootSet (redK P).SplittingField,
    Irreducible (((redK P).map (algebraMap (Kξ m₁ m₂ m₃) (Kξ m₁ m₂ m₃)⟮c⟯)) /ₘ
      (X - C (AdjoinSimple.gen (Kξ m₁ m₂ m₃) c)))

theorem galoisTwoTransitive_of_irreducible (P : (Rξ m₁ m₂ m₃)[X]) (hirr : Irreducible (redK P))
    (hirr2 : IrredSecond P) : GaloisTwoTransitive P := by
  have h2 := CirclePlan.Curve.two_transitive_of_irreducible (redK P) hirr hirr2
  unfold GaloisTwoTransitive
  rw [MulAction.isMultiplyPretransitive_iff]
  intro u v
  obtain ⟨σ, hσ⟩ := h2 u v
  refine ⟨⟨Gal.galActionHom (redK P) (redK P).SplittingField
    (Gal.restrict (redK P) (redK P).SplittingField σ), ⟨_, rfl⟩⟩, ?_⟩
  ext j
  show ((Gal.galActionHom (redK P) (redK P).SplittingField
    (Gal.restrict (redK P) (redK P).SplittingField σ) (u j) : _) : (redK P).SplittingField) = v j
  rw [Gal.galActionHom_restrict]; exact hσ j

theorem natDegree_pos_of_simplePoint (P : (Rξ m₁ m₂ m₃)[X]) (h : SimplePoint P) : 0 < P.natDegree := by
  obtain ⟨ξ₀, t₀, i, hlc, hroot, -, -, -⟩ := h
  have hne : P.map (MvPolynomial.eval ξ₀) ≠ 0 := fun h0 => hlc (by
    have := congrArg leadingCoeff h0
    rwa [leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc, leadingCoeff_zero] at this)
  rw [← natDegree_map_of_leadingCoeff_ne_zero _ hlc]
  by_contra h0
  have h0' := eq_C_of_natDegree_le_zero (not_lt.mp h0)
  rw [h0', eval_C] at hroot
  exact hne (by rw [h0', hroot, C_0])

/-- the Galois inputs for every reduction, from the source's second irreducibility and simple tangency -/
theorem galoisInputs_of_simplePoint (T : Trio m₁ m₂ m₃) (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hf : RootHyp T l f) (Q : ℕ) [hQ : Fact Q.Prime] (hQf : f.totalDegree < Q) (c₀ : ℝ)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (hW : WindowNear T Q l c₀ lo hi)
    (h : ∀ (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]), genRoot Q lo hi f = X ^ L * P → P.coeff 0 ≠ 0 →
      IrredSecond P ∧ SimplePoint P) : GaloisInputs Q f lo hi := by
  intro L P hP hP0
  obtain ⟨hOL, hLP, hirrf, hhom, -, -⟩ := id hf
  have hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a := fun c hc a ha =>
    ⟨(hW a (hOL c hc a ha)).1, (hW a (hOL c hc a ha)).2.1⟩
  have hirr : Irreducible (substTQ Q f) := roots_count_irreducible hf hQf
  obtain ⟨h2, hs⟩ := h L P hP hP0
  have hdeg := natDegree_pos_of_simplePoint P hs
  have hirrP := irreducible_reduced lo hi f hirr hLP.1 hhom hw L P hP hP0 hdeg
  have hirrK : Irreducible (redK P) :=
    ((hirrP.isPrimitive hdeg.ne').irreducible_iff_irreducible_map_fraction_map).mp hirrP
  exact ⟨galoisTwoTransitive_of_irreducible P hirrK h2, galoisHasSwap_of_simplePoint P hs⟩

/-- **B5.5** `roots_independent` (outline statement) from the source's two problem-specific inputs for each
reduction `𝒫̃` at large primes: the second irreducibility (double transitivity) and a simple tangency -/
theorem roots_independent_of_irreducible (T : Trio m₁ m₂ m₃) (l : Fin 3)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : RootHyp T l f) (hwa : T.A.mass < width T 1 f) (c₀ : ℝ)
    (hgal : ∀ (Q : ℕ), Q.Prime → f.totalDegree < Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      ∀ (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]), genRoot Q lo hi f = X ^ L * P → P.coeff 0 ≠ 0 →
        IrredSecond P ∧ SimplePoint P) :
    ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
        let Xf := digitFamily lo hi (fun a u => ξ (a, u))
        let P := rootPoly Q f Xf
        let M := ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (hi a - lo a)
        ∀ R ⊆ nzRoots P, (R.card : ℤ) = M →
          ∀ Y : Idx m₁ m₂ m₃ → ℂ[X],
            (∀ a, listOf a ≠ l → Y a = 0) →
            (∀ a n, (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) →
            (∀ t ∈ R, (jacPoly Q f l Xf Y).eval t = 0) → ∀ a, Y a = 0 :=
  roots_independent_of_galois T l f hf hwa c₀ fun Q hQ hQf lo hi hW =>
    haveI : Fact Q.Prime := ⟨hQ⟩
    galoisInputs_of_simplePoint T l f hf Q hQf c₀ lo hi hW (hgal Q hQ hQf lo hi hW)

end Circle.Mono
