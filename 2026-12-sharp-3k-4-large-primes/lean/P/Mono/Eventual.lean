import P.Mono.TwoTrans

/-!
# Mono/Eventual — the eventual-in-`Q` forms (statement finding of the section 5)

At small primes `Q` a window can be a single digit; then `f(T^Q, X(T))` can be `T^{·} g(T^Q)`, its roots form
`μ_Q`-orbits and the Galois group is imprimitive. So `GaloisInputs Q f lo hi` "for every prime `Q > deg f`" (the
hypothesis of `roots_independent_of_galois`) is not provable in general: **statement finding**, corrected form
`roots_independent_of_galois_large` (inputs only for `Q ≥ Q₁`). The transposition field of the section 5 block
(S5/S5eFinal.lean) has the eventual form; `GaloisSwapInput'` copies its
`GaloisSwapInput` verbatim, and `galoisSwapInput_large` gives the field from the simple-tangency input.
-/

open Polynomial

noncomputable section

namespace Circle.Mono

open Circle Circle.S5 Circle.S5c

variable {m₁ m₂ m₃ : ℕ}

/-- verbatim copy of `Circle.S5c.GaloisSwapInput` (S5/S5eFinal.lean) -/
def GaloisSwapInput' (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  ∀ (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]), genRoot Q lo hi f = X ^ L * P → P.coeff 0 ≠ 0 → GaloisHasSwap P

/-- the simple tangency for every reduction, eventually in `Q` -/
def SimplePointInput (T : Trio m₁ m₂ m₃) (l : Fin 3) (c₀ : ℝ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
    ∀ (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]), genRoot Q lo hi f = X ^ L * P → P.coeff 0 ≠ 0 → SimplePoint P

/-- the transposition field (eventual form of the section 5 block) from the simple-tangency input -/
theorem galoisSwapInput_large (T : Trio m₁ m₂ m₃) (l : Fin 3) (c₀ : ℝ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (h : SimplePointInput T l c₀ f) :
    ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      GaloisSwapInput' Q lo hi f := by
  obtain ⟨Q₀, hQ₀⟩ := h
  exact ⟨Q₀, fun Q hQ hle lo hi hW L P hP hP0 =>
    galoisHasSwap_of_simplePoint P (hQ₀ Q hQ hle lo hi hW L P hP hP0)⟩

/-- **B5.5** `roots_independent` (outline statement) with the Galois inputs only for large primes
(corrected form of `roots_independent_of_galois`) -/
theorem roots_independent_of_galois_large (T : Trio m₁ m₂ m₃) (l : Fin 3)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : RootHyp T l f) (hwa : T.A.mass < width T 1 f) (c₀ : ℝ)
    (hgal : ∃ Q₁ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₁ ≤ Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      GaloisInputs Q f lo hi) :
    ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
        let Xf := digitFamily lo hi (fun a u => ξ (a, u))
        let P := rootPoly Q f Xf
        let M := ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (hi a - lo a)
        ∀ R ⊆ nzRoots P, (R.card : ℤ) = M →
          ∀ Y : Idx m₁ m₂ m₃ → ℂ[X],
            (∀ a, listOf a ≠ l → Y a = 0) →
            (∀ a n, (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) →
            (∀ t ∈ R, (jacPoly Q f l Xf Y).eval t = 0) → ∀ a, Y a = 0 := by
  classical
  obtain ⟨Q₁, hQ₁⟩ := hgal
  obtain ⟨Q₂, hQ₂⟩ := injOn_digitSet T l c₀
  refine ⟨max (max Q₁ Q₂) (f.totalDegree + 1), fun Q hQp hQ lo hi hW => ?_⟩
  have : Fact Q.Prime := ⟨hQp⟩
  have hwin : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a := fun a ha => ⟨(hW a ha).1, (hW a ha).2.1⟩
  have hres := hQ₂ Q (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQ) lo hi hW
  have hQf : f.totalDegree < Q := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hQ)
  have hall := jac_allRoots_generic T l f hf hQf lo hi hwin hres
  have htr := monodromyTransfer_of_inputs T l f hf Q hQf c₀ lo hi hW
    (hQ₁ Q hQp (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ) lo hi hW)
    (digitSet l lo hi) (jacE Q f l lo hi) hall
  refine htr.mono fun ξ hξ => ?_
  intro _ _ _ R hR hRc Y hYl hYw hev a
  have hcard : R.card = Fintype.card (digitSet l lo hi) := by
    rw [Fintype.card_coe]
    have := card_digitSet l lo hi hwin
    omega
  have hc := hξ R hR hcard (fun d => (Y d.1.1).coeff d.1.2) (fun t ht => by
    rw [← jac_eval_eq Q f l lo hi ξ Y hYw t]
    exact hev t ht)
  by_cases ha : listOf a = l
  · ext n
    rw [coeff_zero]
    by_contra hn
    obtain ⟨h1, h2⟩ := hYw a n hn
    have hd : (a, n) ∈ digitSet l lo hi := by
      refine mem_digitSet.mpr ⟨ha, ?_, ?_⟩
      · simp only
        have e1 := Int.toNat_of_nonneg (hwin a ha).1
        omega
      · simp only
        have e1 := Int.toNat_of_nonneg (le_trans (hwin a ha).1 (hwin a ha).2)
        omega
    exact hn (congrFun hc ⟨(a, n), hd⟩)
  · exact hYl a ha

end Circle.Mono
