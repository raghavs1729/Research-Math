import P.Mono.Join

/-!
# Mono/RootsIndep — **B5.5** `roots_independent` from double transitivity and a transposition

the original statement `Circle.roots_independent` (P/Circle/S5Statements), with one added hypothesis
`hgal`: for every large prime `Q` and window near `[Q b, Q e]`, the reduced generic polynomial `𝒫̃`
(`genRoot Q lo hi f = T^L 𝒫̃`, `𝒫̃(0) ≠ 0`) satisfies (G1) `GaloisTwoTransitive` and (G2) `GaloisHasSwap`
(the section 5 forms, S5/MonoContent). Chain: Jordan (`galoisSymmetric_of`), the joining step
(`Mono.monodromyTransfer_of_galoisSymmetric`), and section 5's `jac_allRoots_generic`.
-/

open Polynomial

noncomputable section

namespace Circle.Mono

open Circle Circle.S5 Circle.S5c

variable {m₁ m₂ m₃ : ℕ}

/-- the two Galois inputs for every reduction `genRoot Q lo hi f = T^L 𝒫̃` with `𝒫̃(0) ≠ 0` -/
def GaloisInputs (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (lo hi : Idx m₁ m₂ m₃ → ℤ) : Prop :=
  ∀ (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]), genRoot Q lo hi f = X ^ L * P → P.coeff 0 ≠ 0 →
    GaloisTwoTransitive P ∧ GaloisHasSwap P

/-- the reduction `genRoot Q lo hi f = T^L 𝒫̃`, `𝒫̃(0) ≠ 0`, exists -/
theorem exists_reduction (Q : ℕ) (hQ : 0 < Q) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf0 : f ≠ 0)
    (hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a) :
    ∃ (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]), genRoot Q lo hi f = X ^ L * P ∧ P.coeff 0 ≠ 0 := by
  classical
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf0
  set L := f.support.inf' hne (wt Q (fun a => (lo a).toNat))
  obtain ⟨hdvd, hcL⟩ := gRoot_bot Q lo hi f hw L (fun c hc => Finset.inf'_le _ hc)
  obtain ⟨P, hP⟩ := hdvd
  refine ⟨L, P, hP, ?_⟩
  have hL0 : (genRoot Q lo hi f).coeff L ≠ 0 := by
    rw [hcL]
    obtain ⟨c, hc, hcw⟩ := Finset.exists_mem_eq_inf' hne (wt Q (fun a => (lo a).toNat))
    exact tie_ne_zero Q f hQ lo L _ (Finset.filter_subset _ _)
      ⟨c, Finset.mem_filter.mpr ⟨hc, hcw.symm⟩⟩ fun c hc => (Finset.mem_filter.mp hc).2
  rwa [hP, coeff_X_pow_mul_self] at hL0

/-- `MonodromyTransfer` from the two Galois inputs (Jordan + the joining step) -/
theorem monodromyTransfer_of_inputs (T : Trio m₁ m₂ m₃) (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hf : RootHyp T l f) (Q : ℕ) [hQ : Fact Q.Prime] (hQf : f.totalDegree < Q) (c₀ : ℝ)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (hW : WindowNear T Q l c₀ lo hi) (hgal : GaloisInputs Q f lo hi) :
    MonodromyTransfer Q f lo hi := by
  obtain ⟨hOL, hLP, hirrf, hhom, -, -⟩ := id hf
  have hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a := fun c hc a ha =>
    ⟨(hW a (hOL c hc a ha)).1, (hW a (hOL c hc a ha)).2.1⟩
  have hirr : Irreducible (substTQ Q f) := roots_count_irreducible hf hQf
  obtain ⟨L, P, hP, hP0⟩ := exists_reduction Q hQ.out.pos lo hi f hirrf.ne_zero hw
  have hres := resultant_reduced_ne_zero lo hi f hirr hLP.1 hhom hw L P hP hP0
  obtain ⟨h2, hs⟩ := hgal L P hP hP0
  exact monodromyTransfer_of_galoisSymmetric Q lo hi f L P hP hP0 hres (galoisSymmetric_of P h2 hs)

/-- **B5.5** `roots_independent` (outline statement plus the Galois inputs `hgal` for large primes) -/
theorem roots_independent_of_galois (T : Trio m₁ m₂ m₃) (l : Fin 3)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : RootHyp T l f) (hwa : T.A.mass < width T 1 f) (c₀ : ℝ)
    (hgal : ∀ (Q : ℕ), Q.Prime → f.totalDegree < Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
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
  obtain ⟨Q₁, hQ₁⟩ := injOn_digitSet T l c₀
  refine ⟨max Q₁ (f.totalDegree + 1), fun Q hQp hQ lo hi hW => ?_⟩
  have : Fact Q.Prime := ⟨hQp⟩
  have hwin : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a := fun a ha => ⟨(hW a ha).1, (hW a ha).2.1⟩
  have hres := hQ₁ Q (le_trans (le_max_left _ _) hQ) lo hi hW
  have hQf : f.totalDegree < Q := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hQ)
  have hall := jac_allRoots_generic T l f hf hQf lo hi hwin hres
  have htr := monodromyTransfer_of_inputs T l f hf Q hQf c₀ lo hi hW (hgal Q hQp hQf lo hi hW)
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
