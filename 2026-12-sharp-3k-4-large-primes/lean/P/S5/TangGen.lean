import P.S5.TangHelp

/-!
# S5/TangGen — the generic conditions on the coefficients of list `i` (B5.8, first step)

graphroots.md l.137–168; w2-a89.tex "By the submersion, the coefficients of list `i` are generic, so
Lemma (focal roots) applies … for generic coefficients of list `i` every root avoids the exception".

`ListGood … Xf`: for the family `Xf`, `P = f_i(T^Q, X_i(T))` has simple nonzero roots, their number is
within `C` of `Q·w(f_i)` (B5.4), any `M` of them give independent evaluations (B5.5), every nonzero root
avoids `g = 0` (`root_avoid`), and `P` does not vanish at the `Q`-th roots of unity. It depends only on
list `i` (`listGood_congr`), and holds for generic coefficients (`listGood_generic`).
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- the generic conditions on list `i` -/
def ListGood (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (i : Fin 3) (Q : ℕ)
    (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (C : ℝ) (Xf : Idx m₁ m₂ m₃ → ℂ[X]) : Prop :=
  (∀ r ∈ nzRoots (rootPoly Q (S3.f i) Xf), (rootPoly Q (S3.f i) Xf).rootMultiplicity r = 1) ∧
  |((nzRoots (rootPoly Q (S3.f i) Xf)).card : ℝ) - Q * width MM.T 1 (S3.f i)| ≤ C ∧
  (∀ R ⊆ nzRoots (rootPoly Q (S3.f i) Xf), (R.card : ℤ) = trimCount MM Q i →
      ∀ Y : Idx m₁ m₂ m₃ → ℂ[X], (∀ a, listOf a ≠ i → Y a = 0) →
        (∀ a n, (Y a).coeff n ≠ 0 → loW MM.T Q a ≤ n ∧ (n : ℤ) ≤ hiW MM.T Q a - 1) →
        (∀ r ∈ R, (jacPoly Q (S3.f i) i Xf Y).eval r = 0) → ∀ a, Y a = 0) ∧
  (∀ r ∈ nzRoots (rootPoly Q (S3.f i) Xf), evalZX (r ^ Q, evalFamily Xf r) g ≠ 0) ∧
  (∀ ζ' : ℂ, ζ' ^ Q = 1 → (rootPoly Q (S3.f i) Xf).eval ζ' ≠ 0)

theorem listGood_congr (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (i : Fin 3) (Q : ℕ)
    (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (C : ℝ) (hOnly : OnlyList i (S3.f i)) (hg : OnlyList i g)
    {Xf Xf' : Idx m₁ m₂ m₃ → ℂ[X]} (h : ∀ a, listOf a = i → Xf a = Xf' a)
    (hgood : ListGood MM S3 i Q g C Xf) : ListGood MM S3 i Q g C Xf' := by
  have hP : rootPoly Q (S3.f i) Xf = rootPoly Q (S3.f i) Xf' := rootPoly_congr hOnly Q h
  obtain ⟨h1, h2, h3, h4, h5⟩ := hgood
  rw [hP] at h1 h2 h3 h4 h5
  refine ⟨h1, h2, fun R hR hRc Y hY0 hYw hev => h3 R hR hRc Y hY0 hYw fun r hr => ?_,
    fun r hr => ?_, h5⟩
  · rw [jacPoly_congr hOnly Q h]; exact hev r hr
  · rw [← evalZX_congr_list hg _ (x := evalFamily Xf r) (fun a ha => by
      simp only [evalFamily, h a ha])]
    exact h4 r hr

theorem generically_finset {σ X : Type*} (F : Finset X) (P : X → (σ → ℂ) → Prop)
    (h : ∀ x ∈ F, Generically (σ := σ) (K := ℂ) (P x)) :
    Generically (σ := σ) (K := ℂ) fun ξ => ∀ x ∈ F, P x ξ := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun ξ _ x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert x F hx ih =>
    refine ((h x (Finset.mem_insert_self _ _)).and
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))).mono fun ξ hξ y hy => ?_
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hξ.1
    · exact hξ.2 y hy

/-- `P` does not vanish at a given nonzero point for generic coefficients, when `f(1, ·) ≠ 0` there -/
theorem generic_eval_ne (Q : ℕ) (hQ : 0 < Q) (lo hi : Idx m₁ m₂ m₃ → ℤ) (hwin : ∀ a, lo a ≤ hi a)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf1 : atOne f ≠ 0) (ζ' : ℂ) (hζ : ζ' ^ Q = 1) :
    Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
      (rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u)))).eval ζ' ≠ 0 := by
  classical
  have hζ0 : ζ' ≠ 0 := by
    rintro rfl
    rw [zero_pow hQ.ne'] at hζ; exact zero_ne_one hζ
  have hev : ∀ ξ : Idx m₁ m₂ m₃ × ℤ → ℂ,
      (rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u)))).eval ζ' =
        MvPolynomial.eval ξ ((genRoot Q lo hi f).eval (MvPolynomial.C ζ')) := by
    intro ξ
    rw [← genSpec_genRoot, genSpec_apply, Polynomial.eval_map, ← Polynomial.eval₂_hom,
      MvPolynomial.eval_C]
  refine ⟨(genRoot Q lo hi f).eval (MvPolynomial.C ζ'), ?_, fun ξ hξ => by
    show _ ≠ _
    rw [hev]; exact hξ⟩
  obtain ⟨v, hv⟩ := exists_eval_ne_zero' hf1
  intro h0
  let ξ : Idx m₁ m₂ m₃ × ℤ → ℂ := fun p => if p.2 = lo p.1 then v p.1 / ζ' ^ (lo p.1).toNat else 0
  have h1 := hev ξ
  rw [h0, map_zero, eval_rootPoly, hζ, ← eval_atOne] at h1
  apply hv
  rw [← h1]
  refine congrArg (fun y => MvPolynomial.eval y (atOne f)) (funext fun a => ?_)
  simp only [evalFamily, digitFamily, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ξ]
  rw [Finset.sum_eq_single (lo a)]
  · rw [if_pos rfl]; field_simp
  · intro u _ hu; rw [if_neg hu, zero_mul]
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hwin a⟩) h

/-- **the conditions of list `i` hold for generic coefficients** (from the generic statements
B5.4, B5.5, root avoidance, and the nonvanishing at each `Q`-th root of unity) -/
theorem listGood_generic (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (i : Fin 3) (Q : ℕ)
    (hQ : 0 < Q) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (C : ℝ)
    (hcount : Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
      let P := rootPoly Q (S3.f i) (digitFamily (loW MM.T Q) (hiW MM.T Q) (fun a u => ξ (a, u)))
      (∀ r ∈ nzRoots P, P.rootMultiplicity r = 1) ∧
        |((nzRoots P).card : ℝ) - Q * width MM.T 1 (S3.f i)| ≤ C)
    (hind : Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
      let Xf := digitFamily (loW MM.T Q) (hiW MM.T Q) (fun a u => ξ (a, u))
      let P := rootPoly Q (S3.f i) Xf
      let M := ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        (hiW MM.T Q a - loW MM.T Q a)
      ∀ R ⊆ nzRoots P, (R.card : ℤ) = M →
        ∀ Y : Idx m₁ m₂ m₃ → ℂ[X],
          (∀ a, listOf a ≠ i → Y a = 0) →
          (∀ a n, (Y a).coeff n ≠ 0 → loW MM.T Q a ≤ n ∧ (n : ℤ) ≤ hiW MM.T Q a - 1) →
          (∀ t ∈ R, (jacPoly Q (S3.f i) i Xf Y).eval t = 0) → ∀ a, Y a = 0)
    (hav : Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
      ∀ r ∈ nzRoots (rootPoly Q (S3.f i)
          (digitFamily (loW MM.T Q) (hiW MM.T Q) (fun a u => ξ (a, u)))),
        evalZX (r ^ Q, evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) (fun a u => ξ (a, u))) r) g
          ≠ 0)
    (hgrid : ∀ ζ' : ℂ, ζ' ^ Q = 1 → Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
      (rootPoly Q (S3.f i) (digitFamily (loW MM.T Q) (hiW MM.T Q) (fun a u => ξ (a, u)))).eval ζ'
        ≠ 0) :
    Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
      ListGood MM S3 i Q g C (digitFamily (loW MM.T Q) (hiW MM.T Q) (fun a u => ξ (a, u))) := by
  classical
  have hG := generically_finset (Polynomial.nthRoots Q (1 : ℂ)).toFinset _ fun ζ' hζ =>
    hgrid ζ' ((Polynomial.mem_nthRoots hQ).mp (Multiset.mem_toFinset.mp hζ))
  refine (((hcount.and hind).and hav).and hG).mono fun ξ ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ =>
    ⟨h1, h2, h3, h4, fun ζ' hζ => h5 ζ' ?_⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hQ).mpr hζ)

end Circle.S5c
