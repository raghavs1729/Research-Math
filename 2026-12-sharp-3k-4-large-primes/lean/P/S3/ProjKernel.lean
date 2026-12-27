import P.S3.TangencyField
import P.S45.TangentB

/-!
# S3/ProjKernel — B3.10 `projEq_on_kernel`

Source: w2-a6.tex, Lemma `lem:w2-tangency` (c) and Lemma `lem:w2-focaleq` (c) ("the proof of
Lemma `w2-tangency`(c) applies verbatim at the generic point").

Route: the algebraic form of the line argument, `S45.tangent_b_core` (P/S45/TangentB, proved by the section 4
argument for tangent divisors), applied to `D = f_l`. Its hypothesis, divisibility `f_l ∣ Σ_a ∂_a f_l · Y_a` for
every polynomial kernel field `Y`, is B3.9(c) (`S3.tangency_field_statement`, P/S3/TangencyField), which takes
`tangency` (B3.9(b)) and a point of maximal rank on `{f_l = 0}` (`MaxRankOn`).
Homogeneity of `f_l` in `x`, needed by `tangent_b_core`, follows from the same divisibility for the Euler field
`Y = x` (`S45.homogX_of_dvd_euler`), so it is not an extra input.
-/

open MvPolynomial Circle

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ}

theorem pderiv_eq_zero_of_onlyList {l : Fin 3} {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList l f)
    {a : Idx m₁ m₂ m₃} (ha : listOf a ≠ l) : pderiv (some a) f = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨c, hc, hca⟩ := (MvPolynomial.mem_vars_iff_mem_support _).1 hm
  exact ha (hf c hc a (Finsupp.mem_support_iff.1 hca))

/-- the list sum equals the full sum for an equation in list `l` only -/
theorem sum_filter_eq_sum {l : Fin 3} {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList l f)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), pderiv (some a) f * Y a =
      ∑ a, pderiv (some a) f * Y a := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rfl
  · rw [pderiv_eq_zero_of_onlyList hf h, zero_mul]

theorem euler_kernelField (T : Trio m₁ m₂ m₃) :
    PolyKernelField T (fun a => (X (some a) : MvPolynomial (ZX m₁ m₂ m₃) ℂ)) :=
  S45.x_mem_Hgen' T

/-- **B3.10 from B3.9(b) and a point of maximal rank on each `{f_l = 0}`**: conclusion of
`projEq_on_kernel`, word for word. -/
theorem projEq_on_kernel_of (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hf : ∀ l, IsProjEq (G.graphPoints MM.T) l (f l)) (ED : EigenData MM.T)
    (htan : ∀ l, S3.TangencyAt MM.T (f l) l) (hne : ∀ l, f l ≠ 0 → S3.MaxRankOn MM.T (f l)) :
    ∃ mult : Fin 3 → Fin ED.n → ℕ, ∀ l, ∀ h ∈ Hgen MM.T,
      algebraMap _ (Kbar m₁ m₂ m₃)
          (MvPolynomial.eval₂ (algebraMap ℂ (Kzx m₁ m₂ m₃))
            (fun o => Option.elim o (genPt (none : ZX m₁ m₂ m₃)) h) (f l)) =
        algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) (f l)) *
          ∏ s, ED.lam s (toBar h) ^ mult l s := by
  classical
  have key : ∀ l, ∃ n : Fin ED.n → ℕ, ∀ h ∈ Hgen MM.T,
      algebraMap _ (Kbar m₁ m₂ m₃)
          (MvPolynomial.eval₂ (algebraMap ℂ (Kzx m₁ m₂ m₃))
            (fun o => Option.elim o (genPt (none : ZX m₁ m₂ m₃)) h) (f l)) =
        algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) (f l)) *
          ∏ s, ED.lam s (toBar h) ^ n s := by
    intro l
    by_cases h0 : f l = 0
    · refine ⟨0, fun h _ => ?_⟩
      rw [h0]; simp
    have hdvd : ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        (fun a => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen MM.T →
          f l ∣ ∑ a, pderiv (some a) (f l) * Y a := by
      intro Y hY
      rw [← sum_filter_eq_sum (hf l).1]
      exact tangency_field_statement MM Rsp G hG f hf l (htan l) (hne l h0) Y hY
    have hE : f l ∣ S45.eulerX (f l) := by
      have := hdvd _ (euler_kernelField MM.T)
      simpa [S45.eulerX, mul_comm] using this
    obtain ⟨δ, hδ⟩ := S45.homogX_of_dvd_euler h0 hE
    exact S45.tangent_b_core ED (f l) hdvd h0 ⟨δ, hδ⟩
  choose n hn using key
  exact ⟨n, hn⟩

/-- **B3.10**, the original statement with `tangency` (B3.9(b)) as hypothesis `htan` and a point
of maximal rank on each nonzero `{f_l = 0}` as hypothesis `hne`. -/
theorem projEq_on_kernel_statement (htan : Circle.tangencyStatement) (hU : UnitaryRankBound)
    (hstrip : StripTheorem) (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hf : ∀ l, IsProjEq (G.graphPoints MM.T) l (f l)) (ED : EigenData MM.T)
    (hne : ∀ l, f l ≠ 0 → S3.MaxRankOn MM.T (f l)) :
    ∃ mult : Fin 3 → Fin ED.n → ℕ, ∀ l, ∀ h ∈ Hgen MM.T,
      algebraMap _ (Kbar m₁ m₂ m₃)
          (MvPolynomial.eval₂ (algebraMap ℂ (Kzx m₁ m₂ m₃))
            (fun o => Option.elim o (genPt (none : ZX m₁ m₂ m₃)) h) (f l)) =
        algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) (f l)) *
          ∏ s, ED.lam s (toBar h) ^ mult l s :=
  projEq_on_kernel_of MM Rsp G hG f hf ED
    (fun l => tangencyAt_of_tangency htan hU hstrip MM Rsp G hG f hf l) hne

end S3
