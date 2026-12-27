import P.Mono.SimpleAssemble
import P.Mono.SimpleCore
import P.Mono.SimplePt
import P.Mono.Eventual
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# Mono/SimpleInput — `SimplePointInput T l c₀ f` from `RootHyp T l f` and the core separability

The second half of the plan (the irreducibility, hence separability over `ℂ(ξ)`, of the part `R` of
`f(T^Q, A + (T − t₀)^2 Y(T))` prime to `T (T − t₀)`) enters as the named statement `SimpleCoreSep`
(the exact conclusion `simple_core_separable`).
-/

open Polynomial Finset

noncomputable section

namespace Circle.Mono

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- **the core statement** (second half of the plan, w2-a89.tex "Monodromy": "all other roots simple"):
for `X_b = A_b + (T − t₀)^2 Y_b` with `Y` generic on windows `[lo, hi]` and `A` free of the lowest digits,
the part `R` of `f(T^Q, X(T))` prime to `T (T − t₀)` is separable over `ℂ(ξ)` -/
def SimpleCoreSep (m₁ m₂ m₃ : ℕ) : Prop :=
  ∀ (Q : ℕ) (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    Irreducible (substTQ Q f) → OnlyList l f → HomogX f →
    ¬ (MvPolynomial.X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ∣ f →
    ∀ (lo hi : Idx m₁ m₂ m₃ → ℤ), (∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a) →
    ∀ (t₀ : ℂ), t₀ ≠ 0 → ∀ (A : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X]),
    (∀ a b n, (b, lo b) ∉ ((A a).coeff n).vars) →
    ∀ (k L : ℕ) (R : (Rξ m₁ m₂ m₃)[X]),
    aevalQ Q (fun b => A b + (X - C (MvPolynomial.C t₀)) ^ 2 * S5.genX lo hi b) f =
      (X - C (MvPolynomial.C t₀)) ^ k * X ^ L * R →
    R.coeff 0 ≠ 0 → R.eval (MvPolynomial.C t₀) ≠ 0 →
    (R.map (algebraMap (Rξ m₁ m₂ m₃) (FractionRing (Rξ m₁ m₂ m₃)))).Separable

namespace SD

variable {D : SD m₁ m₂ m₃} (hD : D.Good)
include hD

/-- the variables of the fixed part are top digits `ξ_{b', hi b'}` of list `l` -/
theorem A_coeff_supported (a : Idx m₁ m₂ m₃) (n : ℕ) :
    (D.A a).coeff n ∈ MvPolynomial.supported ℂ {p | listOf p.1 = D.l ∧ p.2 = D.hi p.1} := by
  have hw : ∀ b, listOf b = D.l →
      D.w b ∈ MvPolynomial.supported ℂ {p | listOf p.1 = D.l ∧ p.2 = D.hi p.1} := by
    intro b hb
    unfold w
    split_ifs
    · refine Subalgebra.sub_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.sum_mem _ fun b' hb' => ?_)
      refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
      rw [MvPolynomial.X_mem_supported]
      exact ⟨(mem_filter.mp hb').2.1, rfl⟩
    · rw [MvPolynomial.X_mem_supported]
      exact ⟨hb, rfl⟩
  unfold A
  split_ifs with ha
  · rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.algebraMap_mem _ _)) (Subalgebra.mul_mem _ (hw a ha) (Subalgebra.algebraMap_mem _ _))
  · rw [coeff_zero]; exact Subalgebra.zero_mem _

theorem A_vars (a b : Idx m₁ m₂ m₃) (n : ℕ) : (b, D.lo' b) ∉ ((D.A a).coeff n).vars := by
  intro h
  have := (MvPolynomial.mem_supported.mp (A_coeff_supported hD a n)) h
  obtain ⟨hb, he⟩ := this
  simp only at hb he
  rw [lo'_of b hb] at he
  have := hD.hwin b hb
  omega

end SD

/-- windows of list `l` have at least four digits for large `Q` -/
theorem exists_wide (T : Trio m₁ m₂ m₃) (l : Fin 3) (c₀ : ℝ) :
    ∃ Q₁ : ℕ, ∀ Q, Q₁ ≤ Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      ∀ b, listOf b = l → 0 ≤ lo b ∧ lo b + 3 ≤ hi b := by
  have hpos : ∀ a : Idx m₁ m₂ m₃, 0 < T.endOf a - T.startOf a := by
    intro a
    rcases a with i | j | k
    · exact sub_pos.mpr (T.A.pos i)
    · exact sub_pos.mpr (T.B.pos j)
    · exact sub_pos.mpr (T.C.pos k)
  let q : Idx m₁ m₂ m₃ → ℕ := fun a => ⌈(3 + 2 * |c₀|) / (T.endOf a - T.startOf a)⌉₊
  refine ⟨univ.sup q, fun Q hQ lo hi hW b hb => ?_⟩
  obtain ⟨h0, -, hlo, hhi⟩ := hW b hb
  refine ⟨h0, ?_⟩
  have hqb : q b ≤ Q := (Finset.le_sup (mem_univ b)).trans hQ
  have h1 : (3 + 2 * |c₀|) / (T.endOf b - T.startOf b) ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hqb)
  have h2 : 3 + 2 * |c₀| ≤ Q * (T.endOf b - T.startOf b) := by
    rwa [div_le_iff₀ (hpos b)] at h1
  have h3 : ((lo b : ℤ) : ℝ) + 3 ≤ (hi b : ℝ) := by
    have := abs_le.mp hlo; have := abs_le.mp hhi
    have := le_abs_self c₀; have := neg_abs_le c₀
    nlinarith
  exact_mod_cast h3

/-- **`SimplePointInput`** from `RootHyp` and the core separability -/
theorem simplePointInput_of_core (T : Trio m₁ m₂ m₃) (l : Fin 3) (c₀ : ℝ)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : RootHyp T l f) (hcore : SimpleCoreSep m₁ m₂ m₃) :
    SimplePointInput T l c₀ f := by
  obtain ⟨hon, hLP, hirr, hhom, -, -⟩ := hf
  obtain ⟨Q₁, hQ₁⟩ := exists_wide T l c₀
  refine ⟨max Q₁ (f.totalDegree + 1), fun Q hQp hQ lo hi hW L P hP hP0 => ?_⟩
  have : Fact Q.Prime := ⟨hQp⟩
  have hQ0 : 0 < Q := hQp.pos
  have hQf : f.totalDegree < Q := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hQ)
  obtain ⟨t₀, v, a, ht, hv, hla, hf0, hca⟩ := exists_simple_point l f hon hLP hirr Q hQ0
  let D : SD m₁ m₂ m₃ := ⟨Q, l, f, lo, hi, t₀, v, a⟩
  have hD : D.Good := ⟨ht, hQ₁ Q (le_trans (le_max_left _ _) hQ) lo hi hW, hv, hla, hf0, hca⟩
  obtain ⟨R, hPR, hR0, hRt⟩ := SD.PW_factor hD hon hQ0 hhom L P hP hP0
  have hFW : D.FW = (X - C (MvPolynomial.C t₀)) ^ 2 * X ^ L * R := by
    rw [SD.FW_eq_mul hD hon hQ0 hhom L P hP hP0, hPR]; ring
  have hirrQ : Irreducible (substTQ Q f) := irreducible_substTQ f hirr hLP fun b =>
    lt_of_le_of_lt (MvPolynomial.degreeOf_le_totalDegree f _) hQf
  have hw' : ∀ b, listOf b = l → 0 ≤ D.lo' b ∧ D.lo' b ≤ D.hi' b := by
    intro b hb
    rw [SD.lo'_of b hb, SD.hi'_of b hb]
    have := hD.hwin b hb
    omega
  have hsep := hcore Q l f hirrQ hon hhom hLP.1 D.lo' D.hi' hw' t₀ ht D.A (SD.A_vars hD) 2 L R hFW hR0 hRt
  exact SD.simplePoint_of_sep hD hon hQ0 hhom L P hP hP0 R hPR hRt hsep

/-- the core statement is proved (second argument, P/Mono/SimpleCore.lean, `simple_core_separable`) -/
theorem simpleCoreSep_holds : SimpleCoreSep m₁ m₂ m₃ :=
  fun Q l f hirr hon hhom hz lo hi hw t₀ ht₀ A hA k L R hR hR0 hRt =>
    simple_core_separable Q l f hirr hon hhom hz lo hi hw t₀ ht₀ A hA k L R hR hR0 hRt

/-- **`SimplePointInput` from `RootHyp`** (no further hypothesis) -/
theorem simplePointInput_of_rootHyp (T : Trio m₁ m₂ m₃) (l : Fin 3) (c₀ : ℝ)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : RootHyp T l f) : SimplePointInput T l c₀ f :=
  simplePointInput_of_core T l c₀ f hf simpleCoreSep_holds

/-- **the swap field of Theorem A** in the eventual form of the section 5 block, from `RootHyp` alone -/
theorem galoisSwapInput_of_rootHyp (T : Trio m₁ m₂ m₃) (l : Fin 3) (c₀ : ℝ)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : RootHyp T l f) :
    ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      GaloisSwapInput' Q lo hi f :=
  galoisSwapInput_large T l c₀ f (simplePointInput_of_rootHyp T l c₀ f hf)

end Circle.Mono
