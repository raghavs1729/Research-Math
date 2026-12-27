import P.S45.Chart4Tri
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# S45/IsoLines — `eq:w2-isoU` from the planes and lines at generic small `a` (block (I) of `IsoU`)

`prop:w2-tri`, part (iii), last two paragraphs ("Isotropy", `w2-a7.tex` l.257–274): for generic small `a` the space
`V` is the `ω`-orthogonal sum of the joint spaces `V_λ` of the commuting family `{A, A_{g₀}}`, `A = Σ a_m A_m`; on
every `V_λ` meeting `U`, `A` is a scalar `μ_λ` and each list `L_i` projects into a line. Then
`ω(A^n p', q') = Σ_λ μ_λ^n ω(π_λ p', π_λ q') = 0` for `p', q' ∈ π_U L_i`, and the left side is a polynomial in `a`.

* `TriData.LinesAt D a`: the decomposition at one `a` (projections `π_λ` with sum `1`, pairwise `ω`-orthogonal
  images, compatible with `U` and `V₀`; on every summand meeting `U`: `A_a` scalar, `π_λ(L_i)` on a line).
* `TriData.isoU_at`: `LinesAt D a` gives the identities of `IsoU` at this `a`.
* `TriData.isoU_of_lines`: `LinesAt D a` for all `a` in a nonempty open set of `ℂ³` gives `D.IsoU`.
-/

open Module MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **planes and lines at `a`** (`prop:w2-tri` (iii), "The joint spaces of `U` are planes" and "Isotropy"):
an `ω`-orthogonal decomposition `1 = Σ π_λ` compatible with `U ⊕ V₀` such that on every summand meeting `U`
the operator `A = Σ a_m A_m` is a scalar and every list projects into a line. -/
def TriData.LinesAt (D : TriData V) (a : Fin 3 → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (π : ι → Module.End ℂ V) (μ : ι → ℂ),
    (∀ u, ∑ l, π l u = u) ∧
    (∀ l l', l ≠ l' → ∀ u w, D.ω (π l u) (π l' w) = 0) ∧
    (∀ l, ∀ u ∈ D.U, π l u ∈ D.U) ∧ (∀ l, ∀ u ∈ D.V0, π l u ∈ D.V0) ∧
    ∀ l, (∃ u ∈ D.U, π l u ≠ 0) →
      (∀ u, (∑ m, a m • D.A m) (π l u) = μ l • π l u) ∧
      ∀ i, ∃ e : V, ∀ p ∈ D.L i, ∃ c : ℂ, π l p = c • e

omit [FiniteDimensional ℂ V] in
theorem TriData.ω_self (D : TriData V) (u : V) : D.ω u u = 0 := by
  have h := D.skew u u
  exact self_eq_neg.1 h

theorem TriData.isCompl_V0_U (D : TriData V) : IsCompl D.V0 D.U :=
  LinearMap.isCompl_iSup_ker_pow_iInf_range_pow D.cc

/-- the identities of `eq:w2-isoU` at one `a` with planes and lines -/
theorem TriData.isoU_at (D : TriData V) {a : Fin 3 → ℂ} (h : D.LinesAt a) (n : ℕ) (i : Fin 3)
    {p q p' q' : V} (hp : p ∈ D.L i) (hq : q ∈ D.L i) (hp' : p' ∈ D.U) (hq' : q' ∈ D.U)
    (hpp : p - p' ∈ D.V0) (hqq : q - q' ∈ D.V0) :
    D.ω (((∑ m, a m • D.A m) ^ n) p') q' = 0 := by
  obtain ⟨ι, _, π, μ, hsum, horth, hU, hV0, hl⟩ := h
  set A : Module.End ℂ V := ∑ m, a m • D.A m with hA
  have hbot : ∀ x, x ∈ D.U → x ∈ D.V0 → x = 0 := fun x hxU hx0 => by
    have := D.isCompl_V0_U.disjoint
    exact (Submodule.disjoint_def.1 this) x hx0 hxU
  -- powers of `A` on the summands
  have hpow : ∀ l, ∀ u ∈ D.U, (A ^ n) (π l u) = μ l ^ n • π l u := by
    intro l u hu
    by_cases h0 : π l u = 0
    · rw [h0, map_zero, smul_zero]
    · have hs := (hl l ⟨u, hu, h0⟩).1
      clear h0
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp, hs u, map_smul, ih, smul_smul, pow_succ, mul_comm]
  -- the diagonal terms
  have hdiag : ∀ l, D.ω (π l p') (π l q') = 0 := by
    intro l
    by_cases h0 : π l p' = 0
    · rw [h0, map_zero, LinearMap.zero_apply]
    · obtain ⟨e, he⟩ := (hl l ⟨p', hp', h0⟩).2 i
      obtain ⟨c, hc⟩ := he p hp
      obtain ⟨c', hc'⟩ := he q hq
      obtain ⟨e0, he0, eU, heU, hee⟩ : ∃ e0 ∈ D.V0, ∃ eU ∈ D.U, e0 + eU = e :=
        Submodule.mem_sup.1 (by rw [D.isCompl_V0_U.sup_eq_top]; trivial)
      have key : ∀ (r r' : V) (d : ℂ), r' ∈ D.U → r - r' ∈ D.V0 → π l r = d • e → π l r' = d • eU := by
        intro r r' d hr' hrr hd
        have h1 : π l r' - d • eU ∈ D.U := D.U.sub_mem (hU l r' hr') (D.U.smul_mem d heU)
        have h2 : π l r' - d • eU ∈ D.V0 := by
          have : π l r' - d • eU = d • e0 - π l (r - r') := by
            rw [map_sub, hd, ← hee, smul_add]; abel
          rw [this]
          exact D.V0.sub_mem (D.V0.smul_mem d he0) (hV0 l _ hrr)
        exact sub_eq_zero.1 (hbot _ h1 h2)
      rw [key p p' c hp' hpp hc, key q q' c' hq' hqq hc']
      simp [D.ω_self]
  calc D.ω ((A ^ n) p') q' = D.ω ((A ^ n) (∑ l, π l p')) (∑ l', π l' q') := by rw [hsum, hsum]
    _ = ∑ l, ∑ l', D.ω ((A ^ n) (π l p')) (π l' q') := by
        simp only [map_sum, LinearMap.sum_apply]
        first | rfl | exact Finset.sum_comm
    _ = 0 := by
        refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => ?_
        rw [hpow l p' hp', map_smul, LinearMap.smul_apply]
        by_cases hll : l = l'
        · subst hll; rw [hdiag, smul_zero]
        · rw [horth l l' hll, smul_zero]

/-- `a ↦ ω(A_a^n u, q)` is a polynomial in `a` -/
theorem TriData.exists_poly (D : TriData V) (n : ℕ) (u q : V) :
    ∃ P : MvPolynomial (Fin 3) ℂ, ∀ a : Fin 3 → ℂ, eval a P = D.ω (((∑ m, a m • D.A m) ^ n) u) q := by
  induction n generalizing u with
  | zero => exact ⟨C (D.ω u q), fun a => by simp⟩
  | succ k ih =>
    choose P hP using fun m : Fin 3 => ih (D.A m u)
    refine ⟨∑ m, X m * P m, fun a => ?_⟩
    rw [pow_succ, mul_apply_eq_comp]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, eval_X, hP, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- a polynomial on `ℂ³` vanishing on a nonempty open set is zero -/
theorem mvPoly_eq_zero_of_open {Ω : Set (Fin 3 → ℂ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (P : MvPolynomial (Fin 3) ℂ) (h : ∀ a ∈ Ω, eval a P = 0) : P = 0 := by
  obtain ⟨a0, ha0⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ a0 ha0
  refine funext_set (fun m => Metric.ball (a0 m) ε)
    (fun m => infinite_of_mem_nhds (a0 m) (Metric.ball_mem_nhds _ hε)) fun x hx => ?_
  rw [map_zero]
  refine h x (hball ?_)
  rw [ball_pi _ hε]
  exact hx

/-- **`eq:w2-isoU` from the planes and lines on a nonempty open set of `a`** (block (I)) -/
theorem TriData.isoU_of_lines (D : TriData V) {Ω : Set (Fin 3 → ℂ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (h : ∀ a ∈ Ω, D.LinesAt a) : D.IsoU := by
  intro a n i p hp q hq p' hp' q' hq' hpp hqq
  obtain ⟨P, hP⟩ := D.exists_poly n p' q'
  have hz : P = 0 := mvPoly_eq_zero_of_open hΩ hne P fun b hb => by
    rw [hP]; exact D.isoU_at (h b hb) n i hp hq hp' hq' hpp hqq
  rw [← hP, hz, map_zero]

end S45

end Circle
