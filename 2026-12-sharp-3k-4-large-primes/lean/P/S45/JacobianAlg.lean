import P.S45.GraphGenAlg
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# S45/JacobianAlg — the Jacobian criterion (library; direction: independent ⟹ full rank)

`M` a field of characteristic zero, `N` a subfield, `D_b` (`b : ι`, finite) derivations of `M` vanishing on `N`,
`x : ι → M` with `D_b x_c = δ_{bc}` and `M` algebraic over `N[x]`. If `y : κ → M` is algebraically independent over
`N`, then the rows `(D_b y_j)_b` are linearly independent: there are `v_j : ι → M` with
`Σ_b v_j(b) D_b y_l = δ_{jl}` (`exists_dual_of_algebraicIndependent`).

Proof. `x` is a transcendence basis (G0 `algebraicIndependent_of_derivations`). Extend `y` to a transcendence basis
`u` (same cardinality as `ι`). The set `{a : (D_b a)_b ∈ V}`, `V = span {(D_b m)_b : m ∈ u}`, contains `N[u]` and
every root of a nonzero polynomial with coefficients in it (`grad_mem_of_root`: a relation of minimal degree has
`P'(a) ≠ 0`), hence is `M`. So `V` contains the gradients of the `x_c`, which are the standard basis: the `|ι|`
gradients of `u` span `M^ι`, so they are a basis, and the dual basis gives `v`.
-/

noncomputable section

namespace Circle

namespace S45

namespace GraphGenAlg

variable {R M : Type*} [CommRing R] [Field M] [Algebra R M]

/-- the chain rule for a derivation and a polynomial with non-constant coefficients -/
theorem derivation_eval (D : Derivation R M M) (P : Polynomial M) (a : M) :
    D (P.eval a) = (P.sum fun n c => D c * a ^ n) + P.derivative.eval a * D a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval_add,
      Polynomial.sum_add_index p q _ (fun i => by simp) (fun n c₁ c₂ => by rw [map_add, add_mul])]
    ring
  | monomial n c =>
    rw [Polynomial.eval_monomial, Polynomial.sum_monomial_index _ _ (by simp),
      Polynomial.derivative_monomial, Polynomial.eval_monomial, Derivation.leibniz,
      Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring

/-- a root of a nonzero polynomial whose coefficients have gradients in `V` has its gradient in `V` -/
theorem grad_mem_of_root [CharZero M] {ι : Type*} (D : ι → Derivation R M M)
    (V : Submodule M (ι → M)) (a : M) :
    ∀ (n : ℕ) (P : Polynomial M), P.natDegree = n → P ≠ 0 →
      (∀ k, (fun b => D b (P.coeff k)) ∈ V) → P.eval a = 0 → (fun b => D b a) ∈ V := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hn hP hc h0
    have hdeg : P.natDegree ≠ 0 := by
      intro hd
      have e := Polynomial.eq_C_of_natDegree_eq_zero hd
      rw [e, Polynomial.eval_C] at h0
      exact hP (by rw [e, h0, Polynomial.C_0])
    by_cases hd : P.derivative.eval a = 0
    · refine ih P.derivative.natDegree (by rw [← hn]; exact Polynomial.natDegree_derivative_lt hdeg)
        P.derivative rfl (fun h => hdeg (Polynomial.derivative_eq_zero.1 h)) (fun k => ?_) hd
      rw [Polynomial.coeff_derivative]
      have e : (fun b => D b (P.coeff (k + 1) * ((k : M) + 1))) =
          ((k : M) + 1) • fun b => D b (P.coeff (k + 1)) := by
        funext b
        have h1 : D b ((k : M) + 1) = 0 := by
          rw [map_add, Derivation.map_natCast, Derivation.map_one_eq_zero, add_zero]
        rw [Derivation.leibniz, h1, smul_zero, zero_add, Pi.smul_apply]
      rw [e]
      exact V.smul_mem _ (hc _)
    · have key : P.derivative.eval a • (fun b => D b a) =
          -∑ k ∈ P.support, a ^ k • fun b => D b (P.coeff k) := by
        funext b
        have h := derivation_eval (D b) P a
        rw [h0, map_zero, Polynomial.sum_def] at h
        have e : ∑ k ∈ P.support, a ^ k * D b (P.coeff k) = ∑ k ∈ P.support, D b (P.coeff k) * a ^ k :=
          Finset.sum_congr rfl fun k _ => mul_comm _ _
        simp only [Pi.smul_apply, Pi.neg_apply, Finset.sum_apply, smul_eq_mul]
        rw [e]
        linear_combination -h
      have e2 : (fun b => D b a) = (P.derivative.eval a)⁻¹ • (P.derivative.eval a • fun b => D b a) := by
        rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
      rw [e2, key]
      exact V.smul_mem _ (V.neg_mem (V.sum_mem fun k _ => V.smul_mem _ (hc k)))

/-- **the Jacobian criterion**: algebraically independent elements have linearly independent gradients -/
theorem exists_dual_of_algebraicIndependent [CharZero M] (N : Subfield M) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (D : ι → Derivation R M M) (hD : ∀ b, ∀ c ∈ N, D b c = 0) (x : ι → M)
    (hx : ∀ b c, D b (x c) = if b = c then 1 else 0)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin N (Set.range x)) M)
    {κ : Type*} [DecidableEq κ] (y : κ → M) (hy : AlgebraicIndependent N y) :
    ∃ v : κ → ι → M, ∀ j l, ∑ b, v j b * D b (y l) = if j = l then 1 else 0 := by
  classical
  have hxi : AlgebraicIndependent N x := by
    have h := algebraicIndependent_of_derivations N (fun j => D ((Fintype.equivFin ι).symm j))
      (fun j a ha => hD _ a ha) (fun k => x ((Fintype.equivFin ι).symm k)) (fun j k => by
        rw [hx]; simp only [EmbeddingLike.apply_eq_iff_eq])
    have h2 := h.comp (Fintype.equivFin ι) (Fintype.equivFin ι).injective
    simpa [Function.comp_def] using h2
  have hxb : IsTranscendenceBasis N x :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨hxi, halg⟩
  obtain ⟨u, hyu, hub⟩ := exists_isTranscendenceBasis_superset (R := N) (s := Set.range y)
    hy.to_subtype_range
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.1 (hxb.lift_cardinalMk_eq hub)
  let F : ι → ι → M := fun c b => D b (e c : M)
  let V : Submodule M (ι → M) := Submodule.span M (Set.range F)
  have halgu := (isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.1 hub).2
  have hgen : ∀ c ∈ Algebra.adjoin N (Set.range ((↑) : u → M)), (fun b => D b c) ∈ V := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem m hm =>
      obtain ⟨m', rfl⟩ := hm
      exact Submodule.subset_span ⟨e.symm m', by simp [F]⟩
    | algebraMap r =>
      have e0 : (fun b => D b (algebraMap N M r)) = 0 := funext fun b => hD b _ r.2
      rw [e0]
      exact V.zero_mem
    | add p q _ _ hp hq =>
      have e0 : (fun b => D b (p + q)) = (fun b => D b p) + fun b => D b q :=
        funext fun b => map_add _ _ _
      rw [e0]
      exact V.add_mem hp hq
    | mul p q _ _ hp hq =>
      have e0 : (fun b => D b (p * q)) = p • (fun b => D b q) + q • fun b => D b p :=
        funext fun b => by simp [Derivation.leibniz]
      rw [e0]
      exact V.add_mem (V.smul_mem _ hq) (V.smul_mem _ hp)
  have hall : ∀ a : M, (fun b => D b a) ∈ V := by
    intro a
    obtain ⟨p, hp0, hpa⟩ := halgu.isAlgebraic a
    refine grad_mem_of_root D V a _ (p.map (algebraMap _ M)) rfl ?_ (fun k => ?_) ?_
    · exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective _ _)).2 hp0
    · rw [Polynomial.coeff_map]
      exact hgen _ (p.coeff k).2
    · rw [Polynomial.eval_map_algebraMap]
      exact hpa
  have hspan : ⊤ ≤ Submodule.span M (Set.range F) := by
    intro f _
    rw [pi_eq_sum_univ f]
    refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
    have h := hall (x c)
    have e0 : (fun b => D b (x c)) = fun b => if c = b then (1 : M) else 0 := by
      funext b
      rw [hx]
      exact if_congr eq_comm rfl rfl
    rw [e0] at h
    exact h
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by simp)
  let B := Module.Basis.mk hli hspan
  have hyu' : ∀ j, y j ∈ u := fun j => hyu ⟨j, rfl⟩
  let bj : κ → ι := fun j => e.symm ⟨y j, hyu' j⟩
  have hbj : ∀ j l, bj l = bj j ↔ j = l := by
    intro j l
    constructor
    · intro h
      have h1 := congrArg Subtype.val (e.symm.injective h)
      exact (hy.injective h1).symm
    · rintro rfl
      rfl
  have hF : ∀ j, B (bj j) = fun b => D b (y j) := fun j => by
    rw [Module.Basis.mk_apply]
    simp [F, bj]
  refine ⟨fun j b => B.coord (bj j) (fun c => if b = c then 1 else 0), fun j l => ?_⟩
  have h1 := LinearMap.pi_apply_eq_sum_univ (B.coord (bj j)) (fun b => D b (y l))
  have h2 : B.coord (bj j) (fun b => D b (y l)) = if j = l then 1 else 0 := by
    rw [← hF l, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr (eq_comm.trans (hbj j l)) rfl rfl
  rw [← h2, h1]
  exact Finset.sum_congr rfl fun b _ => by rw [smul_eq_mul, mul_comm]

end GraphGenAlg

end S45

end Circle
