import P.S3.ProjEqProof
import Mathlib.RingTheory.Nullstellensatz

/-!
# B3.9(c) `tangency_field` from B3.9(b) (w2-a6.tex Lemma `w2-tangency`(b); gausstangent.md "Two implications")

`TangencyAt T f l`: the conclusion of `tangency` (B3.9(b)) for one polynomial `f` and list `l`.
`MaxRankOn T f`: some point `(z, x)`, `z ≠ 0`, with `f(z, x) = 0` at which `ι_x τ_z` has maximal rank `2r`
(w2-a6.tex Lemma `w2-tangency`(a), second sentence: "The set of such `x` is nonempty").

`tangency_field_of`: for `f` prime, not dividing `z`, with `TangencyAt` and `MaxRankOn`, every polynomial kernel field
`Y` has `f ∣ d_{x_l} f (Y_l)`. Proof: `z · Δ · d_{x_l} f(Y_l)` vanishes on `{f = 0}` for each `2r`-minor `Δ` of
`z^D ω(z, x)`; the Nullstellensatz (mathlib `vanishingIdeal_zeroLocus_eq_radical`) and primality of `f` give the
divisibility, after excluding `f ∣ z` and `f ∣ Δ` for a minor not vanishing at the point of `MaxRankOn`.

`tangency_field_statement`: the original statement, with `TangencyAt` (`tangency`) and `MaxRankOn` as
hypotheses; primality of `f l` comes from `IsProjEq` and the connectedness of the graph (L2), the case `f l = 0` is
trivial.
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

/-- the conclusion of `tangency` for `f` and `l` -/
def TangencyAt (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3) : Prop :=
  ∀ z : ℂ, z ≠ 0 → ∀ x : Idx m₁ m₂ m₃ → ℂ, evalZX (z, x) f = 0 → (contract (T.tauZ z) x).rank = twoR T →
    ∀ h : Idx m₁ m₂ m₃ → ℂ, contract (T.tauZ z) x *ᵥ h = 0 →
      ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), evalZX (z, x) (pderiv (some a) f) * h a = 0

/-- a point of maximal rank on `{f = 0}` -/
def MaxRankOn (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  ∃ (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ), z ≠ 0 ∧ evalZX (z, x) f = 0 ∧ (contract (T.tauZ z) x).rank = twoR T

theorem pt_eq (pt : ZX m₁ m₂ m₃ → ℂ) : pt = fun o => Option.elim o (pt none) (fun a => pt (some a)) := by
  funext o; rcases o with _ | a <;> rfl

/-- **B3.9(c) from B3.9(b)** -/
theorem tangency_field_of {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hfp : Prime f) (hfz : ¬ f ∣ X none) (l : Fin 3)
    (hT : TangencyAt T f l) (hne : MaxRankOn T f) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hY : PolyKernelField T Y) :
    f ∣ ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), pderiv (some a) f * Y a := by
  classical
  set g := ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), pderiv (some a) f * Y a
  obtain ⟨z₀, x₀, hz₀, hf₀, hr₀⟩ := hne
  -- a minor of maximal size not vanishing at the point
  obtain ⟨r, c, hrc⟩ := Circle.GenRank.exists_submatrix_det_ne_zero (contract (T.tauZ z₀) x₀)
  revert r c hrc
  rw [hr₀]
  intro r c hrc
  set Δ := ((omegaP T).submatrix r c).det
  have hevΔ : ∀ (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ), z ≠ 0 →
      eval (fun o => Option.elim o z x) Δ = (z ^ Dexp T) ^ twoR T * ((contract (T.tauZ z) x).submatrix r c).det := by
    intro z x hz
    rw [show Δ = ((omegaP T).submatrix r c).det from rfl, RingHom.map_det, RingHom.mapMatrix_apply,
      show ((omegaP T).submatrix r c).map (eval (fun o => Option.elim o z x)) =
        ((omegaP T).map (eval (fun o => Option.elim o z x))).submatrix r c from rfl,
      map_eval_omegaP T hz x, show (z ^ Dexp T • contract (T.tauZ z) x).submatrix r c =
        z ^ Dexp T • (contract (T.tauZ z) x).submatrix r c from rfl, det_smul, Fintype.card_fin]
  -- the kernel field is in the kernel at every point
  have hY0 : omegaP T *ᵥ Y = 0 := omegaP_mulVec_eq_zero T (c := 1) hY (fun a => by rw [one_mul])
  -- `z · Δ · g` vanishes on `{f = 0}`
  have hvan : X none * Δ * g ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {f})) := by
    rw [mem_vanishingIdeal_iff]
    intro pt hpt
    have hfpt : eval pt f = 0 := (mem_zeroLocus_iff.1 hpt) f (Ideal.mem_span_singleton_self f)
    show eval pt (X none * Δ * g) = 0
    rw [map_mul, map_mul, eval_X]
    by_cases hz : pt none = 0
    · rw [hz, zero_mul, zero_mul]
    by_cases hΔ : eval pt Δ = 0
    · rw [hΔ, mul_zero, zero_mul]
    set z := pt none
    set x : Idx m₁ m₂ m₃ → ℂ := fun a => pt (some a)
    have hpt' : pt = fun o => Option.elim o z x := pt_eq pt
    rw [hpt'] at hΔ hfpt ⊢
    have hrk : (contract (T.tauZ z) x).rank = twoR T := by
      refine le_antisymm (rank_contract_tauZ_le_twoR T hz x) ?_
      rw [hevΔ z x hz] at hΔ
      have h1 := Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ r c (right_ne_zero_of_mul hΔ)
      exact h1
    have hker : contract (T.tauZ z) x *ᵥ (fun a => eval (fun o => Option.elim o z x) (Y a)) = 0 := by
      have h2 : (omegaP T).map (eval (fun o => Option.elim o z x)) *ᵥ
          (fun a => eval (fun o => Option.elim o z x) (Y a)) = 0 := by
        funext v
        have := congrArg (eval (fun o => Option.elim o z x)) (congrFun hY0 v)
        simpa [mulVec, dotProduct, map_sum, map_mul] using this
      rw [map_eval_omegaP T hz x, smul_mulVec] at h2
      exact (smul_eq_zero.1 h2).resolve_left (zpow_ne_zero _ hz)
    have h := hT z hz x hfpt hrk _ hker
    rw [show eval (fun o => Option.elim o z x) g = ∑ a ∈ Finset.univ.filter (fun a => listOf a = l),
      evalZX (z, x) (pderiv (some a) f) * eval (fun o => Option.elim o z x) (Y a) by
        simp only [g, map_sum, map_mul]; rfl, h, mul_zero]
  rw [vanishingIdeal_zeroLocus_eq_radical, (Ideal.span_singleton_prime hfp.ne_zero).2 hfp |>.radical,
    Ideal.mem_span_singleton] at hvan
  rcases hfp.dvd_or_dvd hvan with h1 | h1
  · rcases hfp.dvd_or_dvd h1 with h2 | h2
    · exact absurd h2 hfz
    · exfalso
      obtain ⟨u, hu⟩ := h2
      have h3 := congrArg (eval (fun o => Option.elim o z₀ x₀)) hu
      rw [hevΔ z₀ x₀ hz₀, map_mul, show eval (fun o => Option.elim o z₀ x₀) f = evalZX (z₀, x₀) f from rfl,
        hf₀, zero_mul] at h3
      exact mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ hz₀)) hrc h3
  · exact h1

variable (hn : Nonempty3 m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)

include hn in

/-- `IsProjEq` and the connectedness of the graph make `f` prime, unless `f = 0` -/
theorem prime_of_isProjEq {Rsp : SeparatedResponse m₁ m₂ m₃} (hG : IsFocalChart T Rsp G) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3}
    (hf : IsProjEq (G.graphPoints T) l f) (hf0 : f ≠ 0) : Prime f := by
  classical
  obtain ⟨hv₀, hε, hρ, hhol, -, -, -⟩ := hG
  obtain ⟨f₀, rfl⟩ := exists_rename_of_onlyList l hf.1
  have hI : vanishingIdeal ℂ (phiL T hn G l '' gU hn G) = Ideal.span {f₀} := by
    ext g'
    rw [← vanish_iff T hn G l g', Ideal.mem_span_singleton, ← dvd_rename_iff]
    exact hf.2 _ (onlyList_rename l g')
  have hprime : (Ideal.span {f₀} : Ideal (MvPolynomial (sL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) ℂ)).IsPrime := by
    rw [← hI]
    exact vanishingIdeal_isPrime' (isOpen_gU hn G) (isPreconnected_gU hn G) (gU_nonempty hn G hv₀ hε hρ)
      (differentiableOn_phiL T hn G hhol l)
  have hf₀ : f₀ ≠ 0 := fun h => hf0 (by rw [h, map_zero])
  exact (prime_rename_iff _).2 ((Ideal.span_singleton_prime hf₀).1 hprime)

/-- **`Circle.tangency_field` from `tangency` and a point of maximal rank** -/
theorem tangency_field_statement (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hf : ∀ l, IsProjEq (G.graphPoints MM.T) l (f l)) (l : Fin 3)
    (htan : TangencyAt MM.T (f l) l) (hne : MaxRankOn MM.T (f l))
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hY : PolyKernelField MM.T Y) :
    f l ∣ ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), MvPolynomial.pderiv (some a) (f l) * Y a := by
  have hn := nonempty3_of_MM MM
  by_cases h0 : f l = 0
  · rw [h0]; simp
  have hfp := prime_of_isProjEq MM.T hn G hG (hf l) h0
  refine tangency_field_of MM.T hfp ?_ l htan hne Y hY
  -- `f l ∤ z`: `f l` vanishes on the graph, `z = e^t` does not
  rintro ⟨u, hu⟩
  obtain ⟨hv₀, hε, hρ, -, -, -, -⟩ := hG
  have hpt := graphPoint_real MM.T G hv₀ hρ (t := G.ε / 2) (by linarith) (by linarith)
  have h1 := ((hf l).2 (f l) (hf l).1).2 dvd_rfl _ hpt
  set p := ((Complex.exp ((G.ε / 2 : ℝ) : ℂ)),
    fun a => Complex.exp (((G.ε / 2 : ℝ) : ℂ) * (MM.T.startOf a : ℂ)) * G.y ((G.ε / 2 : ℝ) : ℂ) G.v₀ a) with hp
  have h3 : evalZX p (X none) = evalZX p (f l) * evalZX p u := by
    rw [hu]; simp only [evalZX, map_mul]
  rw [h1, zero_mul] at h3
  exact Complex.exp_ne_zero ((G.ε / 2 : ℝ) : ℂ) (by simpa [evalZX, p] using h3)

/-- `tangency` gives `TangencyAt` -/
theorem tangencyAt_of_tangency (htan : Circle.tangencyStatement) (hU : UnitaryRankBound) (hs : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hf : ∀ l, IsProjEq (G.graphPoints MM.T) l (f l)) (l : Fin 3) : TangencyAt MM.T (f l) l :=
  fun z hz x h0 hr h hh => htan hU hs MM Rsp G hG f hf l z hz x h0 hr h hh

end S3
