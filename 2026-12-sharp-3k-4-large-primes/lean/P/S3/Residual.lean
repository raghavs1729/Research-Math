import P.S3.Schur
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic

/-!
# The whole residual vanishes (B3.1, focallocus.md l.44–51)

An alternating matrix `R(p)` of rank `≤ 2` for all `p` near `p₀`, whose three entries on the
representatives `r₁, r₂, r₃` vanish at `p₀` with a surjective derivative, vanishes at `p₀`:
the `4 × 4` Pfaffians vanish identically (`pf4_eq_zero_of_rank_le_two`), and differentiating them at
`p₀` kills first the entries pairing another index with the representatives, then all others.
-/

open Matrix Filter Topology

noncomputable section

namespace S3

/-- the Pfaffian of a `4 × 4` alternating matrix -/
def pf4 {K : Type*} [CommRing K] (a : Fin 4 → Fin 4 → K) : K :=
  a 0 1 * a 2 3 - a 0 2 * a 1 3 + a 0 3 * a 1 2

theorem det_eq_pf4_sq {K : Type*} [CommRing K] (a : Fin 4 → Fin 4 → K) (hd : ∀ i, a i i = 0)
    (ha : ∀ i j, a j i = -a i j) : (Matrix.of a).det = pf4 a ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.of_apply]
  simp only [pf4, Fin.succAbove, Fin.succ, Fin.castSucc]
  have h10 := ha 0 1; have h20 := ha 0 2; have h30 := ha 0 3
  have h21 := ha 1 2; have h31 := ha 1 3; have h32 := ha 2 3
  simp [Fin.ext_iff, hd] at *
  rw [h10, h20, h30, h21, h31, h32]
  ring

variable {K : Type*} [Field K]

theorem pf4_eq_zero_of_rank_le_two {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K)
    (hM : M.rank ≤ 2) (hd : ∀ i, M i i = 0) (ha : ∀ i j, M j i = -M i j) (f : Fin 4 → ι) : pf4 (fun i j => M (f i) (f j)) = 0 := by
  have hdet : (M.submatrix f f).det = 0 := by
    by_contra h
    have := rank_submatrix_le M f f
    rw [rank_of_det_ne_zero h, Fintype.card_fin] at this
    omega
  have : (Matrix.of fun i j => M (f i) (f j)).det = pf4 (fun i j => M (f i) (f j)) ^ 2 :=
    det_eq_pf4_sq _ (fun i => hd _) (fun i j => ha _ _)
  rw [show (Matrix.of fun i j => M (f i) (f j)) = M.submatrix f f from rfl, hdet] at this
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this.symm

theorem pf4_vec {α : Type*} (M : α → α → K) (a b c d : α) :
    pf4 (fun i j => M (![a, b, c, d] i) (![a, b, c, d] j)) =
      M a b * M c d - M a c * M b d + M a d * M b c := rfl

/-- a function vanishing near a point has zero derivative there -/
theorem hasFDerivAt_zero_of_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {g' : E →L[ℂ] ℂ} {p₀ : E} (hg : HasFDerivAt g g' p₀) (h0 : g =ᶠ[𝓝 p₀] 0) :
    g' = 0 :=
  hg.unique ((hasFDerivAt_const (0 : ℂ) p₀).congr_of_eventuallyEq h0)

/-- **the whole residual vanishes** (focallocus.md l.44–51) -/
theorem residual_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (R : E → Matrix ι ι ℂ) (p₀ : E) (dR : ι → ι → E →L[ℂ] ℂ)
    (hR : ∀ i j, HasFDerivAt (fun p => R p i j) (dR i j) p₀)
    (hrank : ∀ᶠ p in 𝓝 p₀, (R p).rank ≤ 2) (hd : ∀ p i, R p i i = 0)
    (ha : ∀ p i j, R p j i = -R p i j) (r : Fin 3 → ι)
    (h0 : ∀ i j, R p₀ (r i) (r j) = 0)
    (hsurj : ∀ c : Fin 3 → ℂ, ∃ q, dR (r 1) (r 2) q = c 0 ∧ dR (r 0) (r 2) q = c 1 ∧
      dR (r 0) (r 1) q = c 2) : R p₀ = 0 := by
  -- the Pfaffians vanish near `p₀`
  have hpf : ∀ a b c d : ι, (fun p => R p a b * R p c d - R p a c * R p b d + R p a d * R p b c)
      =ᶠ[𝓝 p₀] 0 := fun a b c d => by
    filter_upwards [hrank] with p hp
    rw [Pi.zero_apply, ← pf4_vec (R p) a b c d]
    exact pf4_eq_zero_of_rank_le_two (R p) hp (hd p) (ha p) _
  have hder : ∀ a b c d : ι, (R p₀ a b • dR c d + R p₀ c d • dR a b) -
      (R p₀ a c • dR b d + R p₀ b d • dR a c) + (R p₀ a d • dR b c + R p₀ b c • dR a d) = 0 :=
    fun a b c d => hasFDerivAt_zero_of_eventually
      ((((hR a b).mul (hR c d)).sub ((hR a c).mul (hR b d))).add ((hR a d).mul (hR b c)))
      (hpf a b c d)
  -- step 1: entries pairing any index with the representatives
  have h1 : ∀ b j, R p₀ b (r j) = 0 := by
    intro b
    have e := hder b (r 0) (r 1) (r 2)
    simp only [h0] at e
    have ev : ∀ q, R p₀ b (r 0) * dR (r 1) (r 2) q - R p₀ b (r 1) * dR (r 0) (r 2) q +
        R p₀ b (r 2) * dR (r 0) (r 1) q = 0 := fun q => by
      have := congrArg (fun L => L q) e
      simpa using this
    obtain ⟨q0, a0, b0, c0⟩ := hsurj ![1, 0, 0]
    obtain ⟨q1, a1, b1, c1⟩ := hsurj ![0, 1, 0]
    obtain ⟨q2, a2, b2, c2⟩ := hsurj ![0, 0, 1]
    have e0 := ev q0; have e1 := ev q1; have e2 := ev q2
    simp only [a0, b0, c0, a1, b1, c1, a2, b2, c2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
    intro j
    fin_cases j
    · simpa using e0
    · simpa using e1
    · simpa using e2
  -- step 2: all other entries
  ext b c
  rw [Matrix.zero_apply]
  have e := hder b c (r 0) (r 1)
  obtain ⟨q, -, -, hq⟩ := hsurj ![0, 0, 1]
  have hq' : dR (r 0) (r 1) q = 1 := by simpa using hq
  have := congrArg (fun L => L q) e
  simpa [h0, h1, hq'] using this

end S3
