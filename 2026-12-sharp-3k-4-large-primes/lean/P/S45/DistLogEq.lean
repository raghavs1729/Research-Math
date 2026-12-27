import P.S45.DistChart

/-!
# S45/DistLogEq — `logEquations` (B4.4) word for word, from the chart inputs

`logEquations` (`Circle/ActiveStatements.lean`) is stated for **every** active form `AF` of an
`s ∈ Δ`. `section4_of_chart` gives the conclusions for one active form per `s` (the conjugates of the
constructed one). B4.3u (`conormalUnique_of_chart`) makes every active form of `s` have the same `S` and the
same `α`: the conormals differ by nonzero factors `c_i`, `α_i = n_i / n_i(x_i)` does not see them, and
`Normalized` forces `ρ' ∏ c_i = ρ` (as in `sval_unique`, `S45/Canon.lean`, repeated here with the
uniqueness written out to keep this file off the Galois-side import chain).
-/

open Matrix Module CommutingOps

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- unique conormals of `(t, i)`, written out (`ConormalUnique` of `S45/Canon`) -/
def ConormalUnique' (ED : EigenData T) (t : Fin ED.n) : Prop :=
  ∀ i : Fin 3, ∀ n n' : Idx m₁ m₂ m₃ → 𝕂, IsConormal 𝕂 T ED.lam i t n → IsConormal 𝕂 T ED.lam i t n' →
    ∃ c : 𝕂, n' = c • n

/-- two active forms of the same eigenform: `n' = c • n`, `ρ' ∏ c = ρ` -/
theorem forms_relate {t : Fin ED.n} (hU : ConormalUnique' ED t)
    (hnd : ∃ h ∈ jointSpace 𝕂 T (ED.lam t), ∃ l ∈ jointSpace 𝕂 T (ED.lam t), ∃ p, tauF 𝕂 T h l p ≠ 0)
    (AF1 AF2 : ActiveForm ED Δ Dx t) :
    ∃ c : Fin 3 → 𝕂, (∀ i, AF2.nv i = c i • AF1.nv i) ∧ AF2.ρ * ∏ i, c i = AF1.ρ := by
  choose c hc using fun i => hU i _ _ (AF1.conormal i) (AF2.conormal i)
  refine ⟨c, hc, ?_⟩
  obtain ⟨h, hh, l, hl, p, hτ⟩ := hnd
  have e1 := AF1.normalized h hh l hl p
  have e2 := AF2.normalized h hh l hl p
  set M : Matrix (Fin 3) (Fin 3) 𝕂 := Matrix.of fun i j => ∑ v, AF1.nv i v * ![h, l, p] j v
  have hM2 : (Matrix.of fun i j : Fin 3 => ∑ v, AF2.nv i v * ![h, l, p] j v) =
      Matrix.of fun i j => c i * M i j := by
    ext i j
    simp only [M, Matrix.of_apply, hc i, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hdet : simpleForm 𝕂 AF2.ρ AF2.nv h l p = AF2.ρ * ((∏ i, c i) * M.det) := by
    rw [simpleForm, hM2, det_mul_column]
  have h1 : simpleForm 𝕂 AF1.ρ AF1.nv h l p = AF1.ρ * M.det := rfl
  have hM0 : M.det ≠ 0 := by
    intro h0; apply hτ; rw [← e1, h1, h0, mul_zero]
  have : AF2.ρ * ((∏ i, c i) * M.det) = AF1.ρ * M.det := by rw [← hdet, ← h1, e1, e2]
  exact mul_right_cancel₀ hM0 (by rw [← this]; ring)

theorem sval_eq_of_relate {t : Fin ED.n} (AF1 AF2 : ActiveForm ED Δ Dx t) (c : Fin 3 → 𝕂)
    (hc : ∀ i, AF2.nv i = c i • AF1.nv i) (hρ : AF2.ρ * ∏ i, c i = AF1.ρ) :
    Sval 𝕂 T AF2.ρ AF2.nv = Sval 𝕂 T AF1.ρ AF1.nv := by
  simp only [Sval, hc, Pi.smul_apply, smul_eq_mul]
  rw [← hρ]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.prod_mul_distrib]

theorem alpha_eq_of_relate {t : Fin ED.n} (AF1 AF2 : ActiveForm ED Δ Dx t) (c : Fin 3 → 𝕂)
    (hc : ∀ i, AF2.nv i = c i • AF1.nv i) (hc0 : ∀ i, c i ≠ 0) :
    alphaLog 𝕂 T AF2.nv = alphaLog 𝕂 T AF1.nv := by
  funext i a
  simp only [alphaLog, hc, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (hc0 i)]

/-- the factors relating two active forms are nonzero -/
theorem relate_ne {t : Fin ED.n} (AF1 AF2 : ActiveForm ED Δ Dx t) (c : Fin 3 → 𝕂)
    (hc : ∀ i, AF2.nv i = c i • AF1.nv i) : ∀ i, c i ≠ 0 := fun i h0 =>
  (AF2.conormal i).1 (by rw [hc i, h0, zero_smul])

/-- a nondegenerate triple for `s₀` from (N), and for every conjugate -/
theorem DistNormal.nondeg {s₀ : Fin ED.n} (N : DistNormal ED s₀) {t : Fin ED.n} {σ : Gal m₁ m₂ m₃}
    (hσ : Conj ED σ s₀ t) :
    ∃ h ∈ jointSpace 𝕂 T (ED.lam t), ∃ l ∈ jointSpace 𝕂 T (ED.lam t), ∃ p, tauF 𝕂 T h l p ≠ 0 := by
  obtain ⟨h0, -, hν0⟩ := N.onto 0
  obtain ⟨h1, hh1, hν1⟩ := N.onto 1
  obtain ⟨h2, hh2, hν2⟩ := N.onto 2
  have e : T3 T 𝕂 h1 h2 h0 = N.ρ := by
    rw [N.sf hh1 hh2, hν0, hν1, hν2, (single_cross_dot _).2.1]; simp
  refine ⟨act σ h1, hσ.joint hh1, act σ h2, hσ.joint hh2, act σ h0, ?_⟩
  rw [tau_act, ← T3_eq_tauF, e]
  exact (map_ne_zero σ).2 N.ρ_ne

/-- **B4.4, `logEquations` word for word**, from the chart inputs (N), (C), (L), (Sub) at one
`s₀ ∈ Δ`: for every `s ∈ Δ` and **every** active form `AF` of `s` -/
theorem logEquations_of_chart (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (N : DistNormal ED s₀) (hC : DistConst ED Dx s₀)
    (hL : DistLog N Dx) (hSub : DistSub N Dx)
    (s : Fin ED.n) (hs : s ∈ Δ) (AF : ActiveForm ED Δ Dx s) :
    let S := Sval (Kbar m₁ m₂ m₃) MM.T AF.ρ AF.nv
    let α := alphaLog (Kbar m₁ m₂ m₃) MM.T AF.nv
    S ≠ 0 ∧
    (∀ i a, listOf a = i → α i a * S = Dx a S) ∧
    (∀ i v, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx v (α i a) * g a + (∑ a, α i a * v a) * (∑ a, α i a * g a) = 0) ∧
    (∀ i, ∀ g ∈ kerF (Kbar m₁ m₂ m₃) MM.T, ∑ a, α i a * g a = ED.lam s g) := by
  obtain ⟨AF₀, hAF₀, -⟩ := section4_of_chart MM S3 ED Δ hΔ Dx hDx hs₀ N hC hL hSub
  obtain ⟨_, _, _, _, _, _, _, horb, _, _⟩ := id hΔ
  obtain ⟨σ, hσ⟩ := conj_of_orbit horb hs₀ hs
  have hU : ConormalUnique' ED s :=
    conormalUnique_of_chart MM S3 ED Δ hΔ hs₀ N s hs
  obtain ⟨c, hc, hρ⟩ := forms_relate hU (N.nondeg hσ) (AF₀ ⟨s, hs⟩) AF
  have hS := sval_eq_of_relate (AF₀ ⟨s, hs⟩) AF c hc hρ
  have hα := alpha_eq_of_relate (AF₀ ⟨s, hs⟩) AF c hc (relate_ne _ _ c hc)
  obtain ⟨h4, -⟩ := hAF₀ ⟨s, hs⟩
  intro S α
  have eS : S = Sval 𝕂 MM.T (AF₀ ⟨s, hs⟩).ρ (AF₀ ⟨s, hs⟩).nv := hS
  have eα : α = alphaLog 𝕂 MM.T (AF₀ ⟨s, hs⟩).nv := hα
  rw [eS, eα]
  exact h4

end S45

end Circle
