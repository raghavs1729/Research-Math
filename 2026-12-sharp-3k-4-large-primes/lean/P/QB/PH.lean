import P.QA.Forms
import P.QA.Bounds
import P.QA.Claim1
import P.QA.UnitaryBound
import P.QB.Q38Laurent

/-!
# QB/PH — `p_H = |Idx| − 2r ≥ 2` at the quarter

`p_H − 1 = dim H_v` (`QA.MaxPt.finrank_H_add`, with `r = k + 1` from Q11, proved by the quarter rank), and the generic
point `v = genE` of `E` lies in the radical `H_v` of `ι_v S` on `E` (`S(v, ·, v) = 0` by alternation), and is
nonzero. So `p_H ≥ 2` (`pH_ge_two`), and `Q38Det2` loses this field: `Q38Det3`, `q38Det2_of3`.
-/

open Matrix Module

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

lemma genE_ne_zero (h : 2 ≤ m₁) : (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃) ≠ 0 := by
  intro h0
  have hvw : ∀ v w : Idx m₁ m₂ m₃, listOf v = listOf w →
      genE v - genE w = (genPt v : Kx m₁ m₂ m₃) - genPt w := by
    intro v w hl
    simp only [genE, hl]; ring
  have := hvw (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨1, by omega⟩) rfl
  revert this
  generalize hv : (Sum.inl ⟨0, by omega⟩ : Idx m₁ m₂ m₃) = v
  generalize hw : (Sum.inl ⟨1, by omega⟩ : Idx m₁ m₂ m₃) = w
  intro hvw
  rw [h0] at hvw
  simp only [Pi.zero_apply, sub_zero] at hvw
  have hne : (genPt v : Kx m₁ m₂ m₃) ≠ genPt w := by
    intro he
    have := IsFractionRing.injective (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃) he
    have := MvPolynomial.X_injective this
    rw [← hv, ← hw] at this
    simp at this
  exact hne (sub_eq_zero.1 hvw.symm)

lemma genE_mem_HL (T : Trio m₁ m₂ m₃) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃) ∈ QA.HL T genE := by
  refine ⟨genE_mem h₁ h₂ h₃, fun w _ => ?_⟩
  rw [← QA.tri_apply]
  exact QA.tri_self13 _ _ _

/-- **`p_H ≥ 2` at the quarter** -/
theorem pH_ge_two (QM : QuarterModel m₁ m₂ m₃) : 2 ≤ Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T := by
  obtain ⟨c₁, c₂, c₃⟩ := QM.counts
  have h11 := QA.quarter_claim1_proof QA.quarterUnitaryRankBound QM
  have M := QA.maxPt_genE QM.T (by omega) (by omega) (by omega) h11.1.le
  have h := M.finrank_H_add
  have hpos : 1 ≤ finrank (Kx m₁ m₂ m₃) (QA.HL QM.T (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃)) := by
    by_contra h0
    have h0' : finrank (Kx m₁ m₂ m₃) (QA.HL QM.T (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃)) = 0 := by omega
    rw [Submodule.finrank_eq_zero] at h0'
    have := genE_mem_HL QM.T (by omega) (by omega) (by omega)
    rw [h0', Submodule.mem_bot] at this
    exact genE_ne_zero (by omega) this
  omega

/-- **the section `Σ` of `det ℋ` at the quarter** (`lem:w3-detH`), `p = |Idx| − 2r` -/
def Q38Det3 : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → Q₀ ≤ Q →
      ∀ (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (tm : Fin (Q / 4) → ℂ), QuarterMarkedData QM S3 l Q x tm →
        ∃ (ord : ∀ I : Finset (Idx m₁ m₂ m₃), I.card = Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T →
            Fin (Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T) ≃ I)
          (Sig : Finset (Idx m₁ m₂ m₃) → ℂ → ℂ),
          (∀ I, I.card = Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T →
            LaurentOn (Sig I) (∑ i ∈ I, ⌈(Q : ℝ) * QM.T.startOf i⌉) (∑ i ∈ I, ⌊(Q : ℝ) * QM.T.endOf i⌋)) ∧
          (∃ I t, I.card = Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T ∧ t ≠ 0 ∧ Sig I t ≠ 0) ∧
          (∃ S : Finset ℂ, ∀ t, t ≠ 0 → t ∉ S →
            ∃ B : Matrix (Idx m₁ m₂ m₃) (Fin (Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T)) ℂ,
            (∀ k, omegaT QM.T Q x t *ᵥ (fun i => B i k) = 0) ∧
            ∀ I (hI : I.card = Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T),
              Sig I t = (Matrix.of fun a b => B (ord I hI a) b).det)

theorem q38Det2_of3 (h : Q38Det3) : Q38Det2 := by
  intro hQU m₁ m₂ m₃ QM S3 l hW
  obtain ⟨q₀, Q₀, hq₀, h'⟩ := h hQU QM S3 l hW
  exact ⟨q₀, Q₀, hq₀, fun Q hQ hQ0 x tm hmd => ⟨pH_ge_two QM, h' Q hQ hQ0 x tm hmd⟩⟩

end Circle.QB
