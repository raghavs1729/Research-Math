import P.S45.QPBBridge
import P.S45.QOnePoleGlue
import P.QC.QIntChart
import P.QC.QBStep

/-!
# S45/QPBDet — `det G` is not a unit at a datum over a point of `𝒮`

For `n < Q/4`, `det G(T)` vanishes at `T = ζ^n` (`evL_det_ptS`: the indicator vector of a list is in the kernel of
`G(ζ^n)`, by the row sums of the list grid, `QC.LGrid.rows`); so at a valuation `w` of `Ω` trivial on `ℂ(p)` with
`w(T − ζ^n) < 1`, `w(det G) < 1` (**`val_det_lt_one`**, by the residue principle `QInt.resid`).
-/

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

/-- `det G(ζ^n) = 0` for `n < Q/4` -/
theorem evL_det_ptS (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    {n : ℕ} (hn : n < Q / 4) :
    QC.evL (QBun.ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n) (QBun.Gm QM Q).det = 0 := by
  classical
  set ξ := QBun.ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n
  have hξ : ξ ∈ QBun.setS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q :=
    Finset.mem_image_of_mem _ (Finset.mem_range.2 hn)
  have hL := QBun.lgrid QM Q 0 (hG 0)
  -- the list `0` is not empty
  have hne : ∃ a : Idx m₁ m₂ m₃, listOf a = 0 := by
    obtain ⟨m, e, B, E, -, -, -, -, -, -, hR⟩ := hG 0
    by_contra hc
    push Not at hc
    have : IsEmpty (ListIdx m₁ m₂ m₃ 0) := ⟨fun a => hc a.1 a.2⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hR
    omega
  obtain ⟨a₀, ha₀⟩ := hne
  rw [RingHom.map_det]
  refine Matrix.exists_mulVec_eq_zero_iff.1
    ⟨fun a => if listOf a = 0 then 1 else 0, fun h => ?_, ?_⟩
  · have := congrFun h a₀
    simp [ha₀] at this
  · funext a'
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, mul_ite, mul_one, mul_zero,
      Pi.zero_apply]
    rw [← Finset.sum_filter]
    by_cases h' : listOf a' = 0
    · have := hL.rows ξ hξ ⟨a', h'⟩
      rw [map_sum] at this
      rw [← this]
      exact (Finset.sum_subtype (Finset.univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = 0) (by simp)
        (fun a => QC.evL ξ (QBun.Gm QM Q a' a))).trans rfl
    · refine Finset.sum_eq_zero fun a ha => ?_
      have hne : listOf a' ≠ listOf a := by rw [(Finset.mem_filter.1 ha).2]; exact h'
      have h0 : QBun.Gm QM Q a' a = 0 := QBun.Gm_off QM Q hne
      rw [h0, map_zero]

/-- **`w(det G) < 1`** at a valuation trivial on `ℂ(p)` centred at `ζ^n`, `n < Q/4` -/
theorem val_det_lt_one (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    {Ω : Type} [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation Ω Γ) (hw : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    {n : ℕ} (hn : n < Q / 4) (hnT : w (ι (TF - cC (zeta Q ^ n))) < 1) :
    w (ι (QInt.GF QM Q).det) < 1 := by
  set v : Valuation (FTA m₁ m₂ m₃) Γ := w.comap ι
  have hv : ∀ k : Fp m₁ m₂ m₃, v (QInt.cF k) ≤ 1 := by
    intro k
    by_cases hk : k = 0
    · subst hk; show w (ι (cF 0)) ≤ 1; simp
    · exact (hw k hk).le
  have hT : v QInt.TF = 1 := val_TF_eq_one Q ι w hw n hnT
  have hξ : v (QInt.TF - QInt.cF ((QBun.ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n : (Fp m₁ m₂ m₃)ˣ) :
      Fp m₁ m₂ m₃)) < 1 := by
    have e : QInt.cF ((QBun.ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n : (Fp m₁ m₂ m₃)ˣ) : Fp m₁ m₂ m₃) =
        cC (zeta Q ^ n) := by
      simp [QBun.ptS, QInt.cF, cC, cF]
    rw [e]; exact hnT
  have h := QInt.Chart.resid v hv hT _ hξ (QBun.Gm QM Q).det
  rw [evL_det_ptS QM Q hG hn, QInt.cF, map_zero, map_zero, sub_zero] at h
  rw [QInt.Chart.GF_det]
  exact h

end Sep

end S45

end Circle
