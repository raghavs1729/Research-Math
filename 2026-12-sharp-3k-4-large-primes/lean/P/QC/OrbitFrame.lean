import P.Circle.QActiveStatements

/-!
# QC/OrbitFrame — the shape of `IsQuarterActive` (Q26)

`isQuarterActive_of`: `IsQuarterActive` follows from four of its parts, with `𝒰 ≠ 0` and `active 𝒰 = Δ`
replaced by "every member of `Δ` is nonzero somewhere on `𝒰`" (the source's prop:w3-orbit(i), third clause).
`active_quarterU_subset`: inactive forms vanish on `𝒰` (definition of `𝒰`).
-/

open Finset

noncomputable section

namespace Circle.QC

variable {m₁ m₂ m₃ : ℕ}

theorem toBar_zero : toBar (0 : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) = 0 := by
  funext a; exact map_zero _

theorem toBar_add (h h' : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) : toBar (h + h') = toBar h + toBar h' := by
  funext a; simp [toBar]

theorem toBar_smul (c : Kzx m₁ m₂ m₃) (h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) :
    toBar (c • h) = algebraMap _ (Kbar m₁ m₂ m₃) c • toBar h := by
  funext a; simp [toBar]

/-- **inactive forms vanish on `𝒰`** -/
theorem lam_quarterU {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) {s : Fin ED.n}
    (hs : s ∉ Δ) {Y : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} (hY : Y ∈ quarterU ED Δ) : ED.lam s (toBar Y) = 0 := by
  induction hY using Submodule.span_induction with
  | mem h hh => exact hh.2 s hs
  | zero => rw [toBar_zero, map_zero]
  | add x y _ _ hx hy => rw [toBar_add, map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [toBar_smul, map_smul, hx, smul_zero]

theorem active_quarterU_subset {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) :
    ED.active (quarterU ED Δ) ⊆ ↑Δ := by
  intro s ⟨Y, hY, hne⟩
  by_contra hs
  exact hne (lam_quarterU ED Δ hs hY)

/-- **the shape of `IsQuarterActive`** -/
theorem isQuarterActive_of (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) (horb : ED.IsOrbit ↑Δ) (hd : ∀ s ∈ Δ, ED.d s = 1)
    (hnz : ∀ s ∈ Δ, ∃ Y ∈ quarterU ED Δ, ED.lam s (toBar Y) ≠ 0)
    (htr : ∀ Y, PolyKernelField QM.T Y →
      (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ quarterU ED Δ → ∀ l,
      algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃)
          (∑ a ∈ Finset.univ.filter (fun a => listOf a = l),
            MvPolynomial.pderiv (some a) (S3.f l) * Y a)) =
        algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) (S3.f l)) *
          ∑ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) :
    IsQuarterActive QM S3 ED Δ := by
  obtain ⟨s0, hs0⟩ := horb.1
  refine ⟨horb, hd, ?_, ?_, htr⟩
  · intro hbot
    obtain ⟨Y, hY, hne⟩ := hnz s0 hs0
    rw [hbot, Submodule.mem_bot] at hY
    apply hne
    rw [hY, toBar_zero, map_zero]
  · refine Set.Subset.antisymm (active_quarterU_subset ED Δ) fun s hs => ?_
    obtain ⟨Y, hY, hne⟩ := hnz s hs
    exact ⟨Y, hY, hne⟩

end Circle.QC
