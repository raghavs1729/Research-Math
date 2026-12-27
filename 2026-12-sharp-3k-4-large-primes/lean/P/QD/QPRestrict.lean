import P.Circle.S3Defs

/-!
# QD/QPRestrict — eigen-data restricted to the indices with `d ≥ 1`

`EigenData` does not constrain an index `s` with `d s = 0` (padding, audit A4). `restrictED ED` keeps the indices with
`d ≥ 1`; all fields survive (`sum_d` and `factor` only see `λ_s^{2 d_s}`), and every `d` of the restriction is `≥ 1`.
-/

open MvPolynomial Circle

noncomputable section

namespace Circle.QP

variable {m₁ m₂ m₃ : ℕ}

/-- the indices with `d ≥ 1`, numbered -/
def rEquiv {T : Trio m₁ m₂ m₃} (ED : EigenData T) :
    Fin (Fintype.card {s : Fin ED.n // 1 ≤ ED.d s}) ≃ {s : Fin ED.n // 1 ≤ ED.d s} :=
  (Fintype.equivFin _).symm

theorem prod_restrict {T : Trio m₁ m₂ m₃} (ED : EigenData T) {M : Type*} [CommMonoid M] (g : Fin ED.n → M)
    (hg : ∀ s, ED.d s = 0 → g s = 1) : ∏ i, g (rEquiv ED i).1 = ∏ s, g s := by
  classical
  refine (Equiv.prod_comp (rEquiv ED) (fun x : {s : Fin ED.n // 1 ≤ ED.d s} => g x.1)).trans ?_
  rw [← Finset.prod_subtype (Finset.univ.filter fun s => 1 ≤ ED.d s) (by simp) g]
  refine Finset.prod_filter_of_ne fun s _ h => ?_
  by_contra h'
  exact h (hg s (by omega))

theorem sum_restrict {T : Trio m₁ m₂ m₃} (ED : EigenData T) (g : Fin ED.n → ℕ)
    (hg : ∀ s, ED.d s = 0 → g s = 0) : ∑ i, g (rEquiv ED i).1 = ∑ s, g s := by
  classical
  refine (Equiv.sum_comp (rEquiv ED) (fun x : {s : Fin ED.n // 1 ≤ ED.d s} => g x.1)).trans ?_
  rw [← Finset.sum_subtype (Finset.univ.filter fun s => 1 ≤ ED.d s) (by simp) g]
  refine Finset.sum_filter_of_ne fun s _ h => ?_
  by_contra h'
  exact h (hg s (by omega))

/-- **the eigen-data restricted to `d ≥ 1`** -/
def restrictED {T : Trio m₁ m₂ m₃} (ED : EigenData T) : EigenData T where
  n := Fintype.card {s : Fin ED.n // 1 ≤ ED.d s}
  lam := fun i => ED.lam (rEquiv ED i).1
  d := fun i => ED.d (rEquiv ED i).1
  distinct := fun s s' h => ED.distinct _ _ fun h' => h ((rEquiv ED).injective (Subtype.ext h'))
  at_x := fun s => ED.at_x _
  sum_d := by
    rw [← ED.sum_d]
    exact sum_restrict ED (fun s => 2 * ED.d s) fun s hs => by simp [hs]
  factor := by
    intro J hJ h hh
    rw [ED.factor J hJ h hh]
    congr 1
    exact (prod_restrict ED (fun s => ED.lam s (toBar h) ^ (2 * ED.d s)) fun s hs => by simp [hs]).symm

theorem restrictED_d {T : Trio m₁ m₂ m₃} (ED : EigenData T) (i : Fin (restrictED ED).n) :
    1 ≤ (restrictED ED).d i := (rEquiv ED i).2

/-- a set of indices with `d = 1`, inside the restriction -/
def rSet {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) : Finset (Fin (restrictED ED).n) :=
  Finset.univ.filter fun i : Fin (Fintype.card {s : Fin ED.n // 1 ≤ ED.d s}) => (rEquiv ED i).1 ∈ Δ

theorem prod_rSet {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) (hΔ : ∀ s ∈ Δ, 1 ≤ ED.d s)
    {M : Type*} [CommMonoid M] (g : Fin ED.n → M) :
    ∏ i ∈ rSet ED Δ, g (rEquiv ED i).1 = ∏ s ∈ Δ, g s := by
  classical
  refine Finset.prod_bij (fun i _ => (rEquiv ED i).1) (fun i hi => (Finset.mem_filter.1 hi).2)
    (fun i _ j _ h => (rEquiv ED).injective (Subtype.ext h)) (fun s hs => ?_) (fun _ _ => rfl)
  refine ⟨(rEquiv ED).symm ⟨s, hΔ s hs⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · rw [Equiv.apply_symm_apply]; exact hs
  · rw [Equiv.apply_symm_apply]

end Circle.QP

