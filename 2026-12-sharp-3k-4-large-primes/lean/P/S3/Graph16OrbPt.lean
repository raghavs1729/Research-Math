import P.S3.Graph16Orbit

/-!
# S3/Graph16OrbPt — orbit products at a point

Elements of `ℂ(z,x)` with denominator nonzero at `p` specialize to their values (`spec_Kzx`). A polynomial
`Φ` over `ℂ(z,x)` has a common denominator (`exists_denoms`); off its zero set its coefficients specialize, and for
`Φ` descending the orbit product (`orbitPoly_descends`) the value of `Φ` at any complex `y` is
`∏_{s ∈ R} (y₀ − Σ_j y_j Lam_s(β_j(p)))` for every branch value `Lam` (`orbit_pt`): independent of `Lam`.
-/

open Matrix MvPolynomial Circle

noncomputable section

namespace S3.G16

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "RZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {p : ZX m₁ m₂ m₃ → ℂ} {Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ}

theorem aeval_eigVals_rename (ED : EigenData T) (N : RZ) :
    aeval (eigVals ED) (rename Sum.inl N) = algebraMap K Kb (algebraMap RZ K N) := by
  rw [aeval_rename]
  induction N using MvPolynomial.induction_on with
  | C c => simp [IsScalarTower.algebraMap_apply ℂ RZ K, IsScalarTower.algebraMap_apply ℂ K Kb]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f o hf =>
    rw [map_mul, hf, aeval_X, map_mul, map_mul]; rfl

theorem spec_Kzx (N D : RZ) (hD : eval p D ≠ 0) :
    SpecAt (eigVals ED) (ptL ED p Lam) (algebraMap K Kb (algebraMap RZ K N / algebraMap RZ K D))
      (eval p N / eval p D) := by
  have hD0 : algebraMap RZ K D ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; rintro rfl; exact hD (map_zero _)
  refine ⟨rename Sum.inl N, rename Sum.inl D, ?_, ?_, ?_⟩
  · rw [eval_rename]; exact hD
  · rw [aeval_eigVals_rename, aeval_eigVals_rename, ← map_mul, div_mul_cancel₀ _ hD0]
  · rw [eval_rename, eval_rename]; exact (div_mul_cancel₀ _ hD).symm

/-- representations of the coefficients of a polynomial over `ℂ(z,x)` -/
theorem exists_denoms {ι : Type*} (Φ : MvPolynomial ι K) :
    ∃ (N D : (ι →₀ ℕ) → RZ), (∀ m, D m ≠ 0) ∧
      ∀ m, Φ.coeff m = algebraMap RZ K (N m) / algebraMap RZ K (D m) := by
  choose N D hD h using fun m => IsFractionRing.div_surjective (A := RZ) (Φ.coeff m)
  exact ⟨N, D, fun m => nonZeroDivisors.ne_zero (hD m), fun m => (h m).symm⟩

/-- the specialized polynomial -/
def specPoly {ι : Type*} (Φ : MvPolynomial ι K) (N D : (ι →₀ ℕ) → RZ) (p : ZX m₁ m₂ m₃ → ℂ) :
    MvPolynomial ι ℂ :=
  ∑ m ∈ Φ.support, monomial m (eval p (N m) / eval p (D m))

open Classical in
theorem coeff_specPoly {ι : Type*} (Φ : MvPolynomial ι K) (N D : (ι →₀ ℕ) → RZ) (m : ι →₀ ℕ) :
    (specPoly Φ N D p).coeff m = if m ∈ Φ.support then eval p (N m) / eval p (D m) else 0 := by
  simp only [specPoly, coeff_sum, coeff_monomial, Finset.sum_ite_eq]

set_option maxHeartbeats 1000000 in
/-- **the orbit product at a point** -/
theorem orbit_pt (hc : Compat (eigVals ED) (ptL ED p Lam)) (R : Finset (Fin ED.n)) {ι : Type*} [Fintype ι]
    (β : ι → Idx m₁ m₂ m₃ → K) (βp : ι → Idx m₁ m₂ m₃ → ℂ)
    (hβ : ∀ j a, SpecAt (eigVals ED) (ptL ED p Lam) (algebraMap K Kb (β j a)) (βp j a))
    (Φ : MvPolynomial (Option (ι)) K) (hΦ : Φ.map (algebraMap K Kb) = orbitPoly ED R β)
    (N D : (Option (ι) →₀ ℕ) → RZ) (hND : ∀ m, Φ.coeff m = algebraMap RZ K (N m) / algebraMap RZ K (D m))
    (hDp : ∀ m ∈ Φ.support, eval p (D m) ≠ 0) (y : Option (ι) → ℂ) :
    eval y (specPoly Φ N D p) = ∏ s ∈ R, (y none - ∑ j, y (some j) * ∑ a, βp j a * Lam s a) := by
  classical
  -- the value of `eval (alg ∘ y) (orbitPoly)`
  have h1 : SpecAt (eigVals ED) (ptL ED p Lam)
      (eval (fun i => algebraMap ℂ Kb (y i)) (orbitPoly ED R β))
      (∏ s ∈ R, (y none - ∑ j, y (some j) * ∑ a, βp j a * Lam s a)) := by
    simp only [orbitPoly, map_prod, map_sub, map_sum, map_mul, eval_X, eval_C]
    refine SpecAt.prod _ fun s _ => (SpecAt.const _).sub (SpecAt.sum _ fun j _ => (SpecAt.const _).mul ?_)
    exact spec_lamh (toBar (β j)) (fun a => hβ j a) s
  -- the same element through `Φ`
  have h2 : SpecAt (eigVals ED) (ptL ED p Lam)
      (eval (fun i => algebraMap ℂ Kb (y i)) (orbitPoly ED R β)) (eval y (specPoly Φ N D p)) := by
    rw [← hΦ, eval_map, eval₂_eq]
    have hsupp : ∀ m ∈ (specPoly Φ N D p).support, m ∈ Φ.support := by
      intro m hm
      by_contra hn
      rw [mem_support_iff, coeff_specPoly] at hm
      split_ifs at hm <;> simp_all
    have e : eval y (specPoly Φ N D p) = ∑ m ∈ Φ.support,
        (specPoly Φ N D p).coeff m * ∏ i ∈ m.support, y i ^ m i := by
      rw [eval_eq]
      exact Finset.sum_subset hsupp (fun m _ hn => by rw [notMem_support_iff.1 hn, zero_mul])
    rw [e]
    refine SpecAt.sum _ fun m hm => SpecAt.mul ?_ (SpecAt.prod _ fun i _ => (SpecAt.const _).pow _)
    rw [hND m, coeff_specPoly]
    split_ifs with h
    · exact spec_Kzx _ _ (hDp m hm)
    · exact absurd hm h
  exact (h2.unique hc h1)

end S3.G16
