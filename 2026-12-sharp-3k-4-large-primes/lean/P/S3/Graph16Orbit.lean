import P.S3.Graph16PtFac

/-!
# S3/Graph16Orbit — orbit products over `ℂ(z,x)`

For a set `R` of eigenform indices stable under the Galois group of `K̄/ℂ(z,x)` (e.g. the complement of an orbit,
`orbitCompl_stable`) and vectors `β_j ∈ H`, the polynomial
`orbitPoly = ∏_{s ∈ R} (X₀ − Σ_j X_j λ_s(β_j))` in `K̄[X₀, X_j]` has coefficients in `ℂ(z,x)`
(`orbitPoly_descends`): every coefficient is fixed by every automorphism (`InfiniteGalois.mem_range_algebraMap_iff_fixed`).
-/

open Matrix MvPolynomial Circle

noncomputable section

namespace S3.G16

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

instance isGalois_Kbar : IsGalois K Kb := isGalois_iff.2 ⟨inferInstance, inferInstance⟩

variable {T : Trio m₁ m₂ m₃}

/-- `∏_{s ∈ R} (X₀ − Σ_j X_j λ_s(β_j))` -/
def orbitPoly (ED : EigenData T) (R : Finset (Fin ED.n)) {ι : Type*} [Fintype ι] (β : ι → Idx m₁ m₂ m₃ → K) :
    MvPolynomial (Option (ι)) Kb :=
  ∏ s ∈ R, (X none - ∑ j, X (some j) * C (ED.lam s (toBar (β j))))

/-- stability of `R` under `σ`, on the vectors `β` -/
def Stable (ED : EigenData T) (R : Finset (Fin ED.n)) {ι : Type*} [Fintype ι] (β : ι → Idx m₁ m₂ m₃ → K) : Prop :=
  ∀ σ : Kb ≃ₐ[K] Kb, ∃ π : Fin ED.n → Fin ED.n, Set.BijOn π R R ∧
    ∀ s ∈ R, ∀ j, ED.lam (π s) (toBar (β j)) = σ (ED.lam s (toBar (β j)))

theorem orbitPoly_map (ED : EigenData T) (R : Finset (Fin ED.n)) {ι : Type*} [Fintype ι] (β : ι → Idx m₁ m₂ m₃ → K)
    (hR : Stable ED R β) (σ : Kb ≃ₐ[K] Kb) :
    (orbitPoly ED R β).map (σ : Kb →+* Kb) = orbitPoly ED R β := by
  obtain ⟨π, hπ, hπl⟩ := hR σ
  simp only [orbitPoly, map_prod, map_sub, map_sum, map_mul, map_X, map_C]
  refine Finset.prod_nbij π (fun s hs => hπ.mapsTo hs) (fun s hs s' hs' h => hπ.injOn hs hs' h)
    (fun s hs => ?_) (fun s hs => ?_)
  · obtain ⟨s', hs', rfl⟩ := hπ.surjOn hs
    exact ⟨s', hs', rfl⟩
  · simp [hπl s hs]

/-- **orbit products descend to `ℂ(z,x)`** -/
theorem orbitPoly_descends (ED : EigenData T) (R : Finset (Fin ED.n)) {ι : Type*} [Fintype ι] (β : ι → Idx m₁ m₂ m₃ → K)
    (hR : Stable ED R β) :
    ∃ Φ : MvPolynomial (Option (ι)) K, Φ.map (algebraMap K Kb) = orbitPoly ED R β := by
  classical
  have hfix : ∀ m, ∃ c : K, algebraMap K Kb c = (orbitPoly ED R β).coeff m := by
    intro m
    have : (orbitPoly ED R β).coeff m ∈ Set.range (algebraMap K Kb) := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro σ
      have h := congrArg (fun P : MvPolynomial (Option (ι)) Kb => P.coeff m) (orbitPoly_map ED R β hR σ)
      simpa [MvPolynomial.coeff_map] using h
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hc⟩
  choose c hc using hfix
  refine ⟨∑ m ∈ (orbitPoly ED R β).support, monomial m (c m), ?_⟩
  rw [map_sum]
  conv_rhs => rw [(orbitPoly ED R β).as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial, hc]

/-- the indices outside the orbit of `s₀` -/
def orbitCompl (ED : EigenData T) (s₀ : Fin ED.n) : Finset (Fin ED.n) :=
  by classical exact Finset.univ.filter (· ∉ O15.orbitSet ED s₀)

theorem mem_orbitCompl {ED : EigenData T} {s₀ s : Fin ED.n} : s ∈ orbitCompl ED s₀ ↔ s ∉ O15.orbitSet ED s₀ := by
  simp [orbitCompl]

/-- **the complement of an orbit is stable** -/
theorem orbitCompl_stable (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (s₀ : Fin ED.n) {ι : Type*} [Fintype ι] (β : ι → Idx m₁ m₂ m₃ → K) (hβ : ∀ j, β j ∈ Hgen T) :
    Stable ED (orbitCompl ED s₀) β := by
  intro σ
  choose π hπd hπ using fun s => O15.perm_global ED hd J hJ hdet σ s
  have hinj : Function.Injective π := by
    intro s s' h
    apply O15.eq_of_lam_eq ED
    intro x hx
    have h1 := hπ s x hx
    have h2 := hπ s' x hx
    rw [h] at h1
    exact σ.injective (h1.symm.trans h2)
  have hin : ∀ s, π s ∈ O15.orbitSet ED s := fun s => ⟨σ, fun x hx => hπ s x hx⟩
  have hback : ∀ s, s ∈ O15.orbitSet ED (π s) := fun s => O15.orbit_symm (hin s)
  have hbij : Function.Bijective π := Finite.injective_iff_bijective.1 hinj
  refine ⟨π, ⟨fun s hs => ?_, fun s _ s' _ h => hinj h, fun t ht => ?_⟩, fun s _ j => hπ s _ (hβ j)⟩
  · rw [Finset.mem_coe, mem_orbitCompl] at hs ⊢
    exact fun h => hs (O15.orbit_trans h (hback s))
  · obtain ⟨s, rfl⟩ := hbij.2 t
    refine ⟨s, ?_, rfl⟩
    rw [Finset.mem_coe, mem_orbitCompl] at ht ⊢
    exact fun h => ht (O15.orbit_trans h (hin s))

end S3.G16
