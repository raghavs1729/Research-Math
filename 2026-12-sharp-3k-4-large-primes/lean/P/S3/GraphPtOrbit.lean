import P.S3.GraphPtRoot

/-!
# S3/GraphPtOrbit — the orbit polynomial is defined over `𝕂`

`orbitPoly_exists`: for `h ∈ H` (`Hgen`) the product `∏_{u ∈ orbit(sℓ)} (X − λ_u(h))` is the image of a
polynomial over `𝕂 = ℂ(z, x)`: the Galois group permutes the orbit (`S3.O15.perm_global`) and the fixed field of
`Gal(K̄ / 𝕂)` is `𝕂` (characteristic zero). This is the algebraic step of B3.16 at points (`S3.GPt.OrbitRoot`): the
product over the orbit, at a point, is the value of one rational function of `(z, x)` and the root.
-/

open Circle Polynomial

noncomputable section

namespace S3.GPt

open S3.O15

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- **the orbit polynomial has coefficients in `𝕂`** -/
theorem orbitPoly_exists {T : Trio m₁ m₂ m₃} (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0) (sℓ : Fin ED.n)
    {h : Idx m₁ m₂ m₃ → K} (hh : h ∈ Hgen T) :
    ∃ Q : Polynomial K, Q.map (algebraMap K Kb) =
      ∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam u (toBar h))) := by
  classical
  have hfix : ∀ σ : Kb ≃ₐ[K] Kb,
      (∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam u (toBar h)))).map (σ : Kb →+* Kb) =
        ∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam u (toBar h))) := by
    intro σ
    choose f _ hf using fun s => perm_global ED hd J hJ hdet σ s
    have hmem : ∀ u ∈ orbitFinset ED sℓ, f u ∈ orbitFinset ED sℓ := by
      intro u hu
      have hu' : u ∈ orbitSet ED sℓ := by rw [← coe_orbitFinset]; exact hu
      have : f u ∈ (↑(orbitFinset ED sℓ) : Set (Fin ED.n)) := by
        rw [coe_orbitFinset]; exact orbit_trans hu' ⟨σ, hf u⟩
      exact this
    have hinj : ∀ u ∈ orbitFinset ED sℓ, ∀ u' ∈ orbitFinset ED sℓ, f u = f u' → u = u' :=
      fun u _ u' _ e => eq_of_lam_eq ED fun g hg => σ.injective (by rw [← hf u g hg, ← hf u' g hg, e])
    have himg : (orbitFinset ED sℓ).image f = orbitFinset ED sℓ :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hmem)
        (by rw [Finset.card_image_of_injOn hinj])
    rw [Polynomial.map_prod]
    calc ∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam u (toBar h))).map (σ : Kb →+* Kb)
        = ∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam (f u) (toBar h))) :=
          Finset.prod_congr rfl fun u _ => by
            rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hf u h hh]; rfl
      _ = ∏ u ∈ (orbitFinset ED sℓ).image f, (X - C (ED.lam u (toBar h))) :=
          (Finset.prod_image (f := fun u => (X - C (ED.lam u (toBar h)) : Polynomial Kb)) hinj).symm
      _ = _ := by rw [himg]
  set R := ∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam u (toBar h))) with hR
  have hcoef : ∀ n, ∃ c : K, algebraMap K Kb c = R.coeff n := by
    intro n
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (R.coeff n)).2 fun σ => ?_
    have := congrArg (fun P : Polynomial Kb => P.coeff n) (hfix σ)
    simpa [Polynomial.coeff_map] using this
  choose c hc using hcoef
  refine ⟨∑ n ∈ Finset.range (R.natDegree + 1), Polynomial.monomial n (c n), ?_⟩
  rw [Polynomial.map_sum]
  conv_rhs => rw [R.as_sum_range]
  exact Finset.sum_congr rfl fun n _ => by rw [Polynomial.map_monomial, hc]

end S3.GPt
