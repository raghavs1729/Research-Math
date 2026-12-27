import P.S3.GraphPtPolarIdB

/-!
# S3/GraphPtPolarIdC — `PolarIdent`: the coefficients of the orbit polynomial of an orbit without `sℓ`

For an orbit `O = orbit(u)` that does not contain `sℓ`, all `s λ_{u'}(Y*) / d`, `u' ∈ O`, have valuation `< 1`.
With `Q = ∏_{u' ∈ O} (X − λ_{u'}(Y*))`, `N₁ = D · Q` and `n = |O|`: for `k < n`,
`s^{n−k} ι(Q_k) / ι(d)^{n−k}` is regular at `s = 0` with reduction `0` (`coeff_data`, as a polynomial identity
in `ℂ[s,v,t]`).
-/

open MvPolynomial Circle

noncomputable section

namespace S3.GPt.PolarId

open S3.PV S3.PI S3.G16 S3.O15

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

theorem memO {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s t : Fin ED.n) :
    t ∈ orbitFinset ED s ↔ t ∈ orbitSet ED s := by
  rw [← coe_orbitFinset]; exact Finset.mem_coe.symm

theorem coeff_data {T : Trio m₁ m₂ m₃} (ED : EigenData T) (sℓ u : Fin ED.n) (hu : u ∉ orbitFinset ED sℓ)
    (Ys : Idx m₁ m₂ m₃ → R) (d : R) (hd0 : d ≠ 0)
    (hval : ∀ u', u' ≠ sℓ → ∃ μ : Kb,
      ED.lam u' (toBar fun a => algebraMap _ K (Ys a)) = algebraMap K Kb (algebraMap _ _ d) * μ ∧
        val (sΩ * κ μ) < 1)
    (Q : Polynomial K)
    (hQ : Q.map (algebraMap K Kb) = ∏ u' ∈ orbitFinset ED u,
      (Polynomial.X - Polynomial.C (ED.lam u' (toBar fun a => algebraMap _ K (Ys a))))) :
    0 < (orbitFinset ED u).card ∧
      (∀ (D : R) (N₁ : Polynomial R), D ≠ 0 → N₁.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D) * Q →
        N₁.natDegree ≤ (orbitFinset ED u).card ∧ N₁.coeff (orbitFinset ED u).card = D) ∧
      ∀ k < (orbitFinset ED u).card, ∃ Nk Dk : Rst m₁ m₂ m₃, red0 Dk ≠ 0 ∧ red0 Nk = 0 ∧
        ∀ (D : R) (N₁ : Polynomial R), D ≠ 0 →
          N₁.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D) * Q →
          X none ^ ((orbitFinset ED u).card - k) * polarSubE (N₁.coeff k) * Dk =
            Nk * polarSubE D * polarSubE d ^ ((orbitFinset ED u).card - k) := by
  classical
  set O := orbitFinset ED u with hO
  set n := O.card with hn
  set A := algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) with hA
  have hAinj : Function.Injective A := IsFractionRing.injective _ _
  have hRinj : Function.Injective (algebraMap R K) := IsFractionRing.injective _ _
  have huO : u ∈ O := (memO ED u u).2 (mem_orbitSet_self ED u)
  have hne : ∀ u' ∈ O, u' ≠ sℓ := by
    rintro u' hu' rfl
    exact hu ((memO ED u' u).2 (orbit_symm ((memO ED u u').1 hu')))
  have hex : ∀ u', ∃ μ : Kb, u' ∈ O →
      (ED.lam u' (toBar fun a => algebraMap _ K (Ys a)) = algebraMap K Kb (algebraMap _ _ d) * μ ∧
        val (sΩ * κ μ) < 1) := by
    intro u'
    by_cases h : u' ∈ O
    · obtain ⟨μ, hμ⟩ := hval u' (hne u' h)
      exact ⟨μ, fun _ => hμ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose μ hμ using hex
  set δ : Ω m₁ m₂ m₃ := φ (A (polarSubE d)) with hδ
  have hδ0 : δ ≠ 0 := by
    rw [hδ, Ne, map_eq_zero, IsFractionRing.to_map_eq_zero_iff]
    exact fun h => hd0 (polarSubE_injective (by rw [h, map_zero]))
  have hs0 : (sΩ : Ω m₁ m₂ m₃) ≠ 0 := sΩ_ne
  have hκd : κ (algebraMap K Kb (algebraMap _ _ d)) = δ := by rw [κ_alg, ι_alg]
  -- the degree and the leading coefficient
  have hQdeg : (Q.map (algebraMap K Kb)).natDegree = n ∧ (Q.map (algebraMap K Kb)).Monic := by
    rw [hQ]; exact natDegree_prod_X_sub_C' _ O
  have hQn : Q.natDegree = n := by rw [← hQdeg.1, Polynomial.natDegree_map]
  have hQc : Q.coeff n = 1 := by
    apply (algebraMap K Kb).injective
    rw [← Polynomial.coeff_map, map_one, ← hQdeg.1]
    exact hQdeg.2
  have hcoef : ∀ (D : R) (N₁ : Polynomial R),
      N₁.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D) * Q →
      ∀ k, algebraMap R K (N₁.coeff k) = algebraMap R K D * Q.coeff k := fun D N₁ hN k => by
    rw [← Polynomial.coeff_map, hN, Polynomial.coeff_C_mul]
  refine ⟨Finset.card_pos.2 ⟨u, huO⟩, fun D N₁ hD hN => ⟨?_, ?_⟩, fun k hk => ?_⟩
  · have hDK : algebraMap R K D ≠ 0 := by rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hD
    rw [← Polynomial.natDegree_map_eq_of_injective hRinj N₁, hN, Polynomial.natDegree_C_mul hDK, hQn]
  · apply hRinj; rw [hcoef D N₁ hN, hQc, mul_one]
  -- the image of `Q` in `Ω`
  set a : Fin ED.n → Ω m₁ m₂ m₃ := fun u' => sΩ * κ (μ u') with ha
  set c : Ω m₁ m₂ m₃ := δ / sΩ with hc
  have hc0 : c ≠ 0 := div_ne_zero hδ0 hs0
  have hmapΩ : Q.map (φ.comp ι) = ∏ u' ∈ O, (Polynomial.X - Polynomial.C (c * a u')) := by
    have e1 : (φ.comp ι : K →+* Ω m₁ m₂ m₃) = κ.comp (algebraMap K Kb) := by
      ext y; simp only [RingHom.comp_apply]; rw [κ_alg]
    rw [e1, ← Polynomial.map_map, hQ, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun u' hu' => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, (hμ u' hu').1, map_mul, hκd, hc, ha]
    congr 2
    field_simp
  have hsc := coeff_scale c a O k
  rw [← hmapΩ, Polynomial.coeff_map] at hsc
  set f : Ω m₁ m₂ m₃ := (∏ u' ∈ O, (Polynomial.X - Polynomial.C (a u'))).coeff k with hf
  have hfv : val f < 1 := (val_coeff_lt val a O (fun u' hu' => (hμ u' hu').2) k).2 hk
  have hQk : φ (ι (Q.coeff k)) = c ^ (n - k) * f := by
    have h1 : c ^ n = c ^ (n - k) * c ^ k := by rw [← pow_add]; congr 1; omega
    have hck : c ^ k ≠ 0 := pow_ne_zero _ hc0
    simp only [RingHom.comp_apply] at hsc
    rw [h1] at hsc
    exact mul_right_cancel₀ hck (by rw [hsc]; ring)
  set F : Kst m₁ m₂ m₃ := svE ^ (n - k) * ι (Q.coeff k) / ι (algebraMap _ _ d) ^ (n - k) with hF
  have hιd : ι (algebraMap R K d) = A (polarSubE d) := ι_alg d
  have hφF : φ F = f := by
    have hsv : φ (svE : Kst m₁ m₂ m₃) = sΩ := rfl
    rw [hF, map_div₀, map_mul, map_pow, map_pow, hsv, hQk, hιd, ← hδ, hc, div_pow]
    field_simp
  have hreg : RegRed F 0 := by
    apply regRed_of_cong
    · rw [hφF]; exact hfv.le
    · rw [map_zero, sub_zero, hφF]; exact hfv
  obtain ⟨Nk, Dk, hDk, h1, h2⟩ := hreg
  refine ⟨Nk, Dk, hDk, ?_, fun D N₁ hD hN => ?_⟩
  · rw [zero_mul] at h2
    exact IsFractionRing.to_map_eq_zero_iff.1 h2.symm
  · apply hAinj
    have hAd0 : A (polarSubE d) ≠ 0 := by
      rw [Ne, IsFractionRing.to_map_eq_zero_iff]
      exact fun h => hd0 (polarSubE_injective (by rw [h, map_zero]))
    have e1 : A (polarSubE (N₁.coeff k)) = A (polarSubE D) * ι (Q.coeff k) := by
      rw [← ι_alg, hcoef D N₁ hN, map_mul, ι_alg]
    simp only [map_mul, map_pow]
    rw [← h1, hF, e1, hιd]
    have : A (X none) = (svE : Kst m₁ m₂ m₃) := rfl
    rw [this]
    field_simp
    rfl

end S3.GPt.PolarId
