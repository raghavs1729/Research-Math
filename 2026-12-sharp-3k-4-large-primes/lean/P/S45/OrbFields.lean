import P.S45.Iso3Stmt
import P.S3.GraphPtSpec

/-!
# S45/OrbFields — `prop:w2-orbit` at points (`Iso3.OrbitFieldsInput`) and `d = 1` on the orbit (`Iso3.OrbitDOne`)

Source: `w2-a6.tex` l.912–917 and the proof l.933–956 (paper).

**Admission.** `Iso3.OrbitFieldsPt ED sℓ` is not provable from its frame alone (`MM`, `D3`, `ED` with all `d ≥ 1`,
`GraphPolar sℓ`): it needs one nonzero gap plane `𝒰` with `active 𝒰 = orbit(sℓ)`, which exists only through the
named inputs of `S3.O15.orbit15` (`Orb.SectionsInput`, `PolarInput`, `DegreeInput`). No statement finding.

**Proved here (compiles, standard axioms).**
* `S3.O15.exists_orbit_plane`: from the inputs of `orbit15`, a plane `𝒰 ≤ H` with `d sℓ = 1`,
  `active 𝒰 = orbit(sℓ)` and a minor `J` (one gap twist; the argument of `orbitHypD_of`).
* `orbitFieldsPt_of_plane`: `𝒰 ≤ H` with `active 𝒰 = orbit(sℓ)` gives `OrbitFieldsPt ED sℓ`, with ONE polynomial
  kernel field `Y ∈ 𝒰` (a field on which `λ_{sℓ}` does not vanish, denominators cleared): the forms outside the
  orbit vanish on `Y` over `K̄`, hence their values vanish at every point; the product over the orbit of the
  `λ_u(Y)` is a nonzero element of `K` (`S3.GPt.orbitPoly_exists`), and `cZ` is its numerator
  (`S3.GPt.branchVal_orbit_eval`).
* `orbitFieldsInput_of`, `orbitDOne_of`: the quantified forms from the inputs of `orbit15`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace S3.O15

variable {m₁ m₂ m₃ : ℕ}

/-- **one gap plane with the orbit as its active set**, from the inputs of `orbit15` -/
theorem exists_orbit_plane (hS : Orb.SectionsInput) {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T}
    {ED : EigenData MM.T} (hd : ∀ s, 1 ≤ ED.d s) (hP : PolarGap MM S3.Rsp) (hPA : PolarAllGap MM S3.Rsp)
    {sℓ : Fin ED.n} (hG : GraphPolar MM.T S3.Rsp ED sℓ) (hD : OrbitDegree MM S3 ED) :
    ∃ 𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃), 𝒰 ≤ Hgen MM.T ∧ ED.d sℓ = 1 ∧
      ED.active 𝒰 = orbitSet ED sℓ ∧ ∃ J : Finset (Idx m₁ m₂ m₃), J.card = (omegaGen MM.T).rank ∧
        (Matrix.of fun a b : J => omegaGen MM.T a.1 b.1).det ≠ 0 := by
  have hin := atGaps_inputs hP hPA hD
  obtain ⟨L, dF, q₀, Q₀, ε, hε, hq₀, hL, hm⟩ := Orb.manySectionsInput_of hS MM S3
  obtain ⟨D, hD0, hDQ⟩ := exists_denom MM
  have hqD : ∀ Q, q₀ * D ∣ Q → IK.QInt MM.T Q := fun Q h => hDQ Q (dvd_trans (dvd_mul_left _ _) h)
  obtain ⟨η, hη, Q₂, hQ₂⟩ := exists_gap MM S3 dF L (q₀ * D) Q₀ ε hε (Orb.manySections_mono D hm)
    (Orb.descentHyp' MM S3 dF L (q₀ * D) hL hqD)
  obtain ⟨Q₁, hQ₁⟩ := hin dF L (q₀ * D) (Nat.mul_pos hq₀ hD0) hL η hη
  set Q := q₀ * D * (Q₁ + Q₂ + 1) with hQdef
  have hQpos : 0 < Q := Nat.mul_pos (Nat.mul_pos hq₀ hD0) (by omega)
  have : NeZero Q := ⟨hQpos.ne'⟩
  have hQge : Q₁ + Q₂ + 1 ≤ Q := Nat.le_mul_of_pos_left _ (Nat.mul_pos hq₀ hD0)
  have hA : Admissible (q₀ * D) Q := ⟨hQpos, dvd_mul_right _ _⟩
  obtain ⟨k, hk, hgap, hne⟩ := hQ₂ Q (by omega) hA
  obtain ⟨hU, hpol, hall, hdeg⟩ := hQ₁ Q (by omega) hA (hqD Q (dvd_mul_right _ _)) k hk hgap hne
  obtain ⟨h1, h2, hJ⟩ := active_eq_orbit ED hd hG hU hpol hall hdeg
  exact ⟨_, hU, h1, h2, hJ⟩

end S3.O15

namespace Circle.S45.Iso3

open S3.O15 S3.G16 S3.GPt

variable {m₁ m₂ m₃ : ℕ}

local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- the value at a point of a form on a polynomial field, from the relation over `K̄` -/
theorem fieldAt_eq_zero {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n)
    (Y : Idx m₁ m₂ m₃ → R) (h0 : ED.lam s (toBar fun a => algebraMap R K (Y a)) = 0)
    (p : ZX m₁ m₂ m₃ → ℂ) (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) (hLam : BranchVal ED p Lam) :
    fieldAt (Lam s) p Y = 0 := by
  have h := hLam (∑ a, MvPolynomial.X (Sum.inr (s, a)) * MvPolynomial.rename Sum.inl (Y a)) (by
    rw [map_sum]
    simp only [map_mul, MvPolynomial.aeval_X, aeval_eigVals_inl]
    rw [← h0, lam_toBar_eq_sum]
    rfl)
  rw [map_sum] at h
  simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename] at h
  exact h

/-- **`prop:w2-orbit` at points from one plane with `active 𝒰 = orbit(sℓ)`** -/
theorem orbitFieldsPt_of_plane {T : Trio m₁ m₂ m₃} (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) (sℓ : Fin ED.n)
    (𝒰 : Submodule K (Idx m₁ m₂ m₃ → K)) (hU : 𝒰 ≤ Hgen T) (hact : ED.active 𝒰 = orbitSet ED sℓ)
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0) : OrbitFieldsPt ED sℓ := by
  classical
  have hs : sℓ ∈ ED.active 𝒰 := by rw [hact]; exact mem_orbitSet_self ED sℓ
  obtain ⟨Y, hY, hne⟩ := hs
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) Y
  choose Y' hY' using hb
  have hbK : algebraMap R K (b : R) ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero b.2 ((IsFractionRing.injective R K) (by rw [h, map_zero]))
  have hvec : (fun a => algebraMap R K (Y' a)) = algebraMap R K (b : R) • Y := by
    funext a
    rw [hY' a, Pi.smul_apply, Algebra.smul_def, smul_eq_mul]
  have hmem : (fun a => algebraMap R K (Y' a)) ∈ 𝒰 := by rw [hvec]; exact 𝒰.smul_mem _ hY
  have hlam : ∀ s, ED.lam s (toBar fun a => algebraMap R K (Y' a)) =
      algebraMap K Kb (algebraMap R K (b : R)) * ED.lam s (toBar Y) := fun s => by
    have e : (toBar fun a => algebraMap R K (Y' a) : Idx m₁ m₂ m₃ → Kb) =
        algebraMap K Kb (algebraMap R K (b : R)) • toBar Y := by
      funext a
      rw [hvec]
      simp only [toBar, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [e, map_smul, smul_eq_mul]
  have hbKb : algebraMap K Kb (algebraMap R K (b : R)) ≠ 0 := fun h =>
    hbK ((algebraMap K Kb).injective (by rw [h, map_zero]))
  -- the orbit polynomial and its numerator
  obtain ⟨Q, hQ⟩ := orbitPoly_exists ED hd J hJ hdet sℓ (hU hmem)
  obtain ⟨c, hcm, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) Q
  set N := IsLocalization.integerNormalization (nonZeroDivisors R) Q with hNdef
  have hN : N.map (algebraMap R K) = Polynomial.C (algebraMap R K c) * Q := by
    rw [hc]
    ext n
    simp [Algebra.smul_def]
  have hcK : algebraMap R K c ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero hcm ((IsFractionRing.injective R K) (by rw [h, map_zero]))
  have horb : ∀ u ∈ orbitFinset ED sℓ, ED.lam u (toBar fun a => algebraMap R K (Y' a)) ≠ 0 := by
    intro u hu
    rw [← Finset.mem_coe, coe_orbitFinset] at hu
    obtain ⟨σ, hσ⟩ := hu
    rw [hσ _ (hU hmem), hlam]
    exact fun h => mul_ne_zero hbKb hne ((map_eq_zero_iff σ σ.injective).1 h)
  have hQ0 : Q.coeff 0 ≠ 0 := by
    intro h
    have h1 : (Q.map (algebraMap K Kb)).coeff 0 = 0 := by rw [Polynomial.coeff_map, h, map_zero]
    rw [hQ, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod] at h1
    obtain ⟨u, hu, hu0⟩ := Finset.prod_eq_zero_iff.1 h1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_eq_zero] at hu0
    exact horb u hu hu0
  have hN0 : N.coeff 0 ≠ 0 := by
    intro h
    have h1 : (N.map (algebraMap R K)).coeff 0 = 0 := by rw [Polynomial.coeff_map, h, map_zero]
    rw [hN, Polynomial.coeff_C_mul] at h1
    exact (mul_ne_zero hcK hQ0) h1
  refine ⟨N.coeff 0, hN0, 1, fun _ => Y', fun _ => hU hmem, fun p hp Lam hLam => ⟨fun s hs j => ?_, fun s hs => ?_⟩⟩
  · refine fieldAt_eq_zero ED s Y' ?_ p Lam hLam
    by_contra h
    exact hs (hact ▸ ⟨_, hmem, h⟩)
  · have e := branchVal_orbit_eval ED (orbitFinset ED sℓ) Y' Q hQ c N hN p Lam hLam 0
    have hr : (N.map (MvPolynomial.eval p)).eval 0 = MvPolynomial.eval p (N.coeff 0) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    rw [hr] at e
    have hprod : ∏ u ∈ orbitFinset ED sℓ, (0 - ∑ a, Lam u a * MvPolynomial.eval p (Y' a)) ≠ 0 :=
      fun h0 => hp (by rw [← e, h0, mul_zero])
    have hmem' : s ∈ orbitFinset ED sℓ := by rw [← Finset.mem_coe, coe_orbitFinset]; exact hs
    have h2 := Finset.prod_ne_zero_iff.1 hprod s hmem'
    refine ⟨0, fun h0 => h2 ?_⟩
    have h3 : ∑ a, Lam s a * MvPolynomial.eval p (Y' a) = 0 := h0
    rw [h3, sub_zero]

/-- **`Iso3.OrbitFieldsInput` from the inputs of `orbit15`** -/
theorem orbitFieldsInput_of (hS : Orb.SectionsInput) (hP : PolarInput) (hD : DegreeInput) :
    OrbitFieldsInput := by
  intro m₁ m₂ m₃ MM D3 ED hd sℓ hG
  obtain ⟨𝒰, hU, -, hact, J, hJ, hdet⟩ :=
    exists_orbit_plane hS hd (hP MM D3).1 (hP MM D3).2 hG (hD MM D3 ED hd)
  exact orbitFieldsPt_of_plane ED hd sℓ 𝒰 hU hact J hJ hdet

/-- **`d = 1` on the orbit of the graph eigenform, from the inputs of `orbit15`** -/
theorem orbitDOne_of (hS : Orb.SectionsInput) (hP : PolarInput) (hD : DegreeInput) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (D3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T D3.Rsp ED sℓ → OrbitDOne ED sℓ := by
  intro m₁ m₂ m₃ MM D3 ED hd sℓ hG
  obtain ⟨𝒰, hU, h1, -, J, hJ, hdet⟩ :=
    exists_orbit_plane hS hd (hP MM D3).1 (hP MM D3).2 hG (hD MM D3 ED hd)
  intro s hs
  rw [d_orbitSet ED hd J hJ hdet hs, h1]

end Circle.S45.Iso3
