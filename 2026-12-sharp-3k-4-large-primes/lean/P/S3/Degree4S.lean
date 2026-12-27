import P.S3.DegreeSteps

/-!
# S3/Degree4S — step 4 over `𝒮` from the identification `ChartAtTn` (block B)

Source: w2-a6 l.948–953 ("Over `𝒮` the roots `λ(Y)`, `λ ∈ Λ`, have nonnegative valuation … so `c_j` is regular
there"). With the embedding `j_n : K_T → Ω` of `ChartAtTn`:
* `j_n(f) = c_j(j_n Y_sec) = e_j(λ_t(j_n Y_sec) : t ∈ Λ)` (the identity of `CoeffPoly` on `H` extends to the
  `Ω`-span of `H`, `polyId_extend`), and `j_n Y_sec = Σ β_i Y_i` with `β_i` integral and `Y_i` regular sections
  of `𝒰` (I1), so every root `λ_t(j_n Y_sec) = Σ β_i λ_t(Y_i)` is integral (`OrbIntegral`), hence so is `e_j`;
* (I2) turns `val (j_n f) ≤ 1` and the representation of step 3 into regularity at `T_n`.

Proved here (compiles, standard axioms): `step4SAt_of_chart`, `step4S_of_chart`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace S3.O15

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃

theorem map_esymm_hom {R S : Type*} [CommSemiring R] [CommSemiring S] (g : R →+* S) (m : Multiset R) (j : ℕ) :
    g (m.esymm j) = (m.map g).esymm j := by
  simp only [Multiset.esymm, map_multiset_sum, Multiset.map_map, Multiset.powersetCard_map]
  congr 1
  refine Multiset.map_congr rfl fun t _ => ?_
  simp [map_multiset_prod]

theorem esymm_mem {R : Type*} [CommRing R] (A : Subring R) (m : Multiset R) (hm : ∀ x ∈ m, x ∈ A) (j : ℕ) :
    m.esymm j ∈ A := by
  refine A.multiset_sum_mem _ fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  exact A.multiset_prod_mem _ fun y hy => hm y (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hy)

theorem val_le_one_iff {x : Ω m₁ m₂ m₃} : val x ≤ 1 ↔ x ∈ (V : ValuationSubring (Ω m₁ m₂ m₃)) :=
  (V : ValuationSubring (Ω m₁ m₂ m₃)).valuation_le_one_iff x

theorem lamΩ_sum {T : Trio m₁ m₂ m₃} (ED : EigenData T) (t : Fin ED.n) {r : ℕ} (β : Fin r → Ω m₁ m₂ m₃)
    (v : Fin r → Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃) :
    lamΩ ED t (∑ i, β i • v i) = ∑ i, β i * lamΩ ED t (v i) := by
  simp only [lamΩ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- the identity of `CoeffPoly` on the `Ω`-span of `H` -/
theorem coeffPoly_extend {T : Trio m₁ m₂ m₃} (ED : EigenData T) {s : Fin ED.n} {j : ℕ}
    {c : MvPolynomial (Idx m₁ m₂ m₃) K} (hc : CoeffPoly ED s j c) {w : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃}
    (hw : w ∈ Wsp T) :
    MvPolynomial.eval w (MvPolynomial.map (κz : K →ₐ[ℂ] Ω m₁ m₂ m₃).toRingHom c) =
      ((orbitFinset ED s).val.map fun t => lamΩ ED t w).esymm j := by
  set R : MvPolynomial (Idx m₁ m₂ m₃) (Ω m₁ m₂ m₃) :=
    MvPolynomial.map (κz : K →ₐ[ℂ] Ω m₁ m₂ m₃).toRingHom c -
      ((orbitFinset ED s).val.map fun t => lamPoly ED t).esymm j with hR
  have hev : ∀ w', MvPolynomial.eval w' R = MvPolynomial.eval w'
      (MvPolynomial.map (κz : K →ₐ[ℂ] Ω m₁ m₂ m₃).toRingHom c) -
      ((orbitFinset ED s).val.map fun t => lamΩ ED t w').esymm j := by
    intro w'
    rw [hR, map_sub, map_esymm_hom, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun t _ => ?_
    simp [eval_lamPoly]
  have h0 := polyId_extend (κz : K →ₐ[ℂ] Ω m₁ m₂ m₃).toRingHom (Hgen T) R (fun u hu => by
    rw [hev, sub_eq_zero, MvPolynomial.eval_map]
    have e1 : MvPolynomial.eval₂ (κz : K →ₐ[ℂ] Ω m₁ m₂ m₃).toRingHom (fun a => (κz : K →ₐ[ℂ] Ω m₁ m₂ m₃).toRingHom (u a)) c =
        κz (MvPolynomial.eval u c) := by
      show _ = (κz : K →ₐ[ℂ] Ω m₁ m₂ m₃).toRingHom (MvPolynomial.eval₂ (RingHom.id _) u c)
      rw [MvPolynomial.eval₂_comp_left]; rfl
    rw [e1, ← κ_alg', hc u hu, orbEsymm, map_esymm_hom, Multiset.map_map]
    congr 2
    funext t
    simp only [Function.comp_apply]
    rw [← lamΩ_bar]
    congr 1; funext a; simp [toBar, κ_alg']) w hw
  rw [hev, sub_eq_zero] at h0
  exact h0

/-- **step 4 over `𝒮` at one frame, from `ChartAtTn` and step 3** -/
theorem step4SAt_of_chart {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {dF L Q : ℕ} [NeZero Q] {k : ℕ} (hU : MM.T.posPlane S3.Rsp Q clO L dF k ≤ Hgen MM.T)
    (h3 : Step3At MM S3 ED dF L Q k) (hch : ∀ n ∈ sPts MM.T Q L, ChartAtTn MM S3 dF L Q k n) :
    Step4SAt MM S3 ED dF L Q k := by
  intro s hint j hj1 hjn c hc sec hsec n hn
  obtain ⟨jn, hjψ, hI1, hI2⟩ := hch n hn
  obtain ⟨E, P, hEP⟩ := h3 s j hj1 hjn c hc sec hsec
  refine hI2 _ E P hEP ?_
  obtain ⟨r, β, Ys, hβ, hYs, hw⟩ := hI1 sec hsec
  set w : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => jn (MM.T.fieldX Q clO sec a) with hwdef
  -- `j_n f = c(j_n Y_sec)` with coefficients mapped by `κz`
  have hjf : jn (fSec MM.T Q c sec) =
      MvPolynomial.eval w (MvPolynomial.map (κz : K →ₐ[ℂ] Ω m₁ m₂ m₃).toRingHom c) := by
    have hcomp : jn.comp (IK.psiQ Q) = (κz : K →ₐ[ℂ] Ω m₁ m₂ m₃).toRingHom := RingHom.ext hjψ
    rw [fSec, MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.eval₂_comp_left, hcomp]; rfl
  -- `w ∈ Wsp`
  have hYW : ∀ i, (fun a => φ (Ys i a)) ∈ Wsp MM.T := fun i => (span_facts ED _ hU (Ys i) (hYs i).1).1
  have hwW : w ∈ Wsp MM.T := by
    rw [hw]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hYW i)
  rw [hjf, coeffPoly_extend ED hc hwW, val_le_one_iff]
  refine esymm_mem _ _ (fun x hx => ?_) j
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  have ht' : t ∈ orbitSet ED s := by
    rw [← coe_orbitFinset]; exact Finset.mem_coe.2 (by simpa using ht)
  rw [hw, lamΩ_sum]
  refine Subring.sum_mem _ fun i _ => Subring.mul_mem _ (val_le_one_iff.1 (hβ i)) ?_
  exact val_le_one_iff.1 (hint t ht' (Ys i) (hYs i))

/-- **step 4 over `𝒮` from the identification `ChartIdent` and step 3** -/
theorem step4S_of_chart {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (h3 : Step3 MM S3 ED) (hch : ChartIdent MM S3) : Step4S MM S3 ED := by
  intro dF L q₀ hq hL η hη
  obtain ⟨Q₁, hQ₁⟩ := h3 dF L q₀ hq hL η hη
  obtain ⟨Q₂, hQ₂⟩ := hch dF L q₀ hq hL η hη
  obtain ⟨Q₃, hQ₃⟩ := atGaps_le_H MM S3.Rsp dF L q₀ hq hL η hη
  refine ⟨max Q₁ (max Q₂ Q₃), fun Q _ hQ hA hI k hk hg hne => ?_⟩
  exact step4SAt_of_chart (hQ₃ Q (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQ) hA hI k hk hg hne)
    (hQ₁ Q (le_trans (le_max_left _ _) hQ) hA hI k hk hg hne)
    (hQ₂ Q (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ) hA hI k hk hg hne)

end S3.O15
