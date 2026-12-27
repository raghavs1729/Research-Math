import P.QC.QIntDegDefs2
import P.QC.QIntEigen
import P.QC.QIntCases

/-!
# QC/QIntDeg — `lem:w3-degU` (`QBun.QuarterDegU0`) from its pieces

`quarterDegU0_of'`: from `DegCore`, `InactiveComplement`, `lem:w3-integral` (`QuarterIntegral`), `deg ℋ_Q ≥ 0`
(`QC.quarter_degrees_kernel`: `SatBasisHyp`, `PfPluckerHyp`, Q11) and the existence of `S3Data` (needed only to apply
`QuarterIntegral`, whose statement carries an `S3Data` argument).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace Circle.QInt

open QC2

/-- inactive forms vanish on `𝒰` -/
theorem lam_quarterU {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n))
    {u : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} (hu : u ∈ quarterU ED Δ) (s : Fin ED.n) (hs : s ∉ Δ) :
    ED.lam s (toBar u) = 0 := by
  have hlin : ∀ (c : Kzx m₁ m₂ m₃) (x y : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃),
      toBar (c • x + y) = algebraMap _ (Kbar m₁ m₂ m₃) c • toBar x + toBar y := by
    intro c x y; funext a; simp [toBar, Algebra.smul_def]
  induction hu using Submodule.span_induction with
  | mem x hx => exact hx.2 s hs
  | zero =>
    have : toBar (0 : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) = 0 := by funext a; simp [toBar]
    rw [this, map_zero]
  | add x y _ _ hx hy =>
    have := hlin 1 x y
    rw [one_smul, map_one, one_smul] at this
    rw [this, map_add, hx, hy, add_zero]
  | smul c x _ hx =>
    have := hlin c x 0
    rw [add_zero] at this
    have h0 : toBar (0 : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) = 0 := by funext a; simp [toBar]
    rw [this, h0, add_zero, map_smul, hx, smul_zero]

theorem quarterU_le_Hgen {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) :
    quarterU ED Δ ≤ Hgen T :=
  Submodule.span_le.2 fun _ hx => hx.1

theorem substSpan_mono {m₁ m₂ m₃ : ℕ} (ψ : Kzx m₁ m₂ m₃ →+* FT m₁ m₂ m₃)
    {𝒰 𝒱 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (h : 𝒰 ≤ 𝒱) :
    substSpan ψ 𝒰 ≤ substSpan ψ 𝒱 :=
  Submodule.span_mono (Set.image_mono h)

/-- **`lem:w3-degU`** from the pieces -/
theorem quarterDegU0_of' (hDC : DegCore) (hIC : InactiveComplement) (hSat : QC.SatBasisHyp)
    (hPf : QC.PfPluckerHyp)
    (h11 : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), twoR QM.T = twoK QM.T + 2)
    (hInt : QuarterIntegral)
    (hSD : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), Nonempty (S3Data QM.T)) :
    QBun.QuarterDegU0 := by
  intro m₁ m₂ m₃ QM ED hd i₀ hd1 hpol
  classical
  obtain ⟨SD⟩ := hSD QM
  obtain ⟨q₁, Q₁, hq₁, H₁⟩ := hInt QM SD ED hd i₀ hd1 hpol
  obtain ⟨q₂, Q₂, hq₂, H₂⟩ := QC.quarter_degrees_kernel hSat hPf QM (h11 QM)
  obtain ⟨q₃, hq₃, H₃⟩ := QC.exists_listGrid QM
  refine ⟨q₁ * q₂ * q₃, max Q₁ Q₂, by positivity, ?_⟩
  intro Q _ hadm hQ
  have hG : ∀ l, QC.ListGrid QM Q l := H₃ Q ⟨hadm.1, (Dvd.intro_left _ rfl).trans hadm.2⟩
  have hI := H₁ Q ⟨hadm.1, (Dvd.intro _ (mul_assoc q₁ q₂ q₃).symm).trans hadm.2⟩
    ((le_max_left _ _).trans hQ) hG
  obtain ⟨rH, wH, hspanH, hindH, -, hdegH⟩ :=
    H₂ Q ⟨hadm.1, ((Dvd.intro_left q₁ rfl).mul_right q₃).trans hadm.2⟩ ((le_max_right _ _).trans hQ)
  set ψ := psiK QM Q hG with hψ
  set Δ := galOrbit ED i₀ with hΔ
  set alg := algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) with halgdef
  set aL := algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) with haL
  -- the embedding of `K̄`
  letI : Algebra (Kzx m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) := (alg.comp ψ).toAlgebra
  have halg : ∀ y, algebraMap (Kzx m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) y = alg (ψ y) := fun y => rfl
  let ψa : Kbar m₁ m₂ m₃ →ₐ[Kzx m₁ m₂ m₃] AlgebraicClosure (FT m₁ m₂ m₃) := IsAlgClosed.lift
  let ψb : Kbar m₁ m₂ m₃ →+* AlgebraicClosure (FT m₁ m₂ m₃) := ψa.toRingHom
  have hψb : ∀ y : Kzx m₁ m₂ m₃, ψb (algebraMap _ (Kbar m₁ m₂ m₃) y) = alg (ψ y) := fun y => ψa.commutes y
  -- the spans
  have hWH : Submodule.span (FT m₁ m₂ m₃) (Set.range fun j a => aL (wH j a)) = substSpan ψ (Hgen QM.T) := by
    rw [hspanH, QBun.substSpan_eq QM Q hG (Hgen QM.T)]; rfl
  obtain ⟨rU, wU, hspanU, hindU, lam, hlam⟩ := hSat (Fp m₁ m₂ m₃) (Idx m₁ m₂ m₃) (substSpan ψ (quarterU ED Δ))
  have hWU : Submodule.span (FT m₁ m₂ m₃) (Set.range fun j a => aL (wU j a)) = substSpan ψ (quarterU ED Δ) :=
    hspanU
  obtain ⟨c, y, σ, hyH, hσ, hdet, hdec⟩ := hIC QM.T ED hd i₀
  -- the forms
  let Lam : Fin c → (Idx m₁ m₂ m₃ → FT m₁ m₂ m₃) →ₗ[FT m₁ m₂ m₃] AlgebraicClosure (FT m₁ m₂ m₃) := fun i =>
    { toFun := fun h => lamL ED ψb (σ i) (fun a => alg (h a))
      map_add' := fun h h' => by
        simp only [lamL, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun k h => by
        simp only [lamL, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Finset.mul_sum,
          Algebra.smul_def, mul_assoc]
        rfl }
  have hLamψ : ∀ i (u : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃), Lam i (vmap ψ u) = ψb (ED.lam (σ i) (toBar u)) :=
    fun i u => lamL_alg ED ψb (fun y => by rw [hψb, halg]) (σ i) u
  have hLamU : ∀ i, ∀ h ∈ substSpan ψ (quarterU ED Δ), Lam i h = 0 := by
    intro i h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      rw [hLamψ, lam_quarterU ED Δ hu (σ i) (hσ i), map_zero]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul k x _ hx => rw [map_smul, hx, smul_zero]
  have hwUmem : ∀ j, (fun a => aL (wU j a)) ∈ substSpan ψ (quarterU ED Δ) := fun j => by
    rw [← hWU]; exact Submodule.subset_span ⟨j, rfl⟩
  have hdetψ : (Matrix.of fun i j => Lam i (vmap ψ (y j))).det ≠ 0 := by
    have e : (Matrix.of fun i j => Lam i (vmap ψ (y j))) =
        ψb.mapMatrix (Matrix.of fun i j => ED.lam (σ i) (toBar (y j))) := by
      ext i j; simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hLamψ]
    rw [e, ← RingHom.map_det]
    exact (map_ne_zero _).2 hdet
  -- the combined family is a basis of the substituted `H`
  set Bf : Fin (rU + c) → Idx m₁ m₂ m₃ → FT m₁ m₂ m₃ :=
    Fin.append (fun j a => aL (wU j a)) (fun j => vmap ψ (y j)) with hBf
  have hBind : LinearIndependent (FT m₁ m₂ m₃) Bf := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_add] at hg
    simp only [hBf, Fin.append_left, Fin.append_right] at hg
    have h2 : ∀ j, g (Fin.natAdd rU j) = 0 := by
      have hmv : (Matrix.of fun i j => Lam i (vmap ψ (y j))).mulVec (fun j => alg (g (Fin.natAdd rU j))) = 0 := by
        funext i
        have := congrArg (Lam i) hg
        rw [map_add, map_sum, map_sum, map_zero] at this
        simp only [map_smul, hLamU i _ (hwUmem _), smul_zero, Finset.sum_const_zero, zero_add] at this
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
        rw [← this]
        exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm]
      have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdetψ hmv
      intro j
      have := congrFun h0 j
      exact (map_eq_zero alg).1 this
    simp only [h2, zero_smul, Finset.sum_const_zero, add_zero] at hg
    have h1 := (Fintype.linearIndependent_iff.1 hindU) (fun j => g (Fin.castAdd c j)) hg
    intro k
    refine Fin.addCases (fun j => h1 j) (fun j => h2 j) k
  have hBspan : Submodule.span (FT m₁ m₂ m₃) (Set.range Bf) = substSpan ψ (Hgen QM.T) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · rw [hBf, Fin.append_left]
        exact substSpan_mono ψ (quarterU_le_Hgen ED Δ) (hwUmem j)
      · rw [hBf, Fin.append_right]
        exact Submodule.subset_span ⟨_, hyH j, rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨a, ha⟩ := hdec h hh
      have e : vmap ψ h = ∑ j, ψ (a j) • vmap ψ (y j) + vmap ψ (h - ∑ j, a j • y j) := by
        funext b
        simp [vmap, Finset.sum_apply, map_sub, map_sum]
      rw [e]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_) ?_
      · have : vmap ψ (y j) = Bf (Fin.natAdd rU j) := by rw [hBf, Fin.append_right]
        rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
      · have h3 : vmap ψ (h - ∑ j, a j • y j) ∈ substSpan ψ (quarterU ED Δ) :=
          Submodule.subset_span ⟨_, ha, rfl⟩
        rw [← hWU] at h3
        refine (Submodule.span_mono ?_) h3
        rintro _ ⟨j, rfl⟩
        exact ⟨Fin.castAdd c j, by rw [hBf, Fin.append_left]⟩
  have hr : rH = rU + c := by
    have e1 := finrank_span_eq_card hindH
    have e2 := finrank_span_eq_card hBind
    rw [hWH] at e1
    rw [hBspan] at e2
    simpa using e1.symm.trans e2
  subst hr
  -- the conclusion
  refine ⟨rU, wU, ?_, hindU, fun q hq => isUnit_of_dvd_one ?_, ?_⟩
  · rw [hWU, QBun.substSpan_eq QM Q hG (quarterU ED Δ)]
  · rw [← hlam]
    exact Finset.dvd_sum fun I _ => Dvd.dvd.mul_left (hq I) _
  · refine hDC (fun a => QBun.Bz QM Q a) (fun a => QBun.Ez QM Q a) (Bz_le_Ez QM Q hG) rU c wU
      (fun j => vmap ψ (y j)) wH hindH (fun j => ?_) (fun j => ?_) Lam (fun i j => hLamU i _ (hwUmem j)) hdetψ
      (fun Γ _ v hv h hh hint i => ?_) ⟨lam, hlam⟩ hdegH
    · rw [hWH]; exact substSpan_mono ψ (quarterU_le_Hgen ED Δ) (hwUmem j)
    · rw [hWH]; exact Submodule.subset_span ⟨_, hyH j, rfl⟩
    · rw [hWH] at hh
      exact hI ψb hψb Γ v hv h hh hint (σ i) (hσ i)

end Circle.QInt

#print axioms Circle.QInt.quarterDegU0_of'
