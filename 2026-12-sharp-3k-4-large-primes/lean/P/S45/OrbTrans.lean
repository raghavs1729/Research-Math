import P.S45.OrbTransFrame
import P.S3.Principal
import P.S3.Jacobian
import P.S3.Orbit15Galois
import P.Linalg.TensorFacts

/-!
# S45/OrbTrans — `Iso3.OrbitLinesTransferAt`, `Iso3.OrbitLinesTransfer` (block (B4): assembly)

The line clause for one index `s` at a point is the vanishing of the polynomials `PhiB ED J W s α β`
(`OrbTrans.pt_frame`). At the chart points `GraphPt` and `GraphLineGen` give it for one member of the orbit, so
`PhiB … s₀ … = 0` in `K̄` for one member `s₀` (`exists_generic`: otherwise a product of nonzero elements of `K̄`
would vanish at a chart point, `ChartDense`, `BranchValExists`, `spec_ne_zero`); conjugation moves the identity to
every member (`galois_PhiB`, `S3.O15.perm_global`, `PhiR_perm`), and `BranchVal` brings it back to points.
-/

open Module Matrix MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace OrbTrans

open S3.G16 S3.GPt S3.O15

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- a principal minor of the generic contraction of the size of its rank -/
theorem exists_J (T : Trio m₁ m₂ m₃) : ∃ J : Finset (Idx m₁ m₂ m₃), J.card = (omegaGen T).rank ∧
    (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 := by
  have hskew : ∀ a b, omegaGen T b a = -omegaGen T a b := by
    intro a b
    simp only [omegaGen, contract, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Trio.tauZ, altExtend_swap23]; ring
  obtain ⟨J, hJ, hdet⟩ := S3.exists_principal_det_ne_zero (omegaGen T) hskew
  exact ⟨J, hJ, hdet⟩

/-- the polynomial minor is nonzero -/
theorem deltaP_ne (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃))
    (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0) :
    (blk (tauP T) (fun a => X (some a)) J).det ≠ 0 := by
  intro h0
  have h1 : ((blk (tauP T) (fun a => X (some a)) J).map (algebraMap Rp K)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have h2 : (blk (tauP T) (fun a => X (some a)) J).map (algebraMap Rp K) =
      ((genPt (none : ZX m₁ m₂ m₃) : K) ^ T.Nbig.toNat) • Matrix.of fun a b : J => omegaGen T a.1 b.1 := by
    have := T.Mpoly_map
    ext a b
    have e := congrFun (congrFun this a.1) b.1
    have e' : algebraMap Rp K (T.Mpoly a.1 b.1) =
        (genPt (none : ZX m₁ m₂ m₃) : K) ^ T.Nbig.toNat * omegaGen T a.1 b.1 := by
      simpa [omegaGen] using e
    exact e'
  rw [h2, Matrix.det_smul] at h1
  exact hdet ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ genZ_ne_zero)))

/-- a separating polynomial kernel field -/
theorem exists_W {T : Trio m₁ m₂ m₃} (ED : EigenData T) :
    ∃ W : Idx m₁ m₂ m₃ → Rp, PolyKernelField T W ∧ ∀ t t', t ≠ t' →
      ED.lam t (toBar fun a => algebraMap Rp K (W a)) ≠ ED.lam t' (toBar fun a => algebraMap Rp K (W a)) := by
  obtain ⟨h₀, hh₀, hsep⟩ := exists_sep ED
  obtain ⟨q, W, hq, hW⟩ := S3.exists_clear h₀
  have hqK : algebraMap Rp K q ≠ 0 := fun h => hq ((IsFractionRing.injective Rp K) (by rw [h, map_zero]))
  have hvec : (fun a => algebraMap Rp K (W a)) = algebraMap Rp K q • h₀ := by
    funext a; rw [hW a]; rfl
  have hbar : (toBar fun a => algebraMap Rp K (W a) : Idx m₁ m₂ m₃ → Kb) =
      algebraMap K Kb (algebraMap Rp K q) • toBar h₀ := by
    funext a
    rw [hvec]
    simp only [toBar, Pi.smul_apply, smul_eq_mul, map_mul]
  refine ⟨W, ?_, fun t t' htt' h => ?_⟩
  · show (fun a => algebraMap Rp K (W a)) ∈ Hgen T
    rw [hvec]; exact (Hgen T).smul_mem _ hh₀
  · rw [hbar, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    exact hsep t t' htt' (mul_left_cancel₀ (fun h' => hqK ((algebraMap K Kb).injective (by rw [h', map_zero]))) h)

/-- **conjugation moves the generic identity along the orbit** -/
theorem galois_PhiB {T : Trio m₁ m₂ m₃} (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (W : Idx m₁ m₂ m₃ → Rp) (hW : PolyKernelField T W) {s₀ s : Fin ED.n} (hs : s ∈ orbitSet ED s₀)
    (α β : Idx m₁ m₂ m₃) (h0 : evG ED (PhiB ED J W s₀ α β) = 0) : evG ED (PhiB ED J W s α β) = 0 := by
  classical
  obtain ⟨σ, hσ⟩ := hs
  choose f hfd hf using fun t => perm_global ED hd J hJ hdet σ t
  have hinj : Function.Injective f := fun u u' e =>
    eq_of_lam_eq ED fun g hg => σ.injective (by rw [← hf u g hg, ← hf u' g hg, e])
  let π : Equiv.Perm (Fin ED.n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hπs : π s₀ = s := eq_of_lam_eq ED fun g hg => by
    show ED.lam (f s₀) (toBar g) = _
    rw [hf s₀ g hg, hσ g hg]
  have hWb : ∀ t, evG ED (lamP ED t W) = ED.lam t (toBar fun a => algebraMap Rp K (W a)) :=
    fun t => evG_lamP ED t W
  have key : ∀ u : Fin ED.n, evG ED (PhiB ED J W u α β) =
      PhiR (fun u v w => algebraMap K Kb (algebraMap Rp K (tauP T u v w)))
        (fun a => algebraMap K Kb (algebraMap Rp K (X (some a))))
        (fun a => algebraMap K Kb (algebraMap Rp K (W a)))
        (fun t => ED.lam t (toBar fun a => algebraMap Rp K (W a))) ED.d J u α β := by
    intro u
    rw [PhiB, PhiR_map]
    simp only [evG_inZ, hWb]
  rw [key] at h0 ⊢
  have h1 := congrArg (σ : Kb →+* Kb) h0
  rw [PhiR_map, map_zero] at h1
  have hc : (fun t => (σ : Kb →+* Kb) (ED.lam t (toBar fun a => algebraMap Rp K (W a)))) =
      fun t => ED.lam (π t) (toBar fun a => algebraMap Rp K (W a)) := by
    funext t
    exact (hf t _ hW).symm
  simp only [RingHom.coe_coe, AlgEquiv.commutes] at h1 hc
  rw [hc, PhiR_perm π _ _ _ (fun t => ED.lam t (toBar fun a => algebraMap Rp K (W a))) ED.d (fun t => hfd t),
    hπs] at h1
  exact h1

end OrbTrans

namespace Iso3

open S3.G16 S3.GPt S3.O15 OrbTrans

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- **the Galois transfer at one chart** (`w2-a6.tex` l.1015–1016) -/
theorem orbitLinesTransferAt (MM : MatchedMinimum m₁ m₂ m₃) (D3 : S3Data MM.T) (ED : EigenData MM.T)
    (sℓ : Fin ED.n) (G : FocalChart m₁ m₂ m₃) : OrbitLinesTransferAt MM D3 ED sℓ G := by
  classical
  intro hd hGc hsepG hdense hGP hGL hBV _ _ hD1
  obtain ⟨J, hJ, hdet⟩ := exists_J MM.T
  obtain ⟨W, hW, hWsep⟩ := exists_W ED
  have hδP := deltaP_ne MM.T J hdet
  -- separation at points
  have hsepG' : evG ED (∏ pr ∈ (Finset.univ : Finset (Fin ED.n × Fin ED.n)).filter (fun pr => pr.1 ≠ pr.2),
      (lamP ED pr.1 W - lamP ED pr.2 W)) ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun pr hpr => ?_
    rw [map_sub, evG_lamP, evG_lamP, sub_ne_zero]
    exact hWsep _ _ (Finset.mem_filter.1 hpr).2
  obtain ⟨c₁, hc₁, hc₁P⟩ := spec_ne_zero ED _ hsepG'
  have hsepP : ∀ p Lam, BranchVal ED p Lam → eval p c₁ ≠ 0 → ∀ t t', t ≠ t' →
      (∑ a, Lam t a * eval p (W a)) ≠ ∑ a, Lam t' a * eval p (W a) := by
    intro p Lam hLam hc t t' htt' he
    apply hc₁P p Lam hLam hc
    rw [map_prod]
    refine Finset.prod_eq_zero (i := (t, t')) (Finset.mem_filter.2 ⟨Finset.mem_univ _, htt'⟩) ?_
    rw [map_sub, evP_lamP, evP_lamP, he, sub_self]
  -- the generic identity for one member of the orbit
  have hgen : ∃ s₀ ∈ orbitSet ED sℓ, ∀ i : Fin 3, ∀ α β : Idx m₁ m₂ m₃, listOf α = i → listOf β = i →
      evG ED (PhiB ED J W s₀ α β) = 0 := by
    by_contra hcon
    push Not at hcon
    have hmemO : ∀ s₀ : (orbitFinset ED sℓ), s₀.1 ∈ orbitSet ED sℓ := fun s₀ => by
      rw [← coe_orbitFinset]; exact s₀.2
    choose i α β hα hβ hne using fun s₀ : (orbitFinset ED sℓ) => hcon s₀.1 (hmemO s₀)
    have hprod : evG ED (∏ s₀ : (orbitFinset ED sℓ), PhiB ED J W s₀.1 (α s₀) (β s₀)) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun s₀ _ => hne s₀
    obtain ⟨c₂, hc₂, hc₂P⟩ := spec_ne_zero ED _ hprod
    obtain ⟨cP, hcP, hGPt⟩ := hGP G hGc hsepG
    obtain ⟨cL, hcL, hGLt⟩ := hGL
    obtain ⟨cB, hcB, hBVt⟩ := hBV
    obtain ⟨t, v, w, hgood, hev⟩ := hdense
      (c₂ * c₁ * X none * (blk (tauP MM.T) (fun a => X (some a)) J).det * cP * cL * cB)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc₂ hc₁) (X_ne_zero _))
        hδP) hcP) hcL) hcB)
    simp only [eval_mul, mul_ne_zero_iff] at hev
    obtain ⟨⟨⟨⟨⟨⟨e2, e1⟩, ez⟩, eδ⟩, eP⟩, eL⟩, eB⟩ := hev
    set p := ptOf MM.T t (G.y t v + w) with hp
    obtain ⟨Lam, hLam⟩ := hBVt p eB
    obtain ⟨s₀, hs₀, hgraph⟩ := hGPt t v w hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2 eP Lam hLam
    have hz : p none ≠ 0 := by simpa using ez
    apply hc₂P p Lam hLam e2
    rw [map_prod]
    have hs₀F : s₀ ∈ orbitFinset ED sℓ := by rw [← Finset.mem_coe, coe_orbitFinset]; exact hs₀
    refine Finset.prod_eq_zero (i := ⟨s₀, hs₀F⟩) (Finset.mem_univ _) ?_
    exact (pt_frame ED J hJ hdet W hW p hz eδ Lam hLam (hsepP p Lam hLam e1) s₀ (hD1 s₀ hs₀)
      (i ⟨s₀, hs₀F⟩)).1 (hGLt t v w hgood eL Lam hLam s₀ hs₀ hgraph (i ⟨s₀, hs₀F⟩))
      (α ⟨s₀, hs₀F⟩) (β ⟨s₀, hs₀F⟩) (hα ⟨s₀, hs₀F⟩) (hβ ⟨s₀, hs₀F⟩)
  obtain ⟨s₀, hs₀, hs₀gen⟩ := hgen
  -- every member, at every point
  refine ⟨c₁ * X none * (blk (tauP MM.T) (fun a => X (some a)) J).det,
    mul_ne_zero (mul_ne_zero hc₁ (X_ne_zero _)) hδP, fun p hp Lam hLam s hs i => ?_⟩
  simp only [eval_mul, mul_ne_zero_iff] at hp
  obtain ⟨⟨e1, ez⟩, eδ⟩ := hp
  have hz : p none ≠ 0 := by simpa using ez
  refine (pt_frame ED J hJ hdet W hW p hz eδ Lam hLam (hsepP p Lam hLam e1) s (hD1 s hs) i).2
    fun α β hα hβ => ?_
  exact branchVal_evP hLam
    (galois_PhiB ED hd J hJ hdet W hW (orbit_trans (orbit_symm hs₀) hs) α β (hs₀gen i α β hα hβ))

/-- **the Galois transfer, quantified** -/
theorem orbitLinesTransfer : OrbitLinesTransfer :=
  fun MM D3 ED sℓ G => orbitLinesTransferAt MM D3 ED sℓ G

end Iso3

end S45

end Circle
