import P.S45.ChartOneBranchDefs
import P.S45.ChartOneZ1
import P.S45.ChartOneBranchAux
import P.S45.Pt3Rank

/-!
# S45/ChartOneKer — (A) `CurveKerMaxG` for curves inside generic sub-charts

`PtFactsA T G t v`: the normal-map facts (B3.5 (i), (ii)) and `dim K = |D| − 2k` at a chart point.
`onGenSub_ptFactsA`: they hold on generic sub-charts. `curveKerMax_of`: with `twoR = twoK + 2` (claim (1), B2.4),
along curves with generic end point, for small `s > 0`, `ker L_s(y + k(s)) = H₀ ⊕ ℂ k(s)`:
`⊇` from (ii) (`τ(·, k, h₀) = ρ det(ν·, νk, νh₀) = 0`), `⊆` by dimension: the rank at the curve points is the
generic rank `2r = 2k + 2` (a minor of the generic contraction, nonzero near `z = 1` off `{z = 1}` at a generic end
point, `eventually_ne_of_z1`), and `dim H₀ = dim K − 3` (`ν : K → ℂ³` onto).
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- the chart facts used for (A) -/
def PtFactsA (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  (∃ ρ : ℂ, ∀ p, ∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v,
    tau3 T t p h l = ρ * FocalChart.det3 (G.nu t v p) (G.nu t v h) (G.nu t v l)) ∧
  (∀ c : Fin 3 → ℂ, ∃ h ∈ G.Kker T t v, G.nu t v h = c) ∧
  Module.finrank ℂ (LinearMap.ker (T.Lt t (G.y t v)).mulVecLin) = Fintype.card (Idx m₁ m₂ m₃) - twoK T

theorem onGenSub_ptFactsA (hHol : S3.HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l) :
    OnGenSub G (PtFactsA MM.T G) := by
  obtain ⟨c₁, hc₁, H1⟩ := S3.normalMaps_generic hHol hU hstrip MM Rsp G hG hsep
  obtain ⟨c₂, hc₂, H2⟩ := S3.kernelStructure_generic hU MM Rsp G hG
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun x hx hxρ => ?_⟩
  rw [map_mul] at hx
  obtain ⟨δ₁, hδ₁, -, ρ, -, -, H1'⟩ := H1 x (left_ne_zero_of_mul hx) hxρ
  obtain ⟨δ₂, hδ₂, H2'⟩ := H2 x (right_ne_zero_of_mul hx) hxρ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t v hpt => ?_⟩
  have p1 := sub_pt_mono (min_le_left δ₁ δ₂) hpt
  have p2 := sub_pt_mono (min_le_right δ₁ δ₂) hpt
  obtain ⟨-, hsurj, hii, -⟩ := H1' t v p1
  exact ⟨⟨ρ t v, fun p h hh l hl => hii p h hh l hl⟩, fun c => hsurj c, (H2' t v p2).2.1⟩

/-! ### auxiliary facts for `curveKerMax_of` -/

/-- `L_t(x)` has the rank of `ω(e^t, e^{tb} x)` (conjugation by an invertible diagonal matrix) -/
theorem rank_Lt_eq (T : Trio m₁ m₂ m₃) (t : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    (T.Lt t x).rank = (contract (T.tauZ (Complex.exp t)) (shiftV T t x)).rank := by
  have hd : IsUnit (Matrix.diagonal (S3.shift T t)).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun a _ => Complex.exp_ne_zero _
  rw [S3.Lt_eq_conj, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hd,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hd]
  rfl

/-- a nonzero polynomial (a `twoR × twoR` minor of `T.Mpoly`) whose nonvanishing at `(z₀, y)` gives
rank `≥ twoR` for the contraction at `(z₀, y)` -/
theorem exists_rank_minor (T : Trio m₁ m₂ m₃) :
    ∃ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ, P ≠ 0 ∧ ∀ z₀ : ℂ, z₀ ≠ 0 → ∀ y : Idx m₁ m₂ m₃ → ℂ,
      MvPolynomial.eval (fun o => Option.elim o z₀ y) P ≠ 0 →
        twoR T ≤ (contract (T.tauZ z₀) y).rank := by
  set A := contract (T.tauZ (zF (Kzx m₁ m₂ m₃) T)) (xF (Kzx m₁ m₂ m₃) T) with hA
  have hR : twoR T = A.rank := rfl
  obtain ⟨r, c, hrc⟩ := Matrix.exists_submatrix_det_ne_zero A
  refine ⟨(T.Mpoly.submatrix r c).det, ?_, fun z₀ hz y hev => ?_⟩
  · intro h0
    have key : spec T (Kzx m₁ m₂ m₃) (xF (Kzx m₁ m₂ m₃) T) (T.Mpoly.submatrix r c).det =
        (zF (Kzx m₁ m₂ m₃) T ^ T.Nbig.toNat) ^ A.rank * (A.submatrix r c).det := by
      have h1 : (T.Mpoly.submatrix r c).map (spec T (Kzx m₁ m₂ m₃) (xF (Kzx m₁ m₂ m₃) T)) =
          (zF (Kzx m₁ m₂ m₃) T ^ T.Nbig.toNat) • A.submatrix r c := by
        rw [← submatrix_map, Mpoly_spec]; rfl
      rw [RingHom.map_det, RingHom.mapMatrix_apply, h1, det_smul, Fintype.card_fin]
    rw [h0, map_zero] at key
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (zF_ne_zero T _))) hrc key.symm
  · rw [hR]
    refine Matrix.le_rank_of_submatrix_det_ne_zero _ r c fun h0 => hev ?_
    have h1 : (T.Mpoly.submatrix r c).map (specPt z₀ y) =
        (z₀ ^ T.Nbig.toNat) • (contract (T.tauZ z₀) y).submatrix r c := by
      rw [← submatrix_map, Mpoly_specPt T z₀ hz]; rfl
    have hpt : specPt z₀ y (T.Mpoly.submatrix r c).det =
        (z₀ ^ T.Nbig.toNat) ^ A.rank * ((contract (T.tauZ z₀) y).submatrix r c).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, h1, det_smul, Fintype.card_fin]
    rw [h0, mul_zero] at hpt
    exact hpt

/-- `⊇`: `H₀ ⊕ ℂ k ⊆ ker L_t(y + k)` at a point with the chart facts -/
theorem ker_sup_of_pt {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} {t : ℂ} {v k : Idx m₁ m₂ m₃ → ℂ}
    (hF : PtFactsA T G t v) (hk : k ∈ G.Kker T t v) (h₀ : Idx m₁ m₂ m₃ → ℂ) (hh₀ : h₀ ∈ G.H0 T t v)
    (c : ℂ) : T.Lt t (G.y t v + k) *ᵥ (h₀ + c • k) = 0 := by
  have hA := S3.alt3_tauExp T t
  obtain ⟨⟨ρ, hii⟩, -, -⟩ := hF
  have hK : h₀ + c • k ∈ G.Kker T t v := by
    show T.Lt t (G.y t v) *ᵥ (h₀ + c • k) = 0
    rw [mulVec_add, mulVec_smul, show T.Lt t (G.y t v) *ᵥ h₀ = 0 from hh₀.1,
      show T.Lt t (G.y t v) *ᵥ k = 0 from hk, smul_zero, add_zero]
  show contract (T.tauExp t) (G.y t v + k) *ᵥ (h₀ + c • k) = 0
  rw [← S3.tri_eq_zero_iff, show Circle.tri (T.tauExp t) (G.y t v + k) =
      Circle.tri (T.tauExp t) (G.y t v) + Circle.tri (T.tauExp t) k from map_add _ _ _,
    LinearMap.add_apply, (S3.mem_Kker_iff G T t v _).1 hK, zero_add]
  have e1 : Circle.tri (T.tauExp t) k k = 0 := LinearMap.ext fun p => hA.self12 k p
  have e2 : Circle.tri (T.tauExp t) k h₀ = 0 := by
    refine LinearMap.ext fun p => ?_
    rw [LinearMap.zero_apply, hA.cyc p k h₀, ← S3.tau3_eq_tri, hii p k hk h₀ hh₀.1,
      show G.nu t v h₀ = 0 from hh₀.2]
    simp [FocalChart.det3, Matrix.det_fin_three]
  rw [map_add, map_smul, e1, e2, smul_zero, add_zero]

/-- the kernel at a point with the chart facts, `ν(k) ≠ 0` and rank `≥ 2k + 2` -/
theorem ker_eq_of_pt {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} {t : ℂ} {v k : Idx m₁ m₂ m₃ → ℂ}
    (hF : PtFactsA T G t v) (hk : k ∈ G.Kker T t v) (hν : G.nu t v k ≠ 0)
    (hrk : twoK T + 2 ≤ (T.Lt t (G.y t v + k)).rank) (h : Idx m₁ m₂ m₃ → ℂ) :
    T.Lt t (G.y t v + k) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • k := by
  constructor
  swap
  · rintro ⟨h₀, hh₀, c, rfl⟩; exact ker_sup_of_pt hF hk h₀ hh₀ c
  intro hker
  set Ker := LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin with hKer
  set K := LinearMap.ker (T.Lt t (G.y t v)).mulVecLin with hKdef
  set N := LinearMap.ker (S3.nuL G t v) with hN
  set H := K ⊓ N with hH
  set W := H ⊔ Submodule.span ℂ {k} with hW
  have hmemH : ∀ z, z ∈ H ↔ z ∈ G.H0 T t v := fun z => Iff.rfl
  have hWle : W ≤ Ker := by
    refine sup_le (fun z hz => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · have := ker_sup_of_pt hF hk z ((hmemH z).1 hz) 0
      rw [zero_smul, add_zero] at this
      exact this
    · have := ker_sup_of_pt hF hk 0 ((hmemH 0).1 (zero_mem _)) 1
      rw [one_smul, zero_add] at this
      exact this
  have hk0 : k ≠ 0 := by rintro rfl; exact hν (map_zero (S3.nuL G t v))
  have hinf : H ⊓ Submodule.span ℂ {k} = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨hzH, hzk⟩ := Submodule.mem_inf.1 hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hzk
    have h1 : S3.nuL G t v (a • k) = 0 := hzH.2
    rw [map_smul] at h1
    rcases smul_eq_zero.1 h1 with ha | ha
    · rw [ha, zero_smul]; exact zero_mem _
    · exact absurd ha hν
  have hcard : Module.finrank ℂ (Idx m₁ m₂ m₃ → ℂ) = Fintype.card (Idx m₁ m₂ m₃) := by simp
  have e1 : Module.finrank ℂ W + Module.finrank ℂ ↥(H ⊓ Submodule.span ℂ {k}) =
      Module.finrank ℂ H + Module.finrank ℂ ↥(Submodule.span ℂ {k}) :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  rw [hinf, finrank_bot, finrank_span_singleton hk0] at e1
  have e2 : Module.finrank ℂ ↥(K ⊔ N) + Module.finrank ℂ H = Module.finrank ℂ K + Module.finrank ℂ N :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  have e3 : Module.finrank ℂ ↥(K ⊔ N) ≤ Fintype.card (Idx m₁ m₂ m₃) :=
    (Submodule.finrank_le _).trans_eq hcard
  have e4 : Module.finrank ℂ (LinearMap.range (S3.nuL G t v)) + Module.finrank ℂ N =
      Fintype.card (Idx m₁ m₂ m₃) :=
    (LinearMap.finrank_range_add_finrank_ker _).trans hcard
  have e5 : Module.finrank ℂ (LinearMap.range (S3.nuL G t v)) ≤ 3 :=
    (Submodule.finrank_le _).trans_eq (by simp)
  have e6 : (T.Lt t (G.y t v + k)).rank + Module.finrank ℂ Ker = Fintype.card (Idx m₁ m₂ m₃) := by
    rw [← Matrix.finrank_range_mulVecLin]
    exact (LinearMap.finrank_range_add_finrank_ker _).trans hcard
  have e7 : Module.finrank ℂ K = Fintype.card (Idx m₁ m₂ m₃) - twoK T := hF.2.2
  have hle : Module.finrank ℂ Ker ≤ Module.finrank ℂ W := by omega
  have hWK := Submodule.eq_of_le_of_finrank_le hWle hle
  have hh : h ∈ W := hWK ▸ (show h ∈ Ker from hker)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hh
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨y, (hmemH y).1 hy, a, rfl⟩

theorem curveKerMax_of (hHol : S3.HolFDeriv) (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G) (hR2 : twoR MM.T = twoK MM.T + 2) :
    CurveKerMaxG (PtFactsA MM.T G) MM.T G := by
  obtain ⟨P, hP, hPr⟩ := exists_rank_minor MM.T
  obtain ⟨c', hc', hz1⟩ := eventually_ne_of_z1 P hP
  have hn := S3.nonempty3_of_MM MM
  refine ⟨c' * uPoly m₁ m₂ m₃, mul_ne_zero hc' (uPoly_ne hn), ?_⟩
  intro v kc ε₀ hε₀ hkc hcurve hΦ hcA
  rw [map_mul] at hcA
  have hc'0 := left_ne_zero_of_mul hcA
  have hu0 := right_ne_zero_of_mul hcA
  have hpt₀ := (hcurve (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩).1
  have hv0 : ((0 : ℂ), v) ∈ S3.box G := (S3.mem_box_iff G _).2
    ⟨by simpa using lt_trans hpt₀.1 hpt₀.2.1, hpt₀.2.2.2⟩
  have hbox : ∀ s ∈ Set.Ico (0 : ℝ) ε₀, ((s : ℂ), v) ∈ S3.box G := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h; simpa using hv0
    · exact S3.pt_mem_box G (hcurve s ⟨h, hs.2⟩).1
  have hcont := chartCurve_continuousOn hG hbox hkc
  have hIco : Set.Ico (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.2 ⟨Set.Iio ε₀, isOpen_Iio, hε₀, fun x hx => ⟨le_of_lt hx.2, hx.1⟩⟩
  have hIoo : Set.Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.2 ⟨Set.Iio ε₀, isOpen_Iio, hε₀, fun x hx => ⟨hx.2, hx.1⟩⟩
  have hγ0 : chartCurve MM.T G v kc 0 = fun o => Option.elim o 1 (v + kc 0) := by
    funext o; cases o <;> simp [chartCurve, shiftV, FocalChart.y]
  have htend : Tendsto (chartCurve MM.T G v kc) (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 (v + kc 0)) := by
    rw [← hγ0]; exact ((hcont 0 ⟨le_rfl, hε₀⟩).mono_of_mem_nhdsWithin hIco).tendsto
  have hzne : ∀ᶠ s in 𝓝[>] (0 : ℝ), chartCurve MM.T G v kc s none ≠ 1 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    show Complex.exp (s : ℂ) ≠ 1
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, Ne, Complex.ofReal_inj, Real.exp_eq_one_iff]
    exact ne_of_gt hs
  have hmin := hz1 _ _ htend hzne hc'0
  have hkcw : ContinuousWithinAt kc (Set.Ioi 0) 0 := (hkc 0 ⟨le_rfl, hε₀⟩).mono_of_mem_nhdsWithin hIco
  have hvz : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := hpt₀.2.2.1
  have hl0 : listSum 0 (kc 0) ≠ 0 := by
    rw [eval_uPoly] at hu0
    have := Finset.prod_ne_zero_iff.1 hu0 0 (Finset.mem_univ _)
    have hv0' : listSum 0 v = 0 := (Submodule.mem_iInf _).1 hvz 0
    rwa [map_add, hv0', zero_add] at this
  have hl0' : G.nu ((0 : ℝ) : ℂ) v (kc 0) 0 ≠ 0 := by simpa [FocalChart.nu] using hl0
  have hnu := (cwa_nu hHol hG hv0 hkcw 0).tendsto.eventually_ne hl0'
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ∀ h, MM.T.Lt s (G.y s v + kc s) *ᵥ h = 0 ↔
      ∃ h₀ ∈ G.H0 MM.T s v, ∃ c : ℂ, h = h₀ + c • kc s := by
    filter_upwards [hIoo, hmin, hnu] with s hs hm hnn
    refine ker_eq_of_pt (hΦ s hs) (hcurve s hs).2 (fun h => hnn (congrFun h 0)) ?_
    rw [← hR2, rank_Lt_eq]
    exact hPr (Complex.exp s) (Complex.exp_ne_zero _) (shiftV MM.T s (G.y s v + kc s)) hm
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  exact ⟨u, hu, fun s hs => hsub hs⟩

end S45

end Circle
