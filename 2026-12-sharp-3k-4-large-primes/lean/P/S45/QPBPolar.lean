import P.S45.QPBDet
import P.S45.QPBTransport
import P.S45.QTForm
import P.S45.PCoverGrid
import P.QD.QPLocal
import P.QD.Section4
import P.Curve.Conjugacy
import P.QPol.Main

/-!
# S45/QPBPolar — the polar eigenform at a datum over `𝒮` is the chart's, up to Galois

* `expand_span`: a pivot basis of `𝒰 ⊆ K^n` (`pivotBasis`) expands every vector of the `L`-span of `𝒰`.
* `kappa_mem_span`: for `Y ∈ 𝒰_Q` and a root embedding `κ`, `κ ∘ Y` lies in the `K̄`-span of `H`.
* `chart_int`: in the chart (`S3.PV.V` through `S3.PV.κ`), every eigenform other than `i₀` is integral on the
  chart-regular vectors of `H` (`QInt.inactiveRegular`).
-/

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- a pivot basis expands the `L`-span -/
theorem expand_span {K L : Type*} [Field K] [Field L] [Algebra K L] {n : Type*} [Fintype n]
    (U : Submodule K (n → K)) {r : ℕ} (Y : Fin r → n → K) (a : Fin r → n)
    (hexp : ∀ u ∈ U, u = ∑ j, u (a j) • Y j) :
    ∀ v ∈ Submodule.span L ((fun u : n → K => fun i => algebraMap K L (u i)) '' U),
      v = ∑ j, v (a j) • (fun i => algebraMap K L (Y j i)) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    funext i
    have e := congrFun (hexp u hu) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
    conv_lhs => rw [e]
    simp [map_sum, map_mul]
  | zero => simp
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    simp [add_smul, Finset.sum_add_distrib]
  | smul c x _ hx =>
    conv_lhs => rw [hx]
    simp [Finset.smul_sum, smul_smul]

/-- `κ ∘ Y` lies in the `K̄`-span of `H` for `Y ∈ 𝒰_Q` -/
theorem kappa_mem_span {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) (Q : ℕ) [NeZero Q]
    {κ : Trio.KT m₁ m₂ m₃ →+* 𝕂} (hκ : IsRootEmb Q κ) {Y : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃}
    (hY : Y ∈ quarterUQ ED Δ Q) :
    (fun a => κ (Y a)) ∈ Submodule.span 𝕂
      ((fun u : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ => fun i => algebraMap (Kzx m₁ m₂ m₃) 𝕂 (u i)) '' Hgen T) := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y₀, hY₀, rfl⟩ := hx
    refine Submodule.subset_span ⟨_, QD.quarterU_le_Hgen ED Δ hY₀, ?_⟩
    funext a
    simp only
    rw [← hκ, S3.IK.psiQ_algebraMap]
  | zero =>
    have : (fun a => κ ((0 : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃) a)) = 0 := by funext a; simp
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have e : (fun a => κ ((x + y) a)) = (fun a => κ (x a)) + fun a => κ (y a) := by funext a; simp
    rw [e]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have e : (fun a => κ ((c • x) a)) = κ c • fun a => κ (x a) := by funext a; simp
    rw [e]; exact Submodule.smul_mem _ (κ c) hx

/-- **the chart sees only `i₀` as polar** -/
theorem chart_int (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T) (hd : ∀ s, 1 ≤ ED.d s)
    (i₀ : Fin ED.n) (hpol : QC2.IsPolarOn ED (Hgen QM.T) i₀) {t : Fin ED.n} (ht : t ≠ i₀)
    {Yb : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} (hYb : Yb ∈ Hgen QM.T)
    (hint : ∀ a, S3.PV.val (S3.PV.φ (S3.PV.ι (Yb a))) ≤ 1) :
    S3.PV.val (S3.PV.κ (ED.lam t (toBar Yb))) ≤ 1 := by
  have h := QInt.inactiveRegular S3.QP.quarterPolarExists S3.QP.quarterPolarB QM SD ED hd i₀ hpol t ht
    (fun a => S3.PV.ι (Yb a)) (QInt.regSecE_of_val QM.T Yb hYb hint)
  have e : S3.PV.lamΩ ED t (fun a => S3.PV.φ (S3.PV.ι (Yb a))) = S3.PV.κ (ED.lam t (toBar Yb)) := by
    rw [← S3.PV.lamΩ_bar]
    congr 1
    funext a
    exact (S3.PV.κ_alg _).symm
  rw [← e]; exact h


/-! ## the valuation subrings: datum, chart, chart restricted to `K = ℂ(z, x)` -/

/-- the chart's valuation subring of `K = ℂ(z, x)` -/
def OV (m₁ m₂ m₃ : ℕ) : ValuationSubring (Kzx m₁ m₂ m₃) :=
  (S3.PV.V : ValuationSubring (S3.PV.Ω m₁ m₂ m₃)).comap (S3.PV.φ.comp S3.PV.ι)

/-- the chart's valuation subring of `K̄` -/
def Och (m₁ m₂ m₃ : ℕ) : ValuationSubring (Kbar m₁ m₂ m₃) :=
  (S3.PV.V : ValuationSubring (S3.PV.Ω m₁ m₂ m₃)).comap S3.PV.κ

theorem mem_Och {x : 𝕂} : x ∈ Och m₁ m₂ m₃ ↔ S3.PV.val (S3.PV.κ x) ≤ 1 := by
  rw [Och, ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff]

theorem Och_comap : (Och m₁ m₂ m₃).comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂) = OV m₁ m₂ m₃ := by
  ext f
  rw [ValuationSubring.mem_comap, Och, OV, ValuationSubring.mem_comap, ValuationSubring.mem_comap,
    S3.PV.κ_alg]
  rfl

theorem mem_OV {f : Kzx m₁ m₂ m₃} : f ∈ OV m₁ m₂ m₃ ↔ S3.PV.val (S3.PV.φ (S3.PV.ι f)) ≤ 1 := by
  rw [OV, ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff]; rfl

/-- **the chart is finer than a datum on `K`** (`RegOfVal` and `ChartCompare`) -/
theorem OV_le (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    {κ : Trio.KT m₁ m₂ m₃ →+* 𝕂} {Ω : Type} [Field Ω] {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : 𝕂 →+* Ω}
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation Ω Γ}
    (hD : SDatum QM.T Q κ ι ψb w) (hQ4 : ⌊QM.T.A.mass * Q⌋₊ = Q / 4) :
    OV m₁ m₂ m₃ ≤ ((w.comap ψb).valuationSubring).comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂) := by
  obtain ⟨hκ, hc, hw, n, hn, hnT⟩ := hD
  intro f hf
  rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff, Valuation.comap_apply,
    compat_psiK Q QM hG hκ hc f]
  set v : Valuation (FTA m₁ m₂ m₃) Γ := w.comap ι
  have hv : ∀ k : Fp m₁ m₂ m₃, v (QInt.cF k) ≤ 1 := by
    intro k
    by_cases hk : k = 0
    · subst hk; show w (ι (cF 0)) ≤ 1; simp
    · exact (hw k hk).le
  have hT : v QInt.TF = 1 := val_TF_eq_one Q ι w hw n hnT
  have hdet : v (QInt.GF QM Q).det < 1 := val_det_lt_one QM Q hG ι w hw (hQ4 ▸ hn) hnT
  exact QInt.chartCompare QM Q hG Γ v hv hT hdet f (QInt.regOfVal m₁ m₂ m₃ _ (mem_OV.1 hf))

/-- the traces of two valuation subrings of `K̄` on `K` agree ⇒ they are Galois conjugate -/
theorem exists_conj_of_comap {O₁ O₂ : ValuationSubring 𝕂}
    (h : O₁.comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂) = O₂.comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂)) :
    ∃ g : Gal m₁ m₂ m₃, ∀ x, x ∈ O₂ ↔ (g⁻¹ : Gal m₁ m₂ m₃) x ∈ O₁ := by
  obtain ⟨g, hg⟩ := CirclePlan.Curve.exists_conj_valuationSubring O₁ O₂ (by
    ext y
    rw [CirclePlan.Curve.mem_ringA, CirclePlan.Curve.mem_ringA]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      obtain ⟨c, rfl⟩ := CirclePlan.Curve.mem_Kr.mp h2
      have : c ∈ O₁.comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂) := h1
      rw [h] at this; exact this
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      obtain ⟨c, rfl⟩ := CirclePlan.Curve.mem_Kr.mp h2
      have : c ∈ O₂.comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂) := h1
      rw [← h] at this; exact this)
  refine ⟨g, fun x => ?_⟩
  rw [← hg, ValuationSubring.mem_comap]
  rfl

set_option maxHeartbeats 1000000 in
/-- **the polar eigenform of a section at a datum is polar on a chart-regular vector of `H`** -/
theorem exists_polar_vec (QM : QuarterModel m₁ m₂ m₃) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n))
    (Q : ℕ) [NeZero Q] {κ : Trio.KT m₁ m₂ m₃ →+* 𝕂} {Ω : Type} [Field Ω] {ι : FTA m₁ m₂ m₃ →+* Ω}
    {ψb : 𝕂 →+* Ω} {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation Ω Γ}
    (hD : SDatum QM.T Q κ ι ψb w) (hdet : (GA QM.T Q clC).det ≠ 0)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hU : fieldXRange QM.T Q lo hi c ∈ quarterUQ ED Δ Q) (s : Fin ED.n)
    (hpole : 1 < w (ψb (lamT ED s κ (fieldXRange QM.T Q lo hi c)))) :
    ∃ Yb ∈ Hgen QM.T, (∀ a, S3.PV.val (S3.PV.φ (S3.PV.ι (Yb a))) ≤ 1) ∧
      1 < w (ψb (ED.lam s (toBar Yb))) := by
  classical
  obtain ⟨hκ, hc, hw, n, -, hnT⟩ := hD
  have hT : w (ι TF) = 1 := val_TF_eq_one Q ι w hw n hnT
  let wz : Valuation (Kzx m₁ m₂ m₃) _ := S3.PV.val.comap (S3.PV.φ.comp S3.PV.ι)
  obtain ⟨r, Yb, a, hYU, hYint, -, hexp⟩ := QInt.pivotBasis wz (Hgen QM.T)
  set Y := fieldXRange QM.T Q lo hi c
  have hspan := kappa_mem_span ED Δ Q hκ hU
  have he := expand_span (L := 𝕂) (Hgen QM.T) Yb a hexp _ hspan
  have hlam : lamT ED s κ Y = ∑ j, κ (Y (a j)) * ED.lam s (toBar (Yb j)) := by
    rw [lamT]
    conv_lhs => rw [he]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  by_contra hcon
  push Not at hcon
  have hsec : ∀ b, w (ι (secFR QM.T Q lo hi c b)) ≤ 1 := by
    intro b
    rw [secFR, map_sum]
    refine Valuation.map_sum_le w fun u _ => ?_
    rw [map_mul, map_mul, map_zpow₀, map_zpow₀, hT, one_zpow, mul_one]
    by_cases h0 : algebraMap _ (Fp m₁ m₂ m₃) (c b u) = 0
    · rw [h0, map_zero, map_zero, map_zero]; exact zero_le_one
    · exact (hw _ h0).le
  refine absurd hpole (not_lt.2 ?_)
  rw [hlam, map_sum]
  refine Valuation.map_sum_le w fun j _ => ?_
  rw [map_mul, map_mul]
  have h1 : w (ψb (κ (Y (a j)))) ≤ 1 := by
    rw [show ψb (κ (Y (a j))) = ι (secFR QM.T Q lo hi c (a j)) from rho_fieldXC hc hdet lo hi c (a j)]
    exact hsec _
  exact mul_le_one' h1 (hcon (Yb j) (hYU j) (fun b => hYint j b))

/-- **at a valuation subring of `K̄` over the chart's trace, a polar eigenform is conjugate to `i₀`** -/
theorem relabel_i₀ (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (i₀ : Fin ED.n) (hpol : QC2.IsPolarOn ED (Hgen QM.T) i₀)
    {O : ValuationSubring 𝕂} {g : Gal m₁ m₂ m₃} (hg : ∀ x, x ∈ O ↔ (g⁻¹ : Gal m₁ m₂ m₃) x ∈ Och m₁ m₂ m₃)
    {s : Fin ED.n} {Yb : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} (hYb : Yb ∈ Hgen QM.T)
    (hint : ∀ a, S3.PV.val (S3.PV.φ (S3.PV.ι (Yb a))) ≤ 1) (hnot : ED.lam s (toBar Yb) ∉ O) :
    ∀ h ∈ Hgen QM.T, (g⁻¹ : Gal m₁ m₂ m₃) (ED.lam s (toBar h)) = ED.lam i₀ (toBar h) := by
  obtain ⟨t, ht⟩ := QInt.conj_perm ED hd (g⁻¹ : Gal m₁ m₂ m₃) s
  by_cases hti : t = i₀
  · subst hti; exact ht
  · exfalso
    apply hnot
    rw [hg, ht Yb hYb, mem_Och]
    exact chart_int QM SD ED hd i₀ hpol hti hYb hint

end Sep

end S45

end Circle
