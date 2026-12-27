import P.S45.ChartOneBranchAux
import P.S45.ChartOneZ1
import P.S45.ChartOneGlue
import P.S45.ChartOneConst

/-!
# S45/ChartOneBranch — `ChartCurveBranch` from `GraphPt`, `PathBranch`, `HomExists`, (A) and (B)

`chartCurveBranch_of`. Construction, for a curve with generic end point:
1. enlarge `f` by the inverses of `λ_u(Y) − λ_{u'}(Y)` for distinguishing polynomial kernel fields
   (`exists_field_ne`) and close under `Gal(K̄/K)` (`galClos`);
2. near `s = 0` every point of the curve is good: off the branch loci (`eventually_ne_of_z1`), maximal rank
   (`CurveKerMax`), `ν(k(s)) ≠ 0`;
3. a branch homomorphism at one point (`HomExists`) continues along `(0, ε']` (`curveHom_of_path`);
4. `GraphPt` gives at every point an index `u` of the orbit of `sℓ` for which `λ_u` is the chart eigenform; distinct
   indices are locally exclusive (continuity, `kernel_of_field`, the distinguishing fields), so one `u` serves
   the whole curve (`index_const`);
5. twisting by `σ` with `σ ∘ λ_{s₀} = λ_u` (orbit) gives homomorphisms under which `λ_{s₀}` is the chart
   eigenform on the values of polynomial kernel fields; (B) gives the span.
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

open S3

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kz" => Kzx m₁ m₂ m₃

/-- the field `Ỹ` of a polynomial vector -/
abbrev fieldBar (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Idx m₁ m₂ m₃ → 𝕂 :=
  toBar fun a => algebraMap _ Kz (Y a)

set_option maxHeartbeats 8000000 in
/-- **`ChartCurveBranch` from `GraphPt`, `PathBranch`, `HomExists`, `CurveKerMax` and `PtJointSpan`** -/
theorem chartCurveBranch_of (hHol : HolFDeriv) (hHom : HomExists m₁ m₂ m₃) (hPath : PathBranch m₁ m₂ m₃)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (ED : EigenData MM.T) (sℓ : Fin ED.n)
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (s₀ : Fin ED.n) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (hA : CurveKerMax MM.T G) {k : ℕ} (f : Fin k → 𝕂) (hzi : (zF 𝕂 MM.T)⁻¹ ∈ specAlg f)
    (hlam : ∀ s a, lamC ED s a ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f) (hB : PtJointSpan MM.T G ED s₀ f hlam b hb) :
    ChartCurveBranch MM.T G f b hb := by
  classical
  have hn := nonempty3_of_MM MM
  -- distinguishing fields and the enlarged family
  set Yd : Fin ED.n → Fin ED.n → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ := fun u u' =>
    if h : u ≠ u' then Classical.choose (exists_field_ne ED h) else 0 with hYd
  have hYdK : ∀ u u', u ≠ u' → PolyKernelField MM.T (Yd u u') := fun u u' h => by
    simp only [hYd, dif_pos h]; exact (Classical.choose_spec (exists_field_ne ED h)).1
  have hYdne : ∀ u u', u ≠ u' →
      ED.lam u (fieldBar (Yd u u')) - ED.lam u' (fieldBar (Yd u u')) ≠ 0 := fun u u' h => by
    simp only [hYd, dif_pos h]; exact sub_ne_zero.2 (Classical.choose_spec (exists_field_ne ED h)).2
  set rr : Fin ED.n → Fin ED.n → 𝕂 := fun u u' =>
    ED.lam u (fieldBar (Yd u u')) - ED.lam u' (fieldBar (Yd u u'))
  set L₁ : List 𝕂 := List.ofFn f ++ (List.ofFn fun u => List.ofFn fun u' => (rr u u')⁻¹).flatten
  set F := listFam (galClos (listFam L₁))
  have hL₁F : ∀ x ∈ L₁, x ∈ specAlg F := fun x hx => by
    obtain ⟨j, rfl⟩ := List.get_of_mem hx
    exact mem_specAlg_listFam (mem_galClos (listFam L₁) j)
  have hfF : ∀ i, f i ∈ specAlg F := fun i =>
    hL₁F _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩))
  have hle : specAlg f ≤ specAlg F := specAlg_le hfF
  have hziF : (zF 𝕂 MM.T)⁻¹ ∈ specAlg F := hle hzi
  have hlamF : ∀ s a, lamC ED s a ∈ specAlg F := fun s a => hle (hlam s a)
  have hrinv : ∀ u u', (rr u u')⁻¹ ∈ specAlg F := fun u u' =>
    hL₁F _ (List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨u, rfl⟩,
      List.mem_ofFn.2 ⟨u', rfl⟩⟩))
  have hrr : ∀ u u', rr u u' ∈ specAlg F := fun u u' =>
    sub_mem (lam_field_mem ED hlamF u _) (lam_field_mem ED hlamF u' _)
  -- the polynomials
  obtain ⟨cP, hcP, HP⟩ := curveHom_of_path hPath F
  obtain ⟨cH, hcH, HH⟩ := hHom F
  obtain ⟨cZ, hcZ, HZ⟩ := hGP G hG hsep
  obtain ⟨cA, hcA, HA⟩ := hA
  obtain ⟨cB, hcB, HBt⟩ := hB
  obtain ⟨dP, hdP, DP⟩ := eventually_ne_of_z1 cP hcP
  obtain ⟨dH, hdH, DH⟩ := eventually_ne_of_z1 cH hcH
  obtain ⟨dZ, hdZ, DZ⟩ := eventually_ne_of_z1 cZ hcZ
  obtain ⟨dB, hdB, DB⟩ := eventually_ne_of_z1 cB hcB
  refine ⟨cA * dP * dH * dZ * dB * uPoly m₁ m₂ m₃,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcA hdP) hdH) hdZ) hdB) (uPoly_ne hn), ?_⟩
  intro v kc ε₀ hε₀ hkc hcurve hx₀
  simp only [map_mul] at hx₀
  obtain ⟨⟨⟨⟨⟨hxA, hxP⟩, hxH⟩, hxZ⟩, hxB⟩, hxU⟩ :=
    (⟨⟨⟨⟨⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul hx₀)))),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul hx₀))))⟩,
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx₀)))⟩,
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx₀))⟩,
      right_ne_zero_of_mul (left_ne_zero_of_mul hx₀)⟩, right_ne_zero_of_mul hx₀⟩ :
      ((((MvPolynomial.eval (v + kc 0) cA ≠ 0 ∧ MvPolynomial.eval (v + kc 0) dP ≠ 0) ∧
        MvPolynomial.eval (v + kc 0) dH ≠ 0) ∧ MvPolynomial.eval (v + kc 0) dZ ≠ 0) ∧
        MvPolynomial.eval (v + kc 0) dB ≠ 0) ∧ MvPolynomial.eval (v + kc 0) (uPoly m₁ m₂ m₃) ≠ 0)
  set γ := chartCurve MM.T G v kc
  set x₀ := v + kc 0
  -- the chart box along the curve
  have hmid : G.Pt ((ε₀ / 2 : ℝ) : ℂ) v := (hcurve _ ⟨half_pos hε₀, half_lt_self hε₀⟩).1
  have hvE : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := hmid.2.2.1
  have hbox : ∀ s ∈ Set.Ico (0 : ℝ) ε₀, ((s : ℂ), v) ∈ box G := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · subst h0; exact (mem_box_iff G _).2 ⟨by simpa using hG.2.1, hmid.2.2.2⟩
    · exact pt_mem_box G (hcurve s ⟨hpos, hs.2⟩).1
  have hv0box : ((0 : ℂ), v) ∈ box G := by simpa using hbox 0 ⟨le_rfl, hε₀⟩
  have hγc : ContinuousOn γ (Set.Ico 0 ε₀) := chartCurve_continuousOn hG hbox hkc
  have hγ0 : γ 0 = fun o => Option.elim o 1 x₀ := by
    funext o; rcases o with _ | a
    · simp [γ, chartCurve]
    · simp [γ, chartCurve, shiftV, FocalChart.y, x₀]
  have hIco : Set.Ico (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hε₀) Set.Ioo_subset_Ico_self
  have hlim : Tendsto γ (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 x₀) := by
    have := ((hγc 0 ⟨le_rfl, hε₀⟩).mono_of_mem_nhdsWithin hIco).tendsto
    rwa [hγ0] at this
  have hz1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s none ≠ 1 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    show Complex.exp (s : ℂ) ≠ 1
    rw [← Complex.ofReal_exp]
    have hs' : (0 : ℝ) < s := hs
    have h1 : 1 < Real.exp s := by have := Real.add_one_lt_exp (ne_of_gt hs'); linarith
    exact fun h => h1.ne' (Complex.ofReal_injective (by simpa using h))
  have hkcw : ContinuousWithinAt kc (Set.Ioi 0) 0 :=
    (hkc 0 ⟨le_rfl, hε₀⟩).mono_of_mem_nhdsWithin hIco
  -- good points near `0`
  obtain ⟨εA, hεA, hAker⟩ := HA v kc ε₀ hε₀ hkc hcurve hxA
  have hnu0 : ∀ i, ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), G.nu (s : ℂ) v (kc s) i ≠ 0 := by
    intro i
    have h := (cwa_nu hHol hG hv0box hkcw i).tendsto
    refine h.eventually_ne ?_
    have e : G.nu ((0 : ℝ) : ℂ) v (kc 0) i = listSum i x₀ := by
      have : listSum i v = 0 := (Submodule.mem_iInf _).mp hvE i
      simp [FocalChart.nu, x₀, map_add, this]
    rw [e]
    intro h0
    rw [eval_uPoly] at hxU
    exact hxU (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hgood : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 ε₀ ∧ s < εA ∧
      MvPolynomial.eval (γ s) cP ≠ 0 ∧ MvPolynomial.eval (γ s) cH ≠ 0 ∧
      MvPolynomial.eval (γ s) cZ ≠ 0 ∧ MvPolynomial.eval (γ s) cB ≠ 0 ∧ ∀ i, G.nu (s : ℂ) v (kc s) i ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hε₀, Ioo_mem_nhdsGT hεA, DP γ x₀ hlim hz1 hxP, DH γ x₀ hlim hz1 hxH,
      DZ γ x₀ hlim hz1 hxZ, DB γ x₀ hlim hz1 hxB, Filter.eventually_all.2 hnu0] with s h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2.2, h3, h4, h5, h6, h7⟩
  obtain ⟨ε₁, hε₁, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hgood
  set ε' := ε₁ / 2
  have hε' : 0 < ε' := half_pos hε₁
  have hIoc : ∀ s ∈ Set.Ioc 0 ε', s ∈ Set.Ioo 0 ε₁ := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 (half_lt_self hε₁)⟩
  have good : ∀ s ∈ Set.Ioc 0 ε', _ := fun s hs => hsub (hIoc s hs)
  have hε'0 : ε' < ε₀ := lt_of_le_of_lt (le_refl ε') (good ε' ⟨hε', le_rfl⟩).1.2
  -- a branch homomorphism along the curve
  obtain ⟨ψ₀, hψ₀⟩ := HH (γ ε') (good ε' ⟨hε', le_rfl⟩).2.2.2.1
  obtain ⟨H''⟩ := HP γ ε' hε'
    (hγc.mono fun s hs => ⟨hs.1.le, lt_of_le_of_lt hs.2 hε'0⟩) (fun s hs => (good s hs).2.2.1) ψ₀ hψ₀
  have hIooIoc : ∀ s ∈ Set.Ioo 0 ε', s ∈ Set.Ioc 0 ε' := fun s hs => ⟨hs.1, hs.2.le⟩
  -- the data at a good point
  have hPt : ∀ s ∈ Set.Ioo 0 ε', G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker MM.T s v := fun s hs =>
    hcurve s (good s (hIooIoc s hs)).1
  have hker : ∀ s ∈ Set.Ioo 0 ε', ∀ h, MM.T.Lt s (G.y s v + kc s) *ᵥ h = 0 ↔
      ∃ h₀ ∈ G.H0 MM.T s v, ∃ c : ℂ, h = h₀ + c • kc s := fun s hs =>
    hAker s ⟨hs.1, (good s (hIooIoc s hs)).2.1⟩
  have hptOf : ∀ s : ℝ, S3.GPt.ptOf MM.T s (G.y s v + kc s) = γ s := fun s => rfl
  -- matched indices
  let M : {u // u ∈ S3.O15.orbitSet ED sℓ} → ℝ → Prop := fun u s =>
    ∀ h₀ ∈ G.H0 MM.T s v, ∀ β : ℂ,
      ∑ a, lamV ED hlamF (H''.hom s) u.1 a * S3.G16.Zt MM.T s (h₀ + β • kc s) a = β
  have hcov : ∀ s ∈ Set.Ioo 0 ε', ∃ u, M u s := by
    intro s hs
    have hg := good s (hIooIoc s hs)
    obtain ⟨u, hu, hmu⟩ := HZ s v (kc s) (hPt s hs).1 (hPt s hs).2 hg.2.2.2.2.2.2 (hker s hs)
      (by rw [hptOf]; exact hg.2.2.2.2.1) (lamV ED hlamF (H''.hom s))
      (by rw [hptOf]; exact branchVal_of_hom ED hlamF (H''.hom s) (H''.coord s hs))
    exact ⟨⟨u, hu⟩, hmu⟩
  -- the key identity: a matched index takes the chart value on the distinguishing fields
  set Bv : Fin ED.n → Fin ED.n → ℝ → ℂ := fun u u' s =>
    G.nu s v (shiftV MM.T (-(s : ℂ)) (fun a => MvPolynomial.eval (γ s) (Yd u u' a))) 0 / G.nu s v (kc s) 0
  have hkey : ∀ s ∈ Set.Ioo 0 ε', ∀ (w : {u // u ∈ S3.O15.orbitSet ED sℓ}) (u u' : Fin ED.n), u ≠ u' → M w s →
      H''.hom s ⟨_, lam_field_mem ED hlamF w.1 (Yd u u')⟩ = Bv u u' s := by
    intro s hs w u u' huu hw
    have hg := good s (hIooIoc s hs)
    have hK := kernel_of_field (H''.hom s) (H''.coord s hs) hziF (hYdK u u' huu)
    have hL := lt_kernel_of_contract MM.T s (G.y s v + kc s) _ hK
    obtain ⟨h₀, hh₀, c, hc⟩ := (hker s hs _).1 hL
    have hY : ∀ a, MvPolynomial.eval (γ s) (Yd u u' a) = S3.G16.Zt MM.T s (h₀ + c • kc s) a := by
      intro a
      have := congrFun hc a
      simp only [shiftV, S3.G16.Zt] at this ⊢
      rw [← this, ← mul_assoc, ← Complex.exp_add]; simp
    rw [pv_lam_field (H''.hom s) (H''.coord s hs) ED hlamF w.1 (Yd u u')]
    simp only [hY]
    rw [hw h₀ hh₀ c]
    have hν0 : G.nu s v h₀ = 0 := hh₀.2
    have hsh : shiftV MM.T (-(s : ℂ)) (fun a => MvPolynomial.eval (γ s) (Yd u u' a)) = h₀ + c • kc s := by
      funext a; simp only [shiftV]; rw [hY a]; simp only [S3.G16.Zt]; rw [← mul_assoc, ← Complex.exp_add]; simp
    show c = G.nu s v (shiftV MM.T (-(s : ℂ)) _) 0 / G.nu s v (kc s) 0
    rw [hsh, ← nuL_apply, map_add, map_smul, nuL_apply, nuL_apply, hν0]
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_add]
    rw [mul_div_assoc, div_self (hg.2.2.2.2.2.2 0), mul_one]
  -- local exclusion
  have hexcl : ∀ s₁ ∈ Set.Ioo 0 ε', ∀ u, M u s₁ → ∀ u', u' ≠ u → ∀ᶠ s in 𝓝 s₁, ¬ M u' s := by
    intro s₁ hs₁ u hu u' huu'
    have hne : u.1 ≠ u'.1 := fun h => huu' (Subtype.ext h.symm)
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    simp only [not_not] at hcon
    have hIoo : ∀ᶠ s in 𝓝 s₁, s ∈ Set.Ioo 0 ε' := Ioo_mem_nhds hs₁.1 hs₁.2
    have hfreq : ∃ᶠ s in 𝓝 s₁, H''.hom s ⟨_, lam_field_mem ED hlamF u'.1 (Yd u.1 u'.1)⟩ = Bv u.1 u'.1 s :=
      (hcon.and_eventually hIoo).mono fun s ⟨hm, hs⟩ => hkey s hs u' u.1 u'.1 hne hm
    have hA' : ContinuousAt (fun s => H''.hom s ⟨_, lam_field_mem ED hlamF u'.1 (Yd u.1 u'.1)⟩) s₁ :=
      (H''.cont _ s₁ hs₁).continuousAt (Ioo_mem_nhds hs₁.1 hs₁.2)
    have hγa : ContinuousAt γ s₁ := (hγc s₁ ⟨hs₁.1.le, lt_of_lt_of_le hs₁.2 hε'0.le⟩).continuousAt
      (Ico_mem_nhds hs₁.1 (lt_of_lt_of_le hs₁.2 hε'0.le))
    have hbox₁ : ((s₁ : ℂ), v) ∈ box G := hbox s₁ ⟨hs₁.1.le, lt_of_lt_of_le hs₁.2 hε'0.le⟩
    have hwY : ContinuousAt (fun s : ℝ => shiftV MM.T (-(s : ℂ)) (fun a => MvPolynomial.eval (γ s) (Yd u.1 u'.1 a)))
        s₁ := by
      refine continuousAt_pi.2 fun a => ?_
      simp only [shiftV]
      exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).mul continuous_const)).continuousAt).mul
        ((MvPolynomial.continuous_eval _).continuousAt.comp hγa)
    have hkca : ContinuousAt kc s₁ := (hkc s₁ ⟨hs₁.1.le, lt_of_lt_of_le hs₁.2 hε'0.le⟩).continuousAt
      (Ico_mem_nhds hs₁.1 (lt_of_lt_of_le hs₁.2 hε'0.le))
    have hBc : ContinuousAt (Bv u.1 u'.1) s₁ :=
      (ca_nu hHol hG hbox₁ hwY 0).div (ca_nu hHol hG hbox₁ hkca 0) ((good s₁ (hIooIoc s₁ hs₁)).2.2.2.2.2.2 0)
    have heq := tendsto_nhds_unique_of_frequently_eq hA' hBc hfreq
    beta_reduce at heq
    have heq' := hkey s₁ hs₁ u u.1 u'.1 hne hu
    -- `ψ(r) = 0`, but `r` is a unit of the subalgebra
    have hr0 : H''.hom s₁ ⟨rr u.1 u'.1, hrr u.1 u'.1⟩ = 0 := by
      have e : (⟨rr u.1 u'.1, hrr u.1 u'.1⟩ : specAlg F) =
          ⟨_, lam_field_mem ED hlamF u.1 (Yd u.1 u'.1)⟩ - ⟨_, lam_field_mem ED hlamF u'.1 (Yd u.1 u'.1)⟩ :=
        Subtype.ext rfl
      rw [e, map_sub, heq', heq, sub_self]
    have hone : H''.hom s₁ ⟨rr u.1 u'.1, hrr u.1 u'.1⟩ * H''.hom s₁ ⟨_, hrinv u.1 u'.1⟩ = 1 := by
      rw [← map_mul, ← map_one (H''.hom s₁)]
      congr 1
      exact Subtype.ext (mul_inv_cancel₀ (hYdne u.1 u'.1 hne))
    rw [hr0, zero_mul] at hone
    exact zero_ne_one hone
  obtain ⟨u, hu⟩ := index_const hε' M hcov hexcl
  -- the twist
  have hus₀ : u.1 ∈ S3.O15.orbitSet ED s₀ := S3.O15.orbit_trans (S3.O15.orbit_symm hs₀) u.2
  obtain ⟨σ, hσ⟩ := hus₀
  let hom : ℝ → (specAlg f →ₐ[ℂ] ℂ) := fun s => restrictHom hfF (twistHom (H''.hom s) σ)
  have hcoord : ∀ s ∈ Set.Ioo 0 ε', ∀ o, hom s ⟨gco o, gco_mem f o⟩ = γ s o := by
    intro s hs o
    show twistHom (H''.hom s) σ ⟨gco o, _⟩ = _
    rw [twistHom_gco]; exact H''.coord s hs o
  have hcont : ∀ r' : specAlg f, ContinuousOn (fun s => hom s r') (Set.Ioo 0 ε') := fun r' =>
    H''.cont ⟨σ r'.1, gal_mem_specAlg (listFam L₁) σ (hle r'.2)⟩
  refine ⟨ε', ⟨hε', hε'0.le⟩, ⟨hom, hcoord, hcont⟩, fun s hs h hh => ?_⟩
  have hg := good s (hIooIoc s hs)
  refine HBt s v (kc s) (hPt s hs).1 (hPt s hs).2 hg.2.2.2.2.2.2 (hker s hs)
    (by rw [hptOf]; exact hg.2.2.2.2.2.1) (hom s) (by rw [hptOf]; exact hcoord s hs) ?_ h hh
  intro Y hY h₀ hh₀ β hYp
  rw [hptOf] at hYp ⊢
  -- the twisted homomorphism on `F`
  set φ' := twistHom (H''.hom s) σ
  have hφ' : ∀ o, φ' ⟨gco o, gco_mem F o⟩ = γ s o := fun o => by rw [twistHom_gco]; exact H''.coord s hs o
  have h1 := pv_lam_field φ' hφ' ED hlamF s₀ Y (lam_field_mem ED hlamF s₀ Y)
  have h2 : φ' ⟨_, lam_field_mem ED hlamF s₀ Y⟩ = H''.hom s ⟨_, lam_field_mem ED hlamF u.1 Y⟩ := by
    rw [twistHom_apply]; congr 1; exact Subtype.ext (hσ _ hY).symm
  have h3 := pv_lam_field (H''.hom s) (H''.coord s hs) ED hlamF u.1 Y (lam_field_mem ED hlamF u.1 Y)
  have h4 : ∑ a, lamV ED hlamF (H''.hom s) u.1 a * MvPolynomial.eval (γ s) (Y a) = β := by
    simp only [hYp]; exact hu s hs h₀ hh₀ β
  show ∑ a, lamV ED hlamF φ' s₀ a * MvPolynomial.eval (γ s) (Y a) = β
  rw [← h1, h2, h3, h4]

set_option maxHeartbeats 8000000 in
/-- **`ChartCurveBranchG` from `GraphPt`, `PathBranch`, `HomExists`, `CurveKerMax` and `PtJointSpan`** -/
theorem chartCurveBranchG_of {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (hHol : HolFDeriv) (hHom : HomExists m₁ m₂ m₃) (hPath : PathBranch m₁ m₂ m₃)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (ED : EigenData MM.T) (sℓ : Fin ED.n)
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (s₀ : Fin ED.n) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (hA : CurveKerMaxG Φ MM.T G) {k : ℕ} (f : Fin k → 𝕂) (hzi : (zF 𝕂 MM.T)⁻¹ ∈ specAlg f)
    (hlam : ∀ s a, lamC ED s a ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f) (hB : PtJointSpanG Φ MM.T G ED s₀ f hlam b hb) :
    ChartCurveBranchG Φ MM.T G f b hb := by
  classical
  have hn := nonempty3_of_MM MM
  -- distinguishing fields and the enlarged family
  set Yd : Fin ED.n → Fin ED.n → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ := fun u u' =>
    if h : u ≠ u' then Classical.choose (exists_field_ne ED h) else 0 with hYd
  have hYdK : ∀ u u', u ≠ u' → PolyKernelField MM.T (Yd u u') := fun u u' h => by
    simp only [hYd, dif_pos h]; exact (Classical.choose_spec (exists_field_ne ED h)).1
  have hYdne : ∀ u u', u ≠ u' →
      ED.lam u (fieldBar (Yd u u')) - ED.lam u' (fieldBar (Yd u u')) ≠ 0 := fun u u' h => by
    simp only [hYd, dif_pos h]; exact sub_ne_zero.2 (Classical.choose_spec (exists_field_ne ED h)).2
  set rr : Fin ED.n → Fin ED.n → 𝕂 := fun u u' =>
    ED.lam u (fieldBar (Yd u u')) - ED.lam u' (fieldBar (Yd u u'))
  set L₁ : List 𝕂 := List.ofFn f ++ (List.ofFn fun u => List.ofFn fun u' => (rr u u')⁻¹).flatten
  set F := listFam (galClos (listFam L₁))
  have hL₁F : ∀ x ∈ L₁, x ∈ specAlg F := fun x hx => by
    obtain ⟨j, rfl⟩ := List.get_of_mem hx
    exact mem_specAlg_listFam (mem_galClos (listFam L₁) j)
  have hfF : ∀ i, f i ∈ specAlg F := fun i =>
    hL₁F _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩))
  have hle : specAlg f ≤ specAlg F := specAlg_le hfF
  have hziF : (zF 𝕂 MM.T)⁻¹ ∈ specAlg F := hle hzi
  have hlamF : ∀ s a, lamC ED s a ∈ specAlg F := fun s a => hle (hlam s a)
  have hrinv : ∀ u u', (rr u u')⁻¹ ∈ specAlg F := fun u u' =>
    hL₁F _ (List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨u, rfl⟩,
      List.mem_ofFn.2 ⟨u', rfl⟩⟩))
  have hrr : ∀ u u', rr u u' ∈ specAlg F := fun u u' =>
    sub_mem (lam_field_mem ED hlamF u _) (lam_field_mem ED hlamF u' _)
  -- the polynomials
  obtain ⟨cP, hcP, HP⟩ := curveHom_of_path hPath F
  obtain ⟨cH, hcH, HH⟩ := hHom F
  obtain ⟨cZ, hcZ, HZ⟩ := hGP G hG hsep
  obtain ⟨cA, hcA, HA⟩ := hA
  obtain ⟨cB, hcB, HBt⟩ := hB
  obtain ⟨dP, hdP, DP⟩ := eventually_ne_of_z1 cP hcP
  obtain ⟨dH, hdH, DH⟩ := eventually_ne_of_z1 cH hcH
  obtain ⟨dZ, hdZ, DZ⟩ := eventually_ne_of_z1 cZ hcZ
  obtain ⟨dB, hdB, DB⟩ := eventually_ne_of_z1 cB hcB
  refine ⟨cA * dP * dH * dZ * dB * uPoly m₁ m₂ m₃,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcA hdP) hdH) hdZ) hdB) (uPoly_ne hn), ?_⟩
  intro v kc ε₀ hε₀ hkc hcurve hΦc hx₀
  simp only [map_mul] at hx₀
  obtain ⟨⟨⟨⟨⟨hxA, hxP⟩, hxH⟩, hxZ⟩, hxB⟩, hxU⟩ :=
    (⟨⟨⟨⟨⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul hx₀)))),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul hx₀))))⟩,
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx₀)))⟩,
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx₀))⟩,
      right_ne_zero_of_mul (left_ne_zero_of_mul hx₀)⟩, right_ne_zero_of_mul hx₀⟩ :
      ((((MvPolynomial.eval (v + kc 0) cA ≠ 0 ∧ MvPolynomial.eval (v + kc 0) dP ≠ 0) ∧
        MvPolynomial.eval (v + kc 0) dH ≠ 0) ∧ MvPolynomial.eval (v + kc 0) dZ ≠ 0) ∧
        MvPolynomial.eval (v + kc 0) dB ≠ 0) ∧ MvPolynomial.eval (v + kc 0) (uPoly m₁ m₂ m₃) ≠ 0)
  set γ := chartCurve MM.T G v kc
  set x₀ := v + kc 0
  -- the chart box along the curve
  have hmid : G.Pt ((ε₀ / 2 : ℝ) : ℂ) v := (hcurve _ ⟨half_pos hε₀, half_lt_self hε₀⟩).1
  have hvE : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := hmid.2.2.1
  have hbox : ∀ s ∈ Set.Ico (0 : ℝ) ε₀, ((s : ℂ), v) ∈ box G := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · subst h0; exact (mem_box_iff G _).2 ⟨by simpa using hG.2.1, hmid.2.2.2⟩
    · exact pt_mem_box G (hcurve s ⟨hpos, hs.2⟩).1
  have hv0box : ((0 : ℂ), v) ∈ box G := by simpa using hbox 0 ⟨le_rfl, hε₀⟩
  have hγc : ContinuousOn γ (Set.Ico 0 ε₀) := chartCurve_continuousOn hG hbox hkc
  have hγ0 : γ 0 = fun o => Option.elim o 1 x₀ := by
    funext o; rcases o with _ | a
    · simp [γ, chartCurve]
    · simp [γ, chartCurve, shiftV, FocalChart.y, x₀]
  have hIco : Set.Ico (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hε₀) Set.Ioo_subset_Ico_self
  have hlim : Tendsto γ (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 x₀) := by
    have := ((hγc 0 ⟨le_rfl, hε₀⟩).mono_of_mem_nhdsWithin hIco).tendsto
    rwa [hγ0] at this
  have hz1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s none ≠ 1 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    show Complex.exp (s : ℂ) ≠ 1
    rw [← Complex.ofReal_exp]
    have hs' : (0 : ℝ) < s := hs
    have h1 : 1 < Real.exp s := by have := Real.add_one_lt_exp (ne_of_gt hs'); linarith
    exact fun h => h1.ne' (Complex.ofReal_injective (by simpa using h))
  have hkcw : ContinuousWithinAt kc (Set.Ioi 0) 0 :=
    (hkc 0 ⟨le_rfl, hε₀⟩).mono_of_mem_nhdsWithin hIco
  -- good points near `0`
  obtain ⟨εA, hεA, hAker⟩ := HA v kc ε₀ hε₀ hkc hcurve hΦc hxA
  have hnu0 : ∀ i, ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), G.nu (s : ℂ) v (kc s) i ≠ 0 := by
    intro i
    have h := (cwa_nu hHol hG hv0box hkcw i).tendsto
    refine h.eventually_ne ?_
    have e : G.nu ((0 : ℝ) : ℂ) v (kc 0) i = listSum i x₀ := by
      have : listSum i v = 0 := (Submodule.mem_iInf _).mp hvE i
      simp [FocalChart.nu, x₀, map_add, this]
    rw [e]
    intro h0
    rw [eval_uPoly] at hxU
    exact hxU (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hgood : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 ε₀ ∧ s < εA ∧
      MvPolynomial.eval (γ s) cP ≠ 0 ∧ MvPolynomial.eval (γ s) cH ≠ 0 ∧
      MvPolynomial.eval (γ s) cZ ≠ 0 ∧ MvPolynomial.eval (γ s) cB ≠ 0 ∧ ∀ i, G.nu (s : ℂ) v (kc s) i ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hε₀, Ioo_mem_nhdsGT hεA, DP γ x₀ hlim hz1 hxP, DH γ x₀ hlim hz1 hxH,
      DZ γ x₀ hlim hz1 hxZ, DB γ x₀ hlim hz1 hxB, Filter.eventually_all.2 hnu0] with s h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2.2, h3, h4, h5, h6, h7⟩
  obtain ⟨ε₁, hε₁, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hgood
  set ε' := ε₁ / 2
  have hε' : 0 < ε' := half_pos hε₁
  have hIoc : ∀ s ∈ Set.Ioc 0 ε', s ∈ Set.Ioo 0 ε₁ := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 (half_lt_self hε₁)⟩
  have good : ∀ s ∈ Set.Ioc 0 ε', _ := fun s hs => hsub (hIoc s hs)
  have hε'0 : ε' < ε₀ := lt_of_le_of_lt (le_refl ε') (good ε' ⟨hε', le_rfl⟩).1.2
  -- a branch homomorphism along the curve
  obtain ⟨ψ₀, hψ₀⟩ := HH (γ ε') (good ε' ⟨hε', le_rfl⟩).2.2.2.1
  obtain ⟨H''⟩ := HP γ ε' hε'
    (hγc.mono fun s hs => ⟨hs.1.le, lt_of_le_of_lt hs.2 hε'0⟩) (fun s hs => (good s hs).2.2.1) ψ₀ hψ₀
  have hIooIoc : ∀ s ∈ Set.Ioo 0 ε', s ∈ Set.Ioc 0 ε' := fun s hs => ⟨hs.1, hs.2.le⟩
  -- the data at a good point
  have hPt : ∀ s ∈ Set.Ioo 0 ε', G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker MM.T s v := fun s hs =>
    hcurve s (good s (hIooIoc s hs)).1
  have hker : ∀ s ∈ Set.Ioo 0 ε', ∀ h, MM.T.Lt s (G.y s v + kc s) *ᵥ h = 0 ↔
      ∃ h₀ ∈ G.H0 MM.T s v, ∃ c : ℂ, h = h₀ + c • kc s := fun s hs =>
    hAker s ⟨hs.1, (good s (hIooIoc s hs)).2.1⟩
  have hptOf : ∀ s : ℝ, S3.GPt.ptOf MM.T s (G.y s v + kc s) = γ s := fun s => rfl
  -- matched indices
  let M : {u // u ∈ S3.O15.orbitSet ED sℓ} → ℝ → Prop := fun u s =>
    ∀ h₀ ∈ G.H0 MM.T s v, ∀ β : ℂ,
      ∑ a, lamV ED hlamF (H''.hom s) u.1 a * S3.G16.Zt MM.T s (h₀ + β • kc s) a = β
  have hcov : ∀ s ∈ Set.Ioo 0 ε', ∃ u, M u s := by
    intro s hs
    have hg := good s (hIooIoc s hs)
    obtain ⟨u, hu, hmu⟩ := HZ s v (kc s) (hPt s hs).1 (hPt s hs).2 hg.2.2.2.2.2.2 (hker s hs)
      (by rw [hptOf]; exact hg.2.2.2.2.1) (lamV ED hlamF (H''.hom s))
      (by rw [hptOf]; exact branchVal_of_hom ED hlamF (H''.hom s) (H''.coord s hs))
    exact ⟨⟨u, hu⟩, hmu⟩
  -- the key identity: a matched index takes the chart value on the distinguishing fields
  set Bv : Fin ED.n → Fin ED.n → ℝ → ℂ := fun u u' s =>
    G.nu s v (shiftV MM.T (-(s : ℂ)) (fun a => MvPolynomial.eval (γ s) (Yd u u' a))) 0 / G.nu s v (kc s) 0
  have hkey : ∀ s ∈ Set.Ioo 0 ε', ∀ (w : {u // u ∈ S3.O15.orbitSet ED sℓ}) (u u' : Fin ED.n), u ≠ u' → M w s →
      H''.hom s ⟨_, lam_field_mem ED hlamF w.1 (Yd u u')⟩ = Bv u u' s := by
    intro s hs w u u' huu hw
    have hg := good s (hIooIoc s hs)
    have hK := kernel_of_field (H''.hom s) (H''.coord s hs) hziF (hYdK u u' huu)
    have hL := lt_kernel_of_contract MM.T s (G.y s v + kc s) _ hK
    obtain ⟨h₀, hh₀, c, hc⟩ := (hker s hs _).1 hL
    have hY : ∀ a, MvPolynomial.eval (γ s) (Yd u u' a) = S3.G16.Zt MM.T s (h₀ + c • kc s) a := by
      intro a
      have := congrFun hc a
      simp only [shiftV, S3.G16.Zt] at this ⊢
      rw [← this, ← mul_assoc, ← Complex.exp_add]; simp
    rw [pv_lam_field (H''.hom s) (H''.coord s hs) ED hlamF w.1 (Yd u u')]
    simp only [hY]
    rw [hw h₀ hh₀ c]
    have hν0 : G.nu s v h₀ = 0 := hh₀.2
    have hsh : shiftV MM.T (-(s : ℂ)) (fun a => MvPolynomial.eval (γ s) (Yd u u' a)) = h₀ + c • kc s := by
      funext a; simp only [shiftV]; rw [hY a]; simp only [S3.G16.Zt]; rw [← mul_assoc, ← Complex.exp_add]; simp
    show c = G.nu s v (shiftV MM.T (-(s : ℂ)) _) 0 / G.nu s v (kc s) 0
    rw [hsh, ← nuL_apply, map_add, map_smul, nuL_apply, nuL_apply, hν0]
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_add]
    rw [mul_div_assoc, div_self (hg.2.2.2.2.2.2 0), mul_one]
  -- local exclusion
  have hexcl : ∀ s₁ ∈ Set.Ioo 0 ε', ∀ u, M u s₁ → ∀ u', u' ≠ u → ∀ᶠ s in 𝓝 s₁, ¬ M u' s := by
    intro s₁ hs₁ u hu u' huu'
    have hne : u.1 ≠ u'.1 := fun h => huu' (Subtype.ext h.symm)
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    simp only [not_not] at hcon
    have hIoo : ∀ᶠ s in 𝓝 s₁, s ∈ Set.Ioo 0 ε' := Ioo_mem_nhds hs₁.1 hs₁.2
    have hfreq : ∃ᶠ s in 𝓝 s₁, H''.hom s ⟨_, lam_field_mem ED hlamF u'.1 (Yd u.1 u'.1)⟩ = Bv u.1 u'.1 s :=
      (hcon.and_eventually hIoo).mono fun s ⟨hm, hs⟩ => hkey s hs u' u.1 u'.1 hne hm
    have hA' : ContinuousAt (fun s => H''.hom s ⟨_, lam_field_mem ED hlamF u'.1 (Yd u.1 u'.1)⟩) s₁ :=
      (H''.cont _ s₁ hs₁).continuousAt (Ioo_mem_nhds hs₁.1 hs₁.2)
    have hγa : ContinuousAt γ s₁ := (hγc s₁ ⟨hs₁.1.le, lt_of_lt_of_le hs₁.2 hε'0.le⟩).continuousAt
      (Ico_mem_nhds hs₁.1 (lt_of_lt_of_le hs₁.2 hε'0.le))
    have hbox₁ : ((s₁ : ℂ), v) ∈ box G := hbox s₁ ⟨hs₁.1.le, lt_of_lt_of_le hs₁.2 hε'0.le⟩
    have hwY : ContinuousAt (fun s : ℝ => shiftV MM.T (-(s : ℂ)) (fun a => MvPolynomial.eval (γ s) (Yd u.1 u'.1 a)))
        s₁ := by
      refine continuousAt_pi.2 fun a => ?_
      simp only [shiftV]
      exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).mul continuous_const)).continuousAt).mul
        ((MvPolynomial.continuous_eval _).continuousAt.comp hγa)
    have hkca : ContinuousAt kc s₁ := (hkc s₁ ⟨hs₁.1.le, lt_of_lt_of_le hs₁.2 hε'0.le⟩).continuousAt
      (Ico_mem_nhds hs₁.1 (lt_of_lt_of_le hs₁.2 hε'0.le))
    have hBc : ContinuousAt (Bv u.1 u'.1) s₁ :=
      (ca_nu hHol hG hbox₁ hwY 0).div (ca_nu hHol hG hbox₁ hkca 0) ((good s₁ (hIooIoc s₁ hs₁)).2.2.2.2.2.2 0)
    have heq := tendsto_nhds_unique_of_frequently_eq hA' hBc hfreq
    beta_reduce at heq
    have heq' := hkey s₁ hs₁ u u.1 u'.1 hne hu
    -- `ψ(r) = 0`, but `r` is a unit of the subalgebra
    have hr0 : H''.hom s₁ ⟨rr u.1 u'.1, hrr u.1 u'.1⟩ = 0 := by
      have e : (⟨rr u.1 u'.1, hrr u.1 u'.1⟩ : specAlg F) =
          ⟨_, lam_field_mem ED hlamF u.1 (Yd u.1 u'.1)⟩ - ⟨_, lam_field_mem ED hlamF u'.1 (Yd u.1 u'.1)⟩ :=
        Subtype.ext rfl
      rw [e, map_sub, heq', heq, sub_self]
    have hone : H''.hom s₁ ⟨rr u.1 u'.1, hrr u.1 u'.1⟩ * H''.hom s₁ ⟨_, hrinv u.1 u'.1⟩ = 1 := by
      rw [← map_mul, ← map_one (H''.hom s₁)]
      congr 1
      exact Subtype.ext (mul_inv_cancel₀ (hYdne u.1 u'.1 hne))
    rw [hr0, zero_mul] at hone
    exact zero_ne_one hone
  obtain ⟨u, hu⟩ := index_const hε' M hcov hexcl
  -- the twist
  have hus₀ : u.1 ∈ S3.O15.orbitSet ED s₀ := S3.O15.orbit_trans (S3.O15.orbit_symm hs₀) u.2
  obtain ⟨σ, hσ⟩ := hus₀
  let hom : ℝ → (specAlg f →ₐ[ℂ] ℂ) := fun s => restrictHom hfF (twistHom (H''.hom s) σ)
  have hcoord : ∀ s ∈ Set.Ioo 0 ε', ∀ o, hom s ⟨gco o, gco_mem f o⟩ = γ s o := by
    intro s hs o
    show twistHom (H''.hom s) σ ⟨gco o, _⟩ = _
    rw [twistHom_gco]; exact H''.coord s hs o
  have hcont : ∀ r' : specAlg f, ContinuousOn (fun s => hom s r') (Set.Ioo 0 ε') := fun r' =>
    H''.cont ⟨σ r'.1, gal_mem_specAlg (listFam L₁) σ (hle r'.2)⟩
  refine ⟨ε', ⟨hε', hε'0.le⟩, ⟨hom, hcoord, hcont⟩, fun s hs h hh => ?_⟩
  have hg := good s (hIooIoc s hs)
  refine HBt s v (kc s) (hPt s hs).1 (hΦc s hg.1) (hPt s hs).2 hg.2.2.2.2.2.2 (hker s hs)
    (by rw [hptOf]; exact hg.2.2.2.2.2.1) (hom s) (by rw [hptOf]; exact hcoord s hs) ?_ h hh
  intro Y hY h₀ hh₀ β hYp
  rw [hptOf] at hYp ⊢
  -- the twisted homomorphism on `F`
  set φ' := twistHom (H''.hom s) σ
  have hφ' : ∀ o, φ' ⟨gco o, gco_mem F o⟩ = γ s o := fun o => by rw [twistHom_gco]; exact H''.coord s hs o
  have h1 := pv_lam_field φ' hφ' ED hlamF s₀ Y (lam_field_mem ED hlamF s₀ Y)
  have h2 : φ' ⟨_, lam_field_mem ED hlamF s₀ Y⟩ = H''.hom s ⟨_, lam_field_mem ED hlamF u.1 Y⟩ := by
    rw [twistHom_apply]; congr 1; exact Subtype.ext (hσ _ hY).symm
  have h3 := pv_lam_field (H''.hom s) (H''.coord s hs) ED hlamF u.1 Y (lam_field_mem ED hlamF u.1 Y)
  have h4 : ∑ a, lamV ED hlamF (H''.hom s) u.1 a * MvPolynomial.eval (γ s) (Y a) = β := by
    simp only [hYp]; exact hu s hs h₀ hh₀ β
  show ∑ a, lamV ED hlamF φ' s₀ a * MvPolynomial.eval (γ s) (Y a) = β
  rw [← h1, h2, h3, h4]

end S45

end Circle
