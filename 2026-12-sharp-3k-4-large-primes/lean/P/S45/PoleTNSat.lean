import P.S45.G3Expand
import P.S45.PoleTN
import P.S45.PoleSub
import P.S45.Y0Spec

/-!
# S45/PoleTNSat — the clauses of `PolarPairVal0TN` at one datum (item 5.3)

At a κ-compatible datum centred at `ζ^n` (`n + L ≤ ⌊mass·Q⌋`): the chart at `τ ≡ ζ^n` gives the polar shape of
`ε(ψ_Q Y₀)` (residue `ψ g₀`, a unit), of the section's field `ε(fieldX c) = Σ Φ_j φ(b_j)` (residue `G_X`, possibly
`0`) and of `fieldX c + t·ψ_Q Y₀` (residue `G_X + t ψ g₀`, a unit for all `t ∈ {1,2,3}` but at most one), all with
the chart index `i₀` of `chart_common`; `polar_datum_T` moves the three shapes with unit residue to the datum, and
`sub_polar_index` (two values of `t`) gives: one index `s` carries the pole of `Y₀`, and the section's field is
integral at every other index. If a list sum of `c` at `ζ^n` is nonzero, `G_X` is a unit and the section's field has
its pole at `s`. The index lies in `Δ` because `λ_s` vanishes on the positive plane off `Δ` and `Y₀` lies in it.

Main result: **`datum_clauses`**.
-/

open MvPolynomial Finset

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "KT" => Trio.KT m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "Ωc" => S3.PV.Ω m₁ m₂ m₃
local notation "vΩ" => S3.PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
local notation "cΩ" => algebraMap ℂ (S3.PV.Ω m₁ m₂ m₃)

theorem lamΩ_comb {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (x y : Idx m₁ m₂ m₃ → Ωc) (t : Ωc) :
    S3.PV.lamΩ ED s (fun a => x a + t * y a) = S3.PV.lamΩ ED s x + t * S3.PV.lamΩ ED s y := by
  simp only [S3.PV.lamΩ, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem lam_comb {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (x y : Idx m₁ m₂ m₃ → Kb) (t : Kb) :
    ED.lam s (fun a => x a + t * y a) = ED.lam s x + t * ED.lam s y := by
  have : (fun a => x a + t * y a) = x + t • y := by funext a; simp
  rw [this, map_add, map_smul, smul_eq_mul]

/-- among three constants, two give a unit residue -/
theorem two_good {G u : Ωc} (hu : vΩ u = 1) (hG : vΩ G ≤ 1) :
    ∃ t₁ t₂ : ℂ, t₁ ≠ t₂ ∧ vΩ (G + cΩ t₁ * u) = 1 ∧ vΩ (G + cΩ t₂ * u) = 1 := by
  · have hle : ∀ t : ℂ, vΩ (G + cΩ t * u) ≤ 1 := fun t =>
      (Valuation.map_add _ _ _).trans (max_le hG (by rw [map_mul, hu, mul_one]; exact S3.PI.val_algC t))
    have hbad : ∀ t t' : ℂ, t ≠ t' → vΩ (G + cΩ t * u) < 1 → vΩ (G + cΩ t' * u) < 1 → False := by
      intro t t' hne h1 h2
      have e : cΩ (t - t') * u = (G + cΩ t * u) - (G + cΩ t' * u) := by rw [map_sub]; ring
      have h3 : vΩ (cΩ (t - t') * u) < 1 := by
        rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
      rw [map_mul, S3.PII.val_cΩ_ne (sub_ne_zero.2 hne), hu, one_mul] at h3
      exact lt_irrefl _ h3
    have hgood : ∀ t, vΩ (G + cΩ t * u) < 1 ∨ vΩ (G + cΩ t * u) = 1 := fun t => lt_or_eq_of_le (hle t)
    rcases hgood 1 with h1 | h1
    · rcases hgood 2 with h2 | h2
      · exact absurd (hbad 1 2 (by norm_num) h1 h2) id
      · rcases hgood 3 with h3 | h3
        · exact absurd (hbad 1 3 (by norm_num) h1 h3) id
        · exact ⟨2, 3, by norm_num, h2, h3⟩
    · rcases hgood 2 with h2 | h2
      · rcases hgood 3 with h3 | h3
        · exact absurd (hbad 2 3 (by norm_num) h2 h3) id
        · exact ⟨1, 3, by norm_num, h1, h3⟩
      · exact ⟨1, 2, by norm_num, h1, h2⟩

/-- the field of a section lies in the `ℂ(T,x)`-span of `ψ_Q(H)` -/
theorem fieldX_spanT (MM : MatchedMinimum m₁ m₂ m₃) (SD : S3Data MM.T) (Q : ℕ) [NeZero Q] (L dF k : ℕ)
    (hstab : ∀ w ∈ MM.T.GammaSpan SD.Rsp Q S3.IK.cl L dF k,
      (fun a => S3.Orb.σn Q 1 (w a)) ∈ MM.T.GammaSpan SD.Rsp Q S3.IK.cl L dF k)
    (hU : MM.T.posPlane SD.Rsp Q ![true, true, false] L dF k ≤ Hgen MM.T)
    {c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ}
    (hcX : MM.T.fieldX Q S3.IK.cl c ∈ MM.T.GammaSpan SD.Rsp Q S3.IK.cl L dF k) :
    MM.T.fieldX Q clA c ∈ SpanT MM.T Q := by
  obtain ⟨F, hF, hFeq⟩ := S3.Orb.descent_expand Q MM.T SD.Rsp S3.IK.cl L dF k hstab hcX
  have : MM.T.fieldX Q clA c = ∑ i ∈ Finset.range Q,
      ((Q : KT)⁻¹ * Trio.varT ^ (-(i : ℤ))) • fun a => S3.IK.psiQ Q (F i a) := by
    funext a
    rw [Finset.sum_apply]
    exact (hFeq a).trans (Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul])
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨F i, hU (hF i), rfl⟩)

theorem psiQ_spanT (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] {Y : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} (hY : Y ∈ Hgen T) :
    (fun a => S3.IK.psiQ Q (Y a)) ∈ SpanT T Q :=
  Submodule.subset_span ⟨Y, hY, rfl⟩

/-- **the clauses of `PolarPairVal0TN` at one datum** (see the header) -/
theorem datum_clauses (MM : MatchedMinimum m₁ m₂ m₃) (SD : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hdΔ : ∀ s ∈ Δ, ED.d s = 1) (hB : S3.PolarIIbH MM.T SD.Rsp)
    (Q : ℕ) [NeZero Q] (hQint : S3.IK.QInt MM.T Q) (L dF k : ℕ) (hL : 2 * m₃ + 1 ≤ L) (hLk : L ≤ k)
    (hstab : ∀ w ∈ MM.T.GammaSpan SD.Rsp Q S3.IK.cl L dF k,
      (fun a => S3.Orb.σn Q 1 (w a)) ∈ MM.T.GammaSpan SD.Rsp Q S3.IK.cl L dF k)
    (hdig : ∀ a, (MM.T.digitsOfArc Q S3.IK.cl a).Nonempty)
    (hU : MM.T.posPlane SD.Rsp Q ![true, true, false] L dF k ≤ Hgen MM.T)
    (hact : ∀ s, s ∉ Δ → ∀ Y ∈ MM.T.posPlane SD.Rsp Q ![true, true, false] L dF k, ED.lam s (toBar Y) = 0)
    (hinj : Function.Injective (substA MM.T Q clA))
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen MM.T).rank)
    (hJdet : (Matrix.of fun a b : J => omegaGen MM.T a.1 b.1).det ≠ 0)
    {c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ}
    (hcX : MM.T.fieldX Q S3.IK.cl c ∈ MM.T.GammaSpan SD.Rsp Q S3.IK.cl L dF k)
    {Y₀ : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} (hY₀ : Y₀ ∈ MM.T.posPlane SD.Rsp Q ![true, true, false] L dF k)
    {g₀ : Kvt m₁ m₂ m₃} (hg₀ : g₀ ≠ 0) (hreg : S3.O15.RegG MM.T SD.Rsp (fun a => S3.PV.ι (Y₀ a)) g₀)
    {n : ℕ} (hnL : n + L ≤ ⌊MM.T.A.mass * Q⌋₊)
    {κ : KT →+* Kb} (hκ : IsRootEmb Q κ) {Ω : Type} [Field Ω] {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : Kb →+* Ω}
    (hT : CompatT MM.T Q κ ι ψb) {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ)
    (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) (hn : w (ι (TF - cC (zeta Q ^ n))) < 1) :
    ∃ s ∈ Δ, w (ψb (ED.lam s (toBar Y₀))) * w (ι (TF ^ Q - 1)) = 1 ∧
      (∀ s' ∈ Δ, s' ≠ s → w (ψb (ED.lam s' (toBar Y₀))) ≤ 1) ∧
      (∀ s' ∈ Δ, s' ≠ s → w (ψb (lamT ED s' κ (MM.T.fieldX Q clA c))) ≤ 1) ∧
      ((∃ l, MM.T.yAt Q S3.IK.cl c n l ≠ 0) →
        w (ψb (lamT ED s κ (MM.T.fieldX Q clA c))) * w (ι (TF ^ Q - 1)) = 1) := by
  classical
  -- the chart at `τ ≡ ζ^n`
  obtain ⟨τ, hτ, hτn⟩ := S3.PII.exists_tau (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n
  have hn' := S3.PII.hn_of_bound MM Q hQint hL hdig hnL
  obtain ⟨r, b, g, Φ, hb, hΦ, hexp, hres⟩ :=
    S3.PII.chart_expand MM SD Q hQint L dF k hL hLk hstab hdig hcX hn' hτ hτn
  obtain ⟨i₀, hd₀, hall⟩ := S3.O15.chart_common ED hB hreg hg₀
  have hbG : ∀ j, S3.O15.RegG MM.T SD.Rsp (b j) (g j) := fun j =>
    ⟨⟨Submodule.span_mono (S3.polarFields_mono hU) (hb j).1.1, (hb j).1.2⟩, (hb j).2⟩
  obtain ⟨hXp, hXo⟩ := S3.O15.chart_comb ED hall b g hbG Φ hΦ
  obtain ⟨hYp, hYo⟩ := hall _ _ hreg
  set X : Idx m₁ m₂ m₃ → KT := MM.T.fieldX Q clA c with hXdef
  set GX : Ωc := ∑ j, Φ j * S3.PV.ψ (g j) with hGXdef
  have hεX : (fun a => S3.PII.eps Q hτ (X a)) = fun a => ∑ j, Φ j * S3.PV.φ (b j a) := funext fun a => hexp a
  have hGX : vΩ GX ≤ 1 := Valuation.map_sum_le _ fun j _ => by
    rw [map_mul]; exact mul_le_one (hΦ j) (S3.PV.val_ψ_le _)
  have hψ0 : vΩ (S3.PV.ψ g₀) = 1 := S3.PV.val_ψ_unit hg₀
  obtain ⟨t₁, t₂, ht12, hG1, hG2⟩ := two_good hψ0 hGX
  -- the vectors over `ℂ(T,x)`
  set tK : ℂ → Kzx m₁ m₂ m₃ := fun t => algebraMap ℂ (Kzx m₁ m₂ m₃) t with htK
  set Zt : ℂ → Idx m₁ m₂ m₃ → KT := fun t a => X a + S3.IK.psiQ Q (tK t * Y₀ a) with hZt
  have hY₀H : Y₀ ∈ Hgen MM.T := hU hY₀
  have hXspan : X ∈ SpanT MM.T Q := fieldX_spanT MM SD Q L dF k hstab hU hcX
  have hYspan := psiQ_spanT MM.T Q hY₀H
  have hZspan : ∀ t, Zt t ∈ SpanT MM.T Q := fun t => by
    refine Submodule.add_mem _ hXspan ?_
    exact psiQ_spanT MM.T Q (Submodule.smul_mem _ (tK t) hY₀H)
  -- chart images
  have hφt : ∀ t, S3.PV.φ (S3.PV.ι (tK t)) = cΩ t := fun t => by
    rw [htK, S3.PV.ι_C, ← IsScalarTower.algebraMap_apply]
  have hεZ : ∀ t, (fun a => S3.PII.eps Q hτ (Zt t a)) =
      fun a => (∑ j, Φ j * S3.PV.φ (b j a)) + cΩ t * S3.PV.φ (S3.PV.ι (Y₀ a)) := fun t => by
    funext a
    simp only [hZt, map_add, S3.PII.eps_psiQ, map_mul, hφt]
    exact congrArg (· + cΩ t * S3.PV.φ (S3.PV.ι (Y₀ a))) (hexp a)
  have hεY : (fun a => S3.PII.eps Q hτ (S3.IK.psiQ Q (Y₀ a))) = fun a => S3.PV.φ (S3.PV.ι (Y₀ a)) :=
    funext fun a => S3.PII.eps_psiQ Q hτ _
  -- chart shapes of `Zt t` with residue `GX + t ψ g₀`
  have hZp : ∀ t, vΩ (S3.PV.sΩ * S3.PV.lamΩ ED i₀ (fun a => S3.PII.eps Q hτ (Zt t a)) -
      (GX + cΩ t * S3.PV.ψ g₀)) < 1 := fun t => by
    rw [hεZ, lamΩ_comb]
    have e : S3.PV.sΩ * (S3.PV.lamΩ ED i₀ (fun a => ∑ j, Φ j * S3.PV.φ (b j a)) +
        cΩ t * S3.PV.lamΩ ED i₀ (fun a => S3.PV.φ (S3.PV.ι (Y₀ a)))) - (GX + cΩ t * S3.PV.ψ g₀) =
        (S3.PV.sΩ * S3.PV.lamΩ ED i₀ (fun a => ∑ j, Φ j * S3.PV.φ (b j a)) - GX) +
          cΩ t * (S3.PV.sΩ * S3.PV.lamΩ ED i₀ (fun a => S3.PV.φ (S3.PV.ι (Y₀ a))) - S3.PV.ψ g₀) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hXp ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (S3.PI.val_algC t)) hYp
  have hZo : ∀ t, ∀ i, i ≠ i₀ → ED.d i ≠ 0 →
      vΩ (S3.PV.lamΩ ED i (fun a => S3.PII.eps Q hτ (Zt t a))) ≤ 1 := fun t i hi hdi => by
    rw [hεZ, lamΩ_comb]
    refine (Valuation.map_add _ _ _).trans (max_le (hXo i hi hdi) ?_)
    rw [map_mul]; exact mul_le_one (S3.PI.val_algC t) (hYo i hi hdi)
  -- to the datum
  obtain ⟨iY, hdY, hpY, hoY⟩ := polar_datum_T ED J hJ hJdet hYspan hdig hn' hτ hτn i₀ hd₀ _ hψ0
    (by rw [hεY]; exact hYp) (fun i hi hdi => by rw [hεY]; exact hYo i hi hdi) hinj hκ hT w ht hn
  obtain ⟨j₁, hd1, hp1, ho1⟩ := polar_datum_T ED J hJ hJdet (hZspan t₁) hdig hn' hτ hτn i₀ hd₀ _ hG1
    (hZp t₁) (hZo t₁) hinj hκ hT w ht hn
  obtain ⟨j₂, -, -, ho2⟩ := polar_datum_T ED J hJ hJdet (hZspan t₂) hdig hn' hτ hτn i₀ hd₀ _ hG2
    (hZp t₂) (hZo t₂) hinj hκ hT w ht hn
  -- the datum's eigenvalues
  have hκY : (fun a => κ (S3.IK.psiQ Q (Y₀ a))) = toBar Y₀ := funext fun a => hκ (Y₀ a)
  have hconst : ∀ t, ψb (algebraMap (Kzx m₁ m₂ m₃) Kb (tK t)) = ι (cC t) := fun t => by
    have h := compat_of_compatT hκ hT (C t)
    have e1 : polyBar (C t : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = algebraMap (Kzx m₁ m₂ m₃) Kb (tK t) := by
      show _ = algebraMap (Kzx m₁ m₂ m₃) Kb (algebraMap ℂ (Kzx m₁ m₂ m₃) t)
      rw [polyBar, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃),
        MvPolynomial.algebraMap_eq]
    rw [← e1, h]
    simp [substA]
  have hlamZ : ∀ t i, ψb (ED.lam i (fun a => κ (Zt t a))) =
      ψb (lamT ED i κ X) + ι (cC t) * ψb (ED.lam i (toBar Y₀)) := fun t i => by
    have e : (fun a => κ (Zt t a)) = fun a => κ (X a) + algebraMap (Kzx m₁ m₂ m₃) Kb (tK t) * toBar Y₀ a := by
      funext a; simp only [hZt, map_add, map_mul, toBar]; rw [hκ (tK t), hκ (Y₀ a)]
    rw [e, lam_comb, map_add, map_mul, hconst]; rfl
  have hlamY : ∀ i, ED.lam i (fun a => κ (S3.IK.psiQ Q (Y₀ a))) = ED.lam i (toBar Y₀) := fun i => by rw [hκY]
  have hπ : w (ι (TF ^ Q - 1)) < 1 := by rw [val_pi ht hn]; exact hn
  have hcw : ∀ t : ℂ, t ≠ 0 → w (ι (cC t)) = 1 := fun t ht0 => ht _ ((map_ne_zero _).2 ht0)
  have hcw' : ∀ t : ℂ, w (ι (cC t)) ≤ 1 := fun t => by
    by_cases ht0 : t = 0
    · rw [ht0, map_zero, map_zero, map_zero]; exact zero_le_one
    · exact (hcw t ht0).le
  rw [hlamY] at hpY
  obtain ⟨hj, hXint⟩ := sub_polar_index w (fun i => ED.d i ≠ 0) (fun i => ψb (lamT ED i κ X))
    (fun i => ψb (ED.lam i (toBar Y₀))) (ι (TF ^ Q - 1)) (ι (cC t₁)) (ι (cC t₂)) hπ (hcw' t₁)
    (by rw [← map_sub, ← map_sub]; exact hcw _ (sub_ne_zero.2 (Ne.symm ht12)))
    (i := iY) (by rw [hdY]; exact one_ne_zero) hpY
    (fun i' hne hdi => by have := hoY i' hne hdi; rwa [hlamY] at this)
    (j₁ := j₁) (by rw [hd1]; exact one_ne_zero) (by rw [← hlamZ]; exact hp1)
    (fun i' hne hdi => by rw [← hlamZ]; exact ho1 i' hne hdi)
    (j₂ := j₂) (fun i' hne hdi => by rw [← hlamZ]; exact ho2 i' hne hdi)
  -- the index lies in `Δ`
  have hiΔ : iY ∈ Δ := by
    by_contra h
    rw [hact iY h Y₀ hY₀, map_zero, map_zero, zero_mul] at hpY
    exact zero_ne_one hpY
  refine ⟨iY, hiΔ, hpY, fun s' hs' hne => ?_, fun s' hs' hne => hXint s' hne (by rw [hdΔ s' hs']; exact one_ne_zero),
    fun ⟨l, hl⟩ => ?_⟩
  · have := hoY s' hne (by rw [hdΔ s' hs']; exact one_ne_zero); rwa [hlamY] at this
  · have hGX1 := hres l hl
    obtain ⟨iX, hdX, hpX, -⟩ := polar_datum_T ED J hJ hJdet hXspan hdig hn' hτ hτn i₀ hd₀ GX hGX1
      (by rw [hεX]; exact hXp) (fun i hi hdi => by rw [hεX]; exact hXo i hi hdi) hinj hκ hT w ht hn
    have hiX : iX = iY := by
      by_contra hne
      exact absurd (hXint iX hne (by rw [hdX]; exact one_ne_zero)) (not_le.2 (not_le_one_of_pole w hπ hpX))
    rw [hiX] at hpX
    exact hpX

end Sep

end S45

end Circle
