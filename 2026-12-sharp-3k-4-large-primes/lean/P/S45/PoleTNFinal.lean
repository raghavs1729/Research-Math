import P.S45.BandMul
import P.S3.PolarBFinal
import P.S3.Polar7Join
import P.S45.ChartCoincide
import P.S3.Principal
import P.Linalg.Commuting

/-!
# S45/PoleTNFinal — the input `PolarPairVal0TN` for band-bounded positive active orbits

**Statement finding.** `IsPositiveActive` (ActiveStatements.lean) carries no bound on its band `L`; the descent of a
section's field (`TransportGap`, B3.12), the value condition (`polar_i_posPlane`) and the digit bound at the centres
(`S_bound`) all need `2m₃ + 1 ≤ L` (the source's `L > 3s`). `IsPositiveActiveB` is `IsPositiveActive` with this bound
on the witness, `PolarPairVal0TNB` is `PolarPairVal0TN` with `IsPositiveActiveB` as antecedent (both new names; the
frozen statements are unchanged).

Proved here: **`polarPairVal0TNB_of : (∀ MM, ScalarTest) → PolarPairVal0TNB`** (`ScalarTest` enters through
`polarIIbH_of`, the chart's polar index). Assembly: a nonzero section `c'` (the positive plane is nonzero) has a
nonzero list sum at some `n₀ ∈ 𝒮` (`section_zero_of_sums`); at `n₀` the chart expansion of its field contains a
regular section with residue `g ≠ 0`, specialized to a rational `Y₀` (`exists_Y0`); `c = ∏_{band}(T − ζ^n)·c'`
vanishes on the band and keeps the nonzero list sum at `n₀`; `datum_clauses` gives the clauses at every datum.
-/

open MvPolynomial Finset
open scoped Matrix

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

/-- `IsPositiveActive` with the band bound `2m₃ + 1 ≤ L` on its witness -/
def IsPositiveActiveB (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ (dF L q₀ Q₀ : ℕ) (η : ℝ), 0 < η ∧ 0 < q₀ ∧ 2 * m₃ + 1 ≤ L ∧ ED.IsOrbit ↑Δ ∧ (∀ s ∈ Δ, ED.d s = 1) ∧
    ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q → ∃ k : ℕ, η * Q ≤ k ∧
      let cl : Fin 3 → Bool := ![true, true, false]
      let 𝒰 := MM.T.posPlane S3.Rsp Q cl L dF k
      MM.T.GammaSpan S3.Rsp Q cl L dF (k - ⌈η * Q⌉₊) = MM.T.GammaSpan S3.Rsp Q cl L dF k ∧
      𝒰 ≠ ⊥ ∧ 𝒰 ≤ Hgen MM.T ∧ ED.active 𝒰 = ↑Δ ∧
      ∀ Y, PolyKernelField MM.T Y →
        (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 → ∀ l,
        algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃)
            (∑ a ∈ Finset.univ.filter (fun a => listOf a = l),
              MvPolynomial.pderiv (some a) (S3.f l) * Y a)) =
          algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) (S3.f l)) *
            ∑ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))

theorem IsPositiveActiveB.toIsPositiveActive {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T}
    {ED : EigenData MM.T} {Δ : Finset (Fin ED.n)} (h : IsPositiveActiveB MM S3 ED Δ) :
    IsPositiveActive MM S3 ED Δ := by
  obtain ⟨dF, L, q₀, Q₀, η, hη, hq₀, -, h1, h2, h3⟩ := h
  exact ⟨dF, L, q₀, Q₀, η, hη, hq₀, h1, h2, h3⟩

/-- **`PolarPairVal0TN` for band-bounded positive active orbits** (see the header) -/
def PolarPairVal0TNB : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActiveB MM S3 ED Δ →
    ∃ L dF q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ChartCoincideAt0 MM.T Q L ∧
    ∃ (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ),
      c ∈ MM.T.GammaSet S3.Rsp Q clA L dF k ∧ BandVanish MM.T Q clA L c ∧
      KernelT MM.T Q (MM.T.fieldX Q clA c) ∧
      ∃ Y₀ : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃, Y₀ ∈ Hgen MM.T ∧
      ∃ n₀ ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L),
      ∀ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃), IsRootEmb Q κ →
      ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω), CompatT MM.T Q κ ι ψb →
        ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
        (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
        (∃ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1) →
        ∃ s ∈ Δ, w (ψb (ED.lam s (toBar Y₀))) * w (ι (TF ^ Q - 1)) = 1 ∧
          (∀ s' ∈ Δ, s' ≠ s → w (ψb (ED.lam s' (toBar Y₀))) ≤ 1) ∧
          (w (ι (TF - cC (zeta Q ^ n₀))) < 1 →
            w (ψb (lamT ED s κ (MM.T.fieldX Q clA c))) * w (ι (TF ^ Q - 1)) = 1) ∧
          ∀ s' ∈ Δ, s' ≠ s → w (ψb (lamT ED s' κ (MM.T.fieldX Q clA c))) ≤ 1

theorem altExtend_skew23 {F : Type*} [Field F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (a b c : Idx m₁ m₂ m₃) :
    altExtend g a b c = -altExtend g a c b := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;> simp [altExtend]

/-- a principal minor of `ω` of full rank -/
theorem exists_J_omega (T : Trio m₁ m₂ m₃) :
    ∃ J : Finset (Idx m₁ m₂ m₃), J.card = (omegaGen T).rank ∧
      (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 := by
  have hsk := Circle.contract_skew (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃))
    (fun a b c => altExtend_skew23 _ a b c) (fun v => genPt (some v))
  obtain ⟨J, hJ, hdet⟩ := S3.exists_principal_det_ne_zero (omegaGen T) (fun a b => by
    have := congrFun (congrFun hsk a) b
    simpa [Matrix.transpose_apply, omegaGen] using this)
  exact ⟨J, hJ, hdet⟩

theorem polarPairVal0TNB_of (hsc : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), MM.T.ScalarTest) :
    PolarPairVal0TNB := by
  intro m₁ m₂ m₃ MM S3 ED Δ hΔ
  classical
  obtain ⟨dF, L, q₀, Q₀, η, hη, hq₀, hL, -, hd1, H⟩ := hΔ
  obtain ⟨D, hD, hDQ⟩ := _root_.S3.exists_denom MM
  obtain ⟨Qt, hQt⟩ := _root_.S3.F7.transportGap_MM MM S3.Rsp dF L q₀ hq₀ hL η hη
  obtain ⟨q₂, Q₂, hq₂, hG⟩ := gridNondeg MM
  obtain ⟨Q₃, hQ₃⟩ := _root_.S3.PII.exists_Q₂ MM.T
  have hB := _root_.S3.PB.polarIIbH_of MM S3 (hsc MM) S3.Rsp
  have hm := _root_.S3.exists_arc_of_MM MM
  obtain ⟨J, hJ, hJdet⟩ := exists_J_omega MM.T
  set N : ℕ := Fintype.card (Idx m₁ m₂ m₃) with hN
  set Qe : ℕ := ⌈((2 * L + N + 1 : ℕ) : ℝ) / η⌉₊ with hQe
  refine ⟨L, dF, q₀ * q₂ * D, Q₀ + Qt + Q₂ + Q₃ + Qe + 4 * L + 1,
    Nat.mul_pos (Nat.mul_pos hq₀ hq₂) hD, fun Q _ hQ hA => ?_⟩
  have hA0 : Admissible q₀ Q := ⟨hA.1, dvd_trans (⟨q₂ * D, by ring⟩ : q₀ ∣ q₀ * q₂ * D) hA.2⟩
  have hA2 : Admissible q₂ Q := ⟨hA.1, dvd_trans (⟨q₀ * D, by ring⟩ : q₂ ∣ q₀ * q₂ * D) hA.2⟩
  have hQint : _root_.S3.IK.QInt MM.T Q := hDQ Q (dvd_trans (⟨q₀ * q₂, by ring⟩ : D ∣ q₀ * q₂ * D) hA.2)
  obtain ⟨-, hinj⟩ := hG Q (by omega) hA2
  have hdig : ∀ a, (MM.T.digitsOfArc Q _root_.S3.IK.cl a).Nonempty := by
    intro a
    rw [← Finset.card_pos]
    have h1 := _root_.S3.IK.card_digitsOfArc MM.T Q _root_.S3.IK.cl hQint a
    have h2 : (2 : ℝ) ≤ Q * (MM.T.endOf a - MM.T.startOf a) := le_trans (hQ₃ a)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show Q₃ ≤ Q by omega))
        (sub_pos.2 (_root_.S3.IK.startOf_lt_endOf MM.T a)).le)
    have : (0 : ℝ) < (MM.T.digitsOfArc Q _root_.S3.IK.cl a).card := by rw [h1]; split_ifs <;> linarith
    exact_mod_cast this
  obtain ⟨k, hk, hgap, hne, hU, hact, -⟩ := H Q (by omega) hA0
  have hstab := hQt Q (by omega) hA0 hQint k hk hgap
  -- sizes
  have hkL : 2 * L + N + 1 ≤ k := by
    have h1 : ((2 * L + N + 1 : ℕ) : ℝ) / η ≤ Q := le_trans (Nat.le_ceil _) (by exact_mod_cast (show Qe ≤ Q by omega))
    have h2 : ((2 * L + N + 1 : ℕ) : ℝ) ≤ η * Q := by rw [div_le_iff₀ hη] at h1; linarith
    exact_mod_cast h2.trans hk
  have hmass : L ≤ ⌊MM.T.A.mass * Q⌋₊ := by
    apply Nat.le_floor
    have h1 := MM.quarter_lt
    have h2 : (4 * L : ℝ) ≤ Q := by exact_mod_cast (show 4 * L ≤ Q by omega)
    nlinarith
  have hmassQ : ⌊MM.T.A.mass * Q⌋₊ < Q := by
    have h1 := MM.le_third
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast hA.1
    have : (⌊MM.T.A.mass * Q⌋₊ : ℝ) < Q :=
      lt_of_le_of_lt (Nat.floor_le (by nlinarith [MM.quarter_lt])) (by nlinarith)
    exact_mod_cast this
  have hact' : ∀ s, s ∉ Δ → ∀ Y ∈ MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k,
      ED.lam s (toBar Y) = 0 := fun s hs Y hY => by
    by_contra h
    have : s ∈ ED.active (MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k) := ⟨Y, hY, h⟩
    rw [hact] at this
    exact hs this
  -- the chart coincidence
  have hCC : ChartCoincideAt0 MM.T Q L := chartCoincideAt0_of hdig fun n hn l =>
    _root_.S3.PII.hn_of_bound MM Q hQint hL hdig (by have := (Finset.mem_Icc.1 hn).2; omega) l
  -- a nonzero section and a point of `𝒮` where it does not vanish
  obtain ⟨c', hc', hc'0⟩ := _root_.S3.PII.exists_section MM.T S3.Rsp Q _root_.S3.IK.cl L dF k
    (_root_.S3.PII.gammaSpan_ne_bot MM.T S3.Rsp Q _root_.S3.IK.cl L dF k hne)
  obtain ⟨n₀, hn₀S, l₀, hy⟩ : ∃ n ∈ Finset.Icc 1 (⌊MM.T.A.mass * Q⌋₊ - L), ∃ l,
      MM.T.yAt Q _root_.S3.IK.cl c' n l ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨a, u, hau⟩ := hc'0
    exact hau (_root_.S3.PII.section_zero_of_sums MM.T S3.Rsp Q L dF k hQint MM.balanced (by omega) hc' h a u)
  have hn₀L : n₀ + L ≤ ⌊MM.T.A.mass * Q⌋₊ := by have := (Finset.mem_Icc.1 hn₀S).2; omega
  -- `Y₀` from the chart at `n₀`
  have hc'X : MM.T.fieldX Q _root_.S3.IK.cl c' ∈ MM.T.GammaSpan S3.Rsp Q _root_.S3.IK.cl L dF k :=
    Submodule.subset_span ⟨c', hc', rfl⟩
  obtain ⟨τ, hτ, hτn⟩ := _root_.S3.PII.exists_tau (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n₀
  obtain ⟨r, b, g, Φ, hb, -, -, hres⟩ := _root_.S3.PII.chart_expand MM S3 Q hQint L dF k hL (by omega) hstab
    hdig hc'X (_root_.S3.PII.hn_of_bound MM Q hQint hL hdig hn₀L) hτ hτn
  obtain ⟨j, hgj⟩ : ∃ j, g j ≠ 0 := by
    by_contra h
    push Not at h
    have := hres l₀ hy
    simp only [h, map_zero, mul_zero, Finset.sum_const_zero] at this
    exact zero_ne_one this
  obtain ⟨Y₀, hY₀, g₀, hg₀, hreg₀, hsum₀⟩ := Y0.exists_Y0 MM.T S3.Rsp hm _ (hb j).1 hgj (hb j).2
  have hregG : _root_.S3.O15.RegG MM.T S3.Rsp (fun a => _root_.S3.PV.ι (Y₀ a)) g₀ :=
    ⟨⟨Submodule.span_mono (_root_.S3.polarFields_mono hU) hreg₀.1, hreg₀.2⟩, hsum₀⟩
  -- the section vanishing on the band
  set band := Finset.Ioc (⌊MM.T.A.mass * Q⌋₊ - L) ⌊MM.T.A.mass * Q⌋₊ with hband
  set zs : List ℂ := band.toList.map (fun n : ℕ => zeta Q ^ (n : ℤ)) with hzsdef
  have hzs : zs.length ≤ L := by
    rw [hzsdef, List.length_map, Finset.length_toList, hband, Nat.card_Ioc]; omega
  set c := mulL zs c' with hcdef
  have hcG : c ∈ MM.T.GammaSet S3.Rsp Q _root_.S3.IK.cl L dF (k - zs.length) := mulL_gamma zs (by omega) hc'
  have hcX : MM.T.fieldX Q _root_.S3.IK.cl c ∈ MM.T.GammaSpan S3.Rsp Q _root_.S3.IK.cl L dF k := by
    rw [hcdef, fieldX_mulL zs (by omega) hc']; exact Submodule.smul_mem _ _ hc'X
  have hyc : MM.T.yAt Q _root_.S3.IK.cl c n₀ l₀ ≠ 0 := by
    rw [hcdef, yAt_mulL zs (by omega) hc']
    refine mul_ne_zero ?_ hy
    rw [Ne, MvPolynomial.C_eq_zero, List.prod_eq_zero_iff]
    simp only [hzsdef, List.mem_map, Finset.mem_toList]
    rintro ⟨_, ⟨n, hn, rfl⟩, h0⟩
    have e : zeta Q ^ n₀ = zeta Q ^ n := by
      have := sub_eq_zero.1 h0
      simpa only [zpow_natCast] using this
    have hn' := Finset.mem_Ioc.1 hn
    have := zeta_isPrimitiveRoot.pow_inj (show n₀ < Q by omega) (show n < Q by omega) e
    have := (Finset.mem_Icc.1 hn₀S).2
    omega
  refine ⟨hCC, k - zs.length, c, hcG, ?_, ?_, Y₀, hU hY₀, n₀,
    Finset.mem_Icc.2 ⟨Nat.zero_le _, (Finset.mem_Icc.1 hn₀S).2⟩, ?_⟩
  · -- the band
    intro n hn a
    show ∑ u ∈ MM.T.digitsOfArc Q _root_.S3.IK.cl a, mulL zs c' a u * MvPolynomial.C ((zeta Q ^ (n : ℤ)) ^ u) = 0
    rw [arcSum_mulL zs (by omega) hc' (zpow_ne_zero _ zeta_ne) a, List.prod_eq_zero, map_zero, zero_mul]
    exact List.mem_map.2 ⟨zeta Q ^ (n : ℤ), List.mem_map.2 ⟨n, Finset.mem_toList.2 hn, rfl⟩, sub_self _⟩
  · -- a kernel field
    have h0 := _root_.S3.IK.fieldX_mem_ker MM.T Q S3.Rsp L dF k hQint MM.balanced MM.liftAvoid hL (by omega) hc'
    show contract (MM.T.tauZ (Trio.varT ^ Q : Trio.KT m₁ m₂ m₃)) Trio.varX *ᵥ MM.T.fieldX Q _root_.S3.IK.cl c = 0
    rw [hcdef, fieldX_mulL zs (by omega) hc', Matrix.mulVec_smul, h0, smul_zero]
  · intro κ hκ Ω _ ι ψb hT Γ _ w ht hnex
    obtain ⟨n, hnS, hn⟩ := hnex
    have hnL : n + L ≤ ⌊MM.T.A.mass * Q⌋₊ := by have := (Finset.mem_Icc.1 hnS).2; omega
    have hπ : w (ι (TF ^ Q - 1)) < 1 := by rw [val_pi ht hn]; exact hn
    obtain ⟨s, hsΔ, hpY, hoY, hoX, -⟩ := datum_clauses MM S3 ED Δ hd1 hB Q hQint L dF k hL (by omega) hstab hdig
      hU hact' hinj J hJ hJdet hcX hY₀ hg₀ hregG hnL hκ hT w ht hn
    refine ⟨s, hsΔ, hpY, hoY, fun hn₀ => ?_, hoX⟩
    obtain ⟨s', hs'Δ, hpY', -, -, hpX'⟩ := datum_clauses MM S3 ED Δ hd1 hB Q hQint L dF k hL (by omega) hstab
      hdig hU hact' hinj J hJ hJdet hcX hY₀ hg₀ hregG hn₀L hκ hT w ht hn₀
    have hss : s' = s := by
      by_contra hne
      exact absurd (hoY s' hs'Δ hne) (not_le.2 (not_le_one_of_pole w hπ hpY'))
    rw [← hss]
    exact hpX' ⟨l₀, hyc⟩

end Sep

end S45

end Circle

#print axioms Circle.S45.Sep.polarPairVal0TNB_of
