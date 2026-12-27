import P.S3.PolarI4

/-!
# S3/PolarIICut — `PolarIIGap` cut into (ii) and (iii)

`PolarII 𝒰` (PolarI4.lean) is the conjunction of
* `PolarIIa 𝒰` — B3.14 (ii), source `lem:w2-polar`(a): a regular section of `ℂ(s,v,t) ⊗ 𝒰` whose list sums
  reduce to `r_l g` with `g ≠ 0`;
* `PolarIIb 𝒰` — B3.14 (iii), source `lem:w2-polar`(b), for **every** such section.
(iii) is stated and needed only on `𝒰 = H` (`PolarIIbH`): it then holds on every `𝒰 ≤ H`, in particular on the
positive plane (`IK.posPlane_le_Hgen`). (ii) is needed only on the positive plane at the gap twists
(`PolarIIaGap`, the frame of `PolarIIGap`). `polarIIGap_of_cut` assembles `PolarIIGap` from the two.
-/

open MvPolynomial Circle

noncomputable section

namespace S3

open PV PI

variable {m₁ m₂ m₃ : ℕ}

/-- **B3.14 (ii)** at one subspace -/
def PolarIIa (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) : Prop :=
  ∃ Y', RegSecE 𝒰 Y' ∧ ∃ g : Kvt m₁ m₂ m₃, g ≠ 0 ∧ ∀ l, RegRed (usumE Y' l) (rRespE T Rsp l * g)

/-- **B3.14 (iii)** at one subspace, for every regular section with `g ≠ 0` -/
def PolarIIb (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) : Prop :=
  ∀ (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (g : Kvt m₁ m₂ m₃), RegSecE 𝒰 Y' → g ≠ 0 →
    (∀ l, RegRed (usumE Y' l) (rRespE T Rsp l * g)) →
    ∃ J : Finset (Idx m₁ m₂ m₃),
      J.card = (contract (T.tauZ zsE) xsE).rank ∧ (omJ T J).det ≠ 0 ∧ 2 ≤ J.card ∧
      (∀ i ≤ J.card, RegRed (svE ^ (J.card - i) * (chiE T Y' J).coeff i / (omJ T J).det)
        ((Polynomial.X ^ (J.card - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
          Polynomial (Kvt m₁ m₂ m₃)).coeff i)) ∧
      (∀ i ≤ J.card, ∃ g' : Kvt m₁ m₂ m₃, RegRed (svE ^ 2 * (chiE T Y' J).coeff i / (omJ T J).det) g')

/-- **(iii) on the generic kernel** (no `Q`, no bundle) -/
def PolarIIbH (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) : Prop :=
  PolarIIb T Rsp (Hgen T)

/-- **(ii) in the gap frame of `PolarIIGap`** -/
def PolarIIaGap (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) : Prop :=
  ∀ dF L q₀ : ℕ, 0 < q₀ → 2 * m₃ + 1 ≤ L → ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ,
    ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → IK.QInt MM.T Q → ∀ k : ℕ, η * Q ≤ k →
      MM.T.GammaSpan Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
        MM.T.GammaSpan Rsp Q ![true, true, false] L dF k →
      MM.T.posPlane Rsp Q ![true, true, false] L dF k ≠ ⊥ →
      PolarIIa MM.T Rsp (MM.T.posPlane Rsp Q ![true, true, false] L dF k)

theorem polarFields_mono {𝒰 𝒱 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (h : 𝒰 ≤ 𝒱) :
    polarFields 𝒰 ⊆ polarFields 𝒱 := by
  rintro _ ⟨Y, hY, rfl⟩
  exact ⟨Y, h hY, rfl⟩

theorem regSecE_mono {𝒰 𝒱 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (h : 𝒰 ≤ 𝒱)
    {Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} (hY : RegSecE 𝒰 Y') : RegSecE 𝒱 Y' :=
  ⟨Submodule.span_mono (polarFields_mono h) hY.1, hY.2⟩

theorem polarIIb_mono {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    {𝒰 𝒱 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (h : 𝒰 ≤ 𝒱) (hb : PolarIIb T Rsp 𝒱) :
    PolarIIb T Rsp 𝒰 :=
  fun Y' g hY hg hs => hb Y' g (regSecE_mono h hY) hg hs

theorem polarII_of_ab {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (ha : PolarIIa T Rsp 𝒰)
    (hb : PolarIIb T Rsp 𝒰) : PolarII T Rsp 𝒰 := by
  obtain ⟨Y', hY, g, hg, hs⟩ := ha
  exact ⟨Y', hY, g, hg, hs, hb Y' g hY hg hs⟩

/-- **`PolarIIGap` from (ii) on the positive plane and (iii) on `H`** -/
theorem polarIIGap_of_cut (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hA : PolarIIaGap MM Rsp) (hB : PolarIIbH MM.T Rsp) : PolarIIGap MM Rsp := by
  intro dF L q₀ hq hL η hη
  obtain ⟨Q₁, hQ₁⟩ := hA dF L q₀ hq hL η hη
  refine ⟨max Q₁ ⌈(L : ℝ) / η⌉₊, fun Q _ hQ hAd hQint k hk hgap hne => ?_⟩
  have hLk : L ≤ k := by
    have h1 : (L : ℝ) / η ≤ Q := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hQ)
    have h2 : (L : ℝ) ≤ η * Q := by rw [div_le_iff₀ hη] at h1; linarith
    exact_mod_cast h2.trans hk
  exact polarII_of_ab (hQ₁ Q (le_trans (le_max_left _ _) hQ) hAd hQint k hk hgap hne)
    (polarIIb_mono (IK.posPlane_le_Hgen MM.T Q Rsp L dF k hQint MM.balanced MM.liftAvoid hL hLk) hB)

end S3
