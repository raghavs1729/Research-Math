import P.S3.OrbitMain
import P.S3.OrbitInject

/-!
# S3/OrbitInputs — the remaining inputs of the field `orbit`, at the boundaries of the source's lemmas

* B3.11: `SectionsInput` — for large admissible `Q`, a NONZERO SECTION of `GammaSet` at twist `⌈εQ⌉`
  (w2-a6.tex, Proposition `lem:w2-posfields`, "Global sections": `≥ εQ` global sections, then a section vanishing to
  order `⌈εQ⌉` at `∞`). `manySectionsInput_of` gives `ManySections` from it: a nonzero section has a nonzero
  field (`OrbitInject.fieldX_ne_zero`, needs `det G ≠ 0`, hence every arc has a digit: large `Q`).
* B3.10: `ProjEqInput` — the product formula `f_l|_H = f_l(x) ∏ λ_s^{mult}` (`projEq_on_kernel` for the
  section 3 data; proved by the spectral argument from `tangency` and `MaxRankOn`: `S3.projEq_on_kernel_of`).
* B3.14–B3.16: the `OrbitHyp` part of `ActiveOrbitInput'`; B3.17(b): `MultOneDelta` — every multiplicity of a product
  formula is one on `Δ` (Proposition `w2-planes`(b), `m_i^* = 1`).
* `orbit_field'`: the assembler's field from `SectionsInput`, `ProjEqInput`, `ActiveOrbitInput'`.
-/

open Circle

noncomputable section

namespace S3.Orb

/-- **input B3.11**: nonzero sections at twist `⌈εQ⌉` -/
def SectionsInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), ∃ (L dF q₀ Q₀ : ℕ) (ε : ℝ),
    0 < ε ∧ 0 < q₀ ∧ 2 * m₃ + 1 ≤ L ∧
    ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
      ∃ c ∈ MM.T.GammaSet S3.Rsp Q ![true, true, false] L dF ⌈ε * Q⌉₊, c ≠ 0

theorem manySectionsInput_of (h : SectionsInput) : ManySectionsInput := by
  intro m₁ m₂ m₃ MM S3
  obtain ⟨L, dF, q₀, Q₀, ε, hε, hq₀, hL, hs⟩ := h MM S3
  obtain ⟨D, hD, hDQ⟩ := exists_denom MM
  obtain ⟨Q₂, hQ₂⟩ := exists_big MM.T
  refine ⟨L, dF, q₀ * D, max Q₀ Q₂, ε, hε, Nat.mul_pos hq₀ hD, hL, fun Q _ hQ hA => ?_⟩
  obtain ⟨c, hc, hc0⟩ := hs Q (le_trans (le_max_left _ _) hQ) ⟨hA.1, dvd_trans (dvd_mul_right _ _) hA.2⟩
  have hQint := hDQ Q (dvd_trans (dvd_mul_left _ _) hA.2)
  have hdig := digits_nonempty MM.T Q ![true, true, false] hQint (hQ₂ Q (le_trans (le_max_right _ _) hQ))
  intro hbot
  have hmem : MM.T.fieldX Q ![true, true, false] c ∈ MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF ⌈ε * Q⌉₊ :=
    Submodule.subset_span ⟨c, hc, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact fieldX_ne_zero MM.T Q _ hdig S3.Rsp hc hc0 hmem

/-- the product formula of B3.10 for the section 3 data -/
def ProjEqProduct {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (mult : Fin 3 → Fin ED.n → ℕ) : Prop :=
  ∀ l, ∀ h ∈ Hgen MM.T, algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec (S3.f l) h) =
    polyBar (S3.f l) * ∏ s, ED.lam s (toBar h) ^ mult l s

/-- **input B3.10** (`projEq_on_kernel` for the section 3 data; the spectral argument: `S3.projEq_on_kernel_of`) -/
def ProjEqInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    ∃ mult, ProjEqProduct MM S3 ED mult

/-- **input B3.17(b)**: every multiplicity of a product formula is one on `Δ` (`m_i^* = 1`) -/
def MultOneDelta {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∀ mult, ProjEqProduct MM S3 ED mult → ∀ l, ∀ s ∈ Δ, mult l s = 1

/-- **input B3.14–B3.16 and B3.17(b)** -/
def ActiveOrbitInput' : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    ∃ Δ : Finset (Fin ED.n), (∀ dF L q₀ : ℕ, 2 * m₃ + 1 ≤ L → 0 < q₀ → OrbitHyp MM S3 ED Δ dF L q₀) ∧
      MultOneDelta MM S3 ED Δ

theorem activeOrbitInput_of (h10 : ProjEqInput) (h : ActiveOrbitInput') : ActiveOrbitInput := by
  intro m₁ m₂ m₃ MM S3 ED
  obtain ⟨Δ, horb, h17⟩ := h MM S3 ED
  obtain ⟨mult, hprod⟩ := h10 MM S3 ED
  exact ⟨Δ, horb, mult, hprod, h17 mult hprod⟩

/-- **the assembler's field `orbit`** from `SectionsInput` (B3.11), `ProjEqInput` (B3.10) and `ActiveOrbitInput'`
(B3.14–B3.16, B3.17(b)) -/
theorem orbit_field' (hs : SectionsInput) (h10 : ProjEqInput) (h : ActiveOrbitInput') :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      ∃ Δ : Finset (Fin ED.n), IsPositiveActive MM S3 ED Δ :=
  orbit_field (manySectionsInput_of hs) (activeOrbitInput_of h10 h)

end S3.Orb
