import P.Bridge.Windows.CoreFacts

/-!
# w5 at four, the case "no tight side": reduction by Lemma orderholes

`cover_data`: a core in an arc shorter than `1/2`, translated by a point over the start of its least
arc, lies over `[0,L]` (`1/4 ≤ L < 1/2`) and meets both end fibres. `pair_cases`: for two such cores,
either the third trace lies in a closed semicircle, or (Lemma orderholes, second alternative) both are
translates of one union of two closed full bands `G ∩ θ⁻¹([0,τ] ∪ [τ',L])` and `μ (X + Y) = 3/4`.
`no_tight_reduction`: if all three cores lie in arcs shorter than `1/2`, then either all three traces
lie in closed semicircles (excluded by `no_three_trace_windows`), or some pair has the two-band shape.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle
local notation "arc" => CirclePlan.arc 1

variable {F : FailSeq} (hG : GoodLimit F) {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- The translate of a core in a short arc: data at its least arc. -/
lemma cover_data (hα : hG.α = 1 / 4) (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) (i : Fin 3)
    {c L₀ : ℝ} (hL₀0 : 0 ≤ L₀) (hL₀ : L₀ < 1 / 2) (hcov : χ '' hG.Cr.core i ⊆ arc c L₀) :
    ∃ g ∈ hG.Cr.core i, ∃ L : ℝ, 1 / 4 ≤ L ∧ L < 1 / 2 ∧
      (∀ x ∈ (fun x => x + g) ⁻¹' hG.Cr.core i, theta χ x ∈ Icc 0 L) ∧
      (∃ y ∈ (fun x => x + g) ⁻¹' hG.Cr.core i, theta χ y = L) := by
  have hcl : IsClosed (χ '' hG.Cr.core i) :=
    ((core_closed hG i).isCompact.image χ.continuous).isClosed
  obtain ⟨a, b, hca, hab, hbc, hsub, ha, hb⟩ :=
    least_arc hcl ((core_nonempty hG hα i).image _) hL₀0 (by linarith) hcov
  obtain ⟨g, hg, hga⟩ := ha
  obtain ⟨y, hy, hyb⟩ := hb
  have hgG := core_subset_G hG i hg
  have hband : ∀ x ∈ (fun x => x + g) ⁻¹' hG.Cr.core i, theta χ x ∈ Icc 0 (b - a) := by
    intro x hx
    obtain ⟨s, hs, hse⟩ := hsub ⟨x + g, hx, rfl⟩
    have hχx : χ x = ((s - a : ℝ) : 𝕋) := by
      have : χ x = χ (x + g) - χ g := by rw [map_add]; abel
      rw [this, ← hse, hga, AddCircle.coe_sub]
    rw [theta_eq_of_chi χ (by linarith [hs.1]) (by linarith [hs.2]) hχx]
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨g, hg, b - a, ?_, by linarith, hband, y - g, by simpa using hy, ?_⟩
  · -- mass
    have h1 : Measure.real (hG.L.μ : Measure Amb) ((fun x => x + g) ⁻¹' hG.Cr.core i) = 1 / 4 := by
      rw [measureReal_translate hG (core_closed hG i).measurableSet hgG, core_mass hG hα i]
    have h2 := measureReal_theta_Icc hG hsurj (a := 0) (b := b - a) le_rfl (by linarith)
    have h3 : Measure.real (hG.L.μ : Measure Amb) ((fun x => x + g) ⁻¹' hG.Cr.core i) ≤
        Measure.real (hG.L.μ : Measure Amb) (theta χ ⁻¹' Icc 0 (b - a)) :=
      measureReal_mono (fun x hx => hband x hx) (measure_ne_top _ _)
    rw [h2, h1, sub_zero, max_eq_left (by linarith)] at h3
    exact h3
  · apply theta_eq_of_chi χ (by linarith) (by linarith)
    rw [map_sub, hga, hyb, AddCircle.coe_sub]

/-- The two translated cores form the data of Lemma orderholes. -/
lemma ohdata_of (hα : hG.α = 1 / 4) (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {gi gj : Amb}
    (hgi : gi ∈ hG.Cr.core i) (hgj : gj ∈ hG.Cr.core j) {Li Lj : ℝ}
    (hbi : ∀ x ∈ (fun x => x + gi) ⁻¹' hG.Cr.core i, theta χ x ∈ Icc 0 Li)
    (hbj : ∀ x ∈ (fun x => x + gj) ⁻¹' hG.Cr.core j, theta χ x ∈ Icc 0 Lj)
    (hei : ∃ y ∈ (fun x => x + gi) ⁻¹' hG.Cr.core i, theta χ y = Li)
    (hej : ∃ y ∈ (fun x => x + gj) ⁻¹' hG.Cr.core j, theta χ y = Lj)
    (hLi : Li < 1 / 2) (hLj : 0 < Lj) (hji : Lj ≤ Li) :
    OHData hG χ ((fun x => x + gi) ⁻¹' hG.Cr.core i) ((fun x => x + gj) ⁻¹' hG.Cr.core j) Li Lj := by
  have hgiG := core_subset_G hG i hgi
  have hgjG := core_subset_G hG j hgj
  have hmemG : ∀ {m : Fin 3} {g x : Amb}, g ∈ hG.L.G → x + g ∈ hG.Cr.core m → x ∈ hG.L.G :=
    fun {m g x} hg hx => by have := hG.L.G.sub_mem (core_subset_G hG m hx) hg; simpa using this
  exact
    { surj := hsurj
      AG := fun x hx => hmemG hgiG hx
      BG := fun x hx => hmemG hgjG hx
      Acl := (core_closed hG i).preimage (continuous_id.add continuous_const)
      Bcl := (core_closed hG j).preimage (continuous_id.add continuous_const)
      Areg := cl_translate hG (core_cl hG i) hgiG
      Breg := cl_translate hG (core_cl hG j) hgjG
      Anull := null_translate hG (core_null hG i) hgiG
      Bnull := null_translate hG (core_null hG j) hgjG
      Amass := by rw [measureReal_translate hG (core_closed hG i).measurableSet hgiG, core_mass hG hα i]
      Bmass := by rw [measureReal_translate hG (core_closed hG j).measurableSet hgjG, core_mass hG hα j]
      Aband := hbi
      Bband := hbj
      M0 := hLj
      ML := hji
      L2 := hLi
      a0 := ⟨0, by simpa using hgi, theta_zero⟩
      aL := hei
      b0 := ⟨0, by simpa using hgj, theta_zero⟩
      bM := hej
      sum := by
        rw [add_translate, measureReal_translate hG
          ((core_closed hG i).isCompact.add (core_closed hG j).isCompact).isClosed.measurableSet
          (hG.L.G.add_mem hgiG hgjG)]
        exact sum_mass hG hα i j k hij hjk hik }

/-- The two-band shape of a translated core. -/
def TwoBand (χ : ContinuousAddMonoidHom Amb 𝕋) (P : Set Amb) (g : Amb) (L τ τ' : ℝ) : Prop :=
  (fun x => x + g) ⁻¹' P = (hG.L.G : Set Amb) ∩ theta χ ⁻¹' (Icc 0 τ ∪ Icc τ' L)

/-- **A pair of cores in arcs shorter than `1/2`.** -/
theorem pair_cases (hα : hG.α = 1 / 4) (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hci : ∃ c L, 0 ≤ L ∧ L < 1 / 2 ∧ χ '' hG.Cr.core i ⊆ arc c L)
    (hcj : ∃ c L, 0 ≤ L ∧ L < 1 / 2 ∧ χ '' hG.Cr.core j ⊆ arc c L) :
    InWindow (χ '' hG.Cr.K k) (1 / 2) ∨
      ∃ gi ∈ hG.L.G, ∃ gj ∈ hG.L.G, ∃ L τ τ' : ℝ, 0 < τ ∧ τ < τ' ∧ τ' < L ∧ L < 1 / 2 ∧
        TwoBand hG χ (hG.Cr.core i) gi L τ τ' ∧ TwoBand hG χ (hG.Cr.core j) gj L τ τ' ∧
        Measure.real (hG.L.μ : Measure Amb) (hG.Cr.core i + hG.Cr.core j) = 3 / 4 := by
  obtain ⟨ci, Li₀, hLi₀0, hLi₀, hcovi⟩ := hci
  obtain ⟨cj, Lj₀, hLj₀0, hLj₀, hcovj⟩ := hcj
  obtain ⟨gi, hgi, Li, hLi4, hLi, hbi, hei⟩ := cover_data hG hα hsurj i hLi₀0 hLi₀ hcovi
  obtain ⟨gj, hgj, Lj, hLj4, hLj, hbj, hej⟩ := cover_data hG hα hsurj j hLj₀0 hLj₀ hcovj
  have hgiG := core_subset_G hG i hgi
  have hgjG := core_subset_G hG j hgj
  have hmeas : MeasurableSet (hG.Cr.core i + hG.Cr.core j) :=
    ((core_closed hG i).isCompact.add (core_closed hG j).isCompact).isClosed.measurableSet
  have hO : ∀ {m n : Fin 3} {g h : Amb}, g ∈ hG.L.G → h ∈ hG.L.G →
      gint hG.L.G ((fun x => x + g) ⁻¹' hG.Cr.core m) + gint hG.L.G ((fun x => x + h) ⁻¹' hG.Cr.core n) =
        (fun x => x + (g + h)) ⁻¹' (hG.Cr.openCore m + hG.Cr.openCore n) := by
    intro m n g h hg hh
    rw [gint_translate hG hg, gint_translate hG hh, add_translate, gint_core, gint_core]
  rcases le_total Lj Li with hji | hij'
  · rcases orderholes (ohdata_of hG hα hsurj hij hjk hik hgi hgj hbi hbj hei hej hLi (by linarith) hji)
      with ⟨c, hc0, hc1, hband⟩ | ⟨hLL, hsum, τ, τ', hτ, hττ, hτL, hA, hB⟩
    · left
      refine window_of_band hG hα hij hjk hik (hG.L.G.add_mem hgiG hgjG) hc0 hc1 fun z hz hzt => ?_
      have := hband z hz hzt
      rw [hO hgiG hgjG] at this
      exact this
    · right
      refine ⟨gi, hgiG, gj, hgjG, Li, τ, τ', hτ, hττ, hτL, hLi, hA, by rw [hLL]; rw [hLL] at hB; exact hB, ?_⟩
      rw [add_translate, measureReal_translate hG hmeas (hG.L.G.add_mem hgiG hgjG)] at hsum
      exact hsum
  · rcases orderholes (ohdata_of hG hα hsurj (Ne.symm hij) hik hjk hgj hgi hbj hbi hej hei hLj
        (by linarith) hij') with ⟨c, hc0, hc1, hband⟩ | ⟨hLL, hsum, τ, τ', hτ, hττ, hτL, hA, hB⟩
    · left
      refine window_of_band hG hα hij hjk hik (hG.L.G.add_mem hgiG hgjG) hc0 hc1 fun z hz hzt => ?_
      have := hband z hz hzt
      rw [hO hgjG hgiG, add_comm gj gi, add_comm (hG.Cr.openCore j)] at this
      exact this
    · right
      refine ⟨gi, hgiG, gj, hgjG, Lj, τ, τ', hτ, hττ, hτL, hLj, hB, hA, ?_⟩
      rw [add_translate, add_comm (hG.Cr.core j), add_comm gj gi,
        measureReal_translate hG hmeas (hG.L.G.add_mem hgiG hgjG)] at hsum
      exact hsum

/-- **No tight side, reduction**: if all three cores lie in arcs shorter than `1/2`, some pair has the
two-band shape (otherwise the three traces lie in closed semicircles, contrary to `¬ HalfTurn`). -/
theorem no_tight_reduction (hHT : ¬ HalfTurn F) (hα : hG.α = 1 / 4) (χ : Character hG.L.G)
    (hcov : ∀ i, ∃ c L, 0 ≤ L ∧ L < 1 / 2 ∧ χ.χ '' hG.Cr.core i ⊆ arc c L) :
    ∃ i j : Fin 3, i ≠ j ∧ ∃ gi ∈ hG.L.G, ∃ gj ∈ hG.L.G, ∃ L τ τ' : ℝ, 0 < τ ∧ τ < τ' ∧ τ' < L ∧
      L < 1 / 2 ∧ TwoBand hG χ.χ (hG.Cr.core i) gi L τ τ' ∧ TwoBand hG χ.χ (hG.Cr.core j) gj L τ τ' ∧
      Measure.real (hG.L.μ : Measure Amb) (hG.Cr.core i + hG.Cr.core j) = 3 / 4 := by
  have hsurj := surj_of_connected hG.L.closed hG.L.connected χ.χ χ.nontrivial
  rcases pair_cases hG hα hsurj (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
    (hcov 1) (hcov 2) with h0 | h0
  · rcases pair_cases hG hα hsurj (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
      (hcov 0) (hcov 2) with h1 | h1
    · rcases pair_cases hG hα hsurj (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
        (hcov 0) (hcov 1) with h2 | h2
      · exfalso
        refine no_three_trace_windows hG hHT χ fun i => ?_
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      · exact ⟨0, 1, by decide, h2⟩
    · exact ⟨0, 2, by decide, h1⟩
  · exact ⟨1, 2, by decide, h0⟩

end BridgePlan.Windows
