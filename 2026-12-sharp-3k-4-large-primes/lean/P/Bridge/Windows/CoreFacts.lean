import P.Bridge.Windows.OHMain

/-!
# The cores as data for Lemma orderholes (w5 at four, "no tight side", first half)

Facts on the cores at `α = 1/4` (closed, in `G`, regular, null frontier, mass `1/4`,
`gint = openCore`, traces in `G`, `μ (X + Y) ≤ 3/4`); translates `P ↦ P - g` (as preimages);
`window_of_band`: an open band of length `1/2` in the translate of `openCore i + openCore j` puts the
third trace in a closed semicircle (traceSub); `pair_data`: two cores in arcs shorter than `1/2`,
translated to their least arcs, form the data of Lemma orderholes.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle
local notation "arc" => CirclePlan.arc 1

variable {F : FailSeq} (hG : GoodLimit F)

lemma core_closed (i : Fin 3) : IsClosed (hG.Cr.core i) := Measure.isClosed_support

lemma core_cl (i : Fin 3) : hG.Cr.core i ⊆ closure (gint hG.L.G (hG.Cr.core i)) :=
  subset_closure_gint (hG.regular i) (core_subset_G hG i)

lemma gint_core (i : Fin 3) : gint hG.L.G (hG.Cr.core i) = hG.Cr.openCore i := by
  rw [gint_eq_val_interior, hG.openCore_eq i]

lemma core_null (i : Fin 3) :
    (hG.L.μ : Measure Amb) (hG.Cr.core i \ gint hG.L.G (hG.Cr.core i)) = 0 := by
  have h := hG.nullFrontier i
  have hcl : IsClosed (rel hG.L.G (hG.Cr.core i)) :=
    (core_closed hG i).preimage continuous_subtypeVal
  rw [frontier, hcl.closure_eq] at h
  refine measure_mono_null ?_ h
  rintro x ⟨hx, hxi⟩
  refine ⟨⟨x, core_subset_G hG i hx⟩, ⟨hx, fun hint => hxi ?_⟩, rfl⟩
  rw [gint_eq_val_interior]; exact ⟨_, hint, rfl⟩

lemma core_mass (hα : hG.α = 1 / 4) (i : Fin 3) :
    Measure.real (hG.L.μ : Measure Amb) (hG.Cr.core i) = 1 / 4 := by
  rw [measureReal_def, measure_core hG i]
  fin_cases i <;> simp [sizeLim, hα] <;> norm_num

lemma core_nonempty (hα : hG.α = 1 / 4) (i : Fin 3) : (hG.Cr.core i).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have := core_mass hG hα i
  rw [h] at this; simp at this

lemma K_subset_G (hα : hG.α = 1 / 4) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    hG.Cr.K i ⊆ hG.L.G := by
  intro x hx
  obtain ⟨y, hy⟩ := core_nonempty hG hα j
  have hxy : x + y ∈ (hG.L.G : Set Amb) \ -(hG.Cr.openCore k) := by
    rw [← hG.traceEq i j k hij hjk hik]; exact ⟨x, hx, y, hy, rfl⟩
  have := hG.L.G.sub_mem hxy.1 (core_subset_G hG j hy)
  simpa using this

lemma openCore_mass (hα : hG.α = 1 / 4) (k : Fin 3) :
    Measure.real (hG.L.μ : Measure Amb) (hG.Cr.openCore k) = 1 / 4 := by
  rw [← gint_core]
  have h1 := core_mass hG hα k
  have h2 := measureReal_sdiff (μ := (hG.L.μ : Measure Amb)) (s₁ := hG.Cr.core k)
    (s₂ := gint hG.L.G (hG.Cr.core k)) gint_subset (measurableSet_gint hG.L.closed)
  have h3 : Measure.real (hG.L.μ : Measure Amb) (hG.Cr.core k \ gint hG.L.G (hG.Cr.core k)) = 0 := by
    rw [measureReal_def, core_null hG k]; simp
  linarith

/-- **`μ (X + Y) ≤ 3/4`** for two distinct cores. -/
lemma sum_mass (hα : hG.α = 1 / 4) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Measure.real (hG.L.μ : Measure Amb) (hG.Cr.core i + hG.Cr.core j) ≤ 3 / 4 := by
  have hsub : hG.Cr.core i + hG.Cr.core j ⊆ (hG.L.G : Set Amb) \ -(hG.Cr.openCore k) := by
    rw [← hG.traceEq i j k hij hjk hik]; exact add_subset_add_right (hG.coreSubTrace i)
  have hm : MeasurableSet (hG.Cr.openCore k) := by
    rw [← gint_core]; exact measurableSet_gint hG.L.closed
  calc Measure.real (hG.L.μ : Measure Amb) (hG.Cr.core i + hG.Cr.core j)
      ≤ Measure.real (hG.L.μ : Measure Amb) ((hG.L.G : Set Amb) \ -(hG.Cr.openCore k)) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = 1 - 1 / 4 := by
        have hOG : -(hG.Cr.openCore k) ⊆ (hG.L.G : Set Amb) := by
          intro x hx
          have : -x ∈ hG.L.G := by
            rw [← gint_core] at hx; exact gint_subset_G hx
          simpa using hG.L.G.neg_mem this
        rw [measureReal_sdiff hOG hm.neg]
        have hG1 : Measure.real (hG.L.μ : Measure Amb) (hG.L.G : Set Amb) = 1 := by
          rw [measureReal_def, show (hG.L.μ : Measure Amb) (hG.L.G : Set Amb) =
            (hG.L.μ : Measure Amb) univ from by rw [← measure_inter_G hG univ, univ_inter]]
          simp
        have hneg : Measure.real (hG.L.μ : Measure Amb) (-(hG.Cr.openCore k)) =
            Measure.real (hG.L.μ : Measure Amb) (hG.Cr.openCore k) := by
          rw [measureReal_def, measureReal_def, measure_neg hG hm]
        rw [hG1, hneg, openCore_mass hG hα k]
    _ = 3 / 4 := by norm_num

/-! ### Translates -/

lemma gint_translate {P : Set Amb} {g : Amb} (hg : g ∈ hG.L.G) :
    gint hG.L.G ((fun x => x + g) ⁻¹' P) = (fun x => x + g) ⁻¹' gint hG.L.G P := by
  have hcont : ∀ c : Amb, Continuous fun x : Amb => x + c := fun c => continuous_id.add continuous_const
  ext x; constructor
  · rintro ⟨hxG, U, hU, hxU, hUP⟩
    refine ⟨hG.L.G.add_mem hxG hg, (fun z => z + -g) ⁻¹' U, hU.preimage (hcont _), by simpa using hxU, ?_⟩
    rintro z ⟨hzU, hzG⟩
    have := hUP ⟨hzU, hG.L.G.add_mem hzG (hG.L.G.neg_mem hg)⟩
    simpa using this
  · rintro ⟨hxG, U, hU, hxU, hUP⟩
    have hx : x ∈ hG.L.G := by
      have := hG.L.G.sub_mem hxG hg; simpa using this
    refine ⟨hx, (fun z => z + g) ⁻¹' U, hU.preimage (hcont _), hxU, ?_⟩
    rintro z ⟨hzU, hzG⟩
    exact hUP ⟨hzU, hG.L.G.add_mem hzG hg⟩

lemma cl_translate {P : Set Amb} (hP : P ⊆ closure (gint hG.L.G P)) {g : Amb} (hg : g ∈ hG.L.G) :
    (fun x => x + g) ⁻¹' P ⊆ closure (gint hG.L.G ((fun x => x + g) ⁻¹' P)) := by
  rw [gint_translate hG hg]
  have := (Homeomorph.addRight g).preimage_closure (gint hG.L.G P)
  simp only [Homeomorph.coe_addRight] at this
  rw [← this]
  exact preimage_mono hP

lemma add_translate (P Q : Set Amb) (g h : Amb) :
    (fun x => x + g) ⁻¹' P + (fun x => x + h) ⁻¹' Q = (fun x => x + (g + h)) ⁻¹' (P + Q) := by
  ext z; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨x + g, hx, y + h, hy, ?_⟩
    show x + g + (y + h) = x + y + (g + h); abel
  · rintro ⟨p, hp, q, hq, hpq⟩
    refine ⟨p - g, by simpa using hp, q - h, by simpa using hq, ?_⟩
    have hpq' : p + q = z + (g + h) := hpq
    show p - g + (q - h) = z
    rw [show p - g + (q - h) = p + q - (g + h) by abel, hpq']; abel

lemma measureReal_translate {P : Set Amb} (hP : MeasurableSet P) {g : Amb} (hg : g ∈ hG.L.G) :
    Measure.real (hG.L.μ : Measure Amb) ((fun x => x + g) ⁻¹' P) =
      Measure.real (hG.L.μ : Measure Amb) P := by
  rw [measureReal_def, measureReal_def, measure_preimage_add hG hP hg]

lemma null_translate {P : Set Amb} (hP : (hG.L.μ : Measure Amb) (P \ gint hG.L.G P) = 0) {g : Amb}
    (hg : g ∈ hG.L.G) :
    (hG.L.μ : Measure Amb) ((fun x => x + g) ⁻¹' P \ gint hG.L.G ((fun x => x + g) ⁻¹' P)) = 0 := by
  rw [gint_translate hG hg, ← preimage_diff]
  refine measure_mono_null (preimage_mono (subset_toMeasurable (hG.L.μ : Measure Amb)
    (P \ gint hG.L.G P))) ?_
  rw [measure_preimage_add hG (measurableSet_toMeasurable _ _) hg, measure_toMeasurable, hP]

/-! ### Window from a band -/

variable {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- **The third trace in a semicircle**: if every point of `G` over the open phases `(c, c+1/2)` is,
after translation by `g`, in `openCore i + openCore j`, then `χ (K k)` lies in a closed semicircle. -/
lemma window_of_band (hα : hG.α = 1 / 4) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {g : Amb} (hg : g ∈ hG.L.G) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c + 1 / 2 < 1)
    (hband : ∀ z ∈ hG.L.G, theta χ z ∈ Ioo c (c + 1 / 2) →
      z + g ∈ hG.Cr.openCore i + hG.Cr.openCore j) :
    InWindow (χ '' hG.Cr.K k) (1 / 2) := by
  refine ⟨-c - 1 - theta χ g, ?_⟩
  rintro _ ⟨κ, hκ, rfl⟩
  have hκG : κ ∈ hG.L.G := K_subset_G hG hα k i j (Ne.symm hik) hij (Ne.symm hjk) hκ
  set z := -κ - g
  have hzG : z ∈ hG.L.G := hG.L.G.sub_mem (hG.L.G.neg_mem hκG) hg
  have hnot : theta χ z ∉ Ioo c (c + 1 / 2) := by
    intro hz
    obtain ⟨a, ha, b, hb, hab⟩ := hband z hzG hz
    have h1 : κ + a ∈ (hG.L.G : Set Amb) \ -(hG.Cr.core j) :=
      hG.traceSub k i j (Ne.symm hik) hij (Ne.symm hjk) ⟨κ, hκ, a, ha, rfl⟩
    apply h1.2
    have hb' : b ∈ hG.Cr.core j := by rw [← gint_core] at hb; exact gint_subset hb
    have : κ + a = -b := by
      have : a + b = -κ := by
        have hab' : a + b = z + g := hab
        rw [hab']; simp [z]
      have h2 : κ = -(a + b) := by rw [this, neg_neg]
      rw [h2]; abel
    rw [this]; simpa using hb'
  have hχ : χ κ = ((-theta χ z - theta χ g : ℝ) : 𝕋) := by
    have : κ = -z - g := by simp [z]
    rw [this, map_sub, map_neg, chi_eq_theta χ z, chi_eq_theta χ g, AddCircle.coe_sub,
      AddCircle.coe_neg]
  have h0 := theta_nonneg χ z
  have h1 := theta_lt_one χ z
  by_cases hz : c + 1 / 2 ≤ theta χ z
  · exact ⟨-theta χ z - theta χ g, ⟨by linarith, by linarith⟩, hχ.symm⟩
  · have hz' : theta χ z ≤ c := by
      by_contra h; push_neg at h hz; exact hnot ⟨h, hz⟩
    refine ⟨-theta χ z - theta χ g - 1, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hχ, AddCircle.coe_sub, show ((1:ℝ) : 𝕋) = 0 from AddCircle.coe_period (p := (1:ℝ)), sub_zero]

end BridgePlan.Windows
