import P.Bridge.Windows.ThreeTight12

/-!
# Three tight cores, case A: from the shape to the core (w5 Step 8 end)

`arcO v a b`, `arcC v a b`: the arcs `v + (a,b)`, `v + [a,b]` of the circle. `dense_band`: a closed set
containing `G ∩ ψ⁻¹ A` contains `G ∩ ψ⁻¹ (closure A)` (`ψ` surjective on `G`). `closure_split`: a
regular closed set over `[0,1/2]` is the closure of its points of phase in `(0,1/2) \ {t}`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- Open arc `v + (a,b)`. -/
def arcO (v : 𝕋) (a b : ℝ) : Set 𝕋 := (fun r : ℝ => v + (r : 𝕋)) '' Ioo a b
/-- Closed arc `v + [a,b]`. -/
def arcC (v : 𝕋) (a b : ℝ) : Set 𝕋 := (fun r : ℝ => v + (r : 𝕋)) '' Icc a b

lemma cont_arc (v : 𝕋) : Continuous fun r : ℝ => v + (r : 𝕋) :=
  continuous_const.add (AddCircle.continuous_mk' 1)

lemma isClosed_arcC (v : 𝕋) (a b : ℝ) : IsClosed (arcC v a b) :=
  (isCompact_Icc.image (cont_arc v)).isClosed

lemma arcC_subset_closure {v : 𝕋} {a b : ℝ} (hab : a < b) : arcC v a b ⊆ closure (arcO v a b) := by
  unfold arcC arcO
  rw [← closure_Ioo hab.ne]
  exact image_closure_subset_closure_image (cont_arc v)

lemma closure_arcO {v : 𝕋} {a b : ℝ} : closure (arcO v a b) ⊆ arcC v a b :=
  closure_minimal (image_mono Ioo_subset_Icc_self) (isClosed_arcC v a b)

lemma arcC_union {v : 𝕋} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    arcC v a b ∪ arcC v b c = arcC v a c := by
  unfold arcC; rw [← image_union, Icc_union_Icc_eq_Icc hab hbc]

lemma arcC_eq_coe (v : 𝕋) (a b : ℝ) :
    arcC v a b = ((↑) : ℝ → 𝕋) '' Icc (lift v + a) (lift v + b) := by
  ext y; constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨lift v + r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, by rw [AddCircle.coe_add, coe_lift]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r - lift v, ⟨by linarith [hr.1], by linarith [hr.2]⟩, by
      show v + ((r - lift v : ℝ) : 𝕋) = r
      rw [AddCircle.coe_sub, coe_lift]; abel⟩

/-- **Density**: a closed set containing `G ∩ ψ⁻¹ A` contains `G ∩ ψ⁻¹ (closure A)`. -/
lemma dense_band (ψ : ContinuousAddMonoidHom Amb 𝕋) (hψs : ∀ y : 𝕋, ∃ g ∈ hG.L.G, ψ g = y)
    {P : Set Amb} (hP : IsClosed P) {A : Set 𝕋} (hA : (hG.L.G : Set Amb) ∩ ψ ⁻¹' A ⊆ P) :
    (hG.L.G : Set Amb) ∩ ψ ⁻¹' closure A ⊆ P := by
  rintro x ⟨hxG, hxA⟩
  rw [← hP.closure_eq, mem_closure_iff_nhds]
  intro V hV
  have hn := chi_image_mem_nhds hG ψ hψs hxG hV
  obtain ⟨_, ⟨y, ⟨hyV, hyG⟩, rfl⟩, hyA⟩ := mem_closure_iff_nhds.1 hxA _ hn
  exact ⟨y, hyV, hA ⟨hyG, hyA⟩⟩

/-- **A regular closed set over `[0,1/2]` is the closure of its points off one phase.** -/
lemma closure_split (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {P : Set Amb}
    (hreg : P ⊆ closure (gint hG.L.G P)) (hband : ∀ x ∈ P, theta χ x ∈ Icc 0 (1 / 2)) (t : ℝ) :
    P ⊆ closure {x | x ∈ P ∧ x ∈ hG.L.G ∧ theta χ x ∈ Ioo 0 (1 / 2) ∧ theta χ x ≠ t} := by
  intro x hx
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff.1 (hreg hx) U hU hxU
  obtain ⟨hzG, V, hV, hzV, hVP⟩ := hz
  have hzθ := gint_band' hsurj le_rfl hband ⟨hzG, V, hV, hzV, hVP⟩
  have hnear := exists_near' hsurj hzG (hU.inter hV) ⟨hzU, hzV⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  set δ := min ε (min (theta χ z) (1 / 2 - theta χ z)) / 2 with hδ
  have hm0 : 0 < min ε (min (theta χ z) (1 / 2 - theta χ z)) :=
    lt_min hε (lt_min hzθ.1 (by linarith [hzθ.2]))
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < ε := by have := min_le_left ε (min (theta χ z) (1 / 2 - theta χ z)); linarith
  have hδ2 : δ < theta χ z := by
    have := min_le_right ε (min (theta χ z) (1 / 2 - theta χ z))
    have := min_le_left (theta χ z) (1 / 2 - theta χ z); linarith
  have hδ3 : δ < 1 / 2 - theta χ z := by
    have := min_le_right ε (min (theta χ z) (1 / 2 - theta χ z))
    have := min_le_right (theta χ z) (1 / 2 - theta χ z); linarith
  -- one of `θz ± δ` differs from `t`
  obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s, dist s (theta χ z) < ε ∧ s ∈ Ioo 0 (1 / 2) ∧ s ≠ t := by
    by_cases h : theta χ z + δ = t
    · refine ⟨theta χ z - δ, ?_, ⟨by linarith, by linarith⟩, by linarith⟩
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · refine ⟨theta χ z + δ, ?_, ⟨by linarith, by linarith⟩, h⟩
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨y, ⟨⟨hyU, hyV⟩, hyG⟩, hχy⟩ := hball hs1
  have hyθ : theta χ y = s := theta_eq_of_chi χ hs2.1.le (by linarith [hs2.2]) hχy
  exact ⟨y, hyU, hVP ⟨hyV, hyG⟩, hyG, by rw [hyθ]; exact hs2, by rw [hyθ]; exact hs3⟩

/-- Lower band description. -/
def LB (P : Set Amb) (ψ : ContinuousAddMonoidHom Amb 𝕋) (v : 𝕋) (t : ℝ) : Prop :=
  ∀ x ∈ hG.L.G, theta χ x ∈ Ioo 0 t → (x ∈ P ↔ ψ x = ((theta χ x / 2 : ℝ) : 𝕋) + v)

/-- Upper band description. -/
def UB (P : Set Amb) (ψ : ContinuousAddMonoidHom Amb 𝕋) (v : 𝕋) (t : ℝ) : Prop :=
  ∀ x ∈ hG.L.G, theta χ x ∈ Ioo t (1 / 2) → (x ∈ P ↔ ψ x = ((theta χ x / 2 : ℝ) : 𝕋) + v)

variable (hG χ) in
/-- `2v = 0` from one point of the band. -/
lemma two_v {ψ : ContinuousAddMonoidHom Amb 𝕋} (hψ2 : ∀ g ∈ hG.L.G, 2 • ψ g = χ g) {v : 𝕋} {x : Amb}
    (hx : x ∈ hG.L.G) (h : ψ x = ((theta χ x / 2 : ℝ) : 𝕋) + v) : 2 • v = 0 := by
  have := hψ2 x hx
  rw [h, smul_add, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
    show 2 * (theta χ x / 2) = theta χ x by ring, chi_eq_theta χ x] at this
  simpa using this

/-- The phase of a point with a given `ψ`. -/
lemma theta_of_psi {ψ : ContinuousAddMonoidHom Amb 𝕋} (hψ2 : ∀ g ∈ hG.L.G, 2 • ψ g = χ g) {v : 𝕋}
    (hv : 2 • v = 0) {x : Amb} (hx : x ∈ hG.L.G) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2)
    (h : ψ x = v + (r : 𝕋)) : theta χ x = 2 * r := by
  apply theta_eq_of_chi χ (by linarith) (by linarith)
  rw [← hψ2 x hx, h, smul_add, hv, zero_add, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]

lemma LB_sub {P : Set Amb} {ψ : ContinuousAddMonoidHom Amb 𝕋} (hψ2 : ∀ g ∈ hG.L.G, 2 • ψ g = χ g)
    {v : 𝕋} (hv : 2 • v = 0) {t : ℝ} (ht : t ≤ 1 / 2) (h : LB (hG := hG) (χ := χ) P ψ v t) :
    (hG.L.G : Set Amb) ∩ ψ ⁻¹' arcO v 0 (t / 2) ⊆ P := by
  rintro x ⟨hx, r, hr, hψx⟩
  have hθ := theta_of_psi hψ2 hv hx hr.1.le (by linarith [hr.2]) hψx.symm
  refine (h x hx (by rw [hθ]; constructor <;> linarith [hr.1, hr.2])).2 ?_
  rw [← hψx, hθ, show 2 * r / 2 = r by ring, add_comm]

lemma UB_sub {P : Set Amb} {ψ : ContinuousAddMonoidHom Amb 𝕋} (hψ2 : ∀ g ∈ hG.L.G, 2 • ψ g = χ g)
    {v : 𝕋} (hv : 2 • v = 0) {t : ℝ} (ht0 : 0 ≤ t) (h : UB (hG := hG) (χ := χ) P ψ v t) :
    (hG.L.G : Set Amb) ∩ ψ ⁻¹' arcO v (t / 2) (1 / 4) ⊆ P := by
  rintro x ⟨hx, r, hr, hψx⟩
  have hθ := theta_of_psi hψ2 hv hx (by linarith [hr.1]) (by linarith [hr.2]) hψx.symm
  refine (h x hx (by rw [hθ]; constructor <;> linarith [hr.1, hr.2])).2 ?_
  rw [← hψx, hθ, show 2 * r / 2 = r by ring, add_comm]

/-- **A side with both bands at the same offset is a full band.** -/
theorem eq_band {P : Set Amb} (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) (hPcl : IsClosed P)
    (hreg : P ⊆ closure (gint hG.L.G P)) (hband : ∀ x ∈ P, theta χ x ∈ Icc 0 (1 / 2))
    {ψ : ContinuousAddMonoidHom Amb 𝕋} (hψ2 : ∀ g ∈ hG.L.G, 2 • ψ g = χ g)
    (hψs : ∀ y : 𝕋, ∃ g ∈ hG.L.G, ψ g = y) {v : 𝕋} (hv : 2 • v = 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < 1 / 2) (hL : LB (hG := hG) (χ := χ) P ψ v t) (hU : UB (hG := hG) (χ := χ) P ψ v t) :
    P = (hG.L.G : Set Amb) ∩ ψ ⁻¹' arcC v 0 (1 / 4) := by
  have hcl : IsClosed ((hG.L.G : Set Amb) ∩ ψ ⁻¹' arcC v 0 (1 / 4)) :=
    hG.L.closed.inter ((isClosed_arcC v 0 (1 / 4)).preimage ψ.continuous)
  apply Subset.antisymm
  · refine (closure_split hsurj hreg hband t).trans (closure_minimal ?_ hcl)
    rintro x ⟨hxP, hxG, hxθ, hxt⟩
    refine ⟨hxG, ?_⟩
    rcases lt_or_gt_of_ne hxt with hlt | hgt
    · have := (hL x hxG ⟨hxθ.1, hlt⟩).1 hxP
      exact ⟨theta χ x / 2, ⟨by linarith [hxθ.1], by linarith [hxθ.2]⟩, by rw [this, add_comm]⟩
    · have := (hU x hxG ⟨hgt, hxθ.2⟩).1 hxP
      exact ⟨theta χ x / 2, ⟨by linarith [hxθ.1], by linarith [hxθ.2]⟩, by rw [this, add_comm]⟩
  · have hA : (hG.L.G : Set Amb) ∩ ψ ⁻¹' (arcO v 0 (t / 2) ∪ arcO v (t / 2) (1 / 4)) ⊆ P := by
      rintro x ⟨hx, hx' | hx'⟩
      · exact LB_sub hψ2 hv ht.le hL ⟨hx, hx'⟩
      · exact UB_sub hψ2 hv ht0 hU ⟨hx, hx'⟩
    refine Subset.trans ?_ (dense_band ψ hψs hPcl hA)
    refine inter_subset_inter_right _ (preimage_mono ?_)
    rcases ht0.lt_or_eq with htpos | ht0'
    · rw [← arcC_union (b := t / 2) (by linarith) (by linarith), closure_union]
      exact union_subset_union (arcC_subset_closure (by linarith))
        (arcC_subset_closure (by linarith))
    · rw [← ht0', zero_div, closure_union]
      exact (arcC_subset_closure (by norm_num)).trans subset_union_right

end BridgePlan.Windows
