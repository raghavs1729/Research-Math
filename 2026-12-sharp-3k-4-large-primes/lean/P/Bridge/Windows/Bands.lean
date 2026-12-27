import P.Bridge.Interfaces
import P.Bridge.Windows.ExtendChar

/-!
# Two small steps of §4 at four

* `index_eq_two_of_measure` (NOTES §1 (c), TIGHTFOUR "The subgroup has index at most two in H"): a measurable
  subgroup of a compact group `H ≤ Amb` with Haar mass `> 1/3` is `H` or has index two.
* `ker_trivial_of_band` (w5 Lemma fourinputs (c), LARGEPRIMES l.568–570: "When a core is a union of full
  bands its character has trivial kernel by aperiodicity"): if a core is `G ∩ χ⁻¹ S`, then `χ` is injective
  on `G`.
-/

open MeasureTheory Set Filter

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

section IndexMeasure

variable (H : AddSubgroup Amb) [CompactSpace H]

/-- A measurable subgroup of Haar mass `> 1/3` is everything or of index two. -/
theorem index_eq_two_of_measure (Γ : AddSubgroup H) (hΓ : MeasurableSet (Γ : Set H))
    (hm : 1 / 3 < haarH H Γ) : Γ = ⊤ ∨ Γ.index = 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, h2⟩ := hcon
  obtain ⟨a, haΓ⟩ : ∃ a, a ∉ Γ := by
    by_contra h; push Not at h; exact hne (eq_top_iff.2 fun x _ => h x)
  obtain ⟨b, hb⟩ : ∃ b, ¬ Xor (b + a ∈ Γ) (b ∈ Γ) := by
    by_contra h; push Not at h; exact h2 (AddSubgroup.index_eq_two_iff.2 ⟨a, h⟩)
  have hbΓ : b ∉ Γ ∧ b + a ∉ Γ := by
    by_cases h1 : b ∈ Γ
    · have : b + a ∈ Γ := by simpa [xor_iff_iff_not, h1] using hb
      exact absurd ((Γ.add_mem_cancel_left h1).1 this) haΓ
    · have : b + a ∉ Γ := by
        intro h; exact hb (by simp [Xor, h, h1])
      exact ⟨h1, this⟩
  set m := haarH H
  let S : H → Set H := fun c => (fun x => c + x) ⁻¹' (Γ : Set H)
  have hSm : ∀ c, MeasurableSet (S c) := fun c => hΓ.preimage (measurable_const_add c)
  have hSμ : ∀ c, m (S c) = m Γ := fun c => measure_preimage_add m c _
  have hdisj : ∀ c d, c - d ∉ Γ → Disjoint (S c) (S d) := by
    intro c d hcd
    rw [Set.disjoint_left]
    intro x hc hd
    apply hcd
    have := Γ.sub_mem hc hd
    simpa using this
  have d01 : Disjoint (S 0) (S (-b)) := hdisj _ _ (by simpa using hbΓ.1)
  have d02 : Disjoint (S 0) (S (-(b + a))) := hdisj _ _ (by simpa using hbΓ.2)
  have d12 : Disjoint (S (-b)) (S (-(b + a))) := hdisj _ _ (by
    have : -b - -(b + a) = a := by abel
    rw [this]; exact haΓ)
  have hunion : m (S 0 ∪ S (-b) ∪ S (-(b + a))) = 3 * m Γ := by
    rw [measure_union (Disjoint.union_left d02 d12) (hSm _), measure_union d01 (hSm _), hSμ, hSμ,
      hSμ]
    ring
  have hle : 3 * m Γ ≤ 1 := by
    rw [← hunion, ← haarH_univ H]; exact measure_mono (subset_univ _)
  have : (1 : ENNReal) < 3 * m Γ := by
    have h3 : (1 / 3 : ENNReal) * 3 = 1 := by
      rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    have h4 : (1 / 3 : ENNReal) * 3 < m Γ * 3 :=
      ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) hm
    rw [h3, mul_comm] at h4
    exact h4
  exact absurd hle (not_le.2 this)

end IndexMeasure

section Band

variable {F : FailSeq}

/-- **A core that is a union of full fibres of `χ` forces `χ` injective on `G`** (aperiodicity). -/
theorem ker_trivial_of_band (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (i : Fin 3)
    (S : Set 𝕋) (hS : hG.Cr.core i = (hG.L.G : Set Amb) ∩ χ ⁻¹' S) :
    ∀ g ∈ hG.L.G, χ g = 0 → g = 0 := by
  intro g hg hχg
  apply hG.aperiodic i g hg
  set μ : Measure Amb := (hG.L.μ : Measure Amb)
  have hinv : (μ.map fun x => x + g) = μ := hG.L.invariant g hg
  have hmeas : Measurable fun x : Amb => x + g := measurable_add_const g
  have hqmp : QuasiMeasurePreserving (fun x : Amb => x + g) μ μ :=
    ⟨hmeas.aemeasurable, by rw [hinv]⟩
  -- the core is exactly `g`-invariant
  have hcore : ∀ x, x ∈ hG.Cr.core i ↔ x + g ∈ hG.Cr.core i := by
    intro x
    rw [hS]
    simp only [mem_inter_iff, SetLike.mem_coe, mem_preimage, map_add, hχg, add_zero]
    constructor
    · rintro ⟨hx, hs⟩; exact ⟨hG.L.G.add_mem hx hg, hs⟩
    · rintro ⟨hx, hs⟩
      refine ⟨?_, hs⟩
      have := hG.L.G.sub_mem hx hg
      simpa using this
  have hD : hG.Cr.D i =ᵐ[μ] hG.Cr.core i := hG.aeD i
  have hD' : ((fun x => x + g) ⁻¹' hG.Cr.D i : Set Amb) =ᵐ[μ] (fun x => x + g) ⁻¹' hG.Cr.core i :=
    hqmp.preimage_ae_eq hD
  filter_upwards [hD, hD'] with x h1 h2
  have e2 : x + g ∈ hG.Cr.D i ↔ x + g ∈ hG.Cr.core i := h2
  rw [h1, e2]
  exact hcore x

end Band

end BridgePlan.Windows
