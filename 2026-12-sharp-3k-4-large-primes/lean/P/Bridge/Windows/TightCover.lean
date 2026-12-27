import P.Bridge.Windows.BandSetup

/-!
# Least covering arcs ("tight covers", w5 Step C4 at four, paragraph "Tight covers")

`least_arc`: a nonempty closed `S ⊆ 𝕋` inside an arc of length `L < 1` lies in a least arc
`arc a (b − a)` whose two ends are points of `S`. `arc_length_ge`: an arc containing two points at
distance `d` (one way round) has length `≥ min (d, 1 − d)`; hence for `b − a ≤ 1/2` no covering arc is
shorter than `b − a` (`least_arc_min`). A cover is *tight* when `b − a = 1/2`.
-/

open Set MeasureTheory Topology

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle
local notation "arc" => CirclePlan.arc 1

/-- **The least covering arc.** -/
theorem least_arc {S : Set 𝕋} (hS : IsClosed S) (hne : S.Nonempty) {c L : ℝ} (hL0 : 0 ≤ L)
    (hL : L < 1) (h : S ⊆ arc c L) :
    ∃ a b : ℝ, c ≤ a ∧ a ≤ b ∧ b ≤ c + L ∧ S ⊆ arc a (b - a) ∧ (a : 𝕋) ∈ S ∧ (b : 𝕋) ∈ S := by
  set D : Set ℝ := Icc c (c + L) ∩ ((↑) : ℝ → 𝕋) ⁻¹' S with hD
  have hDc : IsCompact D :=
    isCompact_Icc.inter_right (hS.preimage (AddCircle.continuous_mk' 1))
  have hDne : D.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨s, hs, rfl⟩ := h hx
    exact ⟨s, hs, hx⟩
  set a := sInf D
  set b := sSup D
  have ha : a ∈ D := hDc.sInf_mem hDne
  have hb : b ∈ D := hDc.sSup_mem hDne
  refine ⟨a, b, ha.1.1, csInf_le_csSup hDne hDc.bddBelow hDc.bddAbove, hb.1.2, ?_, ha.2, hb.2⟩
  intro x hx
  obtain ⟨s, hs, rfl⟩ := h hx
  have hsD : s ∈ D := ⟨hs, hx⟩
  exact ⟨s, ⟨csInf_le hDc.bddBelow hsD, by linarith [le_csSup hDc.bddAbove hsD]⟩, rfl⟩

/-- An arc of length `L' < 1` containing `a` and `b` (`0 ≤ b − a < 1`) has
`L' ≥ b − a` or `L' ≥ 1 − (b − a)`. -/
theorem arc_length_ge {a b a' L' : ℝ} (hL0 : 0 ≤ L') (hab : 0 ≤ b - a) (hab1 : b - a < 1)
    (ha : (a : 𝕋) ∈ arc a' L') (hb : (b : 𝕋) ∈ arc a' L') : b - a ≤ L' ∨ 1 - (b - a) ≤ L' := by
  have u := (mem_arc_iff hL0).1 ha
  have v := (mem_arc_iff hL0).1 hb
  have fu := Int.floor_add_fract (a - a')
  have fv := Int.floor_add_fract (b - a')
  have nu := Int.fract_nonneg (a - a')
  have nv := Int.fract_nonneg (b - a')
  set k : ℤ := ⌊b - a'⌋ - ⌊a - a'⌋
  have hk : (k : ℝ) = (b - a) - (Int.fract (b - a') - Int.fract (a - a')) := by
    simp only [k]; push_cast; linarith
  have hk1 : (-1 : ℝ) < k := by rw [hk]; linarith [Int.fract_lt_one (b - a')]
  have hk2 : (k : ℝ) < 2 := by rw [hk]; linarith [Int.fract_lt_one (a - a')]
  have hk1' : -1 < k := by exact_mod_cast hk1
  have hk2' : k < 2 := by exact_mod_cast hk2
  have : k = 0 ∨ k = 1 := by omega
  rcases this with h0 | h1
  · left; rw [h0] at hk; push_cast at hk; linarith
  · right; rw [h1] at hk; push_cast at hk; linarith

/-- **Minimality** of the least arc when it has length `≤ 1/2`. -/
theorem least_arc_min {S : Set 𝕋} {a b : ℝ} (hab : 0 ≤ b - a) (hab2 : b - a ≤ 1 / 2)
    (ha : (a : 𝕋) ∈ S) (hb : (b : 𝕋) ∈ S) {a' L' : ℝ} (hL0 : 0 ≤ L') (h : S ⊆ arc a' L') :
    b - a ≤ L' := by
  rcases arc_length_ge hL0 hab (by linarith) (h ha) (h hb) with h1 | h1 <;> linarith

end BridgePlan.Windows
