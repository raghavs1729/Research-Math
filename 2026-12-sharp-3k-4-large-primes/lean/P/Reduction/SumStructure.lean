import P.Reduction.Window

/-!
# The sum of two arc lists and of their right enlargements (B1.2b)

`sum_structure`: for nonempty weak arc lists `A, B` on `𝕋` with `μ(A+B) < 1` there are a window start
`x₀`, a finite family `R` of intervals in `(x₀, x₀+1)`, separated by more than `δ₁ > 0`, such that for
all right enlargements `δA, δB ≥ 0` with `δA + δB < δ₁` the sum of the enlarged lists is the union of
the arcs `[x.1, x.2 + δA + δB]`, `x ∈ R`.
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Reduction

open Circle

theorem sum_structure {m n : ℕ} (A : WArcList m) (B : WArcList n) (hm : 0 < m) (hn : 0 < n)
    (hAB : volume (A.toSet + B.toSet) < 1) :
    ∃ (x₀ δ₁ : ℝ) (R : Finset (ℝ × ℝ)), 0 < δ₁ ∧ R.Nonempty ∧ (∀ x ∈ R, x.1 ≤ x.2) ∧
      (∀ x ∈ R, x₀ < x.1 ∧ x.2 + δ₁ < x₀ + 1) ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → x.2 + δ₁ < y.1 ∨ y.2 + δ₁ < x.1) ∧
      ∀ δA δB : ℝ, 0 ≤ δA → 0 ≤ δB → δA + δB < δ₁ →
        (⋃ i, ((↑) : ℝ → 𝕋) '' Icc (A.b i) (A.e i + δA)) +
          (⋃ j, ((↑) : ℝ → 𝕋) '' Icc (B.b j) (B.e j + δB)) =
        ⋃ x ∈ R, ((↑) : ℝ → 𝕋) '' Icc x.1 (x.2 + (δA + δB)) := by
  classical
  set p : Fin m × Fin n → ℝ := fun t => A.b t.1 + B.b t.2
  set q : Fin m × Fin n → ℝ := fun t => A.e t.1 + B.e t.2
  have hpq : ∀ t, p t ≤ q t := fun t => add_le_add (A.le t.1) (B.le t.2)
  have hsum : ∀ δA δB : ℝ, 0 ≤ δA → 0 ≤ δB →
      (⋃ i, ((↑) : ℝ → 𝕋) '' Icc (A.b i) (A.e i + δA)) +
        (⋃ j, ((↑) : ℝ → 𝕋) '' Icc (B.b j) (B.e j + δB)) =
      ⋃ t : Fin m × Fin n, ((↑) : ℝ → 𝕋) '' Icc (p t) (q t + (δA + δB)) := by
    intro δA δB hA hB
    rw [iUnion_add_iUnion _ _ _ _ (fun i => by linarith [A.le i]) (fun j => by linarith [B.le j]),
      Set.iUnion_prod']
    refine iUnion_congr fun i => iUnion_congr fun j => ?_
    simp only [p, q]
    congr 2
    ring
  have hsum0 : A.toSet + B.toSet = ⋃ t : Fin m × Fin n, ((↑) : ℝ → 𝕋) '' Icc (p t) (q t) := by
    have := hsum 0 0 le_rfl le_rfl
    simp only [add_zero] at this
    exact this
  -- a point outside the slightly enlarged sum
  set v := (volume (A.toSet + B.toSet)).toReal
  have hne : volume (A.toSet + B.toSet) ≠ ⊤ := measure_ne_top _ _
  have hv : v < 1 := by
    have := (ENNReal.toReal_lt_toReal hne ENNReal.one_ne_top).2 hAB
    rwa [ENNReal.toReal_one] at this
  set c : ℝ := ((Fintype.card (Fin m × Fin n) : ℕ) : ℝ)
  set δ₀ := min (1 / 2) ((1 - v) / (2 * (c + 1)))
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hcδ : c * δ₀ < 1 - v := by
    have h1 : δ₀ ≤ (1 - v) / (2 * (c + 1)) := min_le_right _ _
    have h2 : δ₀ * (2 * (c + 1)) ≤ 1 - v := by rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith
  set S' := ⋃ t : Fin m × Fin n, ((↑) : ℝ → 𝕋) '' Icc (p t) (q t + δ₀)
  have hS' : volume S' < 1 := by
    have hsub : S' ⊆ (A.toSet + B.toSet) ∪ ⋃ t : Fin m × Fin n, ((↑) : ℝ → 𝕋) '' Icc (q t) (q t + δ₀) := by
      refine iUnion_subset fun t => ?_
      rintro _ ⟨s, hs, rfl⟩
      by_cases hsq : s ≤ q t
      · left; rw [hsum0]; exact mem_iUnion.2 ⟨t, s, ⟨hs.1, hsq⟩, rfl⟩
      · right; exact mem_iUnion.2 ⟨t, s, ⟨(not_le.1 hsq).le, hs.2⟩, rfl⟩
    have h2 : ∀ t, volume (((↑) : ℝ → 𝕋) '' Icc (q t) (q t + δ₀)) ≤ ENNReal.ofReal δ₀ := fun t => by
      exact volume_image_Icc_le hδ₀.le (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    have h3 : volume S' ≤ ENNReal.ofReal v + ∑ _t : Fin m × Fin n, ENNReal.ofReal δ₀ := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
      · rw [ENNReal.ofReal_toReal hne]
      · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun t _ => h2 t)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hδ₀.le), ← ENNReal.ofReal_add
      ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => hδ₀.le), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at h3
    refine lt_of_le_of_lt h3 (ENNReal.ofReal_lt_one.2 ?_)
    linarith
  obtain ⟨x, hx⟩ : ∃ x : 𝕋, x ∉ S' := by
    by_contra hcon
    push Not at hcon
    have : volume (univ : Set 𝕋) ≤ volume S' := measure_mono fun x _ => hcon x
    rw [AddCircle.measure_univ, ENNReal.ofReal_one] at this
    exact absurd hS' (not_lt.2 this)
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  -- lifts of the pair arcs into the window
  have hk : ∀ t, ∃ k : ℤ, x₀ < p t + k ∧ q t + δ₀ + k < x₀ + 1 := fun t =>
    exists_lift fun h => hx (mem_iUnion.2 ⟨t, h⟩)
  choose k hk using hk
  set s : Finset (ℝ × ℝ) := Finset.univ.image fun t => (p t + k t, q t + k t)
  have hs : ∀ y ∈ s, y.1 ≤ y.2 := by
    intro y hy
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hy
    simp only; linarith [hpq t]
  have hswin : ∀ y ∈ s, x₀ < y.1 ∧ y.2 + δ₀ < x₀ + 1 := by
    intro y hy
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨(hk t).1, by simp only; linarith [(hk t).2]⟩
  obtain ⟨R, hR⟩ := exists_merged s hs
  -- the gaps of `R`
  obtain ⟨γ, hγ, hγR⟩ := exists_pos_le (ι := R × R)
    (fun z => if z.1.1.2 < z.2.1.1 then z.2.1.1 - z.1.1.2 else z.1.1.1 - z.2.1.2)
    (fun z => z.1 ≠ z.2) (by
      rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hxy
      have hne : x ≠ y := fun h => hxy (by simp only [h])
      simp only
      split_ifs with h
      · linarith
      · rcases hR.sep x hx y hy hne with h' | h'
        · exact absurd h' h
        · linarith)
  set δ₁ := min γ δ₀
  have hδ₁ : 0 < δ₁ := lt_min hγ hδ₀
  refine ⟨x₀, δ₁, R, hδ₁, ?_, hR.le, ?_, ?_, ?_⟩
  · obtain ⟨t⟩ : Nonempty (Fin m × Fin n) := ⟨(⟨0, hm⟩, ⟨0, hn⟩)⟩
    obtain ⟨x, hx, -⟩ := hR.cover _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    exact ⟨x, hx⟩
  · intro x hx
    constructor
    · have hx1 : x.1 ∈ ⋃ y ∈ R, Icc y.1 y.2 := mem_iUnion₂.2 ⟨x, hx, le_rfl, hR.le x hx⟩
      rw [hR.union] at hx1
      obtain ⟨y, hy, hy1⟩ := mem_iUnion₂.1 hx1
      linarith [(hswin y hy).1, hy1.1]
    · obtain ⟨y, hy, hyx⟩ := hR.right x hx
      have := (hswin y hy).2
      have : δ₁ ≤ δ₀ := min_le_right _ _
      linarith
  · intro x hx y hy hxy
    have := hγR ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ (fun h => hxy (congrArg Subtype.val h))
    have hγ₁ : δ₁ ≤ γ := min_le_left _ _
    simp only at this
    split_ifs at this with h
    · left; linarith
    · right; linarith
  · intro δA δB hδA hδB hδ
    set δ := δA + δB
    have hδ0 : 0 ≤ δ := add_nonneg hδA hδB
    calc _ = ⋃ t : Fin m × Fin n, ((↑) : ℝ → 𝕋) '' Icc (p t) (q t + δ) := hsum δA δB hδA hδB
      _ = ⋃ y ∈ s, ((↑) : ℝ → 𝕋) '' Icc y.1 (y.2 + δ) := by
        rw [Finset.set_biUnion_finset_image]
        simp only [Finset.mem_univ, iUnion_true]
        refine iUnion_congr fun t => ?_
        rw [← image_Icc_add_int (p t) (q t + δ) (k t)]
        congr 2
        ring
      _ = ((↑) : ℝ → 𝕋) '' ⋃ y ∈ s, Icc y.1 (y.2 + δ) := by rw [image_iUnion₂]
      _ = ((↑) : ℝ → 𝕋) '' ⋃ x ∈ R, Icc x.1 (x.2 + δ) := by rw [biUnion_enlarge_eq hR hs hδ0]
      _ = _ := by rw [image_iUnion₂]

end Reduction
