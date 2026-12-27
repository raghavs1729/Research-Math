import P.Bridge.Interfaces
import P.Bridge.Windows.CircleChar

/-!
# Characters of `𝕋^ℕ` and the character transfer (4.0, special case)

* `small_of_tail`, `zero_of_nsmul_small`: no small subgroups; a continuous character of `Amb = ℕ → 𝕋`
  vanishes on the coordinates beyond some `J`.
* `ambChar_eq_sum`: every continuous character of `Amb` is `x ↦ ∑_{j<J} n_j • x_j`.
* `character_transfer`: 4.0, realization of characters by nonzero frequencies on late grids.
-/

open Filter Topology

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

/-- No small subgroups in the circle: if all multiples of `y` have norm `< 1/4`, then `y = 0`. -/
lemma zero_of_nsmul_small (y : 𝕋) (h : ∀ m : ℕ, ‖m • y‖ < 1 / 4) : y = 0 := by
  obtain ⟨r, rfl, hr⟩ := exists_rep y
  have hr4 : |r| < 1 / 4 := by rw [hr]; simpa using h 1
  by_contra hne
  have hr0 : r ≠ 0 := by rintro rfl; simp at hne
  have hpos : 0 < |r| := abs_pos.2 hr0
  set m : ℕ := ⌈1 / (4 * |r|)⌉₊ with hm
  have hm1 : 1 / (4 * |r|) ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < 1 / (4 * |r|) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlow : 1 / 4 ≤ m * |r| := by
    rw [div_le_iff₀ (by positivity)] at hm1; linarith
  have hhigh : m * |r| < 1 / 2 := by
    have : (m : ℝ) * |r| < (1 / (4 * |r|) + 1) * |r| := mul_lt_mul_of_pos_right hm2 hpos
    have e : (1 / (4 * |r|) + 1) * |r| = 1 / 4 + |r| := by field_simp
    linarith
  have hnorm : ‖((m * r : ℝ) : 𝕋)‖ = |m * r| := by
    rw [AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero]
    rw [abs_mul, Nat.abs_cast]; norm_num; linarith
  have := h m
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, hnorm, abs_mul, Nat.abs_cast] at this
  linarith

/-- A continuous character of `Amb` vanishes on the vectors supported beyond some `J`. -/
lemma exists_tail_zero (χ : ContinuousAddMonoidHom Amb 𝕋) :
    ∃ J : ℕ, ∀ x : Amb, (∀ j < J, x j = 0) → χ x = 0 := by
  have hV : IsOpen (χ ⁻¹' Metric.ball (0 : 𝕋) (1 / 4)) :=
    Metric.isOpen_ball.preimage χ.continuous
  have h0 : (0 : Amb) ∈ χ ⁻¹' Metric.ball (0 : 𝕋) (1 / 4) := by simp
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hV 0 h0
  refine ⟨I.sup id + 1, fun x hx => ?_⟩
  have hsmall : ∀ y : Amb, (∀ j < I.sup id + 1, y j = 0) → ‖χ y‖ < 1 / 4 := by
    intro y hy
    have : y ∈ (I : Set ℕ).pi u := by
      intro a ha
      have : a < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)
      rw [hy a this]
      exact (hu a ha).2
    simpa using hsub this
  apply zero_of_nsmul_small
  intro m
  rw [← map_nsmul]
  exact hsmall _ (fun j hj => by simp [hx j hj])

/-- The coordinate embedding `𝕋 → Amb` at `j`. -/
noncomputable def single (j : ℕ) : 𝕋 →+ Amb := AddMonoidHom.single (fun _ : ℕ => 𝕋) j

lemma continuous_single (j : ℕ) : Continuous (single j) := by
  apply continuous_pi
  intro i
  by_cases h : i = j
  · subst h; simp only [single, AddMonoidHom.single_apply, Pi.single_eq_same]; exact continuous_id
  · simp only [single, AddMonoidHom.single_apply]
    simp only [Pi.single_apply, h, ite_false]
    exact continuous_const

/-- **Characters of `𝕋^ℕ`** are finite integer combinations of the coordinates. -/
theorem ambChar_eq_sum (χ : ContinuousAddMonoidHom Amb 𝕋) :
    ∃ (J : ℕ) (n : ℕ → ℤ), ∀ x : Amb, χ x = ∑ j ∈ Finset.range J, n j • x j := by
  obtain ⟨J, hJ⟩ := exists_tail_zero χ
  have hn : ∀ j, ∃ n : ℤ, ∀ y, χ (single j y) = n • y := fun j =>
    circleChar_eq_zsmul ((χ : Amb →+ 𝕋).comp (single j)) (χ.continuous.comp (continuous_single j))
  choose n hn using hn
  refine ⟨J, n, fun x => ?_⟩
  set y : Amb := ∑ j ∈ Finset.range J, single j (x j) with hy
  have hyj : ∀ j < J, y j = x j := by
    intro j hj
    simp only [hy, Finset.sum_apply, single, AddMonoidHom.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.2 hj) h
  have hxy : χ (x - y) = 0 := hJ _ (fun j hj => by simp [hyj j hj])
  have : χ x = χ y := by
    have := map_sub χ x y
    rw [hxy] at this
    exact (sub_eq_zero.1 this.symm)
  rw [this, hy, map_sum]
  exact Finset.sum_congr rfl (fun j _ => hn j _)

variable {F : FailSeq}

/-- **4.0** (LARGEPRIMES l.489–498): every character of `G` is realized on late grids by a
nonzero frequency. -/
theorem character_transfer (hG : GoodLimit F) (χ : Character hG.L.G) :
    ∃ k : (n : ℕ) → ZMod (F.p n), (∀ᶠ n in Uf, k n ≠ 0) ∧
      ∀ᶠ n in Uf, ∀ x : ZMod (F.p n),
        χ.χ (hG.L.φ n x) = (letI := F.fact n; ZMod.toAddCircle (k n * x)) := by
  obtain ⟨J, c, hc⟩ := ambChar_eq_sum χ.χ
  set k : (n : ℕ) → ZMod (F.p n) := fun n => ∑ j ∈ Finset.range J, (c j : ZMod (F.p n)) *
    hG.L.freq n j with hk
  have hreal : ∀ n (x : ZMod (F.p n)),
      χ.χ (hG.L.φ n x) = (letI := F.fact n; ZMod.toAddCircle (k n * x)) := by
    intro n x
    let _ := F.fact n
    rw [hc, hk, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_assoc, ← zsmul_eq_mul, map_zsmul]
    rfl
  refine ⟨k, ?_, Filter.Eventually.of_forall hreal⟩
  obtain ⟨g, hgG, hg⟩ := χ.nontrivial
  have hU : IsOpen {y : Amb | χ.χ y ≠ 0} := isOpen_ne_fun χ.χ.continuous continuous_const
  have := hG.L.dense _ hU ⟨g, hg, hgG⟩
  filter_upwards [this] with n hn
  obtain ⟨y, hyU, x, rfl⟩ := hn
  intro hk0
  apply hyU
  rw [hreal, hk0, zero_mul, map_zero]

end BridgePlan.Windows
