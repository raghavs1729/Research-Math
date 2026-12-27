import P.Kneser.StripImage
import P.Circle.Defs

/-!
# Lifting arc lists to `ℝ × ℤ/h` (PROOF.md l.70–79, UNCLEAR U2 (a))

If `h·X ⊆ [hc, hc + u]` with `u < 1`, every arc `[bᵢ, eᵢ]` of `X` has an integer `kᵢ` with
`h bᵢ − h c − kᵢ ≥ 0` and `h eᵢ − h c − kᵢ ≤ u` (`exists_sheet`): the arc lifts to the interval
`[h bᵢ − h c − kᵢ, h eᵢ − h c − kᵢ]` on the sheet `kᵢ mod h`. The projection back is
`Ψ c (s, j) = c + (s + j)/h mod 1` (`psi`); it is additive up to the constant (`psi_add`), and on
sets inside `[0, w] × ℤ/h`, `w < 1`, it carries `stripMass` to the measure (`volume_psi_image`).
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Circle

open CirclePlan

lemma coe_eq_coe_iff_int {x y : ℝ} : ((x : 𝕋) = (y : 𝕋)) ↔ ∃ k : ℤ, x - y = k := by
  constructor
  · intro hxy
    have := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).1 hxy
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 this
    refine ⟨-k, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hk
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    rw [show x = y + k by linarith, AddCircle.coe_add]
    simp

lemma dil_coe (h : ℕ) {X : Set 𝕋} {x : ℝ} (hx : (x : 𝕋) ∈ X) : ((h * x : ℝ) : 𝕋) ∈ dil h X :=
  ⟨x, hx, by show h • (x : 𝕋) = _; rw [← AddCircle.coe_nsmul, nsmul_eq_mul]⟩

/-- the sheet of an arc -/
lemma exists_sheet {m : ℕ} (X : ArcList m) {h : ℕ} (hh : 0 < h) {c u : ℝ} (hu : u < 1)
    (hw : dil h X.toSet ⊆ ((↑) : ℝ → 𝕋) '' Icc (h * c) (h * c + u)) (i : Fin m) :
    ∃ k : ℤ, 0 ≤ h * X.b i - h * c - k ∧ h * X.e i - h * c - k ≤ u := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hmem : ∀ x ∈ Icc (X.b i) (X.e i), ∃ t ∈ Icc (h * c) (h * c + u), ∃ k : ℤ, h * x - t = k := by
    intro x hx
    obtain ⟨t, ht, hte⟩ := hw (dil_coe h (mem_iUnion.2 ⟨i, x, hx, rfl⟩))
    obtain ⟨k, hk⟩ := coe_eq_coe_iff_int.1 hte.symm
    exact ⟨t, ht, k, hk⟩
  obtain ⟨t, ht, k, hk⟩ := hmem (X.b i) ⟨le_rfl, (X.pos i).le⟩
  refine ⟨k, by linarith [ht.1], ?_⟩
  by_contra hgt
  have hgt := not_le.1 hgt
  set s := h * X.b i - h * c - k
  set y := min (h * X.e i - h * c - k) ((u + 1) / 2)
  have hy1 : u < y := lt_min hgt (by linarith)
  have hy2 : y < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsy : s ≤ y := by linarith [ht.2]
  set x := X.b i + (y - s) / h
  have hx : x ∈ Icc (X.b i) (X.e i) := by
    constructor
    · have : 0 ≤ (y - s) / h := div_nonneg (by linarith) hh'.le
      linarith
    · have : (y - s) / h ≤ X.e i - X.b i := by
        rw [div_le_iff₀ hh']
        have := min_le_left (h * X.e i - h * c - k) ((u + 1) / 2)
        nlinarith
      linarith
  obtain ⟨t', ht', k', hk'⟩ := hmem x hx
  have hxv : h * x = y + h * c + k := by
    simp only [x, s]
    field_simp
    ring
  have h1 : (0 : ℝ) < k' - k := by linarith [ht'.2]
  have h2 : (k' : ℝ) - k < 1 := by linarith [ht'.1]
  have : (0 : ℤ) < k' - k := by exact_mod_cast h1
  have : k' - k < (1 : ℤ) := by exact_mod_cast h2
  omega

/-- the projection `ℝ × ℤ/h → 𝕋` -/
def psi (h : ℕ) (c : ℝ) (p : ℝ × ZMod h) : 𝕋 := ((c + (p.1 + (p.2.val : ℝ)) / h : ℝ) : 𝕋)

lemma psi_intCast {h : ℕ} (hh : 0 < h) (c s : ℝ) (k : ℤ) :
    psi h c (s, (k : ZMod h)) = ((c + (s + k) / h : ℝ) : 𝕋) := by
  have : NeZero h := ⟨hh.ne'⟩
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  unfold psi
  rw [coe_eq_coe_iff_int]
  refine ⟨-(k / h), ?_⟩
  have hv : ((k : ZMod h).val : ℤ) = k % h := ZMod.val_intCast k
  have hv' : (((k : ZMod h).val : ℕ) : ℝ) = ((k % h : ℤ) : ℝ) := by exact_mod_cast hv
  simp only
  rw [hv', Int.emod_def]
  push_cast
  field_simp
  ring

lemma psi_add {h : ℕ} (hh : 0 < h) (c c' : ℝ) (p q : ℝ × ZMod h) :
    psi h (c + c') (p + q) = psi h c p + psi h c' q := by
  have : NeZero h := ⟨hh.ne'⟩
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  unfold psi
  rw [← AddCircle.coe_add, coe_eq_coe_iff_int, Prod.fst_add, Prod.snd_add, ZMod.val_add]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (p.2.val + q.2.val) / h := ⟨_, rfl⟩
  refine ⟨-(n : ℤ), ?_⟩
  have := Nat.mod_add_div (p.2.val + q.2.val) h
  rw [← hn] at this
  have hr : (((p.2.val + q.2.val) % h : ℕ) : ℝ) = (p.2.val + q.2.val : ℝ) - h * n := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast this
  rw [hr]
  push_cast
  field_simp
  ring

/-- `psi` carries `stripMass` to the measure on sets inside `[0, w] × ℤ/h`, `w < 1`. -/
lemma volume_psi_image {h : ℕ} [NeZero h] (c w : ℝ) (hw : w < 1) {Z : Set (ℝ × ZMod h)}
    (hZ : ∀ j, stripSlice Z j ⊆ Icc 0 w) (hZm : ∀ j, MeasurableSet (stripSlice Z j)) :
    volume (psi h c '' Z) = ENNReal.ofReal (stripMass Z) := by
  have hh : (0 : ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h)
  set R : ZMod h → Set ℝ := fun j => (c + (j.val : ℝ) / h) +ᵥ ((h : ℝ)⁻¹ • stripSlice Z j)
  have hR : ∀ j, R j = (fun s => c + (s + j.val) / h) '' stripSlice Z j := by
    intro j
    ext x
    simp only [R, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add, smul_eq_mul, mem_image]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, by field_simp; ring⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨_, ⟨s, hs, rfl⟩, by field_simp; ring⟩
  have himg : psi h c '' Z = ((↑) : ℝ → 𝕋) '' ⋃ j, R j := by
    ext y
    simp only [mem_image, mem_iUnion, hR, Prod.exists, psi]
    constructor
    · rintro ⟨s, j, hz, rfl⟩; exact ⟨_, ⟨j, s, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, s, hz, rfl⟩, rfl⟩; exact ⟨s, j, hz, rfl⟩
  have hsub : ∀ j, R j ⊆ Icc (c + (j.val : ℝ) / h) (c + (j.val + w) / h) := by
    intro j
    rw [hR]
    rintro _ ⟨s, hs, rfl⟩
    have := hZ j hs
    constructor
    · have : (j.val : ℝ) / h ≤ (s + j.val) / h := div_le_div_of_nonneg_right (by linarith [this.1]) hh.le
      linarith
    · have : (s + j.val) / h ≤ (j.val + w) / h := div_le_div_of_nonneg_right (by linarith [this.2]) hh.le
      linarith
  have hIoc : (⋃ j, R j) ⊆ Ioc (c - (1 - w) / h) (c - (1 - w) / h + 1) := by
    refine iUnion_subset fun j => (hsub j).trans fun x hx => ?_
    have hj : (j.val : ℝ) + 1 ≤ h := by exact_mod_cast ZMod.val_lt j
    have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have e1 : (0 : ℝ) ≤ (j.val : ℝ) / h := div_nonneg hj0 hh.le
    have e2 : (1 - w) / h > 0 := div_pos (by linarith) hh
    have e3 : (j.val + w) / h ≤ 1 - (1 - w) / h := by
      rw [div_le_iff₀ hh, sub_mul, div_mul_cancel₀ _ hh.ne']; linarith
    constructor <;> linarith [hx.1, hx.2]
  have hRm : ∀ j, MeasurableSet (R j) := fun j =>
    ((hZm j).const_smul₀ _).const_vadd _
  have hdisj : Pairwise (Function.onFun Disjoint R) := by
    intro i j hij
    have hv : i.val ≠ j.val := fun h' => hij (ZMod.val_injective h h')
    rcases lt_or_gt_of_ne hv with hlt | hlt
    · refine Disjoint.mono (hsub i) (hsub j) (Set.disjoint_left.2 fun x hx hx' => ?_)
      have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      have : (i.val + w) / h < (j.val : ℝ) / h := div_lt_div_of_pos_right (by linarith) hh
      linarith [hx.2, hx'.1]
    · refine Disjoint.mono (hsub i) (hsub j) (Set.disjoint_left.2 fun x hx hx' => ?_)
      have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hlt
      have : (j.val + w) / h < (i.val : ℝ) / h := div_lt_div_of_pos_right (by linarith) hh
      linarith [hx.1, hx'.2]
  have hfin : ∀ j, volume (stripSlice Z j) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono (hZ j))
  rw [himg, volume_coe_image_of_subset_Ioc (L := 1) _ (MeasurableSet.iUnion hRm) hIoc,
    measure_iUnion hdisj hRm, tsum_fintype]
  have hRvol : ∀ j, volume (R j) = ENNReal.ofReal (h : ℝ)⁻¹ * volume (stripSlice Z j) := by
    intro j
    rw [measure_vadd, Measure.addHaar_smul, Module.finrank_self, pow_one,
      abs_of_pos (inv_pos.2 hh)]
  simp_rw [hRvol]
  unfold stripMass rawMass
  rw [ZMod.card, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hh.le), ← Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg (fun j _ => ENNReal.toReal_nonneg)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_toReal (hfin j)).symm

end Circle
