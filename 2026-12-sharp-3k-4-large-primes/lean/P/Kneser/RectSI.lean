import P.Kneser.RectLift
import P.Kneser.Bridge

/-!
# Shortened arc lists and their lifts (PROOF.md l.80–82: "shorten the two lists slightly")

* `ArcList.shorten X δ`: every arc `[bᵢ, eᵢ]` becomes `[bᵢ + δ, eᵢ − δ]`; mass `m·2δ` less.
* `liftSI Y h c k`: the lifted sheet intervals `[h bᵢ − h c − kᵢ, h eᵢ − h c − kᵢ] × {kᵢ mod h}`;
  its projection by `psi h c` is `Y`, its mass is the mass of `Y` (`stripMass_liftSI`), its sheets
  are the labels of `Y` (`sheets_liftSI`), and it lies in `[0, u] × ℤ/h` under the window bounds.
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Circle

open CirclePlan

/-- shorten every arc by `δ` at both ends -/
def ArcList.shorten {m : ℕ} (X : ArcList m) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : ∀ i, 2 * δ < X.width i) :
    ArcList m where
  b i := X.b i + δ
  e i := X.e i - δ
  pos i := by have := hδ i; unfold ArcList.width at this; linarith
  ordered i j hij := by have := X.ordered i j hij; linarith
  wrap i j := by have := X.wrap i j; linarith

lemma ArcList.mass_shorten {m : ℕ} (X : ArcList m) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ i, 2 * δ < X.width i) : (X.shorten δ hδ0 hδ).mass = X.mass - m * (2 * δ) := by
  unfold ArcList.mass ArcList.shorten
  simp only
  rw [show ∑ i : Fin m, (X.e i - δ - (X.b i + δ)) = ∑ i : Fin m, ((X.e i - X.b i) - 2 * δ) from
    Finset.sum_congr rfl fun i _ => by ring, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma ArcList.shorten_subset_interior {m : ℕ} (X : ArcList m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ i, 2 * δ < X.width i) : (X.shorten δ hδ0.le hδ).toSet ⊆ X.interiorSet := by
  refine iUnion_subset fun i => ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_iUnion.2 ⟨i, x, ⟨by simp only [ArcList.shorten] at hx; linarith [hx.1],
    by simp only [ArcList.shorten] at hx; linarith [hx.2]⟩, rfl⟩

lemma ArcList.toSet_nonempty {m : ℕ} (X : ArcList m) (hm : 0 < m) : X.toSet.Nonempty :=
  ⟨_, mem_iUnion.2 ⟨⟨0, hm⟩, X.b _, ⟨le_rfl, (X.pos _).le⟩, rfl⟩⟩

/-- the lifted sheet intervals -/
def liftSI {m : ℕ} (Y : ArcList m) (h : ℕ) (hh : 0 < h) (c : ℝ) (k : Fin m → ℤ) :
    SheetIntervals (ZMod h) where
  pieces := Finset.univ.image fun i => ((k i : ZMod h), h * Y.b i - h * c - k i, h * Y.e i - h * c - k i)
  pos p hp := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    have : (0 : ℝ) < h := by exact_mod_cast hh
    have := mul_lt_mul_of_pos_left (Y.pos i) this
    simp only
    linarith

lemma mem_liftSI {m : ℕ} {Y : ArcList m} {h : ℕ} {hh : 0 < h} {c : ℝ} {k : Fin m → ℤ}
    {p : ℝ × ZMod h} : p ∈ (liftSI Y h hh c k).toSet ↔
      ∃ i, p.1 ∈ Icc (h * Y.b i - h * c - k i) (h * Y.e i - h * c - k i) ∧ p.2 = (k i : ZMod h) := by
  simp only [SheetIntervals.toSet, liftSI, mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and,
    exists_prop, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h1, h2⟩; exact ⟨i, h1, h2⟩
  · rintro ⟨i, h1, h2⟩; exact ⟨_, ⟨i, rfl⟩, h1, h2⟩

lemma psi_image_liftSI {m : ℕ} (Y : ArcList m) {h : ℕ} (hh : 0 < h) (c : ℝ) (k : Fin m → ℤ) :
    psi h c '' (liftSI Y h hh c k).toSet = Y.toSet := by
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hhp : (0 : ℝ) < h := by exact_mod_cast hh
  ext y
  simp only [mem_image, ArcList.toSet, mem_iUnion]
  constructor
  · rintro ⟨⟨s, j⟩, hp, rfl⟩
    obtain ⟨i, hs, rfl⟩ := mem_liftSI.1 hp
    rw [psi_intCast hh]
    refine ⟨i, c + (s + k i) / h, ⟨?_, ?_⟩, rfl⟩
    · rw [← sub_nonneg]
      have : c + (s + k i) / h - Y.b i = (s - (h * Y.b i - h * c - k i)) / h := by field_simp; ring
      rw [this]; exact div_nonneg (by linarith [hs.1]) hhp.le
    · rw [← sub_nonneg]
      have : Y.e i - (c + (s + k i) / h) = ((h * Y.e i - h * c - k i) - s) / h := by field_simp; ring
      rw [this]; exact div_nonneg (by linarith [hs.2]) hhp.le
  · rintro ⟨i, x, hx, rfl⟩
    refine ⟨(h * x - h * c - k i, (k i : ZMod h)), mem_liftSI.2 ⟨i, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · nlinarith [hx.1]
    · nlinarith [hx.2]
    · rw [psi_intCast hh]
      congr 1
      field_simp
      ring

lemma liftSI_subset {m : ℕ} (Y : ArcList m) {h : ℕ} (hh : 0 < h) (c u : ℝ) (k : Fin m → ℤ)
    (hk : ∀ i, 0 ≤ h * Y.b i - h * c - k i ∧ h * Y.e i - h * c - k i ≤ u) (j : ZMod h) :
    stripSlice (liftSI Y h hh c k).toSet j ⊆ Icc 0 u := by
  intro s hs
  obtain ⟨i, hi, -⟩ := mem_liftSI.1 hs
  exact ⟨(hk i).1.trans hi.1, hi.2.trans (hk i).2⟩

lemma stripMass_liftSI {m : ℕ} (Y : ArcList m) {h : ℕ} (hh : 0 < h) (c u : ℝ) (hu : u < 1)
    (k : Fin m → ℤ) (hk : ∀ i, 0 ≤ h * Y.b i - h * c - k i ∧ h * Y.e i - h * c - k i ≤ u) :
    have : NeZero h := ⟨hh.ne'⟩
    stripMass (liftSI Y h hh c k).toSet = Y.mass := by
  intro _
  have hm := volume_psi_image (h := h) c u hu (liftSI_subset Y hh c u k hk)
    (fun j => (isCompact_stripSlice_of (liftSI Y h hh c k).isStripArcUnion j).isClosed.measurableSet)
  rw [psi_image_liftSI, ArcList.volume_toSet] at hm
  have h1 : 0 ≤ Y.mass := Finset.sum_nonneg fun i _ => (Y.width_pos i).le
  have h2 : 0 ≤ stripMass (liftSI Y h hh c k).toSet :=
    div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Nat.cast_nonneg _)
  exact ((ENNReal.ofReal_eq_ofReal_iff h2 h1).1 hm.symm)

lemma sheets_liftSI {m : ℕ} (Y : ArcList m) {h : ℕ} (hh : 0 < h) (c : ℝ) (k : Fin m → ℤ) :
    (liftSI Y h hh c k).sheets = range fun i => (k i : ZMod h) := by
  ext j
  simp [SheetIntervals.sheets, liftSI, eq_comm]

/-- the labels of a list in its window are the sheets of its lift -/
lemma labels_eq {m : ℕ} (X : ArcList m) {h : ℕ} (hh : 0 < h) (c u : ℝ) (hu : u < 1)
    (k : Fin m → ℤ) (hk : ∀ i, 0 ≤ h * X.b i - h * c - k i ∧ h * X.e i - h * c - k i ≤ u) :
    labels h c u X.toSet = range fun i => (k i : ZMod h) := by
  ext j
  simp only [labels, mem_ofPred_eq, mem_range]
  constructor
  · rintro ⟨t, ht, k', rfl, hk'⟩
    obtain ⟨i, x, hx, hxt⟩ := mem_iUnion.1 ht
    obtain ⟨n, hn⟩ := coe_eq_coe_iff_int.1 hxt
    refine ⟨i, ?_⟩
    -- `h t − h c − k'` and `h x − h c − kᵢ` both lie in `[0, u]` and differ by an integer
    have e1 : 0 ≤ h * x - h * c - k i ∧ h * x - h * c - k i ≤ u := by
      have hhp : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      constructor <;> nlinarith [(hk i).1, (hk i).2, hx.1, hx.2]
    have e2 : (h * t - h * c - k') - (h * x - h * c - k i) = ((k i - k' - h * n : ℤ) : ℝ) := by
      have : t = x - n := by linarith
      rw [this]; push_cast; ring
    have hz : k i - k' - h * n = 0 := by
      have a1 : ((k i - k' - h * n : ℤ) : ℝ) < 1 := by linarith [hk'.2, e1.1]
      have a2 : (-1 : ℝ) < ((k i - k' - h * n : ℤ) : ℝ) := by linarith [hk'.1, e1.2]
      have : k i - k' - h * n < 1 := by exact_mod_cast a1
      have : -1 < k i - k' - h * n := by exact_mod_cast a2
      omega
    have : (k i : ZMod h) = (k' : ZMod h) := by
      rw [show k i = k' + h * n by omega]
      push_cast
      simp
    exact this
  · rintro ⟨i, rfl⟩
    have h1 := (hk i).2
    have h2 := X.pos i
    have h3 : (0 : ℝ) < h := by exact_mod_cast hh
    have h4 : h * X.b i - h * c - k i ≤ u := by nlinarith
    exact ⟨X.b i, mem_iUnion.2 ⟨i, X.b i, ⟨le_rfl, (X.pos i).le⟩, rfl⟩, k i, rfl, (hk i).1, h4⟩

end Circle
