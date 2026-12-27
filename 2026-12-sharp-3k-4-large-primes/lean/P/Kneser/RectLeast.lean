import P.Kneser.Rectification

/-!
# The rectification lemma, least-multiplier form (BLUEPRINT B1.4; U2 (b)–(d))

`Circle.rectification_least'` is `Circle.rectification_least` of `P/Circle/B1Statements.lean` with
the strip theorem proved and with `0 < m₁`, `0 < m₂` added (without them the statement is false, by
the same example as for the prescribed form).

Proof: if the label differences of the two windows generate a proper subgroup of `ℤ/h`, that
subgroup lies in `gℤ/h` for some divisor `g > 1` of `h`; translating the windows by a label and
dividing the multiplier by `g` gives windows of lengths `u/g`, `v/g` for `h/g`. Strong induction on
`h` ends in the prescribed form.
-/

open Set Pointwise

noncomputable section

namespace Circle

/-- a proper subgroup of `ℤ/h` lies in `gℤ/h` for a divisor `g > 1` of `h` -/
lemma exists_divisor_of_ne_top {h : ℕ} (hh : 0 < h) (H : AddSubgroup (ZMod h)) (hH : H ≠ ⊤) :
    ∃ g : ℕ, 1 < g ∧ g ∣ h ∧ ∀ y ∈ H, g ∣ y.val := by
  have : NeZero h := ⟨hh.ne'⟩
  classical
  have hex : ∃ k, 0 < k ∧ ((k : ℕ) : ZMod h) ∈ H := ⟨h, hh, by simp [H.zero_mem]⟩
  set g := Nat.find hex with hg
  have hg0 : 0 < g := (Nat.find_spec hex).1
  have hgH : ((g : ℕ) : ZMod h) ∈ H := (Nat.find_spec hex).2
  have key : ∀ n : ℕ, ((n : ℕ) : ZMod h) ∈ H → g ∣ n := by
    intro n hn
    by_contra hnd
    have hr : 0 < n % g := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
    have hrH : ((n % g : ℕ) : ZMod h) ∈ H := by
      have : ((n % g : ℕ) : ZMod h) = (n : ZMod h) - (n / g) • ((g : ℕ) : ZMod h) := by
        have := Nat.mod_add_div n g
        rw [nsmul_eq_mul, eq_sub_iff_add_eq, mul_comm, ← Nat.cast_mul, ← Nat.cast_add, this]
      rw [this]; exact H.sub_mem hn (H.nsmul_mem hgH _)
    exact Nat.find_min hex (Nat.mod_lt n hg0) ⟨hr, hrH⟩
  refine ⟨g, ?_, key h (by simp [H.zero_mem]), fun y hy => key _ (by rwa [ZMod.natCast_zmod_val])⟩
  by_contra hle
  have hg1 : g = 1 := by omega
  apply hH
  rw [eq_top_iff]
  intro y _
  rw [← ZMod.natCast_zmod_val y, ← nsmul_one]
  have h1 : ((1 : ℕ) : ZMod h) ∈ H := hg1 ▸ hgH
  exact H.nsmul_mem (by simpa using h1) _

/-- every point of `X` gives a label -/
lemma exists_label {h : ℕ} (_hh : 0 < h) {X : Set 𝕋} {c u t : ℝ} (ht : (t : 𝕋) ∈ X)
    (hw : dil h X ⊆ ((↑) : ℝ → 𝕋) '' Icc (h * c) (h * c + u)) :
    ∃ k : ℤ, h * t - h * c - k ∈ Icc 0 u := by
  obtain ⟨s, hs, hst⟩ := hw (dil_coe h ht)
  obtain ⟨k, hk⟩ := coe_eq_coe_iff_int.1 hst.symm
  refine ⟨k, ?_, ?_⟩ <;> linarith [hs.1, hs.2]

/-- dividing the multiplier by a common divisor of the label differences -/
lemma dil_div_window {h g : ℕ} (hh : 0 < h) (hg : 0 < g) (hgh : g ∣ h) {X : Set 𝕋} {c u : ℝ}
    (hw : dil h X ⊆ ((↑) : ℝ → 𝕋) '' Icc (h * c) (h * c + u)) (k₀ : ℤ)
    (hdiv : ∀ j ∈ labels h c u X, g ∣ (j - (k₀ : ZMod h)).val) :
    dil (h / g) X ⊆ ((↑) : ℝ → 𝕋) ''
      Icc ((h / g : ℕ) * (c + k₀ / h)) ((h / g : ℕ) * (c + k₀ / h) + u / g) := by
  have : NeZero h := ⟨hh.ne'⟩
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hn : ((h / g : ℕ) : ℝ) = h / g := Nat.cast_div hgh hgr.ne'
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ((t : ℝ) : 𝕋) ∈ X at hx
  obtain ⟨k, hk⟩ := exists_label hh hx hw
  have hlab : ((k : ℤ) : ZMod h) ∈ labels h c u X := ⟨t, hx, k, rfl, hk⟩
  have hd := hdiv _ hlab
  rw [← Int.cast_sub] at hd
  have hd' : (g : ℤ) ∣ k - k₀ := by
    have h1 : (g : ℤ) ∣ (((k - k₀ : ℤ) : ZMod h).val : ℤ) := Int.natCast_dvd_natCast.2 hd
    rw [ZMod.val_intCast] at h1
    have h2 : (g : ℤ) ∣ (h : ℤ) := by exact_mod_cast hgh
    have := Int.emod_add_mul_ediv (k - k₀) h
    rw [← this]; exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
  obtain ⟨q, hq⟩ := hd'
  have hqr : (k : ℝ) - k₀ = g * q := by exact_mod_cast hq
  refine ⟨(h / g : ℕ) * (c + k₀ / h) + (h * t - h * c - k) / g, ⟨?_, ?_⟩, ?_⟩
  · have := div_nonneg hk.1 hgr.le; linarith
  · have := div_le_div_of_nonneg_right hk.2 hgr.le; linarith
  · show _ = (h / g) • ((t : ℝ) : 𝕋)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    apply (coe_eq_coe_iff_int).2
    refine ⟨-q, ?_⟩
    rw [hn]
    have hk0 : (k₀ : ℝ) = k - g * q := by linarith
    rw [hk0]; push_cast; field_simp; ring

/-- **B1.4, least form**, corrected (`0 < m₁`, `0 < m₂`) and with the strip theorem proved -/
theorem rectification_least' {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hT : T.Strict) (h : ℕ) (hh : 0 < h) (u v : ℝ) (huv : u + v < 1)
    (hA : InArc (dil h T.A.toSet) u) (hB : InArc (dil h T.B.toSet) v) : T.Good := by
  induction h using Nat.strong_induction_on generalizing u v with
  | _ h ih =>
  have : NeZero h := ⟨hh.ne'⟩
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨cA', hcA⟩ := hA
  obtain ⟨cB', hcB⟩ := hB
  set cA := cA' / h
  set cB := cB' / h
  have ecA : (h : ℝ) * cA = cA' := by simp only [cA]; field_simp
  have ecB : (h : ℝ) * cB = cB' := by simp only [cB]; field_simp
  rw [← ecA] at hcA
  rw [← ecB] at hcB
  have hxA : ((T.A.b ⟨0, hm₁⟩ : ℝ) : 𝕋) ∈ T.A.toSet :=
    mem_iUnion.2 ⟨⟨0, hm₁⟩, T.A.b _, ⟨le_rfl, (T.A.pos _).le⟩, rfl⟩
  have hxB : ((T.B.b ⟨0, hm₂⟩ : ℝ) : 𝕋) ∈ T.B.toSet :=
    mem_iUnion.2 ⟨⟨0, hm₂⟩, T.B.b _, ⟨le_rfl, (T.B.pos _).le⟩, rfl⟩
  obtain ⟨kA, hkA⟩ := exists_label hh hxA hcA
  obtain ⟨kB, hkB⟩ := exists_label hh hxB hcB
  have hu0 : 0 ≤ u := hkA.1.trans hkA.2
  have hv0 : 0 ≤ v := hkB.1.trans hkB.2
  set H := AddSubgroup.closure
      ({x | ∃ j ∈ labels h cA u T.A.toSet, ∃ j' ∈ labels h cA u T.A.toSet, x = j - j'} ∪
       {x | ∃ j ∈ labels h cB v T.B.toSet, ∃ j' ∈ labels h cB v T.B.toSet, x = j - j'}) with hH
  by_cases htop : H = ⊤
  · have havoid : (0 : 𝕋) ∉ T.A.interiorSet + T.B.interiorSet + (T.C.toSet ∪ (∅ : Finset 𝕋)) := by
      have hsub : ∀ {m} (X : ArcList m), X.interiorSet ⊆ X.toSet := fun X =>
        iUnion_mono fun i => Set.image_mono Ioo_subset_Icc_self
      intro h0
      apply hT.1.2.2
      simp only [Finset.coe_empty, union_empty] at h0
      exact add_subset_add_right (add_subset_add_left (hsub T.B)) h0
    obtain ⟨h1, h2, h3⟩ := rectification_prescribed' T hm₁ hm₂ ∅ havoid hT.2 h hh cA cB u v huv
      hcA hcB htop
    simp only [Finset.coe_empty, union_empty] at h3
    exact ⟨h, hh, h1, h2, h3⟩
  · obtain ⟨g, hg1, hgh, hgH⟩ := exists_divisor_of_ne_top hh H htop
    have hg0 : 0 < g := by omega
    have hgr : (1 : ℝ) < g := by exact_mod_cast hg1
    have hdA : ∀ j ∈ labels h cA u T.A.toSet, g ∣ (j - (kA : ZMod h)).val := fun j hj =>
      hgH _ (AddSubgroup.subset_closure (Or.inl ⟨j, hj, _, ⟨_, hxA, kA, rfl, hkA⟩, rfl⟩))
    have hdB : ∀ j ∈ labels h cB v T.B.toSet, g ∣ (j - (kB : ZMod h)).val := fun j hj =>
      hgH _ (AddSubgroup.subset_closure (Or.inr ⟨j, hj, _, ⟨_, hxB, kB, rfl, hkB⟩, rfl⟩))
    have hlt : h / g < h := Nat.div_lt_self hh hg1
    have hpos : 0 < h / g := Nat.div_pos (Nat.le_of_dvd hh hgh) hg0
    refine ih (h / g) hlt hpos (u / g) (v / g) ?_ ⟨_, dil_div_window hh hg0 hgh hcA kA hdA⟩
      ⟨_, dil_div_window hh hg0 hgh hcB kB hdB⟩
    rw [← add_div, div_lt_one (by linarith)]
    linarith

end Circle
