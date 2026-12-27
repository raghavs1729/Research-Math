import P.Bridge.Windows.ThreeTight15

/-!
# Three tight cores, case A: the contradiction (w5 Steps 7–8 and 4.7, continuous part)

`caseA_le`: for `t ≤ 1/3`, the sides are `ψ`-bands; a single band is excluded by `no_full_band'`;
otherwise all three sides have offsets `v₀`, `v₀ + 1/2`, the lifts of `ψ (q - κ)` lie in
`{0, t} ∪ [1/2, 1/2 + t/2] ∪ [3/4 + t/2, 1)`, and: for `t ≥ 1/6` the character `3ψ` puts the three traces
in closed semicircles; for `t < 1/6` either `ψ` does, or a trace has a remote point (`RemoteStmt`).
`constStmt2_of`: case A from `RemoteStmt` (the reflection reduces `t > 1/3` to `t < 1/6`).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

lemma exists_mem_of_hm_pos {P : Set Amb} {E : Set ℝ} (h : 0 < hm hG χ P E) :
    ∃ x ∈ P, theta χ x ∈ E := by
  by_contra h'
  push_neg at h'
  have : theta χ ⁻¹' E ∩ P = ∅ := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
    exact fun hE hP => h' x hP hE
  unfold hm at h; rw [this, measureReal_empty] at h; exact lt_irrefl _ h

lemma coe_sub_nat (x : ℝ) (k : ℕ) : ((x - k : ℝ) : 𝕋) = (x : 𝕋) := by
  rw [AddCircle.coe_sub, show ((k : ℝ) : 𝕋) = 0 by
    rw [show (k : ℝ) = (k : ℕ) • (1 : ℝ) by simp, AddCircle.coe_nsmul, AddCircle.coe_period, nsmul_zero],
    sub_zero]

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- **Case A for `t ≤ 1/3`.** -/
theorem caseA_le (hHT : ¬ HalfTurn F) (hNI : NoIntIsoStmt) (hRem : RemoteStmt F) (hα : hG.α = 1 / 4)
    (hL : Link D) (ht : theta χ q < 1 / 2) (ht13 : theta χ q ≤ 1 / 3) (hLc : D.Lc) (hUc : D.Uc) :
    False := by
  set t := theta χ q with htdef
  have ht0 := theta_nonneg χ q
  obtain ⟨ψ, hψ2, v₀, v₂, hLX, hUX⟩ := D.shape_A ht hLc hUc
  have hsurj := D.surj
  have hψs := psi_surj hψ2 hsurj
  have huX := D.XG D.uXX
  have huY := D.YG D.uYY
  have huZ := D.ZG D.uZZ
  obtain ⟨r, gX, gY, gZ, hgX, hgY, hgZ, hX, hY, hZ, hKX, hKY, hKZ⟩ := id hL
  obtain ⟨hKXG, hKYG, hKZG⟩ := hL.K_sub hα
  have hLY : LB (hG := hG) (χ := χ) Y ψ v₀ t :=
    D.LB_of (fun p hp hθ => (D.lower_eq' ht.le p hp hθ).1) hLX
  have hLZ : LB (hG := hG) (χ := χ) Z ψ v₀ t :=
    D.LB_of (fun p hp hθ => (D.lower_eq' ht.le p hp hθ).1.trans (D.lower_eq' ht.le p hp hθ).2) hLX
  have hUY := D.UB_of ht huY D.uYθ (fun p hp hθ => (D.upper_eq ht p hp hθ).1) hUX
  have hUZ := D.UB_of ht huZ D.uZθ
    (fun p hp hθ => (D.upper_eq ht p hp hθ).1.trans (D.upper_eq ht p hp hθ).2) hUX
  obtain ⟨-, -, -, mXu, -, -⟩ := D.masses_int ht
  -- `2 v₂ = 0`
  obtain ⟨x₂, hx₂, hθx₂⟩ := exists_mem_of_hm_pos (hG := hG) (χ := χ) (P := X) (E := Ioo t (1 / 2)) (by
    rw [hm_Ioo_eq_Icc hG hsurj X D.Xcl.measurableSet ht, mXu]; linarith)
  have hv₂ : 2 • v₂ = 0 := two_v hG χ hψ2 (D.XG hx₂) ((hUX x₂ (D.XG hx₂) hθx₂).1 hx₂)
  have hd : ∀ {u : Amb}, u ∈ hG.L.G → theta χ u = 1 / 2 → 2 • (v₂ - ψ (uX - u)) = 0 := by
    intro u hu huθ
    rw [smul_sub, hv₂, hψ2 _ (hG.L.G.sub_mem huX hu), map_sub, chi_eq_theta χ uX, chi_eq_theta χ u,
      D.uXθ, huθ, sub_self, sub_self]
  -- `t = 0`: a single band
  rcases ht0.lt_or_eq with htpos | ht0'
  swap
  · refine no_single hHT hNI hα hsurj D.Xcl D.Xreg D.Xband hgX hX hψ2 hv₂ ht0 ht ?_ hUX
    intro x hx hθ; exfalso; have := hθ.2; rw [← ht0'] at this; linarith [hθ.1]
  -- `t > 0`
  obtain ⟨x₀, hx₀, hθx₀⟩ := exists_mem_of_hm_pos (hG := hG) (χ := χ) (P := X) (E := Ioo 0 t) (by
    rw [hm_Ioo_eq_Icc hG hsurj X D.Xcl.measurableSet htpos, (D.masses_low ht.le).1]; linarith)
  have hv₀ : 2 • v₀ = 0 := two_v hG χ hψ2 (D.XG hx₀) ((hLX x₀ (D.XG hx₀) hθx₀).1 hx₀)
  set h : 𝕋 := ((1 / 2 : ℝ) : 𝕋) with hh
  have hv₀h : 2 • (v₀ + h) = 0 := by
    rw [smul_add, hv₀, zero_add, hh, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, AddCircle.coe_period]
  -- each side has upper offset `v₀ + 1/2`
  have hoff : ∀ {P : Set Amb} {i : Fin 3} {g : Amb} {w : 𝕋}, IsClosed P →
      P ⊆ closure (gint hG.L.G P) → (∀ x ∈ P, theta χ x ∈ Icc 0 (1 / 2)) → g ∈ hG.L.G →
      P = σ r g ⁻¹' hG.Cr.core i → 2 • w = 0 → LB (hG := hG) (χ := χ) P ψ v₀ t →
      UB (hG := hG) (χ := χ) P ψ w t → w = v₀ + h := by
    intro P i g w hPcl hPreg hPb hg hP hw hLP hUP
    have h2 : 2 • (w - v₀) = 0 := by rw [smul_sub, hw, hv₀, sub_self]
    rcases two_torsion' h2 with h0 | h1
    · exfalso
      rw [sub_eq_zero] at h0
      subst h0
      exact no_single hHT hNI hα hsurj hPcl hPreg hPb hg hP hψ2 hw ht0 ht hLP hUP
    · rw [hh, ← h1]; abel
  have eX := hoff D.Xcl D.Xreg D.Xband hgX hX hv₂ hLX hUX
  have eY := hoff D.Ycl D.Yreg D.Yband hgY hY (hd huY D.uYθ) hLY hUY
  have eZ := hoff D.Zcl D.Zreg D.Zband hgZ hZ (hd huZ D.uZθ) hLZ hUZ
  rw [eX] at hUX
  rw [eY] at hUY
  rw [eZ] at hUZ
  have hsub : ∀ {P : Set Amb}, LB (hG := hG) (χ := χ) P ψ v₀ t →
      UB (hG := hG) (χ := χ) P ψ (v₀ + h) t → (hG.L.G : Set Amb) ∩ ψ ⁻¹' arcs2 v₀ t ⊆ P := by
    intro P hLP hUP x ⟨hx, hx'⟩
    rcases hx' with h1 | h2
    · exact LB_sub hψ2 hv₀ ht.le hLP ⟨hx, h1⟩
    · exact UB_sub hψ2 hv₀h ht0 hUP ⟨hx, h2⟩
  have sX := hsub hLX hUX
  have sY := hsub hLY hUY
  have sZ := hsub hLZ hUZ
  -- lifts of avoided sums
  have hz : ∀ {K : Set Amb}, K ⊆ hG.L.G → ∀ κ ∈ K, q - κ ∈ hG.L.G := fun hK κ hκ =>
    hG.L.G.sub_mem D.qG (hK hκ)
  have JX : ∀ κ ∈ KX, lift (ψ (q - κ)) = 0 ∨ lift (ψ (q - κ)) = t ∨ lift (ψ (q - κ)) ∈ Icc (1 / 2) (1 / 2 + t / 2) ∨ 3 / 4 + t / 2 ≤ lift (ψ (q - κ)) := fun κ hκ => lift_J hψs hv₀ htpos ht sY sZ (hz hKXG κ hκ)
    (by rintro ⟨y, hy, z, hz', hyz⟩
        apply D.TXY κ hκ y (gint_subset hy)
        have : q - (κ + y) = z := by
          calc q - (κ + y) = (q - κ) - y := by abel
            _ = (y + z) - y := by rw [← show y + z = q - κ from hyz]
            _ = z := by abel
        rw [this]; exact hz')
  have JY : ∀ κ ∈ KY, lift (ψ (q - κ)) = 0 ∨ lift (ψ (q - κ)) = t ∨ lift (ψ (q - κ)) ∈ Icc (1 / 2) (1 / 2 + t / 2) ∨ 3 / 4 + t / 2 ≤ lift (ψ (q - κ)) := fun κ hκ => lift_J hψs hv₀ htpos ht sX sZ (hz hKYG κ hκ)
    (by rintro ⟨x, hx, z, hz', hxz⟩
        apply D.TYX κ hκ x (gint_subset hx)
        have : q - (κ + x) = z := by
          calc q - (κ + x) = (q - κ) - x := by abel
            _ = (x + z) - x := by rw [← show x + z = q - κ from hxz]
            _ = z := by abel
        rw [this]; exact hz')
  have JZ : ∀ κ ∈ KZ, lift (ψ (q - κ)) = 0 ∨ lift (ψ (q - κ)) = t ∨ lift (ψ (q - κ)) ∈ Icc (1 / 2) (1 / 2 + t / 2) ∨ 3 / 4 + t / 2 ≤ lift (ψ (q - κ)) := fun κ hκ => lift_J hψs hv₀ htpos ht sX sY (hz hKZG κ hκ)
    (by rintro ⟨x, hx, y, hy, hxy⟩
        apply D.TZY κ hκ y (gint_subset hy)
        have : q - (κ + y) = x := by
          calc q - (κ + y) = (q - κ) - y := by abel
            _ = (x + y) - y := by rw [← show x + y = q - κ from hxy]
            _ = x := by abel
        rw [this]; exact hx)
  rcases le_or_gt (1 / 6) t with h16 | h16
  · -- the character `3ψ`
    have hw : ∀ {K : Set Amb}, (∀ κ ∈ K, lift (ψ (q - κ)) = 0 ∨ lift (ψ (q - κ)) = t ∨
        lift (ψ (q - κ)) ∈ Icc (1 / 2) (1 / 2 + t / 2) ∨ 3 / 4 + t / 2 ≤ lift (ψ (q - κ))) →
        InWindow (triple ψ '' K) (1 / 2) := by
      intro K hK
      refine window_of_lifts (triple ψ) (q := q) fun κ hκ => ?_
      set f := lift (ψ (q - κ)) with hf
      have hf1 := lift_lt_one (ψ (q - κ))
      have e : triple ψ (q - κ) = ((3 * f : ℝ) : 𝕋) := by
        show 3 • ψ (q - κ) = _
        rw [← coe_lift (ψ (q - κ)), ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
      rw [e]
      have hJ := hK κ hκ
      rw [← hf] at hJ
      rcases hJ with h0 | h1 | h2 | h3
      · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
        rw [h0, mul_zero, AddCircle.coe_zero, show ((1 : ℝ) : 𝕋) = 0 from AddCircle.coe_period (p := (1:ℝ))]
      · exact ⟨3 * f, ⟨by rw [h1]; linarith, by rw [h1]; linarith⟩, rfl⟩
      · refine ⟨3 * f - (1 : ℕ), ⟨by push_cast; linarith [h2.1], by push_cast; linarith [h2.2]⟩, ?_⟩
        rw [coe_sub_nat]
      · refine ⟨3 * f - (2 : ℕ), ⟨by push_cast; linarith, by push_cast; linarith⟩, ?_⟩
        rw [coe_sub_nat]
    obtain ⟨g₆, hg₆, hψg₆⟩ := hψs ((1 / 6 : ℝ) : 𝕋)
    have hnt : ∃ g ∈ hG.L.G, triple ψ g ≠ 0 := ⟨g₆, hg₆, by
      show 3 • ψ g₆ ≠ 0
      rw [hψg₆, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
        show (3 : ℝ) * (1 / 6) = 1 / 2 by norm_num]
      exact half_ne_zero⟩
    exact hL.no_windows hHT ⟨triple ψ, hnt⟩ ⟨hw JX, hw JY, hw JZ⟩
  · -- `t < 1/6`: remote point or windows of `ψ`
    by_cases hrem : ∃ κ, (κ ∈ KX ∨ κ ∈ KY ∨ κ ∈ KZ) ∧ ψ (q - κ) = ((t : ℝ) : 𝕋)
    · refine hRem hG hα χ X Y Z KX KY KZ uX uY uZ q D hL htpos h16 ψ hψ2 v₀ hv₀ ?_ hrem
      rintro P (rfl | rfl | rfl)
      · exact ⟨hLX, hUX⟩
      · exact ⟨hLY, hUY⟩
      · exact ⟨hLZ, hUZ⟩
    · push_neg at hrem
      have hw : ∀ {K : Set Amb}, (∀ κ ∈ K, ψ (q - κ) ≠ ((t : ℝ) : 𝕋)) →
          (∀ κ ∈ K, lift (ψ (q - κ)) = 0 ∨ lift (ψ (q - κ)) = t ∨
            lift (ψ (q - κ)) ∈ Icc (1 / 2) (1 / 2 + t / 2) ∨ 3 / 4 + t / 2 ≤ lift (ψ (q - κ))) →
          InWindow (ψ '' K) (1 / 2) := by
        intro K hK hJ
        refine window_of_lifts ψ (q := q) fun κ hκ => ?_
        set f := lift (ψ (q - κ)) with hf
        have hf1 := lift_lt_one (ψ (q - κ))
        have e : ψ (q - κ) = ((f : ℝ) : 𝕋) := (coe_lift _).symm
        rw [e]
        have hJ' := hJ κ hκ
        rw [← hf] at hJ'
        rcases hJ' with h0 | h1 | h2 | h3
        · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
          rw [h0, AddCircle.coe_zero, show ((1 : ℝ) : 𝕋) = 0 from AddCircle.coe_period (p := (1:ℝ))]
        · exact absurd (by rw [e, h1]) (hK κ hκ)
        · exact ⟨f, ⟨h2.1, by linarith [h2.2]⟩, rfl⟩
        · exact ⟨f, ⟨by linarith, hf1.le⟩, rfl⟩
      exact hL.no_windows hHT ⟨ψ, psi_nontrivial hψ2 hsurj⟩
        ⟨hw (fun κ hκ => hrem κ (Or.inl hκ)) JX, hw (fun κ hκ => hrem κ (Or.inr (Or.inl hκ))) JY,
          hw (fun κ hκ => hrem κ (Or.inr (Or.inr hκ))) JZ⟩

end T3Data

/-- **Case A from the remote statement.** -/
theorem constStmt2_of (hHT : ¬ HalfTurn F) (hNI : NoIntIsoStmt) (hRem : RemoteStmt F) :
    ConstStmt2 F := by
  intro hG hα χ X Y Z KX KY KZ uX uY uZ q D hL ht hLc hUc
  by_cases h13 : theta χ q ≤ 1 / 3
  · exact D.caseA_le hHT hNI hRem hα hL ht h13 hLc hUc
  · push_neg at h13
    have hθ := D.theta_reflect ht.le
    exact D.reflect.caseA_le hHT hNI hRem hα hL.reflect (by rw [hθ]; linarith)
      (by rw [hθ]; linarith) (D.Lc_reflect ht hUc) (D.Uc_reflect ht hLc)

end BridgePlan.Windows
