import P.Bridge.Windows.TwoBandArith

/-!
# The two-band case of "no tight side", conclusion

`trace_phase` (traces of the two two-band cores, in phases), `not_neg_trace` (`-K_k` misses
`openCore i + openCore j`), `full_band_of_sum` (when `D₀ + D₀ = [0,3/4]` the third core is a full band),
`twoBand_neg` (the character `-χ` reflects the shape), `b1_contra` (case `τ' = 2τ`), and
**`two_band_contra`**: the two-band pair is impossible.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle
local notation "arc" => CirclePlan.arc 1

variable {F : FailSeq} (hG : GoodLimit F) {χ : ContinuousAddMonoidHom Amb 𝕋}
variable {i j k : Fin 3} {gi gj : Amb} {L τ τ' : ℝ}

/-- Traces of a two-band core, in phases. -/
lemma trace_phase (hα : hG.α = 1 / 4) (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hgi : gi ∈ hG.L.G) (hgj : gj ∈ hG.L.G)
    (h0 : 0 < τ) (h1 : τ < τ') (h2 : τ' < L) (hL : L < 1 / 2)
    (hX : TwoBand hG χ (hG.Cr.core i) gi L τ τ') (hY : TwoBand hG χ (hG.Cr.core j) gj L τ τ')
    (hsum : Measure.real (hG.L.μ : Measure Amb) (hG.Cr.core i + hG.Cr.core j) = 3 / 4) :
    ∀ w ∈ hG.Cr.K i, ∀ d ∈ Icc 0 τ ∪ Icc τ' L,
      (theta χ (w - gi) + d < 1 ∧ theta χ (w - gi) + d ∈ SS L τ τ') ∨ 1 ≤ theta χ (w - gi) + d := by
  intro w hw d hd
  have hwG := K_subset_G hG hα i j k hij hjk hik hw
  have hdb : d ∈ Icc 0 L := by
    rcases hd with hd | hd
    · exact ⟨hd.1, by linarith [hd.2]⟩
    · exact ⟨by linarith [hd.1], hd.2⟩
  obtain ⟨y₀, hy₀G, hy₀⟩ := hsurj ((d : ℝ) : 𝕋)
  have hy₀θ : theta χ y₀ = d := theta_eq_of_chi χ hdb.1 (by linarith [hdb.2]) hy₀
  have hy₀Y : y₀ + gj ∈ hG.Cr.core j := by
    have : y₀ ∈ (fun x => x + gj) ⁻¹' hG.Cr.core j := by
      rw [hY]; exact ⟨hy₀G, by rw [mem_preimage, hy₀θ]; exact hd⟩
    exact this
  have hsumw := trace_sub_sum hG hα hij hjk hik hsum w hw _ hy₀Y
  have hmem : (w - gi) + y₀ ∈ (fun x => x + (gi + gj)) ⁻¹' (hG.Cr.core i + hG.Cr.core j) := by
    show (w - gi) + y₀ + (gi + gj) ∈ hG.Cr.core i + hG.Cr.core j
    rw [show w - gi + y₀ + (gi + gj) = w + (y₀ + gj) by abel]; exact hsumw
  rw [sum_shape hG hsurj h0 h1 h2 hL hX hY] at hmem
  rcases theta_add' (χ := χ) (w - gi) y₀ with ⟨hlt, he⟩ | ⟨hge, -⟩
  · left; rw [hy₀θ] at hlt he; exact ⟨hlt, he ▸ hmem.2⟩
  · right; rw [hy₀θ] at hge; exact hge

/-- `-K_k` misses `openCore i + openCore j`. -/
lemma not_neg_trace (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {κ : Amb} (hκ : κ ∈ hG.Cr.K k) :
    -κ ∉ hG.Cr.openCore i + hG.Cr.openCore j := by
  rintro ⟨a, ha, b, hb, hab⟩
  have h1 : κ + a ∈ (hG.L.G : Set Amb) \ -(hG.Cr.core j) :=
    hG.traceSub k i j (Ne.symm hik) hij (Ne.symm hjk) ⟨κ, hκ, a, ha, rfl⟩
  apply h1.2
  have hb' : b ∈ hG.Cr.core j := by rw [← gint_core] at hb; exact gint_subset hb
  have hab' : a + b = -κ := hab
  have : κ + a = -b := by
    have h2 : κ = -(a + b) := by rw [hab', neg_neg]
    rw [h2]; abel
  rw [this]; simpa using hb'

/-- Arcs in `𝕋` from phases: if all phases `θ (w - g)` (`w ∈ S`) lie in `[0,ℓ]`, then `χ S` lies
in an arc of length `ℓ`. -/
lemma image_sub_arc {S : Set Amb} {g : Amb} {ℓ : ℝ} (h : ∀ w ∈ S, theta χ (w - g) ∈ Icc 0 ℓ) :
    χ '' S ⊆ ((↑) : ℝ → 𝕋) '' Icc (theta χ g) (theta χ g + ℓ) := by
  rintro _ ⟨w, hw, rfl⟩
  have hb := h w hw
  refine ⟨theta χ g + theta χ (w - g), ⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_⟩
  rw [AddCircle.coe_add, ← chi_eq_theta, ← chi_eq_theta, ← map_add]; congr 1; abel

/-- **The third core is a full band** when `D₀ + D₀` is the interval `[0, 3/4]`. -/
lemma full_band_of_sum (hα : hG.α = 1 / 4) (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {g : Amb} (hg : g ∈ hG.L.G)
    (hC : ∀ x ∈ hG.L.G, x ∈ hG.Cr.core i + hG.Cr.core j ↔ theta χ (x - g) ≤ 3 / 4)
    (hR : ∀ w ∈ hG.Cr.K i, ∀ y ∈ hG.Cr.core j, w + y ∈ hG.Cr.core i + hG.Cr.core j) :
    hG.Cr.core k = (hG.L.G : Set Amb) ∩
      χ ⁻¹' (((↑) : ℝ → 𝕋) '' Icc (-theta χ g - 1) (-theta χ g - 1 + 1 / 4)) := by
  set c := -theta χ g - 1
  set J : Set 𝕋 := ((↑) : ℝ → 𝕋) '' Ioo c (c + 1 / 4)
  -- `openCore k = G ∩ χ⁻¹ J`
  have hO : ∀ x ∈ hG.L.G, x ∈ hG.Cr.openCore k ↔ χ x ∈ J := by
    intro x hx
    have hxg : -x - g ∈ hG.L.G := hG.L.G.sub_mem (hG.L.G.neg_mem hx) hg
    have hχ : χ x = ((-theta χ (-x - g) - theta χ g : ℝ) : 𝕋) := by
      rw [AddCircle.coe_sub, AddCircle.coe_neg, ← chi_eq_theta, ← chi_eq_theta, ← map_neg,
        ← map_sub]; congr 1; abel
    have hiff : x ∈ hG.Cr.openCore k ↔ 3 / 4 < theta χ (-x - g) := by
      constructor
      · intro hxO
        by_contra hle; push_neg at hle
        have hmem := (hC (-x) (hG.L.G.neg_mem hx)).2 (by simpa [sub_eq_add_neg] using hle)
        -- `-x ∈ core i + core j ⊆ G ∖ -openCore k`
        have : -x ∈ (hG.L.G : Set Amb) \ -(hG.Cr.openCore k) := by
          rw [← hG.traceEq i j k hij hjk hik]
          exact add_subset_add_right (hG.coreSubTrace i) hmem
        exact this.2 (by simpa using hxO)
      · intro hlt
        by_contra hxO
        have hR' : -x ∈ (hG.L.G : Set Amb) \ -(hG.Cr.openCore k) :=
          ⟨hG.L.G.neg_mem hx, by simpa using hxO⟩
        rw [← hG.traceEq i j k hij hjk hik] at hR'
        obtain ⟨w, hw, y, hy, hwy⟩ := hR'
        have := (hC (-x) (hG.L.G.neg_mem hx)).1 (hwy ▸ hR w hw y hy)
        rw [show -x - g = -x - g from rfl] at this
        linarith
    rw [hiff]
    constructor
    · intro hlt
      exact ⟨-theta χ (-x - g) - theta χ g, ⟨by simp only [c]; linarith [theta_lt_one χ (-x - g)],
        by simp only [c]; linarith⟩, hχ.symm⟩
    · rintro ⟨t, ht, hte⟩
      have h1 : theta χ (-x - g) = -t - theta χ g := by
        apply theta_eq_of_chi χ (by simp only [c] at ht; linarith [ht.2])
          (by simp only [c] at ht; linarith [ht.1])
        rw [map_sub, map_neg, ← hte, chi_eq_theta χ g, AddCircle.coe_sub, AddCircle.coe_neg]
      rw [h1]; simp only [c] at ht; linarith [ht.2]
  have hJc : closure J ⊆ ((↑) : ℝ → 𝕋) '' Icc c (c + 1 / 4) :=
    closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
  ext x; constructor
  · intro hx
    refine ⟨core_subset_G hG k hx, ?_⟩
    have hcl := core_cl hG k hx
    rw [gint_core] at hcl
    have hsub : hG.Cr.openCore k ⊆ χ ⁻¹' J := fun y hy => by
      have hyG : y ∈ hG.L.G := by rw [← gint_core] at hy; exact gint_subset_G hy
      exact (hO y hyG).1 hy
    have h3 := χ.continuous.closure_preimage_subset J (closure_mono hsub hcl)
    exact hJc h3
  · rintro ⟨hxG, hxJ⟩
    have h1 : x ∈ (hG.L.G : Set Amb) ∩ χ ⁻¹' closure J := by
      refine ⟨hxG, ?_⟩
      have := closure_image_Ioo (s := c) (g := 1 / 4) (by norm_num)
      exact this hxJ
    have h2 := band_closure hG χ hsurj J h1
    refine closure_minimal ?_ (core_closed hG k) h2
    rintro y ⟨hyG, hyJ⟩
    have := (hO y hyG).2 hyJ
    rw [← gint_core] at this; exact gint_subset this

lemma coe_sub_one' (x : ℝ) : ((x - 1 : ℝ) : 𝕋) = (x : 𝕋) := by
  rw [AddCircle.coe_sub, show ((1:ℝ) : 𝕋) = 0 from AddCircle.coe_period (p := (1:ℝ)), sub_zero]

lemma coe_add_one' (x : ℝ) : ((x + 1 : ℝ) : 𝕋) = (x : 𝕋) := by
  rw [AddCircle.coe_add, show ((1:ℝ) : 𝕋) = 0 from AddCircle.coe_period (p := (1:ℝ)), add_zero]

/-- The character `-χ` reflects the two-band shape. -/
lemma twoBand_neg {P : Set Amb} {g h : Amb} (hX : TwoBand hG χ P g L τ τ')
    (h0 : 0 < τ) (h1 : τ < τ') (h2 : τ' < L) (hL : L < 1 / 2) (hh : h ∈ hG.L.G)
    (hhL : χ h = ((L : ℝ) : 𝕋)) :
    TwoBand hG (-χ) P (g + h) L (L - τ') (L - τ) := by
  have r1 : ∀ x : Amb, theta χ (x + h) ∈ Icc 0 L → theta (-χ) x = L - theta χ (x + h) := by
    intro x hx
    apply theta_eq_of_chi (-χ) (by linarith [hx.2]) (by linarith [hx.1])
    show -χ x = _
    have : χ x = χ (x + h) - χ h := by rw [map_add]; abel
    rw [this, chi_eq_theta χ (x + h), hhL, AddCircle.coe_sub]; abel
  have r2 : ∀ x : Amb, theta (-χ) x ∈ Icc 0 L → theta χ (x + h) = L - theta (-χ) x := by
    intro x hx
    apply theta_eq_of_chi χ (by linarith [hx.2]) (by linarith [hx.1])
    have : χ x = -((-χ) x) := by simp
    rw [map_add, this, chi_eq_theta (-χ) x, hhL, AddCircle.coe_sub]; abel
  unfold TwoBand at hX ⊢
  ext x; constructor
  · intro hx
    have hx' : x + h ∈ (fun x => x + g) ⁻¹' P := by
      show x + h + g ∈ P; rw [show x + h + g = x + (g + h) by abel]; exact hx
    rw [hX] at hx'
    obtain ⟨hxG, hxθ⟩ := hx'
    have hxG' : x ∈ hG.L.G := by have := hG.L.G.sub_mem hxG hh; simpa using this
    have hb : theta χ (x + h) ∈ Icc 0 L := by
      rcases hxθ with hd | hd
      · exact ⟨hd.1, by linarith [hd.2]⟩
      · exact ⟨by linarith [hd.1], hd.2⟩
    refine ⟨hxG', ?_⟩
    rw [mem_preimage, r1 x hb]
    rcases hxθ with hd | hd
    · right; exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
    · left; exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
  · rintro ⟨hxG, hxθ⟩
    have hb : theta (-χ) x ∈ Icc 0 L := by
      rcases hxθ with hd | hd
      · exact ⟨hd.1, by linarith [hd.2]⟩
      · exact ⟨by linarith [hd.1], hd.2⟩
    have hmem : x + h ∈ (hG.L.G : Set Amb) ∩ theta χ ⁻¹' (Icc 0 τ ∪ Icc τ' L) := by
      refine ⟨hG.L.G.add_mem hxG hh, ?_⟩
      rw [mem_preimage, r2 x hb]
      rcases hxθ with hd | hd
      · right; exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
      · left; exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
    rw [← hX] at hmem
    show x + (g + h) ∈ P
    rw [show x + (g + h) = x + h + g by abel]; exact hmem

lemma fin3_cover (i j k m : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    m = i ∨ m = j ∨ m = k := by
  revert i j k m; decide

/-- The triple of a character. -/
def tripleChar (χ : Character hG.L.G) : Character hG.L.G where
  χ := χ.χ + χ.χ + χ.χ
  nontrivial := by
    have hsurj := surj_of_connected hG.L.closed hG.L.connected χ.χ χ.nontrivial
    obtain ⟨g, hg, hgχ⟩ := hsurj (((1 / 9 : ℝ) : ℝ) : 𝕋)
    refine ⟨g, hg, fun h => ?_⟩
    have h1 : (χ.χ + χ.χ + χ.χ) g = (((1 / 3 : ℝ) : ℝ) : 𝕋) := by
      show χ.χ g + χ.χ g + χ.χ g = _
      rw [hgχ, ← AddCircle.coe_add, ← AddCircle.coe_add]; norm_num
    rw [h1] at h
    have := lift_coe (show (0:ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
    rw [h, show (0 : 𝕋) = ((0 : ℝ) : 𝕋) by simp, lift_coe le_rfl one_pos] at this
    norm_num at this

/-- **Case `τ' = 2τ`** of the two-band pair (w5: `t = 2a`). -/
theorem b1_contra (hHT : ¬ HalfTurn F) (hPD : PairDiam F) (hNI : NoIntIsoStmt)
    (hα : hG.α = 1 / 4) (χ : Character hG.L.G)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hgi : gi ∈ hG.L.G) (hgj : gj ∈ hG.L.G)
    (h0 : 0 < τ) (h1 : τ < τ') (h2 : τ' < L) (hL : L < 1 / 2)
    (hX : TwoBand hG χ.χ (hG.Cr.core i) gi L τ τ') (hY : TwoBand hG χ.χ (hG.Cr.core j) gj L τ τ')
    (hsum : Measure.real (hG.L.μ : Measure Amb) (hG.Cr.core i + hG.Cr.core j) = 3 / 4)
    (e1 : τ' = 2 * τ) : False := by
  have hsurj := surj_of_connected hG.L.closed hG.L.connected χ.χ χ.nontrivial
  obtain ⟨hm, hle1, hle2⟩ := two_band_ineq hG hα hsurj hgi hgj h0 h1 h2 hL hX hY hsum
  have hLτ : L = 1 / 4 + τ := by linarith
  have hτ8 : 1 / 8 ≤ τ := by linarith
  set g := gi + gj
  have hgG : g ∈ hG.L.G := hG.L.G.add_mem hgi hgj
  have hshape := sum_shape hG hsurj h0 h1 h2 hL hX hY
  have hR := trace_sub_sum hG hα hij hjk hik hsum
  rcases hτ8.lt_or_eq with hτ8 | hτ8
  · -- `τ > 1/8`: the traces
    have hsum' : Measure.real (hG.L.μ : Measure Amb) (hG.Cr.core j + hG.Cr.core i) = 3 / 4 := by
      rw [add_comm]; exact hsum
    have hph : ∀ {m n : Fin 3} {gm gn : Amb}, m ≠ n → n ≠ k → m ≠ k → gm ∈ hG.L.G → gn ∈ hG.L.G →
        TwoBand hG χ.χ (hG.Cr.core m) gm L τ τ' → TwoBand hG χ.χ (hG.Cr.core n) gn L τ τ' →
        Measure.real (hG.L.μ : Measure Amb) (hG.Cr.core m + hG.Cr.core n) = 3 / 4 →
        ∀ w ∈ hG.Cr.K m, theta χ.χ (w - gm) ∈ Icc 0 τ ∪ Icc τ' L ∨
          (τ = 1 / 6 ∧ theta χ.χ (w - gm) = 2 / 3) := by
      intro m n gm gn hmn hnk hmk hgm hgn hXm hXn hs w hw
      have := trace_phase hG hα hsurj hmn hnk hmk hgm hgn h0 h1 h2 hL hXm hXn hs w hw
      subst e1; subst hLτ
      exact b1_arith hτ8 (by linarith) (theta_nonneg _ _) (theta_lt_one _ _) this
    have hKi := hph hij hjk hik hgi hgj hX hY hsum
    have hKj := hph (Ne.symm hij) hik hjk hgj hgi hY hX hsum'
    by_cases h6 : τ = 1 / 6
    · -- the triple character puts all three traces in semicircles
      have hτ' : τ' = 1 / 3 := by rw [e1, h6]; norm_num
      have hL' : L = 5 / 12 := by rw [hLτ, h6]; norm_num
      set χ3 := tripleChar hG χ
      have hχ3 : ∀ x, χ3.χ x = χ.χ x + χ.χ x + χ.χ x := fun x => rfl
      have tri : ∀ a : ℝ, (a : 𝕋) + a + a = ((3 * a : ℝ) : 𝕋) := by
        intro a; rw [← AddCircle.coe_add, ← AddCircle.coe_add]; ring_nf
      have hwin : ∀ {m n : Fin 3} {gm : Amb}, (∀ w ∈ hG.Cr.K m, theta χ.χ (w - gm) ∈ Icc 0 τ ∪ Icc τ' L ∨
          (τ = 1 / 6 ∧ theta χ.χ (w - gm) = 2 / 3)) → InWindow (χ3.χ '' hG.Cr.K m) (1 / 2) := by
        intro m n gm hK
        refine ⟨3 * theta χ.χ gm, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        set φ := theta χ.χ (w - gm)
        have hχw : χ3.χ w = ((3 * theta χ.χ gm + 3 * φ : ℝ) : 𝕋) := by
          have : w = (w - gm) + gm := by abel
          rw [hχ3, this, map_add, chi_eq_theta χ.χ (w - gm), chi_eq_theta χ.χ gm]
          rw [show (((φ : ℝ) : 𝕋) + ((theta χ.χ gm : ℝ) : 𝕋)) = ((φ + theta χ.χ gm : ℝ) : 𝕋) from
            by rw [AddCircle.coe_add], tri]; ring_nf
        rcases hK w hw with ((hφ | hφ) | ⟨-, hφ⟩)
        · exact ⟨3 * theta χ.χ gm + 3 * φ, ⟨by linarith [hφ.1], by rw [h6] at hφ; linarith [hφ.2]⟩,
            hχw.symm⟩
        · refine ⟨3 * theta χ.χ gm + 3 * φ - 1, ⟨by rw [hτ'] at hφ; linarith [hφ.1],
            by rw [hL'] at hφ; linarith [hφ.2]⟩, ?_⟩
          rw [hχw]; exact coe_sub_one' _
        · refine ⟨3 * theta χ.χ gm, ⟨le_rfl, by linarith⟩, ?_⟩
          rw [hχw, show φ = 2 / 3 from hφ,
            show 3 * theta χ.χ gm + 3 * (2 / 3 : ℝ) = 3 * theta χ.χ gm + 1 + 1 by ring,
            coe_add_one', coe_add_one']
      have hwk : InWindow (χ3.χ '' hG.Cr.K k) (1 / 2) := by
        refine ⟨-1 - 3 * theta χ.χ g, ?_⟩
        rintro _ ⟨κ, hκ, rfl⟩
        have hκG := K_subset_G hG hα k i j (Ne.symm hik) hij (Ne.symm hjk) hκ
        set ψ := theta χ.χ (-κ - g)
        have hzG : -κ - g ∈ hG.L.G := hG.L.G.sub_mem (hG.L.G.neg_mem hκG) hgG
        -- `ψ` avoids the open sums
        have hO : gint hG.L.G ((fun x => x + gi) ⁻¹' hG.Cr.core i) +
            gint hG.L.G ((fun x => x + gj) ⁻¹' hG.Cr.core j) =
              (fun x => x + g) ⁻¹' (hG.Cr.openCore i + hG.Cr.openCore j) := by
          rw [gint_translate hG hgi, gint_translate hG hgj, add_translate, gint_core, gint_core]
        have hnot : ∀ {a b a' b' : ℝ}, 0 ≤ a → 0 ≤ a' → a < b → a' < b' → b + b' ≤ 1 →
            (∀ x ∈ hG.L.G, theta χ.χ x ∈ Ioo a b → x ∈ gint hG.L.G ((fun x => x + gi) ⁻¹' hG.Cr.core i)) →
            (∀ x ∈ hG.L.G, theta χ.χ x ∈ Ioo a' b' → x ∈ gint hG.L.G ((fun x => x + gj) ⁻¹' hG.Cr.core j)) →
            ψ ∉ Ioo (a + a') (b + b') := by
          intro a b a' b' ha ha' hab hab' hbb hA hB hψ
          have := band_add hG hsurj ha ha' hab hab' hbb hA hB (-κ - g) hzG hψ
          rw [hO] at this
          exact not_neg_trace hG hij hjk hik hκ (by simpa using this)
        have bi : ∀ {P : Set Amb} {gp : Amb}, TwoBand hG χ.χ P gp L τ τ' →
            (∀ x ∈ hG.L.G, theta χ.χ x ∈ Ioo 0 τ → x ∈ gint hG.L.G ((fun x => x + gp) ⁻¹' P)) ∧
            (∀ x ∈ hG.L.G, theta χ.χ x ∈ Ioo τ' L → x ∈ gint hG.L.G ((fun x => x + gp) ⁻¹' P)) := by
          intro P gp hP
          constructor
          · exact gint_of_band le_rfl (by linarith) fun x hx h => by
              rw [hP]; exact ⟨hx, Or.inl h⟩
          · exact gint_of_band (by linarith) (by linarith) fun x hx h => by
              rw [hP]; exact ⟨hx, Or.inr h⟩
        have n1 := hnot le_rfl le_rfl h0 h0 (by linarith) (bi hX).1 (bi hY).1
        have n2 := hnot le_rfl (by linarith) h0 h2 (by linarith) (bi hX).1 (bi hY).2
        have n3 := hnot (by linarith) (by linarith) h2 h2 (by linarith) (bi hX).2 (bi hY).2
        rw [h6] at n1; rw [hτ', h6, hL'] at n2; rw [hτ', hL'] at n3
        have hψ0 := theta_nonneg χ.χ (-κ - g)
        have hψ1 := theta_lt_one χ.χ (-κ - g)
        have hχκ : χ3.χ κ = ((-(3 * ψ) - 3 * theta χ.χ g : ℝ) : 𝕋) := by
          have : κ = -(-κ - g) - g := by abel
          rw [hχ3, this, map_sub, map_neg, chi_eq_theta χ.χ (-κ - g), chi_eq_theta χ.χ g]
          rw [AddCircle.coe_sub, AddCircle.coe_neg, ← tri, ← tri]; abel
        simp only [mem_Ioo, not_and_or, not_lt] at n1 n2 n3
        -- `3ψ` modulo `1` lies in `[1/2, 1]`
        by_cases c1 : ψ = 0
        · refine ⟨-(3 * ψ) - 3 * theta χ.χ g - 1, ⟨by rw [c1]; linarith, by rw [c1]; linarith⟩, ?_⟩
          rw [hχκ, coe_sub_one']
        by_cases c2 : ψ ≤ 1 / 3
        · have hψ3 : ψ = 1 / 3 := by
            rcases n1 with h | h
            · exact absurd (le_antisymm (by linarith) hψ0) c1
            · linarith
          refine ⟨-(3 * ψ) - 3 * theta χ.χ g, ⟨by rw [hψ3]; linarith, by rw [hψ3]; linarith⟩, hχκ.symm⟩
        by_cases c3 : ψ ≤ 2 / 3
        · have hψ7 : 7 / 12 ≤ ψ := by
            rcases n2 with h | h
            · linarith
            · linarith
          refine ⟨-(3 * ψ) - 3 * theta χ.χ g + 1, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hχκ, coe_add_one']
        · have hψ5 : 5 / 6 ≤ ψ := by
            rcases n3 with h | h
            · linarith
            · linarith
          refine ⟨-(3 * ψ) - 3 * theta χ.χ g + 1 + 1, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hχκ, coe_add_one', coe_add_one']
      refine no_three_trace_windows hG hHT χ3 fun m => ?_
      rcases fin3_cover i j k m hij hjk hik with rfl | rfl | rfl
      · exact hwin (n := j) hKi
      · exact hwin (n := i) hKj
      · exact hwk
    · -- two traces in arcs of length `L`
      have hK1 : ∀ {m : Fin 3} {gm : Amb}, (∀ w ∈ hG.Cr.K m, theta χ.χ (w - gm) ∈ Icc 0 τ ∪ Icc τ' L ∨
          (τ = 1 / 6 ∧ theta χ.χ (w - gm) = 2 / 3)) →
          χ.χ '' hG.Cr.K m ⊆ ((↑) : ℝ → 𝕋) '' Icc (theta χ.χ gm) (theta χ.χ gm + L) := by
        intro m gm hK
        apply image_sub_arc
        intro w hw
        rcases hK w hw with ((hφ | hφ) | ⟨h6', -⟩)
        · exact ⟨hφ.1, by linarith [hφ.2]⟩
        · exact ⟨by linarith [hφ.1], hφ.2⟩
        · exact absurd h6' h6
      exact no_pair_trace_windows hG hPD χ i j hij _ _ L L (by linarith) (by linarith) (by linarith)
        (hK1 hKi) (hK1 hKj)
  · -- `τ = 1/8`: the third core is a full band
    have hC : ∀ x ∈ hG.L.G, x ∈ hG.Cr.core i + hG.Cr.core j ↔ theta χ.χ (x - g) ≤ 3 / 4 := by
      intro x hx
      have hxg : x - g ∈ hG.L.G := hG.L.G.sub_mem hx hgG
      have e : x ∈ hG.Cr.core i + hG.Cr.core j ↔ x - g ∈ (fun x => x + g) ⁻¹' (hG.Cr.core i + hG.Cr.core j) := by
        simp
      rw [e, hshape]
      have hτ' : τ' = 1 / 4 := by rw [e1, ← hτ8]; norm_num
      have hL' : L = 3 / 8 := by rw [hLτ, ← hτ8]; norm_num
      simp only [mem_inter_iff, mem_preimage, SS, mem_union, mem_Icc, hτ', hL', ← hτ8]
      have := theta_nonneg χ.χ (x - g)
      constructor
      · rintro ⟨-, ((h | h) | h)⟩ <;> linarith [h.2]
      · intro h
        refine ⟨hxg, ?_⟩
        by_cases a : theta χ.χ (x - g) ≤ 1 / 4
        · left; left; constructor <;> linarith
        by_cases b : theta χ.χ (x - g) ≤ 1 / 2
        · left; right; constructor <;> linarith
        · right; constructor <;> linarith
    have hband := full_band_of_sum hG hα hsurj hij hjk hik hgG hC hR
    exact no_full_band' hHT hNI hG hα χ k (-theta χ.χ g - 1) hband

/-- The negative of a character. -/
def negChar (χ : Character hG.L.G) : Character hG.L.G where
  χ := -χ.χ
  nontrivial := by
    obtain ⟨g, hg, hne⟩ := χ.nontrivial
    exact ⟨g, hg, fun h => hne (by simpa using h)⟩

/-- **The two-band pair is impossible** (w5, "no tight side", second alternative). -/
theorem two_band_contra (hHT : ¬ HalfTurn F) (hPD : PairDiam F) (hNI : NoIntIsoStmt)
    (hα : hG.α = 1 / 4) (χ : Character hG.L.G)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hgi : gi ∈ hG.L.G) (hgj : gj ∈ hG.L.G)
    (h0 : 0 < τ) (h1 : τ < τ') (h2 : τ' < L) (hL : L < 1 / 2)
    (hX : TwoBand hG χ.χ (hG.Cr.core i) gi L τ τ') (hY : TwoBand hG χ.χ (hG.Cr.core j) gj L τ τ')
    (hsum : Measure.real (hG.L.μ : Measure Amb) (hG.Cr.core i + hG.Cr.core j) = 3 / 4)
    (hcovk : ∃ c Lk, 0 ≤ Lk ∧ Lk < 1 / 2 ∧ χ.χ '' hG.Cr.core k ⊆ arc c Lk) : False := by
  have hsurj := surj_of_connected hG.L.closed hG.L.connected χ.χ χ.nontrivial
  obtain ⟨hm, hle1, hle2⟩ := two_band_ineq hG hα hsurj hgi hgj h0 h1 h2 hL hX hY hsum
  by_cases e1 : τ' = 2 * τ
  · exact b1_contra hG hHT hPD hNI hα χ hij hjk hik hgi hgj h0 h1 h2 hL hX hY hsum e1
  by_cases e2 : τ + L = 2 * τ'
  · -- reflect by `-χ`
    obtain ⟨h, hh, hhL⟩ := hsurj ((L : ℝ) : 𝕋)
    have hX' := twoBand_neg hG hX h0 h1 h2 hL hh hhL
    have hY' := twoBand_neg hG hY h0 h1 h2 hL hh hhL
    exact b1_contra hG hHT hPD hNI hα (negChar hG χ) hij hjk hik (hG.L.G.add_mem hgi hh)
      (hG.L.G.add_mem hgj hh) (by linarith) (by linarith) (by linarith) hL hX' hY' hsum
      (by linarith)
  · obtain ⟨c, Lk, hLk0, hLk, hcov⟩ := hcovk
    obtain ⟨c', hgap⟩ := gap_arc hG hα hsurj hij hjk hik hgi hgj h0 h1 h2 hL hX hY hsum hcov
    exact both_gaps_contra h0 h1 h2 hL hm (lt_of_le_of_ne hle1 (Ne.symm e1))
      (lt_of_le_of_ne hle2 e2) hLk0 hLk hgap

/-- **The case "no tight side"** of w5 Proposition prop:four: if every core lies in an arc of length
`< 1/2` for a character, contradiction. -/
theorem no_tight_side (hHT : ¬ HalfTurn F) (hPD : PairDiam F) (hNI : NoIntIsoStmt)
    (hα : hG.α = 1 / 4) (χ : Character hG.L.G)
    (hcov : ∀ m, ∃ c L, 0 ≤ L ∧ L < 1 / 2 ∧ χ.χ '' hG.Cr.core m ⊆ arc c L) : False := by
  obtain ⟨i, j, hij, gi, hgi, gj, hgj, L, τ, τ', h0, h1, h2, hL, hX, hY, hsum⟩ :=
    no_tight_reduction hG hHT hα χ hcov
  have hex : ∀ i j : Fin 3, i ≠ j → ∃ k, j ≠ k ∧ i ≠ k := by decide
  obtain ⟨k, hjk, hik⟩ := hex i j hij
  exact two_band_contra hG hHT hPD hNI hα χ hij hjk hik hgi hgj h0 h1 h2 hL hX hY hsum (hcov k)

end BridgePlan.Windows
