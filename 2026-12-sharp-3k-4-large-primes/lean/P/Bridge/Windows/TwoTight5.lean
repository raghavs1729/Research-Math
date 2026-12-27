import P.Bridge.Windows.TwoTight4

/-!
# "At least two tight sides" with the third cover `< 1/2`: conclusion (w5 Step 4)

`ttdata_of`: the translated cores form `TTData`. `two_tight_small`: two tight cores and a third in an
arc shorter than `1/2` are impossible (`K_X` in a semicircle, `K_Z` in an arc of length `c`;
PairDiam).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle
local notation "arc" => CirclePlan.arc 1

variable {F : FailSeq} (hG : GoodLimit F) {χ : ContinuousAddMonoidHom Amb 𝕋}
variable {i j k : Fin 3}

/-- The translated cores with two tight sides form `TTData`. -/
lemma ttdata_of (hα : hG.α = 1 / 4) (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {gX gY gZ uX uY uZ : Amb} {c : ℝ}
    (hgX : gX ∈ hG.Cr.core i) (hgY : gY ∈ hG.Cr.core j) (hgZ : gZ ∈ hG.Cr.core k)
    (hXb : ∀ x ∈ (fun x => x + gX) ⁻¹' hG.Cr.core i, theta χ x ∈ Icc 0 (1 / 2))
    (hYb : ∀ x ∈ (fun x => x + gY) ⁻¹' hG.Cr.core j, theta χ x ∈ Icc 0 (1 / 2))
    (hZb : ∀ x ∈ (fun x => x + gZ) ⁻¹' hG.Cr.core k, theta χ x ∈ Icc 0 c)
    (huX : uX ∈ (fun x => x + gX) ⁻¹' hG.Cr.core i) (huXθ : theta χ uX = 1 / 2)
    (huY : uY ∈ (fun x => x + gY) ⁻¹' hG.Cr.core j) (huYθ : theta χ uY = 1 / 2)
    (huZ : uZ ∈ (fun x => x + gZ) ⁻¹' hG.Cr.core k) (huZθ : theta χ uZ = c)
    (hc0 : 0 ≤ c) (hc2 : c < 1 / 2) :
    TTData hG χ ((fun x => x + gX) ⁻¹' hG.Cr.core i) ((fun x => x + gY) ⁻¹' hG.Cr.core j)
      ((fun x => x + gZ) ⁻¹' hG.Cr.core k) ((fun x => x + gX) ⁻¹' hG.Cr.K i)
      ((fun x => x + gY) ⁻¹' hG.Cr.K j) ((fun x => x + gZ) ⁻¹' hG.Cr.K k) uX uY uZ
      (-(gX + gY + gZ)) c := by
  have hgXG := core_subset_G hG i hgX
  have hgYG := core_subset_G hG j hgY
  have hgZG := core_subset_G hG k hgZ
  have hmemG : ∀ {m : Fin 3} {h x : Amb}, h ∈ hG.L.G → x + h ∈ hG.Cr.core m → x ∈ hG.L.G :=
    fun {m h x} hh hx => by have := hG.L.G.sub_mem (core_subset_G hG m hx) hh; simpa using this
  have hcl : ∀ (m : Fin 3) {g : Amb}, IsClosed ((fun x => x + g) ⁻¹' hG.Cr.core m) :=
    fun m g => (core_closed hG m).preimage (continuous_id.add continuous_const)
  have hT : ∀ {m n l : Fin 3} {gm gn gl : Amb}, m ≠ n → n ≠ l → m ≠ l → gl ∈ hG.L.G →
      ∀ a ∈ (fun x => x + gm) ⁻¹' hG.Cr.K m, ∀ b ∈ (fun x => x + gn) ⁻¹' hG.Cr.core n,
        ∀ {q : Amb}, q = -(gm + gn + gl) →
        q - (a + b) ∉ gint hG.L.G ((fun x => x + gl) ⁻¹' hG.Cr.core l) := by
    intro m n l gm gn gl hmn hnl hml hgl a ha b hb q hq hmem
    rw [gint_translate hG hgl, gint_core] at hmem
    have h1 : (a + gm) + (b + gn) ∈ (hG.L.G : Set Amb) \ -(hG.Cr.openCore l) := by
      rw [← hG.traceEq m n l hmn hnl hml]; exact ⟨a + gm, ha, b + gn, hb, rfl⟩
    apply h1.2
    have : (a + gm) + (b + gn) = -(q - (a + b) + gl) := by rw [hq]; abel
    rw [this, Set.neg_mem_neg]; exact hmem
  exact
    { surj := hsurj
      XG := fun x hx => hmemG hgXG hx
      YG := fun x hx => hmemG hgYG hx
      ZG := fun x hx => hmemG hgZG hx
      Xcl := hcl i
      Ycl := hcl j
      Zcl := hcl k
      Xreg := cl_translate hG (core_cl hG i) hgXG
      Yreg := cl_translate hG (core_cl hG j) hgYG
      Zreg := cl_translate hG (core_cl hG k) hgZG
      Xnull := null_translate hG (core_null hG i) hgXG
      Ynull := null_translate hG (core_null hG j) hgYG
      Znull := null_translate hG (core_null hG k) hgZG
      Xmass := by rw [measureReal_translate hG (core_closed hG i).measurableSet hgXG, core_mass hG hα i]
      Ymass := by rw [measureReal_translate hG (core_closed hG j).measurableSet hgYG, core_mass hG hα j]
      Zmass := by rw [measureReal_translate hG (core_closed hG k).measurableSet hgZG, core_mass hG hα k]
      XK := fun x hx => hG.coreSubTrace i hx
      YK := fun x hx => hG.coreSubTrace j hx
      ZK := fun x hx => hG.coreSubTrace k hx
      Xband := hXb
      Yband := hYb
      Zband := hZb
      c0 := hc0
      c2 := hc2
      X0 := by simpa using hgX
      Y0 := by simpa using hgY
      Z0 := by simpa using hgZ
      uXX := huX
      uXθ := huXθ
      uYY := huY
      uYθ := huYθ
      uZZ := huZ
      uZθ := huZθ
      qG := hG.L.G.neg_mem (hG.L.G.add_mem (hG.L.G.add_mem hgXG hgYG) hgZG)
      TXY := fun a ha b hb => hT hij hjk hik hgZG a ha b hb rfl
      TYX := fun a ha b hb => hT (gm := gY) (gn := gX) (gl := gZ) (Ne.symm hij) hik hjk hgZG a ha b hb
        (by abel)
      TZY := fun a ha b hb => hT (gm := gZ) (gn := gY) (gl := gX) (Ne.symm hjk) (Ne.symm hij)
        (Ne.symm hik) hgXG a ha b hb (by abel) }

/-- Window of a translated trace from the phases of `q - κ`. -/
lemma window_of_phases {K : Set Amb} {g q : Amb} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1 / 2)
    (htℓ : theta χ q ≤ ℓ)
    (h : ∀ κ ∈ (fun x => x + g) ⁻¹' K, theta χ (q - κ) ∉ Ioo (theta χ q) (theta χ q + 1 - ℓ)) :
    χ '' K ⊆ ((↑) : ℝ → 𝕋) '' Icc (theta χ g - 1) (theta χ g - 1 + ℓ) := by
  rintro _ ⟨κ', hκ', rfl⟩
  have hκ : κ' - g ∈ (fun x => x + g) ⁻¹' K := by simpa using hκ'
  have hn := h _ hκ
  set φ := theta χ (q - (κ' - g))
  have h0 := theta_nonneg χ (q - (κ' - g))
  have h1 := theta_lt_one χ (q - (κ' - g))
  have ht0 := theta_nonneg χ q
  have hχ : χ κ' = ((theta χ q + theta χ g - φ : ℝ) : 𝕋) := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, ← chi_eq_theta, ← chi_eq_theta, ← chi_eq_theta,
      ← map_add, ← map_sub]; congr 1; abel
  by_cases hφ : theta χ q + 1 - ℓ ≤ φ
  · exact ⟨theta χ q + theta χ g - φ, ⟨by linarith, by linarith⟩, hχ.symm⟩
  · have hφ' : φ ≤ theta χ q := by
      by_contra hc; push_neg at hc hφ; exact hn ⟨hc, hφ⟩
    refine ⟨theta χ q + theta χ g - φ - 1, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hχ]; exact coe_sub_one' _

/-- **Two tight sides and a third cover shorter than `1/2`**: impossible. -/
theorem two_tight_small (hPD : PairDiam F) (hα : hG.α = 1 / 4) (χ : Character hG.L.G)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {gX gY uX uY : Amb}
    (hgX : gX ∈ hG.Cr.core i) (hgY : gY ∈ hG.Cr.core j)
    (hXb : ∀ x ∈ (fun x => x + gX) ⁻¹' hG.Cr.core i, theta χ.χ x ∈ Icc 0 (1 / 2))
    (hYb : ∀ x ∈ (fun x => x + gY) ⁻¹' hG.Cr.core j, theta χ.χ x ∈ Icc 0 (1 / 2))
    (huX : uX ∈ (fun x => x + gX) ⁻¹' hG.Cr.core i) (huXθ : theta χ.χ uX = 1 / 2)
    (huY : uY ∈ (fun x => x + gY) ⁻¹' hG.Cr.core j) (huYθ : theta χ.χ uY = 1 / 2)
    (hck : ∃ c L, 0 ≤ L ∧ L < 1 / 2 ∧ χ.χ '' hG.Cr.core k ⊆ arc c L) : False := by
  have hsurj := surj_of_connected hG.L.closed hG.L.connected χ.χ χ.nontrivial
  obtain ⟨ck, Lk, hLk0, hLk, hcovk⟩ := hck
  obtain ⟨gZ, hgZ, c, hc4, hc2, hZb, uZ, huZ, huZθ⟩ := cover_data hG hα hsurj k hLk0 hLk hcovk
  have D := ttdata_of hG hα hsurj hij hjk hik hgX hgY hgZ hXb hYb hZb huX huXθ huY huYθ huZ huZθ
    (by linarith) hc2
  have htc := D.step1.1
  have hKX := window_of_phases (K := hG.Cr.K i) (g := gX) (q := -(gX + gY + gZ)) (ℓ := 1 / 2)
    (by norm_num) le_rfl (le_of_lt D.θq2) (fun κ hκ => by
      have := D.winX hκ (by
        have := K_subset_G hG hα i j k hij hjk hik hκ
        have h2 := hG.L.G.sub_mem this (core_subset_G hG i hgX); simpa using h2)
      rwa [show theta χ.χ (-(gX + gY + gZ)) + 1 - 1 / 2 = theta χ.χ (-(gX + gY + gZ)) + 1 / 2 by ring])
  have hKZ := window_of_phases (K := hG.Cr.K k) (g := gZ) (q := -(gX + gY + gZ)) (ℓ := c)
    (by linarith [D.c4]) hc2.le htc (fun κ hκ => D.winZ hκ (by
        have := K_subset_G hG hα k i j (Ne.symm hik) hij (Ne.symm hjk) hκ
        have h2 := hG.L.G.sub_mem this (core_subset_G hG k hgZ); simpa using h2))
  exact no_pair_trace_windows hG hPD χ i k hik _ _ (1 / 2) c (by norm_num) (by linarith [D.c4])
    (by linarith) hKX hKZ

end BridgePlan.Windows
