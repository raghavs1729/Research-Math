import P.Bridge.Windows.ThreeTight19

/-!
# Three tight cores, case B1: strict parts and their end fibres (w5 Step 9)

`Profile.Hyp.pos_end`: a profile with positive total has positive mass on every terminal interval.
`end_low_big`, `end_up_big`: a strictly end-dense exterior part has an end fibre (over `0`, resp. `u`)
of mass `> 1/2` (chord inequality, `exists_big_slice`, `fibre_ge_of_near`). `stab_up_of`,
`stab_low_of`: entries of an end fibre stabilize the slices of the parts compared with their help.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

namespace Profile.Hyp

variable {m : ℝ → ℝ → ℝ} {D : ℝ} (H : Profile.Hyp m D)
include H

/-- **Positive mass on every terminal interval.** -/
theorem pos_end (hD : 0 < D) (hpos : 0 < m 0 D) {e : ℝ} (he : 0 < e) (heD : e ≤ D) : 0 < m (D - e) D := by
  obtain ⟨n, hn⟩ := exists_nat_gt (D / e)
  have hn0 : (0 : ℝ) < n := lt_trans (div_pos hD he) hn
  set h := D / n with hh
  have hh0 : 0 < h := div_pos hD hn0
  have hhe : h ≤ e := by
    rw [hh, div_le_iff₀ hn0]; rw [div_lt_iff₀ he] at hn; linarith
  have hnh : (n : ℝ) * h = D := by rw [hh]; field_simp
  have htele := H.tele le_rfl hh0.le n (by rw [zero_add, hnh])
  rw [zero_add, hnh] at htele
  have hle : ∀ k ∈ Finset.range n, m (0 + k * h) (0 + (k + 1) * h) ≤ m (D - h) D := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have := H.mono' (a := k * h) (b := D - h) (h := h) (by positivity) (by nlinarith) hh0 (by linarith)
    simpa [add_mul, one_mul, add_assoc, sub_add_cancel] using this
  have hsum := Finset.sum_le_sum hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [htele] at hsum
  have h1 : 0 < m (D - h) D := by
    by_contra h0; push_neg at h0
    have := mul_nonpos_of_nonneg_of_nonpos hn0.le h0 -- n * m ≤ 0
    linarith
  have h2 := H.add (D - e) (D - h) D (by linarith) (by linarith) (by linarith) le_rfl
  have h3 := H.nn (D - e) (D - h) (by linarith) (by linarith) (by linarith)
  linarith

/-- Concavity at the end: averages over terminal intervals decrease with the length. -/
theorem avg_end {e₁ e : ℝ} (he : 0 < e) (hee : e ≤ e₁) (he₁ : e₁ ≤ D) :
    m (D - e₁) D * e ≤ e₁ * m (D - e) D := by
  have c := H.chord (a := D - e₁) (b := D - e) (c := D) (by linarith) (by linarith) (by linarith) le_rfl
  have a := H.add (D - e₁) (D - e) D (by linarith) (by linarith) (by linarith) le_rfl
  rw [show D - (D - e) = e by ring, show D - e - (D - e₁) = e₁ - e by ring] at c
  nlinarith

end Profile.Hyp

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

attribute [local instance] compact_kerIn

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- **A strictly end-dense part has a large end fibre** (generic form: profile `m`, end point `b`). -/
theorem big_end_fibre {P : Set Amb} (hP : IsClosed P) {m : ℝ → ℝ → ℝ} {Dl : ℝ}
    (hH : Profile.Hyp m Dl) (hDl : 0 < Dl) {b : Amb} (hb : b ∈ hG.L.G)
    (hband : ∀ e, 0 < e → e ≤ Dl → ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧ β - α = e ∧
      (∀ φ ∈ Ioo α β, |φ - theta χ b| < e) ∧
      m (Dl - e) Dl ≤ Measure.real (hG.L.μ : Measure Amb) (P ∩ theta χ ⁻¹' Ioo α β))
    (hstrict : ∀ e, 0 < e → e < Dl → e < 2 * m (Dl - e) Dl) :
    ENNReal.ofReal (1 / 2) < haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) b P) := by
  set e₁ := Dl / 2 with he₁
  have he₁0 : 0 < e₁ := by positivity
  have hs1 := hstrict e₁ he₁0 (by linarith)
  set c := m (Dl - e₁) Dl / e₁ with hc
  have hc1 : 1 / 2 < c := by rw [hc, lt_div_iff₀ he₁0]; linarith
  set c'' := (1 / 2 + c) / 2 with hc''
  have hc''1 : 1 / 2 < c'' := by linarith
  have hc''2 : c'' < c := by linarith
  refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hc''1 |>.trans_le ?_
  refine fibre_ge_of_near D.surj hP hb fun δ hδ => ?_
  set e := min (δ / 2) e₁ with he
  have he0 : 0 < e := lt_min (by linarith) he₁0
  have hee₁ : e ≤ e₁ := min_le_right _ _
  have heδ : e < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨α, β, hα, hαβ, hβ, hlen, hnear, hmass⟩ := hband e he0 (by linarith)
  have havg := hH.avg_end he0 hee₁ (by linarith)
  have hbig : c'' * (β - α) < Measure.real (hG.L.μ : Measure Amb) (P ∩ theta χ ⁻¹' Ioo α β) := by
    rw [hlen]
    have : c * e ≤ m (Dl - e) Dl := by
      rw [hc, div_mul_eq_mul_div, div_le_iff₀ he₁0]; linarith
    nlinarith
  obtain ⟨g, hg, hgθ, hgm⟩ := exists_big_slice D.surj hP.measurableSet hα hαβ hβ (by linarith) hbig
  exact ⟨g, hg, (hnear _ hgθ).trans heδ, hgm.le⟩

/-- Entries of the fibre of `N` over `0` stabilize the upper slices of a part compared with `N`. -/
lemma stab_up_of (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P) (hL : IsClosed L)
    (hPG : P ⊆ hG.L.G) (hPK : P ⊆ KP) (hN0 : (0 : Amb) ∈ N)
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L)
    (hmP : hm hG χ P (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hmL : hm hG χ L (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    {g : Amb} (hg : g ∈ hG.L.G) (hθ : theta χ g ∈ Ioo (theta χ q - 1 / 2) (1 / 2)) :
    fibre (kerIn hG.L.G χ) 0 N ⊆ CptGrp.stab (fibre (kerIn hG.L.G χ) g P) := by
  intro e he
  refine CptGrp.mem_stab_of_forward (isClosed_fibre _ g hP) fun f hf => ?_
  have hf' : g + (f : Amb) ∈ P := hf
  have he' : (e : Amb) ∈ N := by simpa [fibre] using he
  show g + ((f + e : kerIn hG.L.G χ) : Amb) ∈ P
  rw [AddSubgroup.coe_add, ← add_assoc]
  refine (D.up_iff_ext ht hP hL hmP hmL hLn (fun x hx => by simpa using hT x (hPK hx) 0 hN0) _
    (hG.L.G.add_mem (hPG hf') e.2.1) ?_).2 (hT _ (hPK hf') _ he')
  rw [theta_add_ker hG χ e, theta_add_ker hG χ f]; exact hθ

/-- Entries of the fibre of `N` over `u` stabilize the lower slices of a part compared with `N`. -/
lemma stab_low_of (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P) (hL : IsClosed L)
    (hPG : P ⊆ hG.L.G) (hPK : P ⊆ KP) {u : Amb} (hu : u ∈ N) (huG : u ∈ hG.L.G)
    (huθ : theta χ u = 1 / 2)
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L)
    (hmP : hm hG χ P (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hmL : hm hG χ L (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    {g : Amb} (hg : g ∈ hG.L.G) (hθ : theta χ g ∈ Ioo 0 (theta χ q - 1 / 2)) :
    fibre (kerIn hG.L.G χ) u N ⊆ CptGrp.stab (fibre (kerIn hG.L.G χ) g P) := by
  intro e he
  refine CptGrp.mem_stab_of_forward (isClosed_fibre _ g hP) fun f hf => ?_
  have hf' : g + (f : Amb) ∈ P := hf
  have he' : u + (e : Amb) ∈ N := he
  show g + ((f + e : kerIn hG.L.G χ) : Amb) ∈ P
  rw [AddSubgroup.coe_add, ← add_assoc]
  refine (D.low_iff_ext ht hP hL huG huθ hmP hmL hLn (fun x hx => hT x (hPK hx) u hu) _
    (hG.L.G.add_mem (hPG hf') e.2.1) ?_).2 ?_
  · rw [theta_add_ker hG χ e, theta_add_ker hG χ f]; exact hθ
  · rw [show q - (g + (f : Amb) + (e : Amb) + u) = q - ((g + (f : Amb)) + (u + (e : Amb))) by abel]
    exact hT _ (hPK hf') _ he'

end T3Data

end BridgePlan.Windows
