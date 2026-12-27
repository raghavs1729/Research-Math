import P.Bridge.Windows.Remote5
import P.Bridge.Windows.Holes

/-!
# Remote points, grid part 2: from the limit to the grids (w5 4.7, the first correction)

`master`: let `φ` be a character of `G` and `c_i ∈ 𝕋` offsets with `c_0 + c_1 + c_2 = (1+a)/2`
(`2/3 < a < 1`). If every trace point `κ ∈ K_i` has `φ κ + c_i` in the common shape
`[0, a/4] ∪ [(1+a)/4, 1/2] ∪ {(1+a)/2}` and some trace point is at the remote anchor `(1+a)/2`, the
grid sides of late failures contradict the first correction (two translates of size `r + 3`).

(The offsets realize the translations of the three sides: `φ (σ⁻¹ κ) = ±φ κ + const`; the sign is
absorbed into `φ`. The grid trio avoids `0`; in the shifted coordinates it avoids `c_0 + c_1 + c_2`.)
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

open LowDensity Remote

variable {F : FailSeq}

lemma adm_ge (F : FailSeq) (n : ℕ) (i : Fin 3) :
    letI := F.fact n
    (F.p n : ℤ) - ((F.X 0 n).card + (F.X 1 n).card + (F.X 2 n).card) + 3 ≤ (F.X i n).card := by
  letI := F.fact n
  obtain ⟨-, -, -, -, h0, h1, h2⟩ := (F.extremal n).bad.1
  have d0 : 0 ≤ delta (trioR (F.A n) (F.B n) (F.C n)) (F.A n) (F.B n) (F.C n) := by
    unfold delta; split_ifs <;> norm_num
  have d1 : 0 ≤ delta (trioR (F.A n) (F.B n) (F.C n)) (F.B n) (F.A n) (F.C n) := by
    unfold delta; split_ifs <;> norm_num
  have d2 : 0 ≤ delta (trioR (F.A n) (F.B n) (F.C n)) (F.C n) (F.A n) (F.B n) := by
    unfold delta; split_ifs <;> norm_num
  simp only [FailSeq.X, side] at *
  unfold trioR at *
  fin_cases i <;> simp only [side] <;> linarith

lemma adm_translate (F : FailSeq) (n : ℕ) (i j : Fin 3) (hij : i ≠ j) (hr : 0 ≤ F.r n)
    (ht : letI := F.fact n; ∃ t, F.X i n = (F.X j n).image (· + t)) :
    letI := F.fact n
    (F.p n : ℤ) - ((F.X 0 n).card + (F.X 1 n).card + (F.X 2 n).card) + 4 ≤ (F.X i n).card := by
  letI := F.fact n
  obtain ⟨-, -, -, -, h0, h1, h2⟩ := (F.extremal n).bad.1
  have hr' : 0 ≤ trioR (F.A n) (F.B n) (F.C n) := hr
  have one : ∀ {X Y Z : Finset (ZMod (F.p n))}, (IsTranslate X Y ∨ IsTranslate X Z) →
      delta (trioR (F.A n) (F.B n) (F.C n)) X Y Z = 1 := fun h => by
    unfold delta; rw [if_pos (Or.inl ⟨hr', h⟩)]
  simp only [FailSeq.X, side] at ht ⊢
  unfold trioR at *
  fin_cases i <;> fin_cases j <;> simp only [side] at ht ⊢ <;> simp at hij
  · rw [one (Or.inl ht)] at h0; linarith
  · rw [one (Or.inr ht)] at h0; linarith
  · rw [one (Or.inl ht)] at h1; linarith
  · rw [one (Or.inr ht)] at h1; linarith
  · rw [one (Or.inl ht)] at h2; linarith
  · rw [one (Or.inr ht)] at h2; linarith

/-- **The remote points are excluded on the grids** (w5 4.7, last part). -/
theorem master (hG : GoodLimit F) (φ : Character hG.L.G) (c : Fin 3 → 𝕋) {a : ℝ} (ha1 : 2 / 3 < a)
    (ha2 : a < 1) (hK : ∀ i, ∀ κ ∈ hG.Cr.K i, φ.χ κ + c i ∈ Esh a)
    (hQ : c 0 + c 1 + c 2 = (((1 + a) / 2 : ℝ) : 𝕋))
    (hR : ∃ i, ∃ κ ∈ hG.Cr.K i, φ.χ κ + c i = (((1 + a) / 2 : ℝ) : 𝕋)) : False := by
  set η := min (1 - a) (3 * a - 2) / 200 with hη
  have hη0 : 0 < η := by rw [hη]; exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hη1 : 200 * η ≤ 1 - a := by have := min_le_left (1 - a) (3 * a - 2); rw [hη]; linarith
  have hη2 : 200 * η ≤ 3 * a - 2 := by have := min_le_right (1 - a) (3 * a - 2); rw [hη]; linarith
  obtain ⟨k, hk, hreal⟩ := character_transfer hG φ
  have hcont : ∀ i, Continuous fun y => φ.χ y + c i := fun i => φ.χ.continuous.add continuous_const
  have hU : ∀ i, ∀ᶠ n in Uf, ((F.X i n : Set (ZMod (F.p n))).image (hG.L.φ n)) ⊆
      (fun y => φ.χ y + c i) ⁻¹' Enb a η := fun i =>
    hG.Cr.traceIn i _ ((isOpen_Enb a η).preimage (hcont i)) (fun κ hκ => Esh_sub hη0 (hK i κ hκ))
  obtain ⟨i₀, κ₀, hκ₀, hκe⟩ := hR
  have hD := hG.Cr.traceDense i₀ ((fun y => φ.χ y + c i₀) ⁻¹' Erem a η)
    ((isOpen_Erem a η).preimage (hcont i₀))
    ⟨κ₀, by rw [mem_preimage, hκe]; exact ⟨(1 + a) / 2, ⟨by linarith, by linarith⟩, rfl⟩, hκ₀⟩
  have hbig : ∀ᶠ n in Uf, 10 ≤ η * F.p n := by
    have hfin : ∀ᶠ n in Uf, ⌈10 / η⌉₊ ≤ n :=
      Filter.Eventually.filter_mono hyperfilter_le_cofinite
        (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop _)
    filter_upwards [hfin] with n hn
    have h1 : (⌈10 / η⌉₊ : ℝ) ≤ F.p n := by exact_mod_cast hn.trans (F.mono.id_le n)
    have h2 := Nat.le_ceil (10 / η)
    rw [div_le_iff₀ hη0] at h2
    nlinarith
  obtain ⟨n, h0, h1, h2, hDn, hkn, hrn, hbn, ⟨hr, -⟩⟩ := ((hU 0).and ((hU 1).and ((hU 2).and
    (hD.and (hk.and (hreal.and (hbig.and (eventually_r_pos hG)))))))).exists
  letI := F.fact n
  have hUn : ∀ i, ((F.X i n : Set (ZMod (F.p n))).image (hG.L.φ n)) ⊆
      (fun y => φ.χ y + c i) ⁻¹' Enb a η := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  -- the sum of the offsets
  obtain ⟨m, hm⟩ := (coe_eq_coe_iff (lift (c 0) + lift (c 1) + lift (c 2)) ((1 + a) / 2)).1 (by
    rw [AddCircle.coe_add, AddCircle.coe_add, coe_lift, coe_lift, coe_lift]; exact hQ)
  have hav : ∀ x ∈ F.X 0 n, ∀ y ∈ F.X 1 n, ∀ z ∈ F.X 2 n, x + y + z ≠ 0 :=
    (F.extremal n).bad.1.2.2.2.1
  obtain ⟨i, j, hij, hn, t, ht⟩ := grid_step (k n) hkn (fun i => F.X i n) hav (adm_ge F n) ha1 ha2
    hη0 hη1 hη2 hbn (fun i => lift (c i)) m (by linarith)
    (fun i x hx => by
      have := hUn i ⟨x, hx, rfl⟩
      rw [mem_preimage, hrn x] at this
      rwa [coe_lift])
    (by
      obtain ⟨y, hyU, x, hx, rfl⟩ := hDn
      refine ⟨i₀, x, hx, ?_⟩
      rw [mem_preimage, hrn x] at hyU
      rwa [coe_lift])
  have := adm_translate F n i j hij (by omega) ⟨t, ht⟩
  linarith

end BridgePlan.Windows
