import P.Bridge.Windows.AboveGrid

/-!
# Above four: (D3) and the configuration of a multiplier

`Φ_diam`: if `k A_*` and `k B_*` lie in arcs of total length `< L`, `PairDiam` is contradicted
(w5 (D3)). `gridCfg`: the `Cfg` of a multiplier. `mem_Hs_of_tendsto`: ultrafilter limits of positions
of points of `Y` lie in `Hs Y`.
-/

open Finset Filter Topology Set
open scoped Pointwise

namespace BridgePlan.Above

open LowDensity Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} (hG : GoodLimit F) (m : (n : ℕ) → ZMod (F.p n))

/-- Limits of positions of points of `Y` are in `Hs Y`. -/
theorem mem_Hs_of_tendsto (Y : (n : ℕ) → Finset (ZMod (F.p n))) (a : (n : ℕ) → ZMod (F.p n))
    (j : ℕ → ℤ) (ha : ∀ᶠ n in Uf, a n ∈ Y n) (y : ℝ)
    (hy : Tendsto (fun n => (ph m n (a n) + j n) / hG.α) Uf (𝓝 y)) : y ∈ Hs hG m Y := by
  intro ε hε
  have := hy.eventually (Metric.ball_mem_nhds y hε)
  filter_upwards [this, ha] with n hn han
  exact ⟨a n, han, j n, by simpa [Metric.mem_ball, Real.dist_eq] using hn⟩

/-- Points of `Y` are eventually near the arc containing `k Hs Y`. -/
theorem eventually_near (Y : (n : ℕ) → Finset (ZMod (F.p n))) (k : ℕ) (hk : 1 ≤ k) (c ℓ : ℝ)
    (hY : ∀ x ∈ Hs hG m Y, ∃ j : ℤ, c ≤ k * x + j * (1 / hG.α) ∧ k * x + j * (1 / hG.α) ≤ c + ℓ)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in Uf, ∀ a ∈ Y n, ∃ j : ℤ, c - η ≤ k * (ph m n a / hG.α) + j * (1 / hG.α) ∧
      k * (ph m n a / hG.α) + j * (1 / hG.α) ≤ c + ℓ + η := by
  have ha := alpha_pos hG
  by_contra hne
  have hbad := (Ultrafilter.eventually_not (f := hyperfilter ℕ)).2 hne
  simp only [not_forall, not_exists, not_and, exists_prop] at hbad
  classical
  let a : (n : ℕ) → ZMod (F.p n) := fun n =>
    if h : ∃ a ∈ Y n, ∀ j : ℤ, c - η ≤ k * (ph m n a / hG.α) + j * (1 / hG.α) →
      ¬ k * (ph m n a / hG.α) + j * (1 / hG.α) ≤ c + ℓ + η then h.choose else 0
  have haY : ∀ᶠ n in Uf, a n ∈ Y n ∧ ∀ j : ℤ, c - η ≤ k * (ph m n (a n) / hG.α) + j * (1 / hG.α) →
      ¬ k * (ph m n (a n) / hG.α) + j * (1 / hG.α) ≤ c + ℓ + η := by
    filter_upwards [hbad] with n hn
    simp only [a, dif_pos hn]
    exact hn.choose_spec
  set y := ulim fun n => ph m n (a n) / hG.α
  have hy : Tendsto (fun n => ph m n (a n) / hG.α) Uf (𝓝 y) := by
    apply tendsto_ulim (1 / hG.α)
    filter_upwards with n
    rw [abs_of_nonneg (div_nonneg (ph_nonneg m n _) ha.le)]
    exact div_le_div_of_nonneg_right (ph_lt_one m n _).le ha.le
  have hyH : y ∈ Hs hG m Y :=
    mem_Hs_of_tendsto hG m Y a (fun _ => 0) (haY.mono fun n hn => hn.1) y (by simpa using hy)
  obtain ⟨j, hj1, hj2⟩ := hY y hyH
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hnear := hy.eventually (Metric.ball_mem_nhds y (show 0 < η / k by positivity))
  obtain ⟨n, hn1, hn2⟩ := (hnear.and haY).exists
  have hd : |(ph m n (a n) / hG.α - y) * k| < η := by
    rw [abs_mul, abs_of_pos hk']; rw [Real.dist_eq, lt_div_iff₀ hk'] at hn1; exact hn1
  rw [abs_lt] at hd
  apply hn2.2 j
  · nlinarith
  · nlinarith

/-- **(D3)**. -/
theorem Φ_diam (hPD : PairDiam F) (hm : ∀ᶠ n in Uf, m n ≠ 0) (k : ℕ) (hk : 1 ≤ k)
    (c₁ ℓ₁ c₂ ℓ₂ : ℝ) (h1 : 0 ≤ ℓ₁) (h2 : 0 ≤ ℓ₂) (h12 : ℓ₁ + ℓ₂ < 1 / hG.α)
    (hA : ∀ x ∈ Hs hG m F.A, ∃ j : ℤ, c₁ ≤ k * x + j * (1 / hG.α) ∧ k * x + j * (1 / hG.α) ≤ c₁ + ℓ₁)
    (hB : ∀ x ∈ Hs hG m F.B, ∃ j : ℤ, c₂ ≤ k * x + j * (1 / hG.α) ∧ k * x + j * (1 / hG.α) ≤ c₂ + ℓ₂) :
    False := by
  have ha := alpha_pos hG
  set η := (1 / hG.α - ℓ₁ - ℓ₂) / 8 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have eA := eventually_near hG m F.A k hk c₁ ℓ₁ hA η hη0
  have eB := eventually_near hG m F.B k hk c₂ ℓ₂ hB η hη0
  obtain ⟨n, hnA, hnB, hmn, hkp⟩ := (eA.and (eB.and (hm.and (eventually_p_gt (k : ℝ))))).exists
  letI := F.fact n
  have hkp' : k < F.p n := by exact_mod_cast hkp
  have hk0 : ((k : ℕ) : ZMod (F.p n)) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)
  have hkm : (k : ZMod (F.p n)) * m n ≠ 0 := mul_ne_zero hk0 hmn
  have hp := p_pos' (F := F) n
  -- phases of the multiplier `k m`
  have hph : ∀ a : ZMod (F.p n), ZMod.toAddCircle ((k : ZMod (F.p n)) * m n * a) =
      ((k * ph m n a : ℝ) : 𝕋) := by
    intro a
    rw [mul_assoc, ← nsmul_eq_mul, map_nsmul, ZMod.toAddCircle_apply, ← AddCircle.coe_nsmul,
      nsmul_eq_mul, ph]
  have arcs : ∀ (Y : Finset (ZMod (F.p n))) (c ℓ : ℝ),
      (∀ a ∈ Y, ∃ j : ℤ, c - η ≤ k * (ph m n a / hG.α) + j * (1 / hG.α) ∧
        k * (ph m n a / hG.α) + j * (1 / hG.α) ≤ c + ℓ + η) →
      ∀ a ∈ Y, ZMod.toAddCircle ((k : ZMod (F.p n)) * m n * a) ∈
        ((↑) : ℝ → 𝕋) '' Icc (hG.α * (c - η)) (hG.α * (c - η) + hG.α * (ℓ + 2 * η)) := by
    intro Y c ℓ hY a haY
    obtain ⟨j, hj1, hj2⟩ := hY a haY
    refine ⟨k * ph m n a + j, ⟨?_, ?_⟩, ?_⟩
    · have := mul_le_mul_of_nonneg_left hj1 ha.le
      rw [mul_add, show hG.α * (k * (ph m n a / hG.α)) = k * ph m n a by field_simp,
        show hG.α * (j * (1 / hG.α)) = j by field_simp] at this
      linarith
    · have := mul_le_mul_of_nonneg_left hj2 ha.le
      rw [mul_add, show hG.α * (k * (ph m n a / hG.α)) = k * ph m n a by field_simp,
        show hG.α * (j * (1 / hG.α)) = j by field_simp] at this
      linarith
    · rw [hph, AddCircle.coe_add]
      have : ((j : ℝ) : 𝕋) = 0 := by
        rw [show (j : ℝ) = j • (1 : ℝ) by simp]
        exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨j, rfl⟩
      rw [this, add_zero]
  have dA := diamLE_of_arc _ hkm (F.A n) _ _ (by positivity) (arcs (F.A n) c₁ ℓ₁ hnA)
  have dB := diamLE_of_arc _ hkm (F.B n) _ _ (by positivity) (arcs (F.B n) c₂ ℓ₂ hnB)
  have hle := hPD n 0 1 (by decide) _ (inv_ne_zero hkm) _ _ dA dB
  have hle' : (F.p n : ℝ) ≤ ⌊hG.α * (ℓ₁ + 2 * η) * F.p n⌋₊ + ⌊hG.α * (ℓ₂ + 2 * η) * F.p n⌋₊ := by
    exact_mod_cast hle
  have f1 := Nat.floor_le (show 0 ≤ hG.α * (ℓ₁ + 2 * η) * (F.p n : ℝ) by positivity)
  have f2 := Nat.floor_le (show 0 ≤ hG.α * (ℓ₂ + 2 * η) * (F.p n : ℝ) by positivity)
  have : hG.α * (ℓ₁ + 2 * η) + hG.α * (ℓ₂ + 2 * η) < 1 := by
    have : ℓ₁ + 2 * η + (ℓ₂ + 2 * η) < 1 / hG.α := by rw [hη]; linarith
    rw [lt_div_iff₀ ha] at this; linarith
  nlinarith

/-- **The configuration of a multiplier.** -/
noncomputable def gridCfg (hα : hG.α < 1 / 4) (hPD : PairDiam F) (hm : ∀ᶠ n in Uf, m n ≠ 0) : Cfg where
  L := 1 / hG.α
  hL := by
    have ha := alpha_pos hG
    rw [lt_div_iff₀ ha]; linarith
  A := Φ hG m F.A
  B := Φ hG m F.B
  S := Φ hG m (fun n => F.A n + F.B n)
  As := Hs hG m F.A
  Bs := Hs hG m F.B
  monoA := Φ_mono hG m _
  monoB := Φ_mono hG m _
  monoS := Φ_mono hG m _
  lipA := Φ_lip hG m _ hm
  lipB := Φ_lip hG m _ hm
  lipS := Φ_lip hG m _ hm
  perA := Φ_per hG m _ 1 (by rw [one_mul]; exact hG.sizeA)
  perB := Φ_per hG m _ 1 (by rw [one_mul]; exact hG.sizeB)
  perS := Φ_per hG m _ 3 (by
    have hC := hG.sizeC
    have : Tendsto (fun n => 1 - ((F.C n).card : ℝ) / F.p n) Uf (𝓝 (1 - (1 - 3 * hG.α))) :=
      tendsto_const_nhds.sub hC
    rw [show 1 - (1 - 3 * hG.α) = 3 * hG.α by ring] at this
    refine this.congr fun n => ?_
    letI := F.fact n
    have hs := sat_card (F.extremal n)
    have hp := p_pos' (F := F) n
    have : ((F.A n + F.B n).card : ℝ) = F.p n - (F.C n).card := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast hs
    rw [this]; field_simp)
  closedAs := isClosed_Hs hG m _
  closedBs := isClosed_Hs hG m _
  perAs := Hs_per hG m _
  perBs := Hs_per hG m _
  suppA := supp_Hs hG m _
  suppB := supp_Hs hG m _
  domA := Φ_dom hG m F.B F.A (fun n => F.A n + F.B n) (fun n a ha b hb => Finset.add_mem_add ha hb) hm
  domB := Φ_dom hG m F.A F.B (fun n => F.A n + F.B n)
    (fun n b hb a ha => by rw [add_comm b a]; exact Finset.add_mem_add ha hb) hm
  hole := fun q hq u v huv _ => Φ_hole hG m F.A F.B hm q hq u v huv
  diam := fun k hk c₁ ℓ₁ c₂ ℓ₂ h1 h2 h12 hA hB =>
    Φ_diam hG m hPD hm k hk c₁ ℓ₁ c₂ ℓ₂ h1 h2 h12 hA hB

end BridgePlan.Above
