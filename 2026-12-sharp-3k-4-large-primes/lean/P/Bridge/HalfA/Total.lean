import P.Bridge.HalfA.Reflect
import P.Bridge.HalfA.Block

-- ===== TotalOfClasses =====

/-!
# The total profile from the class profiles (LIMITFORMS l.43)

`cls_count`: for `V ⊆ ℕ` and `g ≥ 1`, `cntR V y = Σ_{r < g} cntR (cls V g r) ((y − r)/g)`.
`dens_total`: `dens_V(x) = Σ_{r<g} dens_{cls_r}(x/g)`.
-/

open Finset Filter Topology

namespace BridgePlan.HalfA

open Blocks

theorem cls_count (V : Finset ℤ) (g : ℕ) (hg : 1 ≤ g) (hV : ∀ v ∈ V, 0 ≤ v) (y : ℝ) :
    cntR V y = ∑ r ∈ range g, cntR (cls V g r) ((y - r) / g) := by
  classical
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  unfold cntR
  rw [card_eq_sum_card_fiberwise (f := fun v : ℤ => (v % (g : ℤ)).toNat) (t := range g)]
  · apply sum_congr rfl
    intro r hr
    rw [mem_range] at hr
    -- fibre of `r` ↔ the class `r`, reindexed
    refine card_bij (fun v _ => (v - r) / g) ?_ ?_ ?_
    · intro v hv
      simp only [mem_filter] at hv ⊢
      obtain ⟨⟨hvV, hvy⟩, hvr⟩ := hv
      have h0 := hV v hvV
      have hm := Int.emod_nonneg v (ne_of_gt hg')
      have hmr : v % g = r := by rw [← hvr, Int.toNat_of_nonneg hm]
      have hdiv : (g : ℤ) ∣ v - r := by
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmr]
        simp [Int.emod_eq_of_lt (Int.natCast_nonneg r) (show (r : ℤ) < g by exact_mod_cast hr)]
      obtain ⟨k, hk⟩ := hdiv
      refine ⟨(mem_cls (by omega)).2 ?_, ?_⟩
      · rw [hk, Int.mul_ediv_cancel_left _ (by omega)]
        rwa [show (r : ℤ) + g * k = v by omega]
      · rw [hk, Int.mul_ediv_cancel_left _ (by omega)]
        rw [le_div_iff₀ hgr]
        have : (v : ℝ) = r + g * k := by exact_mod_cast (show v = r + g * k by omega)
        rw [this] at hvy; push_cast; linarith
    · intro v hv w hw h
      simp only [mem_filter] at hv hw
      obtain ⟨⟨hvV, -⟩, hvr⟩ := hv
      obtain ⟨⟨hwV, -⟩, hwr⟩ := hw
      have hm1 := Int.emod_nonneg v (ne_of_gt hg'); have hm2 := Int.emod_nonneg w (ne_of_gt hg')
      have e1 : v % g = r := by rw [← hvr, Int.toNat_of_nonneg hm1]
      have e2 : w % g = r := by rw [← hwr, Int.toNat_of_nonneg hm2]
      have d1 := Int.emod_add_mul_ediv v g; have d2 := Int.emod_add_mul_ediv w g
      have hv' : (v - r) / g = v / g := by
        rw [show v - r = g * (v / g) by omega, Int.mul_ediv_cancel_left _ (by omega)]
      have hw' : (w - r) / g = w / g := by
        rw [show w - r = g * (w / g) by omega, Int.mul_ediv_cancel_left _ (by omega)]
      rw [hv', hw'] at h
      calc v = v % g + g * (v / g) := d1.symm
        _ = w % g + g * (w / g) := by rw [e1, e2, h]
        _ = w := d2
    · intro k hk
      simp only [mem_filter] at hk
      obtain ⟨hkc, hky⟩ := hk
      rw [mem_cls (by omega)] at hkc
      refine ⟨r + g * k, ?_, ?_⟩
      · simp only [mem_filter]
        refine ⟨⟨hkc, ?_⟩, ?_⟩
        · rw [le_div_iff₀ hgr] at hky; push_cast; linarith
        · have : (r + g * k) % (g : ℤ) = r := by
            rw [Int.add_mul_emod_self_left]
            exact Int.emod_eq_of_lt (Int.natCast_nonneg r) (show (r : ℤ) < g by exact_mod_cast hr)
          rw [this]; simp
      · rw [show (r : ℤ) + g * k - r = g * k by ring, Int.mul_ediv_cancel_left _ (by omega)]
  · intro v hv
    show (v % (g : ℤ)).toNat ∈ ((range g : Finset ℕ) : Set ℕ)
    rw [Finset.mem_coe, mem_range]
    have hm := Int.emod_nonneg v (ne_of_gt hg'); have hm2 := Int.emod_lt_of_pos v hg'
    omega

end BridgePlan.HalfA

namespace BridgePlan.HalfA

open Finset Filter Topology Blocks

theorem dens_total {V : ℕ → Finset ℤ} {p : ℕ → ℕ} (hP : Profile V p) (g : ℕ) (hg : 1 ≤ g)
    (hPr : ∀ r ∈ range g, Profile (fun n => cls (V n) g r) p) {x : ℝ} (hx : 0 ≤ x) :
    dens V p x = ∑ r ∈ range g, dens (fun n => cls (V n) g r) p (x / g) := by
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hT := dens_tendsto hP hx
  have hS : Tendsto (fun n => ∑ r ∈ range g, (cntR (cls (V n) g r) ((x * p n - r) / g) : ℝ) / p n) Uf
      (𝓝 (∑ r ∈ range g, dens (fun n => cls (V n) g r) p (x / g))) := by
    apply tendsto_finsetSum
    intro r hr
    refine ratio_moving (hPr r hr) (by positivity) (fun n => (x * p n - r) / g) ?_
    have h0 : Tendsto (fun n => ((r : ℝ) / g) / p n) Uf (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [inv_small hP (show 0 < ε / (2 * ((r : ℝ) / g + 1)) by positivity)] with n hinv
      have hp : (0 : ℝ) < p n := by
        have : (0 : ℝ) < ε / (2 * ((r : ℝ) / g + 1)) * p n := by linarith
        by_contra h; push Not at h
        have : ε / (2 * ((r : ℝ) / g + 1)) * p n ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) h
        linarith
      have hr0 : (0 : ℝ) ≤ (r : ℝ) / g := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hp]
      have : (r : ℝ) / g + 1 > 0 := by linarith
      have h2 : 1 ≤ ε / (2 * ((r : ℝ) / g + 1)) * p n := hinv
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h2
      nlinarith
    have := (tendsto_const_nhds (x := x / g)).sub h0
    simp only [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hP.big 1] with n hn
    have hp : (0 : ℝ) < p n := by exact_mod_cast hn
    field_simp
  refine tendsto_nhds_unique hT (hS.congr' ?_)
  filter_upwards [hP.sub] with n hsub
  unfold ratio
  rw [cls_count (V n) g hg (fun v hv => (hsub v hv).1), Nat.cast_sum, sum_div]

end BridgePlan.HalfA

-- ===== ClassSlack =====

/-!
# Class pairs under reflection (LIMITFORMS l.43, "reflection of residues")

For `Y, Z ⊆ ℕ` with no `y + z = Q` and classes `r`, `r'` with `g ∣ Q − r − r'`, the reindexed classes avoid
the sum `Q_r = (Q − r − r')/g`; their slack is nonnegative, and the class slacks over a complete system of
pairs add up to at most the total slack plus boundary terms.
-/

namespace BridgePlan.HalfA

open Finset Blocks

theorem cls_avoid (Y Z : Finset ℤ) {g Q r r' : ℤ} (hg : g ≠ 0) (hd : ∀ y ∈ Y, ∀ z ∈ Z, y + z ≠ Q)
    (hdiv : g ∣ Q - r - r') : ∀ k ∈ cls Y g r, ∀ k' ∈ cls Z g r', k + k' ≠ (Q - r - r') / g := by
  intro k hk k' hk' h
  rw [mem_cls hg] at hk hk'
  obtain ⟨m, hm⟩ := hdiv
  rw [hm, Int.mul_ediv_cancel_left _ hg] at h
  apply hd _ hk _ hk'
  have : g * (k + k') = g * m := by rw [h]
  linarith

end BridgePlan.HalfA

-- ===== ClassShift =====

/-!
# A small shift translates full classes (LIMITFORMS l.51, "Each one translates every full limiting
interval of any residue into a full interval at the same location in the shifted residue")

Finite form: `Y, Z ⊆ ℕ`, `y + z ≠ Q` and `y + u + z ≠ Q` (`u` a point of the third side), `σ` the
reflection slack of `(Y, Z)` in `[0, Q]`. For an interval `[a, b]` with `0 ≤ a`, `b + u ≤ Q`, the holes of
`Y` in the class `r + u` on `[a + u, b + u]` are at most the holes in the class `r` on `[a, b]` plus `σ`.
-/

namespace BridgePlan.HalfA

open Finset

def holesCls (Y : Finset ℤ) (g r a b : ℤ) : Finset ℤ := (Icc a b).filter (fun v => g ∣ v - r ∧ v ∉ Y)

theorem shift_holes (Y Z : Finset ℤ) {g Q u r a b : ℤ} (hY : ∀ y ∈ Y, 0 ≤ y) (hZ : ∀ z ∈ Z, 0 ≤ z)
    (hd : ∀ y ∈ Y, ∀ z ∈ Z, y + z ≠ Q) (hdu : ∀ y ∈ Y, ∀ z ∈ Z, y + u + z ≠ Q) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hb : b + u ≤ Q) (hQ0 : 0 ≤ Q) :
    ((holesCls Y g (r + u) (a + u) (b + u)).card : ℤ) ≤
      (holesCls Y g r a b).card + (Q + 1 - (Y.filter (· ≤ Q)).card - (Z.filter (· ≤ Q)).card) := by
  classical
  set H := holesCls Y g (r + u) (a + u) (b + u)
  -- points of `H` reflecting into `Z` come from holes of the class `r` on `[a, b]`
  set H₁ := H.filter (fun v => Q - v ∈ Z)
  set H₂ := H.filter (fun v => Q - v ∉ Z)
  have hsplit := card_filter_add_card_filter_not (s := H) (fun v => Q - v ∈ Z)
  have h1 : H₁.card ≤ (holesCls Y g r a b).card := by
    refine card_le_card_of_injOn (fun v => v - u) (fun v hv => ?_) (fun v _ w _ h => by simp only at h; linarith)
    have hv' := mem_coe.1 hv
    simp only [H₁, H, holesCls, mem_filter, mem_Icc] at hv'
    obtain ⟨⟨⟨h1, h2⟩, hdiv, hvY⟩, hz⟩ := hv'
    refine mem_coe.2 ?_
    simp only [holesCls, mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, by rwa [show v - u - r = v - (r + u) by ring], fun hy => ?_⟩
    exact hdu _ hy _ hz (by ring)
  -- the others are unused positions of `[0, Q]`
  have h2 : (H₂.card : ℤ) ≤ Q + 1 - (Y.filter (· ≤ Q)).card - (Z.filter (· ≤ Q)).card := by
    set R := (Z.filter (· ≤ Q)).image (fun z => Q - z)
    have hR : R.card = (Z.filter (· ≤ Q)).card := card_image_of_injective _ (fun a b h => by simpa using h)
    have hsub : H₂ ∪ (Y.filter (· ≤ Q)) ∪ R ⊆ Icc 0 Q := by
      intro x hx
      simp only [H₂, H, holesCls, R, mem_union, mem_filter, mem_image, mem_Icc] at hx
      rcases hx with (⟨⟨⟨h1, h2⟩, -, -⟩, -⟩ | ⟨hx, hxq⟩) | ⟨z, ⟨hz, hzq⟩, rfl⟩
      · exact mem_Icc.2 ⟨by omega, by omega⟩
      · exact mem_Icc.2 ⟨hY x hx, hxq⟩
      · exact mem_Icc.2 ⟨by omega, by have := hZ z hz; omega⟩
    have d1 : Disjoint H₂ (Y.filter (· ≤ Q)) := by
      rw [disjoint_left]; intro x hx hx'
      simp only [H₂, H, holesCls, mem_filter] at hx hx'
      exact hx.1.2.2 hx'.1
    have d2 : Disjoint (H₂ ∪ Y.filter (· ≤ Q)) R := by
      rw [disjoint_left]; intro x hx hxR
      simp only [R, mem_image, mem_filter] at hxR
      obtain ⟨z, ⟨hz, -⟩, rfl⟩ := hxR
      rcases mem_union.1 hx with hx | hx
      · simp only [H₂, mem_filter] at hx
        exact hx.2 (by rwa [show Q - (Q - z) = z by ring])
      · exact hd _ (mem_filter.1 hx).1 z hz (by ring)
    have hc := card_le_card hsub
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hR, Int.card_Icc] at hc
    have hQ : 0 ≤ Q + 1 := by omega
    have : (((Q + 1 - 0).toNat : ℕ) : ℤ) = Q + 1 := by rw [sub_zero]; exact Int.toNat_of_nonneg hQ
    have : ((H₂.card + (Y.filter (· ≤ Q)).card + (Z.filter (· ≤ Q)).card : ℕ) : ℤ) ≤ Q + 1 := by
      rw [← this]; exact_mod_cast hc
    push_cast at this
    omega
  have : (H.card : ℤ) = H₁.card + H₂.card := by exact_mod_cast hsplit.symm
  have h1' : (H₁.card : ℤ) ≤ (holesCls Y g r a b).card := by exact_mod_cast h1
  omega

end BridgePlan.HalfA

namespace BridgePlan.HalfA

open Finset Filter Topology

/-- A class is full on `[s, t]` (scale `p`): `o(p)` holes of the class. -/
def ClassFull (Y : ℕ → Finset ℤ) (p : ℕ → ℕ) (g r : ℤ) (s t : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ((holesCls (Y n) g r ⌈s * p n⌉ ⌊t * p n⌋).card : ℝ) ≤ ε * p n

/-- **A small shift translates full classes** (limit form). -/
theorem class_shift_full {Y Z : ℕ → Finset ℤ} {p : ℕ → ℕ} (hPY : Profile Y p) (hPZ : Profile Z p)
    (Qn un : ℕ → ℤ) {κ : ℝ} (hQ : Tendsto (fun n => (Qn n : ℝ) / p n) Uf (𝓝 κ))
    (hd : ∀ᶠ n in Uf, ∀ y ∈ Y n, ∀ z ∈ Z n, y + z ≠ Qn n)
    (hdu : ∀ᶠ n in Uf, ∀ y ∈ Y n, ∀ z ∈ Z n, y + un n + z ≠ Qn n)
    (hu0 : ∀ᶠ n in Uf, 0 ≤ un n) (hu : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (un n : ℝ) ≤ ε * p n)
    (hσ : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf,
      ((Qn n + 1 - ((Y n).filter (· ≤ Qn n)).card - ((Z n).filter (· ≤ Qn n)).card : ℤ) : ℝ) ≤ ε * p n)
    {g r r' : ℤ} (hrr : ∀ᶠ n in Uf, g ∣ r + un n - r') {s t δ : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hδ : 0 < δ)
    (hδt : t + δ < κ) (hfull : ClassFull Y p g r s t) : ClassFull Y p g r' (s + δ) (t - δ) := by
  intro ε hε
  filter_upwards [hd, hdu, hu0, hu (δ / 2) (by positivity), hσ (ε / 2) (by positivity),
    hfull (ε / 2) (by positivity), hrr, hPY.sub, hPZ.sub,
    (Metric.tendsto_nhds.1 hQ) (κ - t - δ) (by linarith), inv_small hPY (show 0 < δ / 2 by positivity)]
    with n hdn hdun hu0n hun hσn hfn hrn hsY hsZ hQn hinv
  have hp : (0 : ℝ) < p n := by
    have : (0 : ℝ) < δ / 2 * p n := by linarith
    by_contra h; push Not at h; nlinarith
  rw [Real.dist_eq, abs_lt] at hQn
  have hQ1 : (t + δ) * p n < Qn n := by
    have := hQn.1
    have h' : (t + δ) < (Qn n : ℝ) / p n := by linarith
    rwa [lt_div_iff₀ hp] at h'
  have hs0 : 0 ≤ ⌈s * p n⌉ := Int.ceil_nonneg (mul_nonneg hs hp.le)
  have c1 := Int.ceil_lt_add_one (s * p n); have c2 := Int.le_ceil ((s + δ) * p n)
  have f1 := Int.floor_le (t * p n); have f2 := Int.lt_floor_add_one (t * p n)
  have f3 := Int.floor_le ((t - δ) * p n)
  have hun' : ((un n : ℤ) : ℝ) ≤ δ / 2 * p n := hun
  have hsub : holesCls (Y n) g r' ⌈(s + δ) * p n⌉ ⌊(t - δ) * p n⌋ ⊆
      holesCls (Y n) g (r + un n) (⌈s * p n⌉ + un n) (⌊t * p n⌋ + un n) := by
    intro v hv
    simp only [holesCls, mem_filter, mem_Icc] at hv ⊢
    obtain ⟨⟨h1, h2⟩, hdiv, hvY⟩ := hv
    have e1 : ((⌈(s + δ) * p n⌉ : ℤ) : ℝ) ≤ v := by exact_mod_cast h1
    have e2 : (v : ℝ) ≤ ⌊(t - δ) * p n⌋ := by exact_mod_cast h2
    refine ⟨⟨?_, ?_⟩, ?_, hvY⟩
    · have : ((⌈s * p n⌉ + un n : ℤ) : ℝ) ≤ v := by push_cast; nlinarith
      exact_mod_cast this
    · have : (v : ℝ) ≤ ((⌊t * p n⌋ + un n : ℤ) : ℝ) := by
        push_cast
        have : (0 : ℝ) ≤ un n := by exact_mod_cast hu0n
        nlinarith
      exact_mod_cast this
    · have := dvd_sub hdiv hrn
      rwa [show v - r' - (r + un n - r') = v - (r + un n) by ring] at this
  have hsh := shift_holes (Y n) (Z n) (g := g) (Q := Qn n) (u := un n) (r := r) (a := ⌈s * p n⌉)
    (b := ⌊t * p n⌋) (fun y hy => (hsY y hy).1) (fun z hz => (hsZ z hz).1) hdn hdun hs0 hu0n
    (by have : ((⌊t * p n⌋ + un n : ℤ) : ℝ) ≤ Qn n := by push_cast; nlinarith
        exact_mod_cast this)
    (by have : (0 : ℝ) ≤ Qn n := by
          have : 0 ≤ (t + δ) * p n := mul_nonneg (by linarith) hp.le
          linarith
        exact_mod_cast this)
  have hc := card_le_card hsub
  have hc' : ((holesCls (Y n) g r' ⌈(s + δ) * p n⌉ ⌊(t - δ) * p n⌋).card : ℝ) ≤
      (holesCls (Y n) g (r + un n) (⌈s * p n⌉ + un n) (⌊t * p n⌋ + un n)).card := by exact_mod_cast hc
  have hsh' : ((holesCls (Y n) g (r + un n) (⌈s * p n⌉ + un n) (⌊t * p n⌋ + un n)).card : ℝ) ≤
      (holesCls (Y n) g r ⌈s * p n⌉ ⌊t * p n⌋).card +
        ((Qn n + 1 - ((Y n).filter (· ≤ Qn n)).card - ((Z n).filter (· ≤ Qn n)).card : ℤ) : ℝ) := by
    exact_mod_cast hsh
  linarith

end BridgePlan.HalfA
