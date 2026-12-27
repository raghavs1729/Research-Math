import P.Bridge.HalfA.SparseFinish
import P.Bridge.HalfA.Addition

-- ===== DenseCut =====

/-!
# The dense case: a divisible cut of linear length and DENSEFOUR (LIMITFORMS l.59)

If residues of realized `o(p)` deficits are multiples of `h`, then for some `δ > 0` all deficits `≤ δ p`
are eventually multiples of `h` (otherwise a diagonal sequence of non-divisible `o(p)` deficits with a
fixed side and residue exists). `N = ⌊δ' p⌋` is then a DENSEFOUR cut, so `h ≤ 3` (`densefour'`).
-/

namespace BridgePlan.HalfA

open Finset Filter Topology Blocks LowDensity

/-- **A divisible cut of linear length.** -/
theorem dense_divcut (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) {g h : ℤ} (hg1 : 1 ≤ g) (hhg : h ∣ g)
    (hreal : ∀ (i : Fin 3) (u : ℕ → ℤ), (∀ᶠ n in Uf, u n ∈ (c n).V i ∧ 0 ≤ u n) →
      (∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (u n : ℝ) ≤ ε * F.p n) → ∀ ρ : ℤ, (∀ᶠ n in Uf, g ∣ u n - ρ) → h ∣ ρ) :
    ∃ δ > (0 : ℝ), ∀ᶠ n in Uf, ∀ i, ∀ v ∈ (c n).defic i 0 ⌊δ * F.p n⌋, h ∣ v := by
  classical
  by_contra hcon
  push Not at hcon
  set Pr : ℝ → ℕ → Prop := fun δ n => ∃ i : Fin 3, ∃ v ∈ (c n).defic i 0 ⌊δ * F.p n⌋, ¬ h ∣ v
  have hmono : ∀ δ δ' n, δ ≤ δ' → Pr δ n → Pr δ' n := by
    rintro δ δ' n hδ ⟨i, v, hv, hnd⟩
    refine ⟨i, v, ?_, hnd⟩
    obtain ⟨hvV, h0, h1⟩ := LiftCfg.defic_sub_V hv
    simp only [LiftCfg.defic, mem_filter] at hv ⊢
    exact ⟨hv.1, h0, h1.trans (Int.floor_mono (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)))⟩
  have hPr : ∀ δ > (0 : ℝ), ∀ᶠ n in Uf, Pr δ n := by
    intro δ hδ
    filter_upwards [hcon δ hδ] with n hn
    exact hn
  obtain ⟨b, hb0, hb, hbP⟩ := uf_diagonal Pr hmono hPr
  obtain ⟨i, hi⟩ := uf_choose' (α := Fin 3) (Q := fun i n => ∃ v ∈ (c n).defic i 0 ⌊b n * F.p n⌋, ¬ h ∣ v) hbP
  have hex : ∀ n, ∃ v : ℤ, (∃ v ∈ (c n).defic i 0 ⌊b n * F.p n⌋, ¬ h ∣ v) →
      v ∈ (c n).defic i 0 ⌊b n * F.p n⌋ ∧ ¬ h ∣ v := fun n => by
    by_cases hh : ∃ v ∈ (c n).defic i 0 ⌊b n * F.p n⌋, ¬ h ∣ v
    · obtain ⟨v, hv, hnd⟩ := hh; exact ⟨v, fun _ => ⟨hv, hnd⟩⟩
    · exact ⟨0, fun h' => absurd h' hh⟩
  choose v hv using hex
  obtain ⟨ρ, -, -, hρ⟩ := uf_mod v hg1
  have hvr : ∀ᶠ n in Uf, v n ∈ (c n).V i ∧ 0 ≤ v n := hi.mono fun n hn => by
    have := LiftCfg.defic_sub_V (hv n hn).1; exact ⟨this.1, this.2.1⟩
  have hvs : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (v n : ℝ) ≤ ε * F.p n := fun ε hε => by
    filter_upwards [hi, hb ε hε] with n hn hbn
    have h1 := (LiftCfg.defic_sub_V (hv n hn).1).2.2
    have h2 : (v n : ℝ) ≤ b n * F.p n := le_trans (by exact_mod_cast h1) (Int.floor_le _)
    exact h2.trans (mul_le_mul_of_nonneg_right hbn (Nat.cast_nonneg _))
  have hhρ := hreal i v hvr hvs ρ hρ
  obtain ⟨n, hn1, hn2⟩ := (hi.and hρ).exists
  apply (hv n hn1).2
  obtain ⟨k, hk⟩ := hn2
  have : v n = ρ + g * k := by linarith
  rw [this]
  exact dvd_add hhρ (dvd_mul_of_dvd_left hhg k)

/-- **DENSEFOUR in the limit**: a divisible cut of linear length forces `h ≤ 3`. -/
theorem dense_h_le_three (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) (F : FailSeq)
    (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c) {h : ℤ} {δ : ℝ} (hδ : 0 < δ)
    (hcut : ∀ᶠ n in Uf, ∀ i, ∀ v ∈ (c n).defic i 0 ⌊δ * F.p n⌋, h ∣ v) : h ≤ 3 := by
  by_contra hh
  push Not at hh
  set δ' := min δ (1 / 10)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' ≤ δ := min_le_left _ _
  have hδ'2 : δ' ≤ 1 / 10 := min_le_right _ _
  have hQ := q'_tendsto F c hS
  have hev := hS.lift.and (hcut.and ((D_small F c hS 0 (δ' / 4) (by positivity)).and
    ((D_small F c hS 1 (δ' / 4) (by positivity)).and ((D_small F c hS 2 (δ' / 4) (by positivity)).and
    ((hS.qsmall (δ' / 4) (by positivity)).and ((hS.diam (1 / 100) (by norm_num)).and
    ((hS.size (1 / 100) (by norm_num)).and (((tendsto_order.1 hQ).1 (1 / 4) (by norm_num)).and
    ((inv_small (V_profile F c 0) (show 0 < δ' / 4 by positivity)).and ((V_profile F c 0).big 1000))))))))))
  obtain ⟨n, hl, hc, hD0, hD1, hD2, hq, hL, hsz, hQn, hinv, hbig⟩ := hev.exists
  have := F.fact n
  have hp : (0 : ℝ) < F.p n := by
    by_contra h'; push Not at h'
    have : δ' / 4 * F.p n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h'
    linarith
  set N := ⌊δ' * F.p n⌋
  have hN1 : (N : ℝ) ≤ δ' * F.p n := Int.floor_le _
  have hN2 : δ' * F.p n < N + 1 := Int.lt_floor_add_one _
  have hr : 10 ≤ trioR (F.A n) (F.B n) (F.C n) := by
    rw [← (c n).r_of_lift hl]
    unfold LiftCfg.r
    have a0 := abs_le.1 (hsz 0); have a1 := abs_le.1 (hsz 1); have a2 := abs_le.1 (hsz 2)
    have : (10 : ℝ) ≤ (F.p n : ℝ) - (c n).sz 0 - (c n).sz 1 - (c n).sz 2 := by
      have : (1000 : ℝ) ≤ F.p n := by exact_mod_cast hbig
      linarith
    exact_mod_cast this
  have hcutN : (c n).Cut N := by
    refine ⟨(c n).D_nonneg_of_lift hdp (F.extremal n) hl, fun i => ?_, ?_, fun i => ?_⟩
    · have haa : ((c n).aa : ℝ) ≤ |((c n).q : ℝ)| := by
        unfold LiftCfg.aa
        have : max 0 (-1 - (c n).q) ≤ |(c n).q| := max_le (abs_nonneg _) (by
          have := neg_abs_le (c n).q; omega)
        exact_mod_cast this
      have hDi : ((c n).D i : ℝ) ≤ δ' / 4 * F.p n := by
        fin_cases i
        · exact (abs_le.1 hD0).2
        · exact (abs_le.1 hD1).2
        · exact (abs_le.1 hD2).2
      have : ((c n).D i : ℝ) + (c n).aa ≤ N := by
        have : (1 : ℝ) ≤ δ' / 4 * F.p n := hinv
        linarith
      exact_mod_cast this
    · have h1 : (1 / 4 : ℝ) * F.p n < (c n).q' := by
        have := hQn; rw [lt_div_iff₀ hp] at this; linarith
      have : (2 * N : ℝ) < (c n).q' := by nlinarith
      exact_mod_cast this
    · have a := abs_le.1 (hL i)
      have : (N : ℝ) ≤ (c n).L i := by nlinarith
      exact_mod_cast this
  have hdiv : (c n).DivCut N h := fun i v hv => by
    refine hc i v ?_
    simp only [LiftCfg.defic, mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.1, hv.2.2.trans (Int.floor_mono (mul_le_mul_of_nonneg_right hδ'1 (Nat.cast_nonneg _)))⟩
  exact densefour' hL3 (F.extremal n) (c n) hl hr N h hcutN hh hdiv

-- ===== IndexNotDvdQ =====

/-- **`h ∤ Q`** (LIMITFORMS l.61; TIPS "`h ∤ Q` by reflection"): if every class `r` with `h ∣ r` is the
identity on `[0, 1/(2g)]`, the residue `ρQ` of `q'` modulo `g` is not a multiple of `h`. -/
theorem h_not_dvd_Q (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    {g h : ℤ} (hg1 : 1 ≤ g) (hhg : h ∣ g)
    (hfib : ∀ r : ℤ, h ∣ r → ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 / g →
      dens (fun n => cls ((c n).V 0) g (r % g)) F.p t = t)
    {ρQ : ℤ} (hQ : ∀ᶠ n in Uf, g ∣ (c n).q' - ρQ) : ¬ h ∣ ρQ := by
  intro hρ
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  set r' := ρQ % g
  have hr0 : 0 ≤ r' := Int.emod_nonneg _ hg0.ne'
  have hrg : r' < g := Int.emod_lt_of_pos _ hg0
  have hhr' : h ∣ r' := by
    have e := Int.emod_add_mul_ediv ρQ g
    have : r' = ρQ - g * (ρQ / g) := by simp only [r']; linarith
    rw [this]; exact dvd_sub hρ (dvd_mul_of_dvd_left hhg _)
  have hdiv : ∀ᶠ n in Uf, g ∣ (c n).q' - 0 - r' := by
    filter_upwards [hQ] with n hn
    obtain ⟨m, hm⟩ := hn
    have e := Int.emod_add_mul_ediv ρQ g
    exact ⟨m + ρQ / g, by simp only [r'] at *; linarith⟩
  have hR := class_reflect (V_profile F c 1) (V_profile F c 2) hg0 le_rfl hg0 hr0 hrg (fun n => (c n).q')
    (by norm_num : (0 : ℝ) < 1 / 2) (q'_tendsto F c hS) (pair_avoid F c (by decide))
    (pair_slack hdp F c hS (by decide)) hdiv (x := 1 / 2 / g) (by positivity) le_rfl
  have h1 := side_to_zero hdp F c hS hg1 1 0 (x := 1 / 2 / g) (by positivity) le_rfl
  have h2 := side_to_zero hdp F c hS hg1 2 r' (x := 1 / 2 / g) (by positivity) le_rfl
  have h3 := side_to_zero hdp F c hS hg1 2 r' (x := 1 / 2 / g - 1 / 2 / g) (by simp) (by simp; positivity)
  have hrr : r' % g = r' := Int.emod_eq_of_lt hr0 hrg
  rw [Int.zero_emod] at h1
  rw [hrr] at h2 h3
  have f1 := hfib 0 (dvd_zero h) (1 / 2 / g) (by positivity) le_rfl
  have f2 := hfib r' hhr' (1 / 2 / g) (by positivity) le_rfl
  have f3 := hfib r' hhr' (1 / 2 / g - 1 / 2 / g) (by simp) (by simp; positivity)
  rw [Int.zero_emod] at f1
  rw [hrr] at f2 f3
  have hκ : (0 : ℝ) < 1 / 2 / g := by positivity
  rw [h1, h2, h3, f1, f2, f3] at hR
  linarith

-- ===== TopPoints =====

/-- **Points of residue `Q mod h` sit at `Q + o(p)`** (LIMITFORMS l.61: "Every point of the residue `Q`
modulo `h` is at `Q + o(p)` by the same argument with `Q − v`"): with full fibers of `hℤ`, every point
`v ∈ V_X` in a class `t ≡ Q (mod h)` satisfies `v ≥ q' − δ p` eventually, for every `δ > 0`. -/
theorem top_points (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    {g h : ℤ} (hg1 : 1 ≤ g) (hhg : h ∣ g)
    (hfib : ∀ r : ℤ, h ∣ r → ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 / g →
      dens (fun n => cls ((c n).V 0) g (r % g)) F.p t = t)
    {ρQ : ℤ} (hQ : ∀ᶠ n in Uf, g ∣ (c n).q' - ρQ) (X : Fin 3) {t : ℤ} (ht0 : 0 ≤ t) (htg : t < g)
    (hht : h ∣ t - ρQ) :
    ∀ δ > (0 : ℝ), ∀ᶠ n in Uf, ∀ v ∈ (c n).V X, g ∣ v - t → ((c n).q' : ℝ) - δ * F.p n ≤ v := by
  intro δ hδ
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  set κ : ℝ := 1 / 2 / g
  have hκ : 0 < κ := by positivity
  set s' := (ρQ - t) % g
  have hs0 : 0 ≤ s' := Int.emod_nonneg _ hg0.ne'
  have hsg : s' < g := Int.emod_lt_of_pos _ hg0
  have hhs : h ∣ s' := by
    have e := Int.emod_add_mul_ediv (ρQ - t) g
    have : s' = (ρQ - t) - g * ((ρQ - t) / g) := by simp only [s']; linarith
    rw [this]
    have : h ∣ ρQ - t := by have := dvd_neg.2 hht; rwa [neg_sub] at this
    exact dvd_sub this (dvd_mul_of_dvd_left hhg _)
  have hXY : X ≠ X + 1 := by fin_cases X <;> decide
  have hXZ : X ≠ X + 2 := by fin_cases X <;> decide
  have hYZ : X + 1 ≠ X + 2 := by fin_cases X <;> decide
  -- full classes on the two other sides
  have hfull : ∀ (T : Fin 3) (r : ℤ), 0 ≤ r → r < g → h ∣ r →
      FullOn (fun n => cls ((c n).V T) g r) F.p 0 κ := by
    intro T r hr0 hrg hhr
    have hP := cls_profile (V_profile F c T) hg0 hr0 hrg
    refine full_of_dens hP le_rfl hκ.le ?_
    have hrr : r % g = r := Int.emod_eq_of_lt hr0 hrg
    have e1 := side_to_zero hdp F c hS hg1 T r hκ.le le_rfl
    have e0 := side_to_zero hdp F c hS hg1 T r le_rfl hκ.le
    rw [hrr] at e1 e0
    rw [e1, e0]
    have f1 := hfib r hhr κ hκ.le le_rfl
    have f0 := hfib r hhr 0 le_rfl hκ.le
    rw [hrr] at f1 f0
    rw [f1, f0]
  have hFY := hfull (X + 1) 0 le_rfl hg0 (dvd_zero h)
  have hFZ := hfull (X + 2) s' hs0 hsg hhs
  set Qc : ℕ → ℤ := fun n => ((c n).q' - 0 - s' - t) / g
  have hdiv : ∀ᶠ n in Uf, g ∣ (c n).q' - 0 - s' - t := by
    filter_upwards [hQ] with n hn
    obtain ⟨m, hm⟩ := hn
    have e := Int.emod_add_mul_ediv (ρQ - t) g
    exact ⟨m + (ρQ - t) / g, by simp only [s'] at *; linarith⟩
  have hav : ∀ᶠ n in Uf, ∀ x ∈ cls ((c n).V (X + 1)) g 0, ∀ y ∈ cls ((c n).V (X + 2)) g s',
      ∀ z ∈ cls ((c n).V X) g t, x + y + z ≠ Qc n := by
    filter_upwards [hdiv] with n hd x hx y hy z hz hxyz
    rw [mem_cls hg0.ne'] at hx hy hz
    have hh := (c n).hi_avoid hXY hXZ hYZ (q'_eq_perm (c n) hXY hXZ hYZ) hz hx hy
    obtain ⟨m, hm⟩ := hd
    apply hh
    have : Qc n = m := by simp only [Qc]; rw [hm, Int.mul_ediv_cancel_left _ hg0.ne']
    rw [this] at hxyz
    linear_combination g * hxyz - hm
  set δ₁ := min (δ / (2 * g)) (κ / 2)
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hδ₁1 : δ₁ ≤ δ / (2 * g) := min_le_left _ _
  have hδ₁2 : δ₁ ≤ κ / 2 := min_le_right _ _
  have hemp := add_empty (cls_profile (V_profile F c (X + 1)) hg0 le_rfl hg0) Qc hav hδ₁
    (by linarith) (by linarith) hFY hFZ
  have hQc : Tendsto (fun n => (Qc n : ℝ) / F.p n) Uf (𝓝 κ) := by
    have h := ((q'_tendsto F c hS).div_const (g : ℝ)).sub (tendsto_inv_p (V_profile F c 0) ((0 + s' + t) / g))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hdiv] with n hn
    obtain ⟨m, hm⟩ := hn
    have hq : (Qc n : ℝ) = (((c n).q' : ℝ) - 0 - s' - t) / g := by
      simp only [Qc]; rw [hm, Int.mul_ediv_cancel_left _ hg0.ne']
      have : (((c n).q' : ℝ) - 0 - s' - t) = g * m := by exact_mod_cast hm
      rw [this]; field_simp
    rw [hq]; ring
  filter_upwards [hemp, hdiv, (tendsto_order.1 hQc).2 (κ + δ₁ / 2) (by linarith), (V_profile F c 0).big 1,
    inv_small (V_profile F c 0) (show 0 < δ / (2 * g) by positivity)] with n hn hd hQn hp1 hinv v hv hvt
  have hp : (0 : ℝ) < F.p n := by exact_mod_cast hp1
  obtain ⟨k, hk⟩ := hvt
  have hkc : k ∈ cls ((c n).V X) g t := by rw [mem_cls hg0.ne']; convert hv using 1; linarith
  have hk0 : 0 ≤ k := cls_nonneg hg0 ht0 htg (fun y hy => (LiftCfg.V_range hy).1) k hkc
  have hnot := hn k hkc
  rw [div_lt_iff₀ hp] at hQn
  have hlow : (Qc n : ℝ) - (κ + κ - δ₁) * F.p n ≤ k := by
    have : (0 : ℝ) ≤ k := by exact_mod_cast hk0
    nlinarith
  have hk1 : (Qc n : ℝ) - (0 + 0 + δ₁) * F.p n < k := by
    by_contra hc; push Not at hc; exact hnot ⟨hlow, hc⟩
  obtain ⟨m, hm⟩ := hd
  have hQm : (Qc n : ℝ) = m := by
    have : Qc n = m := by simp only [Qc]; rw [hm, Int.mul_ediv_cancel_left _ hg0.ne']
    exact_mod_cast this
  have hm' : ((c n).q' : ℝ) - s' - t = g * m := by
    have : (c n).q' - 0 - s' - t = g * m := hm
    have : (((c n).q' - s' - t : ℤ) : ℝ) = ((g * m : ℤ) : ℝ) := by rw [← this]; ring_nf
    push_cast at this; exact this
  have hvk : (v : ℝ) = t + g * k := by
    have : v = t + g * k := by linarith
    exact_mod_cast this
  have hsg' : (s' : ℝ) < g := by exact_mod_cast hsg
  have hgδ : (g : ℝ) * δ₁ * F.p n ≤ δ / 2 * F.p n := by
    have : (g : ℝ) * δ₁ ≤ δ / 2 := by
      calc (g : ℝ) * δ₁ ≤ g * (δ / (2 * g)) := mul_le_mul_of_nonneg_left hδ₁1 hgr.le
        _ = δ / 2 := by field_simp
    exact mul_le_mul_of_nonneg_right this hp.le
  have hg2 : (g : ℝ) ≤ δ / 2 * F.p n := by
    have := mul_le_mul_of_nonneg_left hinv hgr.le
    have e : (g : ℝ) * (δ / (2 * g) * F.p n) = δ / 2 * F.p n := by field_simp
    linarith
  rw [hQm] at hk1
  have : (g : ℝ) * (m - δ₁ * F.p n) < g * k := by
    apply mul_lt_mul_of_pos_left _ hgr; linarith
  nlinarith

-- ===== LinearCut =====

/-- **A cut of linear length** (DENSEFOUR l.13–14): for `0 < δ' ≤ 1/10`, eventually `⌊δ' p⌋` is a
DENSEFOUR cut of the lifted extremal failure, with `r ≥ 10` and `δ' p / 2 ≤ ⌊δ' p⌋`. -/
theorem linear_cut (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    {δ' : ℝ} (hδ' : 0 < δ') (hδ'2 : δ' ≤ 1 / 10) :
    ∀ᶠ n in Uf, (letI := F.fact n; (c n).IsLiftOf (fun i => F.X i n)) ∧
      10 ≤ trioR (F.A n) (F.B n) (F.C n) ∧ (c n).Cut ⌊δ' * F.p n⌋ ∧
      δ' / 2 * F.p n ≤ (⌊δ' * F.p n⌋ : ℝ) ∧ (1000 : ℝ) ≤ F.p n := by
  have hQ := q'_tendsto F c hS
  filter_upwards [hS.lift, D_small F c hS 0 (δ' / 4) (by positivity), D_small F c hS 1 (δ' / 4) (by positivity),
    D_small F c hS 2 (δ' / 4) (by positivity), hS.qsmall (δ' / 4) (by positivity),
    hS.diam (1 / 100) (by norm_num), hS.size (1 / 100) (by norm_num), (tendsto_order.1 hQ).1 (1 / 4) (by norm_num),
    inv_small (V_profile F c 0) (show 0 < δ' / 4 by positivity), (V_profile F c 0).big 1000]
    with n hl hD0 hD1 hD2 hq hL hsz hQn hinv hbig
  have := F.fact n
  have hp : (0 : ℝ) < F.p n := by
    by_contra h'; push Not at h'
    have : δ' / 4 * F.p n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h'
    linarith
  have hbig' : (1000 : ℝ) ≤ F.p n := by exact_mod_cast hbig
  set N := ⌊δ' * F.p n⌋
  have hN1 : (N : ℝ) ≤ δ' * F.p n := Int.floor_le _
  have hN2 : δ' * F.p n < N + 1 := Int.lt_floor_add_one _
  refine ⟨hl, ?_, ⟨(c n).D_nonneg_of_lift hdp (F.extremal n) hl, fun i => ?_, ?_, fun i => ?_⟩, ?_, hbig'⟩
  · rw [← (c n).r_of_lift hl]
    unfold LiftCfg.r
    have a0 := abs_le.1 (hsz 0); have a1 := abs_le.1 (hsz 1); have a2 := abs_le.1 (hsz 2)
    have : (10 : ℝ) ≤ (F.p n : ℝ) - (c n).sz 0 - (c n).sz 1 - (c n).sz 2 := by linarith
    exact_mod_cast this
  · have haa : ((c n).aa : ℝ) ≤ |((c n).q : ℝ)| := by
      unfold LiftCfg.aa
      have : max 0 (-1 - (c n).q) ≤ |(c n).q| := max_le (abs_nonneg _) (by
        have := neg_abs_le (c n).q; omega)
      exact_mod_cast this
    have hDi : ((c n).D i : ℝ) ≤ δ' / 4 * F.p n := by
      fin_cases i
      · exact (abs_le.1 hD0).2
      · exact (abs_le.1 hD1).2
      · exact (abs_le.1 hD2).2
    have : ((c n).D i : ℝ) + (c n).aa ≤ N := by
      have : (1 : ℝ) ≤ δ' / 4 * F.p n := hinv
      have := (abs_le.1 hq).2
      linarith
    exact_mod_cast this
  · have h1 : (1 / 4 : ℝ) * F.p n < (c n).q' := by
      have := hQn; rw [lt_div_iff₀ hp] at this; linarith
    have : (2 * N : ℝ) < (c n).q' := by nlinarith
    exact_mod_cast this
  · have a := abs_le.1 (hL i)
    have : (N : ℝ) ≤ (c n).L i := by nlinarith
    exact_mod_cast this
  · have : (1 : ℝ) ≤ δ' / 4 * F.p n := hinv
    linarith

end BridgePlan.HalfA
