import P.Bridge.HalfA.ClassRefl
import P.Bridge.HalfA.SparseCut
import P.Bridge.HalfA.Residues
import P.Bridge.HalfA.Quarter
import P.Bridge.HalfA.Equal

-- ===== HiSetting =====

/-!
# The sparse case of LIMITFORMS (l.47–53)

Setting facts in high coordinates along `Uf` (`Q = q'`, `Q / p → 1/2`, the pairwise slacks `o(p)`,
avoidance with a shift from the third side), class profiles equal across sides (reflection against the
third side), and the assembly: all classes empty near zero ⇒ `QuarterLimit`.
-/

namespace BridgePlan.HalfA

open Finset Filter Topology Blocks

theorem third_ne (Y Z : Fin 3) (h : Y ≠ Z) : -(Y + Z) ≠ Y ∧ -(Y + Z) ≠ Z := by
  fin_cases Y <;> fin_cases Z <;> simp_all <;> decide

theorem q'_eq_perm {p : ℕ} (c : LiftCfg p) {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    c.q' = c.L X + c.L Y + c.L Z - p - c.q := by
  unfold LiftCfg.q' LiftCfg.P
  fin_cases X <;> fin_cases Y <;> fin_cases Z <;> simp_all <;> ring

theorem q'_tendsto (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c) :
    Tendsto (fun n => ((c n).q' : ℝ) / F.p n) Uf (𝓝 (1 / 2)) := by
  have hq : Tendsto (fun n => ((c n).q : ℝ) / F.p n) Uf (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hS.qsmall (ε / 2) (by positivity), (V_profile F c 0).big 1] with n hn hp1
    have hp : (0 : ℝ) < F.p n := by exact_mod_cast hp1
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    nlinarith
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ)) Uf (𝓝 1) := tendsto_const_nhds
  have h := (((L_tendsto F c hS 0).add (L_tendsto F c hS 1)).add (L_tendsto F c hS 2)).sub h1 |>.sub hq
  have e : (1 / 2 + 1 / 2 + 1 / 2 - 1 - 0 : ℝ) = 1 / 2 := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [(V_profile F c 0).big 1] with n hp1
  have hp : (0 : ℝ) < F.p n := by exact_mod_cast hp1
  unfold LiftCfg.q' LiftCfg.P
  push_cast
  field_simp

theorem D_small (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c) (i : Fin 3) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, |((c n).D i : ℝ)| ≤ ε * F.p n := by
  intro ε hε
  filter_upwards [hS.diam (ε / 3) (by positivity)] with n hL
  have h := (c n).D_eq i
  have h' : ((c n).D i : ℝ) = (c n).L (i + 1) + (c n).L (i + 2) - F.p n := by exact_mod_cast h
  have a := abs_le.1 (hL (i + 1)); have b := abs_le.1 (hL (i + 2))
  rw [h', abs_le]; constructor <;> linarith

theorem abs_E_le {p : ℕ} (c : LiftCfg p) (i : Fin 3) :
    |c.E i| ≤ max |c.E 0| (max |c.E 1| |c.E 2|) := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem sigHi_small (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    (Y Z : Fin 3) (hYZ : Y ≠ Z) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ((c n).sigHi Y Z : ℝ) ≤ ε * F.p n := by
  intro ε hε
  set X := -(Y + Z)
  obtain ⟨hXY, hXZ⟩ := third_ne Y Z hYZ
  have hYZX : (Y = X + 1 ∧ Z = X + 2) ∨ (Y = X + 2 ∧ Z = X + 1) := by
    simp only [X]; fin_cases Y <;> fin_cases Z <;> simp_all <;> decide
  filter_upwards [hS.lift, D_small F c hS (X + 1) (ε / 6) (by positivity), D_small F c hS (X + 2) (ε / 6) (by positivity),
    hS.qsmall (ε / 6) (by positivity), W_small F c hS (ε / 6) (by positivity),
    (V_profile F c 0).big 1, inv_small (V_profile F c 0) (show 0 < ε / 6 by positivity)]
    with n hl hD1 hD2 hq hW hp1 hinv
  have := F.fact n
  have hD := (c n).D_nonneg_of_lift hdp (F.extremal n) hl
  have h := (c n).sigHi_le_all hD X
  have hEX : -((c n).W) ≤ (c n).E X := by
    have : |(c n).E X| ≤ max |(c n).E 0| (max |(c n).E 1| |(c n).E 2|) := abs_E_le (c n) X
    have := neg_abs_le ((c n).E X)
    unfold LiftCfg.W; have := abs_nonneg (c n).q; linarith
  have hmax : max 0 (-(c n).q - 1) ≤ |(c n).q| := by
    rcases le_total 0 (-(c n).q - 1) with h' | h'
    · rw [max_eq_right h']; have := neg_le_abs (c n).q; linarith
    · rw [max_eq_left h']; exact abs_nonneg _
  have hs : (c n).sigHi Y Z = (c n).sigHi (X + 1) (X + 2) := by
    rcases hYZX with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, LiftCfg.sigHi_symm]
  rw [hs]
  have key : (c n).sigHi (X + 1) (X + 2) ≤ (c n).D (X + 1) + (c n).D (X + 2) + 2 + |(c n).q| + (c n).W := by
    linarith
  have key' : ((c n).sigHi (X + 1) (X + 2) : ℝ) ≤ ((c n).D (X + 1) : ℝ) + (c n).D (X + 2) + 2 + |((c n).q : ℝ)| + (c n).W := by
    have : (((c n).sigHi (X + 1) (X + 2) : ℤ) : ℝ) ≤ (((c n).D (X + 1) + (c n).D (X + 2) + 2 + |(c n).q| + (c n).W : ℤ) : ℝ) := by
      exact_mod_cast key
    push_cast at this; exact this
  have a1 := (abs_le.1 hD1).2; have a2 := (abs_le.1 hD2).2
  have : (2 : ℝ) ≤ 2 * (ε / 6 * F.p n) := by linarith
  linarith

/-- Avoidance in high coordinates with a shift from the third side. -/
theorem hi_avoid_seq (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) {X Y Z : Fin 3}
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (u : ℕ → ℤ) (hu : ∀ᶠ n in Uf, u n ∈ (c n).V X) :
    ∀ᶠ n in Uf, ∀ y ∈ (c n).V Y, ∀ z ∈ (c n).V Z, y + u n + z ≠ (c n).q' := by
  filter_upwards [hu] with n hun y hy z hz
  exact (c n).hi_avoid hXY hXZ hYZ (q'_eq_perm (c n) hXY hXZ hYZ) hun hy hz

theorem V_card {p : ℕ} (c : LiftCfg p) (i : Fin 3) : ((c.V i).card : ℤ) = c.sz i := by
  unfold LiftCfg.V LiftCfg.sz
  rw [card_image_of_injective _ (sub_right_injective)]

theorem dens_V_one (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c) (i : Fin 3) :
    dens (fun n => (c n).V i) F.p 1 = 1 / 4 := by
  refine tendsto_nhds_unique (dens_tendsto (V_profile F c i) zero_le_one) ?_
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hS.size (ε / 2) (by positivity), (V_profile F c i).big 1, (V_profile F c i).sub] with n hs hp1 hsub
  have hp : (0 : ℝ) < F.p n := by exact_mod_cast hp1
  have hc : cntR ((c n).V i) (1 * F.p n) = ((c n).V i).card := by
    unfold cntR; congr 1
    apply filter_true_of_mem
    intro z hz; have := (hsub z hz).2; rw [one_mul]; exact_mod_cast this
  rw [Real.dist_eq, ratio, hc]
  have : ((((c n).V i).card : ℕ) : ℝ) = (c n).sz i := by exact_mod_cast V_card (c n) i
  rw [this, show ((c n).sz i : ℝ) / F.p n - 1 / 4 = (((c n).sz i : ℝ) - F.p n / 4) / F.p n by field_simp,
    abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  have := hs i; nlinarith

theorem uf_mod (x : ℕ → ℤ) {g : ℤ} (hg : 1 ≤ g) : ∃ ρ : ℤ, 0 ≤ ρ ∧ ρ < g ∧ ∀ᶠ n in Uf, g ∣ x n - ρ := by
  obtain ⟨k, hk⟩ := uf_choose' (α := Fin g.toNat) (Q := fun k n => x n % g = (k : ℕ))
    (Eventually.of_forall fun n => ⟨⟨(x n % g).toNat, by
      have := Int.emod_lt_of_pos (x n) (show 0 < g by omega); omega⟩, by
      simp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]⟩)
  refine ⟨(k : ℕ), Nat.cast_nonneg _, by have := k.2; omega, hk.mono fun n hn => ?_⟩
  have e := Int.emod_add_mul_ediv (x n) g
  exact ⟨x n / g, by rw [← hn]; linarith⟩

-- ===== CrossEqual =====

theorem pair_avoid (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) {Y X : Fin 3} (hYX : Y ≠ X) :
    ∀ᶠ n in Uf, ∀ y ∈ (c n).V Y, ∀ x ∈ (c n).V X, y + x ≠ (c n).q' := by
  obtain ⟨hZY, hZX⟩ := third_ne Y X hYX
  filter_upwards [hi_avoid_seq F c hZY hZX hYX (fun _ => 0) (Eventually.of_forall fun n => (c n).zero_mem_V _)]
    with n h y hy x hx
  have := h y hy x hx; simpa using this

theorem pair_slack (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    {Y X : Fin 3} (hYX : Y ≠ X) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (((c n).q' + 1 - (((c n).V Y).filter (· ≤ (c n).q')).card -
      (((c n).V X).filter (· ≤ (c n).q')).card : ℤ) : ℝ) ≤ ε * F.p n := fun ε hε =>
  sigHi_small hdp F c hS Y X hYX ε hε

/-- **Class profiles are common to the sides** (LIMITFORMS l.43: "These limits are common to the three
sides by reflection against the same third"). -/
theorem cross_equal (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    {g : ℤ} (hg : 1 ≤ g) {Y Z : Fin 3} (hYZ : Y ≠ Z) {r : ℤ} (hr0 : 0 ≤ r) (hrg : r < g) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2 / g) :
    dens (fun n => cls ((c n).V Y) g r) F.p x = dens (fun n => cls ((c n).V Z) g r) F.p x := by
  have hg0 : 0 < g := by omega
  set X := -(Y + Z)
  obtain ⟨hXY, hXZ⟩ := third_ne Y Z hYZ
  obtain ⟨ρQ, -, -, hQ⟩ := uf_mod (fun n => (c n).q') hg
  set r'' := (ρQ - r) % g
  have hr0'' : 0 ≤ r'' := Int.emod_nonneg _ hg0.ne'
  have hrg'' : r'' < g := Int.emod_lt_of_pos _ hg0
  have hdiv : ∀ᶠ n in Uf, g ∣ (c n).q' - r - r'' := by
    filter_upwards [hQ] with n hn
    obtain ⟨m, hm⟩ := hn
    have e := Int.emod_add_mul_ediv (ρQ - r) g
    exact ⟨m + (ρQ - r) / g, by simp only [r''] at *; linear_combination hm - e⟩
  have h1 := class_reflect (V_profile F c Y) (V_profile F c X) hg0 hr0 hrg hr0'' hrg'' (fun n => (c n).q')
    (by norm_num : (0 : ℝ) < 1 / 2) (q'_tendsto F c hS) (pair_avoid F c (Ne.symm hXY))
    (pair_slack hdp F c hS (Ne.symm hXY)) hdiv hx0 hx
  have h2 := class_reflect (V_profile F c Z) (V_profile F c X) hg0 hr0 hrg hr0'' hrg'' (fun n => (c n).q')
    (by norm_num : (0 : ℝ) < 1 / 2) (q'_tendsto F c hS) (pair_avoid F c (Ne.symm hXZ))
    (pair_slack hdp F c hS (Ne.symm hXZ)) hdiv hx0 hx
  linarith

end BridgePlan.HalfA


-- ===== SparseFinish =====

/-!
# The sparse case finished (LIMITFORMS l.45–53)

`ClassData`: the block data of all classes on all sides (`class_profiles_all`). If every class is empty
near zero: the sparse cut, HIGHSPARSE (generating residues), translation by the realized small deficits
(all class profiles equal), totals from classes, and `quarter_of_common` (HIGHGAP) give `QuarterLimit`.
-/

namespace BridgePlan.HalfA

open Finset Filter Topology Blocks

/-- The class data of `class_profiles_all`. -/
def ClassData (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (g : ℤ) (Kb : ℕ → ℤ) : Prop :=
  1 ≤ g ∧ g ≤ 10 ∧ ∀ T : Fin 3, ∀ r : ℤ, 0 ≤ r → r < g →
      Profile (fun n => cls ((c n).V T) g r) F.p ∧ ∃ C : ℕ,
        (∀ᶠ n in Uf, minT (fun n => cls ((c n).V T) g r) (fun n => (Kb n).toNat)
            (fun n => F.p n / (Kb n).toNat + 1) n ≤ 20000 * (c n).W) ∧
        (∀ᶠ n in Uf, (chPts (fun n => cls ((c n).V T) g r) F.p (fun n => (Kb n).toNat)
            (fun n => F.p n / (Kb n).toNat + 1) n).card ≤ C) ∧
        (∀ᶠ n in Uf, 1 ≤ (Kb n).toNat ∧ (Kb n : ℤ) ≤ 2 * (c n).W) ∧
        (∀ P : Finset ℝ, (∀ β ∈ P, β ∈ limPts (chPts (fun n => cls ((c n).V T) g r) F.p
            (fun n => (Kb n).toNat) (fun n => F.p n / (Kb n).toNat + 1))) → P.card ≤ C) ∧
        ∀ s u : ℝ, 0 ≤ s → s ≤ u → u ≤ 1 →
          (∀ β ∈ Set.Icc s u, β ∉ limPts (chPts (fun n => cls ((c n).V T) g r) F.p
            (fun n => (Kb n).toNat) (fun n => F.p n / (Kb n).toNat + 1))) →
          dens (fun n => cls ((c n).V T) g r) F.p u - dens (fun n => cls ((c n).V T) g r) F.p s = 0 ∨
          dens (fun n => cls ((c n).V T) g r) F.p u - dens (fun n => cls ((c n).V T) g r) F.p s = u - s

theorem uniform_pos {α : Type*} (s : Finset α) (f : α → ℝ) (h : ∀ a ∈ s, 0 < f a) :
    ∃ m > (0 : ℝ), ∀ a ∈ s, m ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨m, hm, hms⟩ := ih (fun b hb => h b (mem_insert_of_mem hb))
    refine ⟨min m (f a), lt_min hm (h a (mem_insert_self _ _)), fun b hb => ?_⟩
    rcases mem_insert.1 hb with rfl | hb
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hms b hb)

theorem set_finite_of_card {S : Set ℝ} {C : ℕ} (h : ∀ P : Finset ℝ, (∀ β ∈ P, β ∈ S) → P.card ≤ C) :
    S.Finite := by
  by_contra hinf
  obtain ⟨P, hPS, hP⟩ := Set.Infinite.exists_subset_card_eq hinf (C + 1)
  have := h P (fun β hβ => hPS hβ)
  omega

/-- Every class function of any side equals the side-`0` one on `[0, 1/(2g)]`. -/
theorem side_to_zero (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    {g : ℤ} (hg : 1 ≤ g) (T : Fin 3) (r : ℤ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2 / g) :
    dens (fun n => cls ((c n).V T) g (r % g)) F.p x = dens (fun n => cls ((c n).V 0) g (r % g)) F.p x := by
  by_cases hT : T = 0
  · rw [hT]
  · exact cross_equal hdp F c hS hg hT (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega)) hx0 hx

/-- **The sparse case** (LIMITFORMS l.45–53). -/
theorem sparse_case (hHS : HighSparseStmt) (hHG : HighGapStmt) (hdp : DiamPairStmt) (F : FailSeq)
    (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c) {K0 : ℤ}
    (hq : ∀ᶠ n in Uf, |(c n).q| ≤ K0 * (c n).maxE) {g : ℤ} {Kb : ℕ → ℤ} (hD : ClassData F c g Kb)
    {η : ℝ} (hη : 0 < η)
    (hsp : ∀ T : Fin 3, ∀ r : ℤ, 0 ≤ r → r < g → dens (fun n => cls ((c n).V T) g r) F.p η = 0) :
    QuarterLimit F c := by
  classical
  obtain ⟨hg1, hg10, hdat⟩ := hD
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  set Lp : Fin 3 → ℤ → Set ℝ := fun T r => limPts (chPts (fun n => cls ((c n).V T) g r) F.p
      (fun n => (Kb n).toNat) (fun n => F.p n / (Kb n).toNat + 1)) with hLp
  -- a uniform gap below all positive limit breakpoints
  have hgap : ∀ (T : Fin 3) (r : ℕ), (r : ℤ) < g → ∃ e > (0 : ℝ), ∀ β ∈ Lp T r, β ∉ Set.Ioo 0 e := by
    intro T r hr
    obtain ⟨-, C, -, -, -, hC, -⟩ := hdat T r (Nat.cast_nonneg r) hr
    exact limPts_gap _ C hC
  choose! e he0 he using hgap
  have hrange : ∀ r ∈ range g.toNat, (r : ℤ) < g := fun r hr => by have := mem_range.1 hr; omega
  obtain ⟨m, hm0, hm⟩ := uniform_pos (univ ×ˢ range g.toNat) (fun x => e x.1 x.2)
    (fun x hx => he0 x.1 x.2 (hrange x.2 (mem_product.1 hx).2))
  set η₁ := min (min m η) 1 / 2
  have hmin1 := min_le_left (min m η) 1
  have hmin2 := min_le_right (min m η) 1
  have hmin3 := min_le_left m η
  have hmin4 := min_le_right m η
  have hminpos : 0 < min (min m η) 1 := lt_min (lt_min hm0 hη) one_pos
  have hη₁ : 0 < η₁ := by positivity
  have hη₁m : η₁ < m := by simp only [η₁]; linarith
  have hη₁η : η₁ ≤ η := by simp only [η₁]; linarith
  have hη₁1 : η₁ ≤ 1 := by simp only [η₁]; linarith
  have hsp' : ∀ T : Fin 3, ∀ r : ℤ, 0 ≤ r → r < g → (∀ β ∈ Set.Ioc 0 η₁, β ∉ Lp T r) ∧
      dens (fun n => cls ((c n).V T) g r) F.p η₁ = 0 := by
    intro T r hr0 hrg
    obtain ⟨hP, -⟩ := hdat T r hr0 hrg
    refine ⟨fun β hβ hβL => ?_, ?_⟩
    · have hr' : r.toNat ∈ range g.toNat := mem_range.2 (by omega)
      have h1 := hm (T, r.toNat) (mem_product.2 ⟨mem_univ _, hr'⟩)
      simp only at h1
      have hcast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
      have h2 := he T r.toNat (by omega) β (by rw [hcast]; exact hβL)
      exact h2 ⟨hβ.1, by linarith [hβ.2]⟩
    · have h1 := dens_mono hP hη₁.le hη₁η
      have h2 := dens_nonneg hP hη₁.le
      rw [hsp T r hr0 hrg] at h1
      linarith
  -- the cut and the generating residues
  obtain ⟨-, C0, -, -, hKb, -, -⟩ := hdat 0 0 le_rfl hg0
  have hmin : ∀ T : Fin 3, ∀ r : ℤ, 0 ≤ r → r < g → ∀ᶠ n in Uf,
      minT (fun n => cls ((c n).V T) g r) (fun n => (Kb n).toNat) (fun n => F.p n / (Kb n).toNat + 1) n ≤
        20000 * (c n).W := fun T r hr0 hrg => by
    obtain ⟨-, C, h, -⟩ := hdat T r hr0 hrg; exact h
  obtain ⟨N, hNp, hNW, hcnt⟩ := sparse_cut F c hS hg1 hg10 Kb hmin hKb hη₁ hη₁1 hsp'
  have hqC : ∃ C : ℝ, ∀ᶠ n in Uf, ((c n).q : ℝ) ≤ C * (c n).maxE := ⟨K0, by
    filter_upwards [hq] with n h
    have h' : (c n).q ≤ K0 * (c n).maxE := (le_abs_self _).trans h
    exact_mod_cast h'⟩
  obtain ⟨R, hR, hgen, hreal⟩ := gcd_residues hHS F c hS hqC N hNp hNW hcnt hg1
  -- class functions of side `0`
  set cf : ℤ → ℝ → ℝ := fun r => dens (fun n => cls ((c n).V 0) g (r % g)) F.p with hcf
  have hr0 : ∀ r : ℤ, 0 ≤ r % g := fun r => Int.emod_nonneg _ hg0.ne'
  have hrg : ∀ r : ℤ, r % g < g := fun r => Int.emod_lt_of_pos _ hg0
  have hPr : ∀ r : ℤ, Profile (fun n => cls ((c n).V 0) g (r % g)) F.p := fun r =>
    cls_profile (V_profile F c 0) hg0 (hr0 r) (hrg r)
  -- the breakpoints of side `0`
  have hfin : ∀ r : ℕ, (r : ℤ) < g → (Lp 0 r).Finite := fun r hr => by
    obtain ⟨-, C, -, -, -, hC, -⟩ := hdat 0 r (Nat.cast_nonneg r) hr
    exact set_finite_of_card hC
  set Bs : ℕ → Finset ℝ := fun r => if h : (r : ℤ) < g then (hfin r h).toFinset else ∅
  set B : Finset ℝ := (range g.toNat).biUnion Bs
  have hBmem : ∀ r : ℤ, 0 ≤ r → r < g → ∀ β ∈ Lp 0 r, β ∈ B := by
    intro r h0 h1 β hβ
    have hcast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg h0
    refine mem_biUnion.2 ⟨r.toNat, mem_range.2 (by omega), ?_⟩
    simp only [Bs, dif_pos (show ((r.toNat : ℕ) : ℤ) < g by omega), Set.Finite.mem_toFinset]
    rw [hcast]; exact hβ
  set κ : ℝ := 1 / 2 / g
  have hκ1 : κ ≤ 1 := by
    simp only [κ]; rw [div_le_iff₀ hgr]
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg1
    linarith
  have hinc : ∀ r s u, 0 ≤ s → s ≤ u → u ≤ κ → (∀ β ∈ B, β ∉ Set.Icc s u) →
      cf r u - cf r s = 0 ∨ cf r u - cf r s = u - s := by
    intro r s u hs hsu hu hB
    obtain ⟨-, C, -, -, -, -, hpc⟩ := hdat 0 (r % g) (hr0 r) (hrg r)
    exact hpc s u hs hsu (hu.trans hκ1) fun β hβ hβL => hB β (hBmem _ (hr0 r) (hrg r) β hβL) hβ
  -- transfers by the realized small deficits
  have htr : ∀ ρ ∈ (R : Set ℤ), ∀ r s t δ, 0 ≤ s → 0 < δ → s + 2 * δ ≤ t → t + δ < κ →
      cf r t - cf r s = t - s → cf (r + ρ) (t - δ) - cf (r + ρ) (s + δ) = (t - δ) - (s + δ) := by
    intro ρ hρ r s t δ hs hδ hst htκ hfull
    obtain ⟨i, u, hu, hρu⟩ := hreal ρ hρ
    have hiY : i ≠ i + 1 := by fin_cases i <;> decide
    have hiZ : i ≠ i + 2 := by fin_cases i <;> decide
    have hYZ : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    have hu' : ∀ᶠ n in Uf, u n ∈ (c n).V i ∧ 0 ≤ u n ∧ u n ≤ N n := hu.mono fun n h => by
      have := LiftCfg.defic_sub_V h; exact ⟨this.1, this.2.1, this.2.2⟩
    have hus : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (u n : ℝ) ≤ ε * F.p n := fun ε hε => by
      filter_upwards [hu', hNp ε hε] with n h1 h2
      have : (u n : ℝ) ≤ (N n : ℝ) := by exact_mod_cast h1.2.2
      linarith
    have hT := shift_transfer (V_profile F c (i + 1)) (V_profile F c (i + 2)) (fun n => (c n).q') u
      (q'_tendsto F c hS) (pair_avoid F c hYZ) (hi_avoid_seq F c hiY hiZ hYZ u (hu'.mono fun n h => h.1))
      (hu'.mono fun n h => h.2.1) hus (pair_slack hdp F c hS hYZ) hg0 hρu r s t δ hs hδ hst htκ
    have ht0 : 0 ≤ t := by linarith
    have htκ' : t ≤ κ := by linarith
    rw [side_to_zero hdp F c hS hg1 (i + 1) r ht0 htκ', side_to_zero hdp F c hS hg1 (i + 1) r hs (by linarith)]
      at hT
    have hT' := hT hfull
    rw [side_to_zero hdp F c hS hg1 (i + 1) (r + ρ) (by linarith) (by linarith),
      side_to_zero hdp F c hS hg1 (i + 1) (r + ρ) (by linarith) (by linarith)] at hT'
    exact hT'
  have hper : ∀ r, cf (r + g) = cf r := fun r => by simp only [cf, Int.add_emod_right]
  have hEq := classes_equal hg0 cf hper B (fun r s u hs hsu _ => dens_mono (hPr r) hs hsu)
    (fun r s u hs hsu _ => dens_lip (hPr r) hs hsu) hinc (fun r => dens_zero (hPr r)) (R : Set ℤ) htr hgen
  -- totals
  have hgg : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg hg0.le
  have hggr : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by exact_mod_cast hgg
  have hTot : ∀ (i : Fin 3) (x : ℝ), 0 ≤ x → x ≤ 1 / 2 →
      dens (fun n => (c n).V i) F.p x = g * cf 0 (x / g) := by
    intro i x hx0 hx
    have hxg0 : 0 ≤ x / g := div_nonneg hx0 hgr.le
    have hxg : x / g ≤ κ := div_le_div_of_nonneg_right hx hgr.le
    have h := dens_total (V_profile F c i) g.toNat (by omega)
      (fun r hr => by rw [hgg]; exact cls_profile (V_profile F c i) hg0 (Nat.cast_nonneg r) (hrange r hr)) hx0
    rw [hgg, hggr] at h
    rw [h]
    have : ∀ r ∈ range g.toNat, dens (fun n => cls ((c n).V i) g (r : ℤ)) F.p (x / g) = cf 0 (x / g) := by
      intro r hr
      have hrr : ((r : ℕ) : ℤ) % g = r := Int.emod_eq_of_lt (Nat.cast_nonneg r) (hrange r hr)
      have h1 := side_to_zero hdp F c hS hg1 i r hxg0 hxg
      rw [hrr] at h1
      rw [h1]
      have h2 := hEq r 0 (x / g) hxg0 hxg
      simp only [cf, hrr] at h2
      rw [h2]
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul, hggr]
  set B' : Finset ℝ := B.image (fun β => (g : ℝ) * β)
  refine quarter_of_common hHG F c hS B' (fun i x hx0 hx => by rw [hTot i x hx0 hx, hTot 0 x hx0 hx])
    (dens_V_one F c hS) (fun s u hs hsu hu hB => ?_)
  have hsg : 0 ≤ s / g := div_nonneg hs hgr.le
  have hsug : s / g ≤ u / g := div_le_div_of_nonneg_right hsu hgr.le
  have hug : u / g ≤ κ := div_le_div_of_nonneg_right hu hgr.le
  rw [hTot 0 u (hs.trans hsu) hu, hTot 0 s hs (hsu.trans hu)]
  rcases hinc 0 (s / g) (u / g) hsg hsug hug (fun β hβ hβI => hB (g * β) (mem_image.2 ⟨β, hβ, rfl⟩) ⟨by
      have := hβI.1; rw [div_le_iff₀ hgr] at this; linarith, by
      have := hβI.2; rw [le_div_iff₀ hgr] at this; linarith⟩) with h | h
  · left; nlinarith
  · right
    have : (g : ℝ) * (cf 0 (u / g) - cf 0 (s / g)) = u - s := by rw [h]; field_simp
    linarith

end BridgePlan.HalfA
