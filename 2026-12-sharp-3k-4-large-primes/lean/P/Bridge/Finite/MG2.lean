import P.Bridge.Finite.MG1

/-!
# The general missing class: the identity and mixed choices (w4.tex `thm:minimum`, Steps 3–4)

As `MC5`, `MC6` for the general data `MG`: `(U' + V') mod m = Q` with `U' = I ∪ 0`, `V' = J ∪ 0`
(`MG.mix_identity`), `Q` aperiodic (`MG.Q_aper`), and mixed choices are impossible
(`MG.mixed_false`: Kemperman's theorem, a progression gives a height, a proper quasi-period the
shape excluded by `WD.shape_false`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

namespace MG

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {m a E : ℤ} (h : MG X Y Z A B m a E)
include h

theorem memB {y : ℤ} (hyQ : y ∈ resid B m) (hy1 : 1 ≤ y) (hym : y < m) : y ∈ B := by
  obtain ⟨b, hb, eb⟩ := mem_resid.1 hyQ
  have hbb := h.wd.hB b hb
  by_cases hbm : b = m
  · rw [hbm, Int.emod_self] at eb; omega
  · rw [Int.emod_eq_of_lt hbb.1 (by omega)] at eb; rw [← eb]; exact hb

/-- **The identity `(U' + V') mod m = Q`.** -/
theorem mix_identity {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m) :
    resid (insert 0 ((resid B m).filter (fun y => 1 ≤ y ∧ q - y + m ∉ A + B)) +
      insert 0 ((resid B m).filter (fun y => 1 ≤ y ∧ q - y + m ∈ A + B))) m = resid B m := by
  have hm := h.mpos
  have hQb : ∀ y ∈ resid B m, 0 ≤ y ∧ y < m := fun y hy => resid_bd hm hy
  apply Subset.antisymm
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_resid.1 hs
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
    rcases mem_insert.1 hx with rfl | hx
    · rcases mem_insert.1 hy with rfl | hy
      · simpa using h.wd.zeroQ
      · have := (mem_filter.1 hy).1; rw [zero_add, Int.emod_eq_of_lt (hQb y this).1 (hQb y this).2]
        exact this
    rcases mem_insert.1 hy with rfl | hy
    · have := (mem_filter.1 hx).1; rw [add_zero, Int.emod_eq_of_lt (hQb x this).1 (hQb x this).2]
      exact this
    obtain ⟨hxQ, hx1, hxo⟩ := mem_filter.1 hx
    obtain ⟨hyQ, hy1, hyi⟩ := mem_filter.1 hy
    have hxb := hQb x hxQ; have hyb := hQb y hyQ
    have hxB := h.memB hxQ hx1 hxb.2
    have hyB := h.memB hyQ hy1 hyb.2
    rcases le_or_gt (x + y) q with hle | hgt
    · -- `y < q`: the inner point `y − q`
      have hz := h.point_inner_lt hq0 hqm hqD hyQ hy1 (by omega) hyi
      have := h.avoid hq0 hqm hqD (t := x + y) (by omega) hle hz hxB (by push_cast; ring)
      exact this
    rcases le_or_gt (x + y) (q + m) with hle' | hgt'
    · -- the outer point `x − m − q`
      have hz := h.point_outer hq0 hqm hx1 hxb.2 hxo
      have := h.avoid hq0 hqm hqD (t := x + y - m) (by omega) (by omega) hz hyB (by push_cast; ring)
      rwa [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl m)] at this
    · -- `y > q`: the inner point `y − 2m − q`
      have hz := h.point_inner_gt hq0 hqm hqD hyQ (by omega) hyb.2 hyi
      have := h.avoid hq0 hqm hqD (t := x + y - 2 * m) (by omega) (by omega) hz hxB
        (by push_cast; ring)
      rwa [show x + y - 2 * m = x + y + m * (-2) by ring, Int.add_mul_emod_self_left] at this
  · intro y hy
    have hyb := hQb y hy
    by_cases hy0 : y = 0
    · rw [hy0]; exact mem_resid.2 ⟨0 + 0, add_mem_add (mem_insert_self _ _) (mem_insert_self _ _),
        by simp⟩
    by_cases hyo : q - y + m ∈ A + B
    · exact mem_resid.2 ⟨0 + y, add_mem_add (mem_insert_self _ _)
        (mem_insert_of_mem (mem_filter.2 ⟨hy, by omega, hyo⟩)),
        by rw [zero_add, Int.emod_eq_of_lt hyb.1 hyb.2]⟩
    · exact mem_resid.2 ⟨y + 0, add_mem_add (mem_insert_of_mem (mem_filter.2 ⟨hy, by omega, hyo⟩))
        (mem_insert_self _ _), by rw [add_zero, Int.emod_eq_of_lt hyb.1 hyb.2]⟩

/-- **`Q` is aperiodic.** -/
theorem Q_aper {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    (hDall : ∀ s, 0 ≤ s → s < m → s ≠ q → s ∈ resid (A + B) m) : Aper m (resid B m) := by
  have hm := h.mpos
  intro g hg0 hgm
  by_contra hno
  push Not at hno
  have hs0 : (q - g) % m ≠ q := by
    intro e
    have e1 := Int.emod_add_mul_ediv (q - g) m
    rw [e] at e1
    rcases le_or_gt ((q - g) / m) (-1) with ht | ht
    · nlinarith
    · have : 0 ≤ (q - g) / m := by omega
      nlinarith
  have hsD := hDall _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hm) hs0
  rw [← resid_add A B m] at hsD
  obtain ⟨t, ht, et⟩ := mem_resid.1 hsD
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
  have hy' := hno y hy
  apply hqD
  rw [← resid_add A B m]
  refine mem_resid.2 ⟨x + (y + g) % m, add_mem_add hx hy', ?_⟩
  rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.add_emod, ← add_assoc,
    Int.add_emod, et, ← Int.add_emod, sub_add_cancel, Int.emod_eq_of_lt hq0 hqm]

set_option maxHeartbeats 3200000 in
/-- **A critical pair with sum `Q` is impossible**: `U', V' ⊆ [0, m)` containing `0`, with
`(U' + V') mod m = Q`, `|U'| + |V'| = |Q| + 1` and `|U'|, |V'| ≥ 2` (w4.tex `lem:critQ` and the
exclusion of the shape). -/
theorem crit_false (hK : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp) {q : ℤ}
    (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    (hDall : ∀ s, 0 ≤ s → s < m → s ≠ q → s ∈ resid (A + B) m)
    (U' V' : Finset ℤ) (hU'b : ∀ x ∈ U', 0 ≤ x ∧ x < m) (hV'b : ∀ x ∈ V', 0 ≤ x ∧ x < m)
    (h0U : (0 : ℤ) ∈ U') (h0V : (0 : ℤ) ∈ V') (hid : resid (U' + V') m = resid B m)
    (hcard : (U'.card : ℤ) + V'.card = (resid B m).card + 1) (hU2 : 2 ≤ U'.card)
    (hV2 : 2 ≤ V'.card) : False := by
  have hm := h.mpos
  have hmab := h.hmab
  have haE := h.haE
  have hcP : ((resid A m).card : ℤ) = a := h.wd.cardP
  have hcQ : ((resid B m).card : ℤ) = Y.card - 1 := h.wd.cardQ
  have hb4 := h.wd.hb4; have ha4 := h.wd.ha4
  set Q := resid B m with hQdef
  set P := resid A m with hPdef
  have hap := h.Q_aper hq0 hqm hqD hDall
  have hQb : ∀ y ∈ Q, 0 ≤ y ∧ y < m := fun y hy => resid_bd hm hy
  have hmodk : ∀ {k : ℤ}, k ∣ m → ∀ t, t % m % k = t % k := fun hkd t => Int.emod_emod_of_dvd t hkd
  rcases hKem m U' V' hm hU'b hV'b ⟨0, h0U⟩ ⟨0, h0V⟩
      (by rw [hid]; omega) (Or.inl (by rw [hid]; exact hap)) with hE |
      ⟨k, hk2, hkm, hkd, x0, hx0, y0, hy0, hUf, hVf, -, huniq⟩
  · rcases hE with h1 | h1 | ⟨g, g', d, hUe, hVe, -⟩ | h1 | ⟨h1, -⟩
    · omega
    · omega
    · -- progressions
      set s := g + g' with hs
      have hQf : ∀ y ∈ Q, ∃ k : ℕ, k < Q.card ∧ y = (s + k * d) % m := by
        intro y hy
        rw [← hid] at hy
        obtain ⟨t, ht, rfl⟩ := mem_resid.1 hy
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 ht
        rw [hUe] at hu; rw [hVe] at hv
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
        rw [mem_range] at hi hj
        refine ⟨i + j, by omega, ?_⟩
        rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), Int.emod_emod_of_dvd _ (dvd_refl m),
          ← Int.add_emod, hs]
        push_cast; ring_nf
      have hQb' : ∀ k : ℕ, k < Q.card → (s + k * d) % m ∈ Q := by
        intro k hk
        rw [← hid]
        set i := min k (U'.card - 1)
        set j := k - i
        have hi : i < U'.card := by omega
        have hj : j < V'.card := by omega
        refine mem_resid.2 ⟨(g + i * d) % m + (g' + j * d) % m, add_mem_add
          (by rw [hUe]; exact mem_image.2 ⟨i, mem_range.2 hi, rfl⟩)
          (by rw [hVe]; exact mem_image.2 ⟨j, mem_range.2 hj, rfl⟩), ?_⟩
        rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), Int.emod_emod_of_dvd _ (dvd_refl m),
          ← Int.add_emod]
        have hik : i ≤ k := min_le_left _ _
        have : (j : ℤ) = k - i := by
          show ((k - i : ℕ) : ℤ) = (k : ℤ) - i
          rw [Nat.cast_sub hik]
        rw [this]; congr 1; ring
      by_cases hg : Int.gcd d m = 1
      · -- a height on `(P, Q)`
        set e := Int.gcdA d m
        have hde : (d * e) % m = 1 % m := by
          have hb := Int.gcd_eq_gcd_ab d m
          rw [hg] at hb
          rw [show d * e = 1 + m * (-(Int.gcdB d m)) by push_cast at hb; linarith,
            Int.add_mul_emod_self_left]
        have hm1 : 1 < m := by omega
        -- indices
        have gQ : ∀ y ∈ Q, ((y - s) * e) % m < Q.card := by
          intro y hy
          obtain ⟨k, hk, rfl⟩ := hQf y hy
          have : ((s + k * d) % m - s) * e % m = (k : ℤ) % m := by
            rw [Int.mul_emod, Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.sub_emod,
              add_sub_cancel_left, ← Int.mul_emod, mul_assoc, Int.mul_emod, hde, ← Int.mul_emod]
            simp [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ 1) hm1]
          rw [this, Int.emod_eq_of_lt (by omega) (by omega)]; exact_mod_cast hk
        have fP : ∀ x ∈ P, Q.card ≤ ((q - x - s) * e) % m := by
          intro x hx
          by_contra hc
          push Not at hc
          set k := ((q - x - s) * e) % m
          have hk0 : 0 ≤ k := Int.emod_nonneg _ (by omega)
          have hkQ := hQb' k.toNat (by omega)
          rw [Int.toNat_of_nonneg hk0] at hkQ
          have e1 : (s + k * d) % m = (q - x) % m := by
            have : (s + k * d) ≡ q - x [ZMOD m] := by
              have h1 : k ≡ (q - x - s) * e [ZMOD m] := Int.mod_modEq _ _
              have h2 : (q - x - s) * e * d ≡ (q - x - s) * 1 [ZMOD m] := by
                rw [mul_assoc, show e * d = d * e by ring]
                exact (Int.ModEq.refl _).mul hde
              calc s + k * d ≡ s + (q - x - s) * e * d [ZMOD m] := (h1.mul_right d).add_left s
                _ ≡ s + (q - x - s) * 1 [ZMOD m] := h2.add_left s
                _ = q - x := by ring
            exact this
          rw [e1] at hkQ
          have hxb := resid_bd hm hx
          exact (h.comp hq0 hqm hqD hxb.1 hxb.2).1 hx hkQ
        refine h.wd.noRes hm (dvd_refl m) ⟨fun x => ((((x - q + s) * e) % m : ℤ) : ℚ),
          fun y => ((((y - s) * e) % m : ℤ) : ℚ), fun x hx x' hx' y hy y' hy' exy => ?_, ?_⟩
        · -- values in `[1, m − 1]` and congruent
          have vx : ∀ x ∈ P, ((x - q + s) * e) % m = m - ((q - x - s) * e) % m := by
            intro x hx
            have hk := fP x hx
            have hkl := Int.emod_lt_of_pos ((q - x - s) * e) hm
            have hme : (x - q + s) * e ≡ m - ((q - x - s) * e) % m [ZMOD m] := by
              rw [Int.modEq_iff_dvd]
              refine ⟨1 + ((q - x - s) * e) / m, ?_⟩
              have := Int.emod_add_mul_ediv ((q - x - s) * e) m
              linear_combination (-1 : ℤ) * this
            have h2 : ((x - q + s) * e) % m = (m - ((q - x - s) * e) % m) % m := hme
            rw [h2]
            exact Int.emod_eq_of_lt (by omega) (by omega)
          have hx1 := vx x hx; have hx2 := vx x' hx'
          have hy1 := gQ y hy; have hy2 := gQ y' hy'
          have hy1' := Int.emod_nonneg ((y - s) * e) (by omega : m ≠ 0)
          have hy2' := Int.emod_nonneg ((y' - s) * e) (by omega : m ≠ 0)
          have f1 := fP x hx; have f2 := fP x' hx'
          have j1 := Int.emod_lt_of_pos ((q - x - s) * e) hm
          have j2 := Int.emod_lt_of_pos ((q - x' - s) * e) hm
          have hcong : ((x - q + s) * e) % m + ((y - s) * e) % m ≡
              ((x' - q + s) * e) % m + ((y' - s) * e) % m [ZMOD m] := by
            have a1 : ((x - q + s) * e) % m + ((y - s) * e) % m ≡ (x + y - q) * e [ZMOD m] := by
              have := (Int.mod_modEq ((x - q + s) * e) m).add (Int.mod_modEq ((y - s) * e) m)
              rw [show (x + y - q) * e = (x - q + s) * e + (y - s) * e by ring]; exact this
            have a2 : ((x' - q + s) * e) % m + ((y' - s) * e) % m ≡ (x' + y' - q) * e [ZMOD m] := by
              have := (Int.mod_modEq ((x' - q + s) * e) m).add (Int.mod_modEq ((y' - s) * e) m)
              rw [show (x' + y' - q) * e = (x' - q + s) * e + (y' - s) * e by ring]; exact this
            have a3 : (x + y - q) * e ≡ (x' + y' - q) * e [ZMOD m] :=
              ((show x + y ≡ x' + y' [ZMOD m] from exy).sub_right q).mul_right e
            exact a1.trans (a3.trans a2.symm)
          have heq : ((x - q + s) * e) % m + ((y - s) * e) % m =
              ((x' - q + s) * e) % m + ((y' - s) * e) % m := by
            have hc := hcong
            unfold Int.ModEq at hc
            rwa [Int.emod_eq_of_lt (a := ((x - q + s) * e) % m + ((y - s) * e) % m) (by omega)
              (by omega), Int.emod_eq_of_lt (a := ((x' - q + s) * e) % m + ((y' - s) * e) % m)
              (by omega) (by omega)] at hc
          push_cast; exact_mod_cast heq
        · -- nonconstant on `Q`
          right
          have h0 := hQb' 0 (by omega)
          have h1 := hQb' 1 (by omega)
          refine ⟨(s + (0 : ℕ) * d) % m, h0, (s + (1 : ℕ) * d) % m, h1, ?_⟩
          have v0 : (((s + ((0 : ℕ) : ℤ) * d) % m - s) * e) % m = 0 := by
            rw [Int.mul_emod, Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.sub_emod]
            simp
          have v1 : (((s + ((1 : ℕ) : ℤ) * d) % m - s) * e) % m = 1 := by
            rw [Int.mul_emod, Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.sub_emod,
              ← Int.mul_emod]
            simp only [Nat.cast_one, one_mul, add_sub_cancel_left]
            rw [hde]; exact Int.emod_eq_of_lt (by omega) hm1
          simp only
          rw [v0, v1]; norm_num
      · -- `gcd(d, m) ≥ 2`: one class against two
        set g0 : ℤ := (Int.gcd d m : ℤ)
        have hg0d : g0 ∣ d := Int.gcd_dvd_left d m
        have hg0n : g0 ∣ m := Int.gcd_dvd_right d m
        have hg0 : 2 ≤ g0 := by
          have h1 : Int.gcd d m ≠ 0 := by intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
          have : (Int.gcd d m : ℤ) ≠ 1 := by exact_mod_cast hg
          omega
        have hQcls : ∀ y ∈ Q, y % g0 = 0 := by
          have key : ∀ y ∈ Q, y % g0 = s % g0 := by
            intro y hy
            obtain ⟨k, -, rfl⟩ := hQf y hy
            rw [Int.emod_emod_of_dvd _ hg0n]
            obtain ⟨u, hu⟩ := hg0d
            rw [hu, show s + (k : ℤ) * (g0 * u) = s + g0 * (k * u) by ring,
              Int.add_mul_emod_self_left]
          intro y hy; rw [key y hy, ← key 0 h.wd.zeroQ]; simp
        have hB1 : ∀ x ∈ resid B g0, x = 0 := by
          intro x hx
          obtain ⟨b, hb, rfl⟩ := mem_resid.1 hx
          rw [← Int.emod_emod_of_dvd b hg0n]
          exact hQcls _ (mem_resid.2 ⟨b, hb, rfl⟩)
        have hA2 : ∃ y ∈ resid A g0, ∃ y' ∈ resid A g0, y ≠ y' := by
          by_contra hno
          push Not at hno
          apply gen_sub h.wd.hgen hg0 hg0n
          intro x hx
          rcases mem_union.1 hx with hx | hx
          · obtain ⟨a, ha, rfl⟩ := mem_resid.1 hx
            rw [Int.emod_emod_of_dvd a hg0n]
            exact hno _ (mem_resid.2 ⟨a, ha, rfl⟩) 0 (mem_resid.2 ⟨0, h.wd.h0A, by simp⟩)
          · exact hQcls x hx
        exact h.wd.noRes (by omega) hg0n
          (resHeight_swapC (single_res hB1 (fun y hy => resid_bd (by omega) hy) hA2))
    · rw [hid] at h1; omega
    · rw [hid] at h1; omega
  · -- a proper quasi-period: the shape
    have hk : 0 < k := by omega
    set β := (x0 + y0) % k with hβdef
    have hβb : 0 ≤ β ∧ β < k := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hk⟩
    have Qfull : ∀ y ∈ Q, y % k ≠ β → ∀ y', 0 ≤ y' → y' < m → y' % k = y % k → y' ∈ Q := by
      intro y hy hyb y' h0 h1 hyc
      rw [← hid] at hy ⊢
      obtain ⟨t, ht, rfl⟩ := mem_resid.1 hy
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 ht
      have hne : u % k ≠ x0 % k ∨ v % k ≠ y0 % k := by
        by_contra hc
        push Not at hc
        apply hyb
        rw [hmodk hkd, hβdef, Int.add_emod, hc.1, hc.2, ← Int.add_emod]
      rcases hne with hu' | hv'
      · have hu'' := hUf u hu hu' ((y' - v) % m) (Int.emod_nonneg _ (by omega))
          (Int.emod_lt_of_pos _ hm) (by
            rw [hmodk hkd]
            have e1 : y' ≡ u + v [ZMOD k] := by
              rw [Int.ModEq, hyc, hmodk hkd]
            have := e1.sub_right v
            exact (by simpa using this : y' - v ≡ u [ZMOD k]))
        refine mem_resid.2 ⟨(y' - v) % m + v, add_mem_add hu'' hv, ?_⟩
        rw [Int.emod_add_emod, sub_add_cancel, Int.emod_eq_of_lt h0 h1]
      · have hv'' := hVf v hv hv' ((y' - u) % m) (Int.emod_nonneg _ (by omega))
          (Int.emod_lt_of_pos _ hm) (by
            rw [hmodk hkd]
            have e1 : y' ≡ u + v [ZMOD k] := by
              rw [Int.ModEq, hyc, hmodk hkd]
            have := e1.sub_right u
            exact (by simpa [add_comm] using this : y' - u ≡ v [ZMOD k]))
        refine mem_resid.2 ⟨u + (y' - u) % m, add_mem_add hu hv'', ?_⟩
        rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.add_emod, add_sub_cancel,
          Int.emod_eq_of_lt h0 h1]
    set α := (q - β) % k with hαdef
    have Pfull : ∀ x ∈ P, x % k ≠ α → ∀ x', 0 ≤ x' → x' < m → x' % k = x % k → x' ∈ P := by
      intro x hx hxa x' h0 h1 hxc
      rw [h.comp hq0 hqm hqD h0 h1]
      intro hq'
      have hxb := resid_bd hm hx
      apply (h.comp hq0 hqm hqD hxb.1 hxb.2).1 hx
      refine Qfull _ hq' ?_ _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hm) ?_
      · intro hc
        apply hxa
        rw [hmodk hkd] at hc
        have e1 : q - x' ≡ β [ZMOD k] := by rw [Int.ModEq, hc, Int.emod_eq_of_lt hβb.1 hβb.2]
        have e2 : x' ≡ q - β [ZMOD k] := by
          have := (Int.ModEq.refl q).sub e1; simpa using this
        rw [hαdef, ← hxc]; exact e2
      · rw [hmodk hkd, hmodk hkd, Int.sub_emod q x', Int.sub_emod q x, hxc]
    have hβB : β ∈ resid B k := by
      have : (x0 + y0) % m ∈ Q := by rw [← hid]; exact mem_resid.2 ⟨x0 + y0, add_mem_add hx0 hy0, rfl⟩
      obtain ⟨b, hb, eb⟩ := mem_resid.1 this
      exact mem_resid.2 ⟨b, hb, by rw [hβdef, ← hmodk hkd b, eb, hmodk hkd]⟩
    have haE2 : a = E + 2 := h.haE
    by_cases hαP : ∃ x ∈ P, x % k = α
    · obtain ⟨x, hx, ex⟩ := hαP
      have hαA : α ∈ resid A k := by
        obtain ⟨a, ha, ea⟩ := mem_resid.1 hx
        exact mem_resid.2 ⟨a, ha, by rw [← hmodk hkd a, ea, ex]⟩
      exact h.wd.shape_false hQL h.hD haE2 h.hβ hk2 hkm hkd hαA hβB Pfull Qfull
    · push Not at hαP
      have h0A : (0 : ℤ) ∈ resid A k := mem_resid.2 ⟨0, h.wd.h0A, by simp⟩
      exact h.wd.shape_false hQL h.hD haE2 h.hβ hk2 hkm hkd h0A hβB
        (fun x hx _ => Pfull x hx (hαP x hx)) Qfull

/-- **Mixed choices are impossible.** -/
theorem mixed_false (hK : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp) {q : ℤ}
    (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    (hDall : ∀ s, 0 ≤ s → s < m → s ≠ q → s ∈ resid (A + B) m)
    (hIne : ∃ y ∈ resid B m, 1 ≤ y ∧ q - y + m ∉ A + B)
    (hJne : ∃ y ∈ resid B m, 1 ≤ y ∧ q - y + m ∈ A + B) : False := by
  have hm := h.mpos
  have hmab := h.hmab
  have haE := h.haE
  have hcP : ((resid A m).card : ℤ) = a := h.wd.cardP
  have hcQ : ((resid B m).card : ℤ) = Y.card - 1 := h.wd.cardQ
  have hb4 := h.wd.hb4; have ha4 := h.wd.ha4
  set Q := resid B m with hQdef
  set P := resid A m with hPdef
  set I := Q.filter (fun y => 1 ≤ y ∧ q - y + m ∉ A + B) with hI
  set J := Q.filter (fun y => 1 ≤ y ∧ q - y + m ∈ A + B) with hJ
  set U' := insert (0 : ℤ) I with hU'
  set V' := insert (0 : ℤ) J with hV'
  have hid : resid (U' + V') m = Q := h.mix_identity hq0 hqm hqD
  have hap := h.Q_aper hq0 hqm hqD hDall
  have hQb : ∀ y ∈ Q, 0 ≤ y ∧ y < m := fun y hy => resid_bd hm hy
  have h0I : (0 : ℤ) ∉ I := fun h0 => by have := (mem_filter.1 h0).2.1; omega
  have h0J : (0 : ℤ) ∉ J := fun h0 => by have := (mem_filter.1 h0).2.1; omega
  have hIJ : I.card + J.card + 1 = Q.card := by
    have hsplit := card_filter_add_card_filter_not (s := Q.filter (fun y => 1 ≤ y))
      (p := fun y => q - y + m ∈ A + B)
    have e1 : (Q.filter (fun y => 1 ≤ y)).filter (fun y => q - y + m ∈ A + B) = J := by
      ext y; simp [hJ, mem_filter, and_assoc]
    have e2 : (Q.filter (fun y => 1 ≤ y)).filter (fun y => ¬ q - y + m ∈ A + B) = I := by
      ext y; simp [hI, mem_filter, and_assoc]
    rw [e1, e2] at hsplit
    have e3 : Q.filter (fun y => 1 ≤ y) = Q.erase 0 := by
      ext y; simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hy, h1⟩; exact ⟨by omega, hy⟩
      · rintro ⟨h0, hy⟩; exact ⟨hy, by have := hQb y hy; omega⟩
    rw [e3, card_erase_of_mem h.wd.zeroQ] at hsplit
    have : 1 ≤ Q.card := card_pos.2 ⟨0, h.wd.zeroQ⟩
    have hQQ : (resid B m).card = Q.card := rfl
    omega
  have hU'c : U'.card = I.card + 1 := card_insert_of_notMem h0I
  have hV'c : V'.card = J.card + 1 := card_insert_of_notMem h0J
  have hU'b : ∀ x ∈ U', 0 ≤ x ∧ x < m := by
    intro x hx; rcases mem_insert.1 hx with rfl | hx
    · exact ⟨le_rfl, hm⟩
    · exact hQb x (mem_filter.1 hx).1
  have hV'b : ∀ x ∈ V', 0 ≤ x ∧ x < m := by
    intro x hx; rcases mem_insert.1 hx with rfl | hx
    · exact ⟨le_rfl, hm⟩
    · exact hQb x (mem_filter.1 hx).1
  obtain ⟨yI, hyI, hyI1, hyIo⟩ := hIne
  obtain ⟨yJ, hyJ, hyJ1, hyJi⟩ := hJne
  have hIn : I.Nonempty := ⟨yI, mem_filter.2 ⟨hyI, hyI1, hyIo⟩⟩
  have hJn : J.Nonempty := ⟨yJ, mem_filter.2 ⟨hyJ, hyJ1, hyJi⟩⟩
  have := card_pos.2 hIn; have := card_pos.2 hJn
  exact h.crit_false hK hKem hQL hq0 hqm hqD hDall U' V' hU'b hV'b (mem_insert_self _ _)
    (mem_insert_self _ _) hid
    (by show (U'.card : ℤ) + V'.card = Q.card + 1
        rw [hU'c, hV'c]; push_cast; omega) (by omega) (by omega)

end MG

end BridgePlan.Finite
