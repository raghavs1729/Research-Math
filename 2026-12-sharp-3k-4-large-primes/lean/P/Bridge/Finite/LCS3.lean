import P.Bridge.Finite.LCS2
import P.Bridge.Finite.LKneser

/-!
# Critical splitting: the quasi-periodic case, classes

`CQ`: a quasi-period `k` of the splitting (Kemperman). With `γ` the class of `x₀ + y₀` and
`β = w − γ`: every class of `A'` other than `γ` is full (`A_full`), every class of `B'` other than `β`
is full (`B_full`); `γ` is not full in `A'` (aperiodicity), so `β` meets `B'`; `β + γ ≡ w` is uniquely
represented in the quotient (`uniq`); two full fibres add into `V = B mod k` (`full_sum_V`, from `β = 0`:
no repeated residue outside `B'`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- A quasi-period of a critical splitting. -/
structure CQ (l m a b p q w : ℤ) (A B P1 P2 : Finset ℤ) (k x0 y0 : ℤ) : Prop where
  cs : CS l m a b p q w A B P1 P2
  hk2 : 2 ≤ k
  hkl : k < l
  hkd : k ∣ l
  hx0 : x0 ∈ P1
  hy0 : y0 ∈ P2
  hP1 : ∀ x ∈ P1, x % k ≠ x0 % k → ∀ x', 0 ≤ x' → x' < l → x' % k = x % k → x' ∈ P1
  hP2 : ∀ y ∈ P2, y % k ≠ y0 % k → ∀ y', 0 ≤ y' → y' < l → y' % k = y % k → y' ∈ P2
  huniq : ∀ x ∈ P1, ∀ y ∈ P2, (x + y) % k = (x0 + y0) % k → x % k = x0 % k ∧ y % k = y0 % k

namespace CQ

variable {l m a b p q w k x0 y0 : ℤ} {A B P1 P2 : Finset ℤ}
  (h : CQ l m a b p q w A B P1 P2 k x0 y0)
include h

theorem lpos : 0 < l := by have := h.cs.n3.lpos; omega

theorem kpos : 0 < k := by have := h.hk2; omega

theorem modk (x : ℤ) : x % l % k = x % k := Int.emod_emod_of_dvd x h.hkd

theorem memA_resid {x : ℤ} (hx : x ∈ resid A l) : x % k ∈ resid A k := by
  obtain ⟨y, hy, rfl⟩ := mem_resid.1 hx
  exact mem_resid.2 ⟨y, hy, (h.modk y).symm⟩

theorem memB_resid {x : ℤ} (hx : x ∈ resid B l) : x % k ∈ resid B k := by
  obtain ⟨y, hy, rfl⟩ := mem_resid.1 hx
  exact mem_resid.2 ⟨y, hy, (h.modk y).symm⟩

/-- Classes of `A'` other than `γ` are full. -/
theorem A_full {c : ℤ} (hc : c ∈ resid A k) (hcg : c ≠ (x0 + y0) % k) :
    ∀ r, 0 ≤ r → r < l → r % k = c → r ∈ resid A l := by
  intro r hr0 hr1 hrc
  have hl := h.lpos
  obtain ⟨x, hx, rfl⟩ := mem_resid.1 hc
  have hs : x % l ∈ resid (P1 + P2) l := by rw [h.cs.hsum]; exact mem_resid.2 ⟨x, hx, rfl⟩
  obtain ⟨t, ht, et⟩ := mem_resid.1 hs
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 ht
  have huvc : (u + v) % k = x % k := by rw [← h.modk (u + v), et, h.modk]
  have hnot : u % k ≠ x0 % k ∨ v % k ≠ y0 % k := by
    by_contra hc'
    push Not at hc'
    apply hcg
    rw [← huvc, Int.add_emod, hc'.1, hc'.2, ← Int.add_emod]
  rw [← h.cs.hsum]
  rcases hnot with hu' | hv'
  · have hu'' : (r - v) % l ∈ P1 := h.hP1 u hu hu' _ (Int.emod_nonneg _ (by omega))
      (Int.emod_lt_of_pos _ hl) (by
        rw [h.modk]
        have : r - v ≡ u + v - v [ZMOD k] := (show r ≡ u + v [ZMOD k] by
          show r % k = (u + v) % k; rw [hrc, huvc]).sub_right v
        rw [show u + v - v = u by ring] at this; exact this)
    refine mem_resid.2 ⟨(r - v) % l + v, add_mem_add hu'' hv, ?_⟩
    rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl l), ← Int.add_emod,
      show r - v + v = r by ring, Int.emod_eq_of_lt hr0 hr1]
  · have hv'' : (r - u) % l ∈ P2 := h.hP2 v hv hv' _ (Int.emod_nonneg _ (by omega))
      (Int.emod_lt_of_pos _ hl) (by
        rw [h.modk]
        have : r - u ≡ u + v - u [ZMOD k] := (show r ≡ u + v [ZMOD k] by
          show r % k = (u + v) % k; rw [hrc, huvc]).sub_right u
        rw [show u + v - u = v by ring] at this; exact this)
    refine mem_resid.2 ⟨u + (r - u) % l, add_mem_add hu hv'', ?_⟩
    rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl l), ← Int.add_emod,
      show u + (r - u) = r by ring, Int.emod_eq_of_lt hr0 hr1]

/-- Classes of `B'` other than `β = w − γ` are full. -/
theorem B_full {c : ℤ} (hc : c ∈ resid B k) (hcb : c ≠ (w - (x0 + y0)) % k) :
    ∀ r, 0 ≤ r → r < l → r % k = c → r ∈ resid B l := by
  intro r hr0 hr1 hrc
  have hl := h.lpos
  have hwf := h.cs.n3.wf
  obtain ⟨y, hy, rfl⟩ := mem_resid.1 hc
  have hy' : y % l ∈ resid B l := mem_resid.2 ⟨y, hy, rfl⟩
  have hyb := resid_bd hl hy'
  have hyA := (hwf.2.2 _ hyb.1 hyb.2).1 hy'
  rw [hwf.2.2 r hr0 hr1]
  intro hrA
  have hcl : (w - r) % l % k = (w - y % l) % l % k := by
    rw [h.modk, h.modk]
    have : w - r ≡ w - y % l [ZMOD k] := by
      apply Int.ModEq.sub_left
      show r % k = y % l % k; rw [hrc, h.modk]
    exact this
  have hne : (w - r) % l % k ≠ (x0 + y0) % k := by
    intro e
    apply hcb
    rw [← hrc]
    have e' : w - r ≡ x0 + y0 [ZMOD k] := by
      show (w - r) % k = (x0 + y0) % k; rw [← h.modk]; exact e
    have := e'.sub_left w
    rw [show w - (w - r) = r by ring] at this
    exact this
  apply hyA
  exact h.A_full (h.memA_resid hrA) hne _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hl)
    hcl.symm

theorem gamma_memA : (x0 + y0) % l ∈ resid A l := by
  rw [← h.cs.hsum]; exact mem_resid.2 ⟨x0 + y0, add_mem_add h.hx0 h.hy0, rfl⟩

theorem gamma_mem : (x0 + y0) % k ∈ resid A k := by
  have := h.memA_resid h.gamma_memA; rwa [h.modk] at this

/-- The class `γ` is not full in `A'`. -/
theorem gamma_hole : ∃ t, 0 ≤ t ∧ t < l ∧ t % k = (x0 + y0) % k ∧ t ∉ resid A l := by
  have hl := h.lpos; have hk := h.kpos
  by_contra hno
  push Not at hno
  obtain ⟨s, hs, hsk⟩ := h.cs.aper k hk h.hkl
  apply hsk
  have hsb := resid_bd hl hs
  have hcl : (s + k) % l % k = s % k := by
    rw [h.modk, Int.add_emod_right]
  by_cases hsg : s % k = (x0 + y0) % k
  · exact hno _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hl) (by rw [hcl, hsg])
  · exact h.A_full (h.memA_resid hs) hsg _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hl)
      hcl

theorem beta_mem : (w - (x0 + y0)) % k ∈ resid B k := by
  have hl := h.lpos
  obtain ⟨t, ht0, ht1, htk, htA⟩ := h.gamma_hole
  have hwf := h.cs.n3.wf
  have hr0 := Int.emod_nonneg (w - t) (show l ≠ 0 by omega)
  have hr1 := Int.emod_lt_of_pos (w - t) hl
  have hrB : (w - t) % l ∈ resid B l := by
    rw [hwf.2.2 _ hr0 hr1]
    have : (w - (w - t) % l) % l = t := by
      rw [sub_sub_emod' w t l, Int.emod_eq_of_lt ht0 ht1]
    rw [this]; exact htA
  have := h.memB_resid hrB
  rwa [h.modk, Int.sub_emod, htk, ← Int.sub_emod] at this

/-- `β + γ ≡ w` is uniquely represented in the quotient. -/
theorem uniq : UniqRep k (resid B k) (resid A k) ((w - (x0 + y0)) % k) ((x0 + y0) % k) := by
  have hl := h.lpos; have hk := h.kpos
  intro Y hY X hX e
  have hXb := resid_bd hk hX; have hYb := resid_bd hk hY
  have e' : Y + X ≡ w [ZMOD k] := by
    have e1 : Y + X ≡ (w - (x0 + y0)) % k + (x0 + y0) % k [ZMOD k] := e
    have e2 : (w - (x0 + y0)) % k + (x0 + y0) % k ≡ w - (x0 + y0) + (x0 + y0) [ZMOD k] :=
      (Int.mod_modEq _ _).add (Int.mod_modEq _ _)
    rw [show w - (x0 + y0) + (x0 + y0) = w by ring] at e2
    exact e1.trans e2
  have hXg : X = (x0 + y0) % k := by
    by_contra hXg
    obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
    set y' := y % l
    have hy' : y' ∈ resid B l := mem_resid.2 ⟨y, hy, rfl⟩
    have hr0 := Int.emod_nonneg (w - y') (show l ≠ 0 by omega)
    have hr1 := Int.emod_lt_of_pos (w - y') hl
    have hrA : (w - y') % l ∈ resid A l := h.A_full hX hXg _ hr0 hr1 (by
      rw [h.modk]
      have e0 : y' ≡ y % k [ZMOD k] := by
        show y % l % k = y % k % k; rw [h.modk, Int.emod_emod_of_dvd _ (dvd_refl k)]
      have e1 : w - y' ≡ w - y % k [ZMOD k] := Int.ModEq.sub_left w e0
      have e2 : w - y % k ≡ y % k + X - y % k [ZMOD k] := e'.symm.sub_right _
      rw [show y % k + X - y % k = X by ring] at e2
      have := e1.trans e2
      rw [this, Int.emod_eq_of_lt hXb.1 hXb.2])
    apply h.cs.n3.hw
    obtain ⟨x1, hx1, ex1⟩ := mem_resid.1 hrA
    refine mem_resid.2 ⟨x1 + y, add_mem_add hx1 hy, ?_⟩
    have : x1 + y ≡ w [ZMOD l] := by
      have e1 : x1 ≡ w - y' [ZMOD l] := by
        show x1 % l = (w - y') % l; exact ex1
      have e2 : x1 + y ≡ w - y' + y [ZMOD l] := e1.add_right y
      have e3 : w - y' + y ≡ w - y + y [ZMOD l] := ((Int.mod_modEq y l).sub_left w).add_right y
      rw [show w - y + y = w by ring] at e3
      exact e2.trans e3
    rw [this, Int.emod_eq_of_lt h.cs.n3.hw0 h.cs.n3.hwl]
  refine ⟨?_, hXg⟩
  rw [hXg] at e'
  have : Y ≡ w - (x0 + y0) % k [ZMOD k] := by
    have := e'.sub_right ((x0 + y0) % k); rwa [show Y + (x0 + y0) % k - (x0 + y0) % k = Y by ring]
      at this
  have e2 : w - (x0 + y0) % k ≡ w - (x0 + y0) [ZMOD k] := (Int.mod_modEq _ k).sub_left w
  have := this.trans e2
  rw [← this, Int.emod_eq_of_lt hYb.1 hYb.2]

/-- Two full fibres add into `V` (no repeated residue outside `B'`). -/
theorem full_sum_V {Y X : ℤ} (hY : Y ∈ resid B k) (hYb : Y ≠ (w - (x0 + y0)) % k)
    (hX : X ∈ resid A k) (hXg : X ≠ (x0 + y0) % k) : (Y + X) % k ∈ resid B k := by
  have hl := h.lpos; have hk := h.kpos
  by_contra hc
  set hh := l / k
  have hlk : l = hh * k := (Int.ediv_mul_cancel h.hkd).symm
  have hh2 : 2 ≤ hh := by
    by_contra hc'; push Not at hc'
    have : hh * k ≤ 1 * k := mul_le_mul_of_nonneg_right (by omega) hk.le
    have := h.hkl; omega
  have hXb := resid_bd hk hX; have hYb' := resid_bd hk hY
  have f1 := fibre_lower A hk (by omega) hlk hXb (h.A_full hX hXg)
  have f2 := fibre_lower B hk (by omega) hlk hYb' (h.B_full hY hYb)
  have hne1 : (A.filter (fun x => x % k = X)).Nonempty := card_pos.1 (by omega)
  have hne2 : (B.filter (fun y => y % k = Y)).Nonempty := card_pos.1 (by omega)
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hne1 hne2
  set c := (Y + X) % k
  set Tc := (A + B).filter (fun t => t % k = c)
  have hsub : A.filter (fun x => x % k = X) + B.filter (fun y => y % k = Y) ⊆ Tc := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨add_mem_add hx1 hy1, by
      show (x + y) % k = (Y + X) % k; rw [Int.add_emod, hx2, hy2, add_comm]⟩
  have hTc1 := card_le_card hsub
  -- injectivity of the reduction outside `B'`
  set F := (A + B).filter (fun t => t % l ∉ resid B l)
  have hβ := h.cs.n3.hβ
  have hF : resid F l = resid (A + B) l \ resid B l := by
    ext s; simp only [mem_resid, mem_sdiff, mem_filter, F]
    constructor
    · rintro ⟨t, ⟨ht, htB⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, htB⟩
    · rintro ⟨⟨t, ht, rfl⟩, htB⟩; exact ⟨t, ⟨ht, htB⟩, rfl⟩
  have hinjF : Set.InjOn (· % l) (F : Set ℤ) := by
    rw [← card_image_iff]
    have : (F.card : ℤ) = ((resid (A + B) l \ resid B l).card : ℤ) := by
      unfold betaR at hβ; simp only [F]; omega
    rw [← hF] at this
    exact_mod_cast this.symm
  have hTcF : Tc ⊆ F := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
    refine mem_filter.2 ⟨ht1, fun hB => hc ?_⟩
    have := h.memB_resid hB
    rwa [h.modk, ht2] at this
  have hTc2 : Tc.card = (Tc.image (· % l)).card :=
    (card_image_of_injOn (hinjF.mono (by exact_mod_cast hTcF))).symm
  have hcls : (((Ico 0 l).filter (fun r => r % k = c)).card : ℤ) = hh := card_class (l := l) hk (show 0 < hh by omega) (by rw [hlk]; ring)
    (Int.emod_nonneg (Y + X) hk.ne') (Int.emod_lt_of_pos (Y + X) hk)
  have hTc3 : Tc.image (· % l) ⊆ (Ico 0 l).filter (fun r => r % k = c) := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hr
    exact mem_filter.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hl⟩,
      by rw [h.modk]; exact (mem_filter.1 ht).2⟩
  have := card_le_card hTc3
  omega

end CQ

end BridgePlan.Finite
