import P.Bridge.Windows.EqAbsBasic

/-!
# Lemma equalspans, analytic part: zero sets

`ZU C`, `ZV C`: holes (of `ℓ dx`, resp. of `r₁ dx`) where `gam` vanishes; equality holds in (D2)
there (`Setup.eqU`, `Setup.eqV`). Two zero `U`-holes `a < a'` make `gam` periodic with period
`a' - a` on `[0, a']` (`pairU`); hence near an accumulation point `p` of `ZU C` there are arbitrarily
small periods, and `gam = 0` on `[0, p]` (`zero_of_accU`). (This replaces w5's use of Steinhaus'
theorem: only the existence of arbitrarily small differences of zero holes is needed.)

`u0 C` is the supremum of the accumulation points of `ZU C` (`0` if none), `w0 C` the infimum of
those of `ZV C` (`2` if none): `gam = 0` on `[0, u0]` and on `[w0, 2]`, no point above `u0` is an
accumulation point of `ZU C`, none below `w0` one of `ZV C`.

`const_of_isolated`: a monotone continuous primitive whose support points are isolated (inside
`(u,v)`) is constant on `[u,v]`.
-/

open Set

namespace BridgePlan.Above

namespace EqAbs

/-- Zero `U`-holes. -/
def ZU (C : Cfg) : Set ℝ := {u | InSupp (Sbar C) u ∧ 0 ≤ u ∧ u ≤ 2 ∧ gam C u = 0}

/-- Zero `V`-holes. -/
def ZV (C : Cfg) : Set ℝ := {v | InSupp (Sbar C) (2 + v) ∧ 0 ≤ v ∧ v ≤ 2 ∧ gam C v = 0}

/-- Accumulation points. -/
def Acc (T : Set ℝ) (p : ℝ) : Prop := ∀ δ > 0, ∃ x ∈ T, x ≠ p ∧ |x - p| < δ

/-- A `1`-Lipschitz function vanishing at `0` and `h`-periodic on `[0, lo + h]` is bounded by `h` on
`[0, lo]`. -/
lemma small_of_periodic {g : ℝ → ℝ} (hlip : ∀ x y, x ≤ y → |g y - g x| ≤ y - x) (g0 : g 0 = 0)
    {h lo : ℝ} (hh : 0 < h) (hper : ∀ w, 0 ≤ w → w ≤ lo → g (w + h) = g w)
    {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ lo) : |g y| ≤ h := by
  set k := ⌊y / h⌋₊
  have hk1 : (k : ℝ) * h ≤ y := by
    have := Nat.floor_le (div_nonneg hy0 hh.le); rwa [le_div_iff₀ hh] at this
  have hk2 : y < (k + 1) * h := by
    have := Nat.lt_floor_add_one (y / h); rwa [div_lt_iff₀ hh] at this
  have hz : ∀ j : ℕ, (j : ℝ) * h ≤ y → g (j * h) = 0 := by
    intro j
    induction j with
    | zero => intro _; simpa using g0
    | succ j ih =>
      intro hj
      push_cast at hj ⊢
      have hj' : (j : ℝ) * h ≤ y := by nlinarith
      rw [show ((j : ℝ) + 1) * h = j * h + h by ring, hper _ (by positivity) (by linarith)]
      exact ih hj'
  have := hlip (k * h) y hk1
  rw [hz k hk1, sub_zero] at this
  linarith

/-- Vanishing on `(a, c)` gives vanishing at `c`. -/
lemma zero_of_left {g : ℝ → ℝ} (hlip : ∀ x y, x ≤ y → |g y - g x| ≤ y - x) {a c : ℝ} (hac : a < c)
    (hz : ∀ y, a < y → y < c → g y = 0) : g c = 0 := by
  apply abs_nonpos_iff.1
  apply le_of_forall_pos_le_add
  intro ε hε
  have hm : 0 < min ε (c - a) := lt_min hε (sub_pos.2 hac)
  set d := min ε (c - a) / 2 with hd
  have hd1 : d < c - a := by have := min_le_right ε (c - a); linarith
  have hd2 : d ≤ ε := by have := min_le_left ε (c - a); linarith
  have := hlip (c - d) c (by linarith)
  rw [hz (c - d) (by linarith) (by linarith), sub_zero] at this
  linarith

/-- Vanishing on `(a, c)` gives vanishing at `a`. -/
lemma zero_of_right {g : ℝ → ℝ} (hlip : ∀ x y, x ≤ y → |g y - g x| ≤ y - x) {a c : ℝ} (hac : a < c)
    (hz : ∀ y, a < y → y < c → g y = 0) : g a = 0 := by
  apply abs_nonpos_iff.1
  apply le_of_forall_pos_le_add
  intro ε hε
  have hm : 0 < min ε (c - a) := lt_min hε (sub_pos.2 hac)
  set d := min ε (c - a) / 2 with hd
  have hd1 : d < c - a := by have := min_le_right ε (c - a); linarith
  have hd2 : d ≤ ε := by have := min_le_left ε (c - a); linarith
  have := hlip a (a + d) (by linarith)
  rw [hz (a + d) (by linarith) (by linarith), zero_sub, abs_neg] at this
  linarith

/-- Support points accumulating at `x` make `x` a support point. -/
lemma inSupp_of_near {Ψ : ℝ → ℝ} (hm : Monotone Ψ) {x : ℝ}
    (h : ∀ δ > 0, ∃ y, |y - x| < δ ∧ InSupp Ψ y) : InSupp Ψ x := by
  intro ε hε
  obtain ⟨y, hy, hs⟩ := h (ε / 2) (by linarith)
  rw [abs_lt] at hy
  have := hs (ε / 2) (by linarith)
  have := hm (show x - ε ≤ y - ε / 2 by linarith)
  have := hm (show y + ε / 2 ≤ x + ε by linarith)
  linarith

/-- **Isolated support points**: the primitive is constant. -/
theorem const_of_isolated {Ψ : ℝ → ℝ} (hm : Monotone Ψ) (hc : Continuous Ψ) {u v : ℝ} (huv : u ≤ v)
    (hiso : ∀ x ∈ Icc u v, ∃ δ > 0, ∀ y ∈ Ioo u v, |y - x| < δ → InSupp Ψ y → y = x) :
    Ψ u = Ψ v := by
  have hmo : MonotoneOn (fun t => - Ψ t) (Icc u v) := by
    apply mono_of_local
    intro x hx
    obtain ⟨δ, hδ, hδx⟩ := hiso x hx
    refine ⟨δ, hδ, fun y z hy hz hyz h1 h2 => ?_⟩
    have := eq_of_supp_finite hm hc {x} hyz (fun w hw hs => by
      have := hδx w ⟨by linarith [hy.1, hw.1], by linarith [hz.2, hw.2]⟩ (by
        rw [abs_lt]; constructor <;> linarith [hw.1, hw.2]) hs
      simp [this])
    show -Ψ y ≤ -Ψ z; linarith
  have := hmo ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
  simp only at this
  linarith [hm huv]

lemma acc_le_two {T : Set ℝ} (hT : ∀ x ∈ T, x ≤ 2) {p : ℝ} (hp : Acc T p) : p ≤ 2 := by
  by_contra hlt; push Not at hlt
  obtain ⟨x, hx, -, hd⟩ := hp (p - 2) (by linarith)
  have := hT x hx
  rw [abs_lt] at hd; linarith

lemma acc_nonneg {T : Set ℝ} (hT : ∀ x ∈ T, 0 ≤ x) {p : ℝ} (hp : Acc T p) : 0 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨x, hx, -, hd⟩ := hp (-p) (by linarith)
  have := hT x hx
  rw [abs_lt] at hd; linarith

/-- Supremum of the accumulation points of `ZU`. -/
noncomputable def u0 (C : Cfg) : ℝ := sSup (insert 0 {p | Acc (ZU C) p})

/-- Infimum of the accumulation points of `ZV`. -/
noncomputable def w0 (C : Cfg) : ℝ := sInf (insert 2 {p | Acc (ZV C) p})

lemma bddU (C : Cfg) : BddAbove (insert 0 {p | Acc (ZU C) p}) := by
  refine ⟨2, ?_⟩
  rintro x (rfl | hx)
  · norm_num
  · exact acc_le_two (fun y (hy : y ∈ ZU C) => hy.2.2.1) hx

lemma bddV (C : Cfg) : BddBelow (insert 2 {p | Acc (ZV C) p}) := by
  refine ⟨0, ?_⟩
  rintro x (rfl | hx)
  · norm_num
  · exact acc_nonneg (fun y (hy : y ∈ ZV C) => hy.2.1) hx

lemma u0_nonneg (C : Cfg) : 0 ≤ u0 C := le_csSup (bddU C) (mem_insert _ _)

lemma u0_le_two (C : Cfg) : u0 C ≤ 2 := by
  apply csSup_le (insert_nonempty _ _)
  rintro x (rfl | hx)
  · norm_num
  · exact acc_le_two (fun y (hy : y ∈ ZU C) => hy.2.2.1) hx

lemma w0_le_two (C : Cfg) : w0 C ≤ 2 := csInf_le (bddV C) (mem_insert _ _)

lemma w0_nonneg (C : Cfg) : 0 ≤ w0 C := by
  apply le_csInf (insert_nonempty _ _)
  rintro x (rfl | hx)
  · norm_num
  · exact acc_nonneg (fun y (hy : y ∈ ZV C) => hy.2.1) hx

lemma not_accU {C : Cfg} {x : ℝ} (hx : u0 C < x) : ¬ Acc (ZU C) x := fun hacc =>
  absurd (le_csSup (bddU C) (mem_insert_of_mem _ hacc)) (not_le.2 hx)

lemma not_accV {C : Cfg} {x : ℝ} (hx : x < w0 C) : ¬ Acc (ZV C) x := fun hacc =>
  absurd (csInf_le (bddV C) (mem_insert_of_mem _ hacc)) (not_le.2 hx)

/-- Not an accumulation point: a punctured neighbourhood misses the set. -/
lemma isolated_of_not_acc {T : Set ℝ} {x : ℝ} (h : ¬ Acc T x) :
    ∃ δ > 0, ∀ y ∈ T, |y - x| < δ → y = x := by
  unfold Acc at h
  push Not at h
  obtain ⟨δ, hδ, hδx⟩ := h
  refine ⟨δ, hδ, fun y hy hyx => ?_⟩
  by_contra hne
  exact absurd (hδx y hy hne) (not_le.2 hyx)

namespace Setup

variable {C : Cfg} (h : Setup C)
include h

lemma gam_abs {x y : ℝ} (hxy : x ≤ y) : |gam C y - gam C x| ≤ y - x :=
  abs_le.2 ⟨le_gam C hxy, gam_le C hxy⟩

/-- **Two zero `U`-holes**: `gam` is periodic. -/
lemma pairU {a a' : ℝ} (ha : a ∈ ZU C) (ha' : a' ∈ ZU C) (hlt : a < a') {w : ℝ} (hw0 : 0 ≤ w)
    (hwa : w ≤ a) : gam C (w + (a' - a)) = gam C w := by
  obtain ⟨s, h0, h2, g⟩ := ha
  obtain ⟨s', h0', h2', g'⟩ := ha'
  have e1 := h.eqU s h0 h2 g (le_refl (0 : ℝ)) (show 0 ≤ a - w by linarith)
    (show a - w ≤ a by linarith)
  have e2 := h.eqU s' h0' h2' g' (le_refl (0 : ℝ)) (show 0 ≤ a - w by linarith)
    (show a - w ≤ a' by linarith)
  rw [show a - (a - w) = w by ring, sub_zero] at e1
  rw [show a' - (a - w) = w + (a' - a) by ring, sub_zero] at e2
  unfold gam at g g' ⊢
  linarith

/-- **Near an accumulation point of `ZU`, `gam` vanishes on the left.** -/
lemma zero_of_accU {p : ℝ} (hp : Acc (ZU C) p) {y : ℝ} (hy0 : 0 ≤ y) (hyp : y < p) :
    gam C y = 0 := by
  have key : ∀ δ, 0 < δ → δ < p - y → |gam C y| ≤ δ := by
    intro δ hδ hδp
    have fin : ∀ lo hi, lo ∈ ZU C → hi ∈ ZU C → lo < hi → y ≤ lo → hi - lo ≤ δ →
        |gam C y| ≤ δ := by
      intro lo hi hlo hhi hlt hylo hd
      have := small_of_periodic (g := gam C) (fun x y hxy => h.gam_abs hxy) (gam_zero C)
        (sub_pos.2 hlt) (fun w hw0 hw => h.pairU hlo hhi hlt hw0 hw) hy0 hylo
      linarith
    obtain ⟨a, ha, hap, had⟩ := hp (δ / 2) (by linarith)
    have hd0 : 0 < |a - p| := abs_pos.2 (sub_ne_zero.2 hap)
    obtain ⟨b, hb, -, hbd⟩ := hp |a - p| hd0
    have hab : a ≠ b := by
      intro e; rw [e] at hbd; exact lt_irrefl _ hbd
    have h1 := abs_lt.1 had
    have h2 := abs_lt.1 (hbd.trans had)
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact fin a b ha hb hlt (by linarith) (by linarith)
    · exact fin b a hb ha hlt (by linarith) (by linarith)
  apply abs_nonpos_iff.1
  apply le_of_forall_pos_le_add
  intro ε hε
  rcases lt_or_ge ε (p - y) with h1 | h1
  · have := key ε hε h1; linarith
  · have := key ((p - y) / 2) (by linarith) (by linarith); linarith

/-- `gam = 0` on `[0, u0]`. -/
lemma zero_upto_u0 {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ u0 C) : gam C y = 0 := by
  have lt : ∀ y, 0 ≤ y → y < u0 C → gam C y = 0 := by
    intro y hy0 hy
    obtain ⟨p, hp, hyp⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) hy
    rcases hp with rfl | hp
    · linarith
    · exact h.zero_of_accU hp hy0 hyp
  rcases hy.lt_or_eq with hlt | rfl
  · exact lt y hy0 hlt
  · rcases hy0.lt_or_eq with hpos | h0
    · exact zero_of_left (fun x y hxy => h.gam_abs hxy) hpos
        (fun y h1 h2 => lt y h1.le h2)
    · rw [← h0]; exact gam_zero C

lemma ZV_refl {v : ℝ} (hv : v ∈ ZV C) : 2 - v ∈ ZU (C.refl 2 2) := by
  obtain ⟨s, h0, h2, g⟩ := hv
  refine ⟨(inSupp_refl C _).2 (by rwa [show 4 - (2 - v) = 2 + v by ring]), by linarith,
    by linarith, ?_⟩
  rw [h.gam_refl, show 2 - (2 - v) = v by ring, g, neg_zero]

lemma ZU_refl {u : ℝ} (hu : u ∈ ZU C) : 2 - u ∈ ZV (C.refl 2 2) := by
  obtain ⟨s, h0, h2, g⟩ := hu
  refine ⟨(inSupp_refl C _).2 (by rwa [show 4 - (2 + (2 - u)) = u by ring]), by linarith,
    by linarith, ?_⟩
  rw [h.gam_refl, show 2 - (2 - u) = u by ring, g, neg_zero]

lemma acc_refl {p : ℝ} (hp : Acc (ZV C) p) : Acc (ZU (C.refl 2 2)) (2 - p) := by
  intro δ hδ
  obtain ⟨x, hx, hxp, hd⟩ := hp δ hδ
  refine ⟨2 - x, h.ZV_refl hx, fun e => hxp (by linarith), ?_⟩
  rw [show 2 - x - (2 - p) = -(x - p) by ring, abs_neg]; exact hd

/-- **Near an accumulation point of `ZV`, `gam` vanishes on the right.** -/
lemma zero_of_accV {p : ℝ} (hp : Acc (ZV C) p) {y : ℝ} (hpy : p < y) (hy2 : y ≤ 2) :
    gam C y = 0 := by
  have := h.refl.zero_of_accU (h.acc_refl hp) (show 0 ≤ 2 - y by linarith) (by linarith)
  rw [h.gam_refl, show 2 - (2 - y) = y by ring] at this
  linarith

/-- `gam = 0` on `[w0, 2]`. -/
lemma zero_from_w0 {y : ℝ} (hy : w0 C ≤ y) (hy2 : y ≤ 2) : gam C y = 0 := by
  have gt : ∀ y, w0 C < y → y ≤ 2 → gam C y = 0 := by
    intro y hy hy2
    obtain ⟨p, hp, hpy⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hy
    rcases hp with rfl | hp
    · linarith
    · exact h.zero_of_accV hp hpy hy2
  rcases hy.lt_or_eq with hlt | rfl
  · exact gt y hlt hy2
  · rcases hy2.lt_or_eq with hlt2 | h2
    · exact zero_of_right (fun x y hxy => h.gam_abs hxy) hlt2
        (fun y h1 h2 => gt y h1 h2.le)
    · rw [h2]; exact h.gam_two

end Setup

end EqAbs

end BridgePlan.Above
