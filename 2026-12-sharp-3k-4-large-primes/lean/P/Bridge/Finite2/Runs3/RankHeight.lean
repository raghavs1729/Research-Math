import P.Bridge.Finite2.Runs3.Rank

/-!
# The height of a rank deficiency, and the contradiction (Lemma `w9-rank`)
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity

variable {p : ℕ} [Fact p.Prime]

section

variable {W X Y : Finset (ZMod p)} {γ α β : ℕ} (RW : RunLift W γ) (RX : RunLift X α)
  (RY : RunLift Y β) (hγ : 0 < γ) (d : List ℤ)

open Classical in
/-- `f(x) = p u_j - D x̃`. -/
noncomputable def fH (x : ZMod p) : ℚ :=
  if hx : x ∈ X then
    ((p * uF RW RX RY hγ d (RX.exists_lift hx).choose_spec.choose - Dsum γ d * (RX.exists_lift hx).choose : ℤ) : ℚ)
  else 0

open Classical in
/-- `g(y) = p v_l - D ỹ`. -/
noncomputable def gH (y : ZMod p) : ℚ :=
  if hy : y ∈ Y then
    ((p * vF RW RX RY hγ d (RY.exists_lift hy).choose_spec.choose - Dsum γ d * (RY.exists_lift hy).choose : ℤ) : ℚ)
  else 0

theorem fH_eq {x : ZMod p} (hx : x ∈ X) {n j : ℤ} (hn : (n : ZMod p) = x) (h1 : RX.S j ≤ n)
    (h2 : n < RX.S j + RX.L j) :
    fH RW RX RY hγ d x = ((p * uF RW RX RY hγ d j - Dsum γ d * n : ℤ) : ℚ) := by
  unfold fH
  rw [dif_pos hx]
  obtain ⟨hc, ha, hb⟩ := (RX.exists_lift hx).choose_spec.choose_spec
  obtain ⟨q, hq, hj⟩ := lift_shift RX (hc.trans hn.symm) ha hb h1 h2
  rw [hq, hj, uF_mul]
  push_cast; ring

theorem gH_eq {y : ZMod p} (hy : y ∈ Y) {n l : ℤ} (hn : (n : ZMod p) = y) (h1 : RY.S l ≤ n)
    (h2 : n < RY.S l + RY.L l) :
    gH RW RX RY hγ d y = ((p * vF RW RX RY hγ d l - Dsum γ d * n : ℤ) : ℚ) := by
  unfold gH
  rw [dif_pos hy]
  obtain ⟨hc, ha, hb⟩ := (RY.exists_lift hy).choose_spec.choose_spec
  obtain ⟨q, hq, hl⟩ := lift_shift RY (hc.trans hn.symm) ha hb h1 h2
  rw [hq, hl, vF_mul]
  push_cast; ring

variable (hav : ∀ x ∈ X, ∀ y ∈ Y, x + y ∉ W)
include hav

/-- The gap index of a sum of points of runs `j`, `l`. -/
theorem ipos_sum {j l n m : ℤ} (h1 : RX.S j ≤ n) (h2 : n < RX.S j + RX.L j) (h3 : RY.S l ≤ m)
    (h4 : m < RY.S l + RY.L l) : RW.ipos hγ (n + m) = gtab RW RX RY hγ j l := by
  have hlo := gtab_lo RW RX RY hγ hav j l
  have hhi := gtab_hi RW RX RY hγ hav j l
  apply RW.ipos_eq hγ
  · have := RW.pos (gtab RW RX RY hγ j l - 1); omega
  · omega

variable (hα : 0 < α) (hβ : 0 < β)
  (hmix : ∀ j : ℕ, j < α → ∀ l : ℕ, l < β →
    Hd γ d (gtab RW RX RY hγ j l) = Hd γ d (gtab RW RX RY hγ j 0) + Hd γ d (gtab RW RX RY hγ 0 l) -
      Hd γ d (gtab RW RX RY hγ 0 0))
include hα hβ hmix

/-- **The height is additive.** -/
theorem height_additive :
    ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, x + y = x' + y' →
      fH RW RX RY hγ d x + gH RW RX RY hγ d y = fH RW RX RY hγ d x' + gH RW RX RY hγ d y' := by
  intro x hx x' hx' y hy y' hy' e
  obtain ⟨n, j, hn, h1, h2⟩ := RX.exists_lift hx
  obtain ⟨n', j', hn', h1', h2'⟩ := RX.exists_lift hx'
  obtain ⟨m, l, hm, h3, h4⟩ := RY.exists_lift hy
  obtain ⟨m', l', hm', h3', h4'⟩ := RY.exists_lift hy'
  rw [fH_eq RW RX RY hγ d hx hn h1 h2, fH_eq RW RX RY hγ d hx' hn' h1' h2',
    gH_eq RW RX RY hγ d hy hm h3 h4, gH_eq RW RX RY hγ d hy' hm' h3' h4']
  have hc : ((n + m : ℤ) : ZMod p) = ((n' + m' : ℤ) : ZMod p) := by push_cast; rw [hn, hm, hn', hm', e]
  obtain ⟨k, hk⟩ := dvd_of_cast_eq hc.symm
  have i1 := ipos_sum RW RX RY hγ hav h1 h2 h3 h4
  have i2 := ipos_sum RW RX RY hγ hav h1' h2' h3' h4'
  rw [hk, RW.ipos_add_mul, i1] at i2
  have s1 := sep RW RX RY hγ d hα hβ hmix j l
  have s2 := sep RW RX RY hγ d hα hβ hmix j' l'
  rw [← i2, Hd_add_mul hγ] at s2
  have : p * uF RW RX RY hγ d j - Dsum γ d * n + (p * vF RW RX RY hγ d l - Dsum γ d * m) =
      p * uF RW RX RY hγ d j' - Dsum γ d * n' + (p * vF RW RX RY hγ d l' - Dsum γ d * m') := by
    have : n' + m' = n + m + p * k := hk
    linear_combination (p : ℤ) * (s2 - s1) + Dsum γ d * this
  exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) this

end

/-- **Lemma `w9-rank`**: a rank deficiency with a nonconstant height contradicts `rigid_rational`. -/
theorem rank_contra (hR : RigidH) {Z X Y : Finset (ZMod p)} (hZ : Extremal Z X Y) (hr : 1 ≤ trioR Z X Y)
    {W : Finset (ZMod p)} {γ α β : ℕ} (RW : RunLift W γ) (RX : RunLift X α) (RY : RunLift Y β)
    (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) (hav : ∀ x ∈ X, ∀ y ∈ Y, x + y ∉ W) (d : List ℤ)
    (hmix : ∀ j : ℕ, j < α → ∀ l : ℕ, l < β →
      Hd γ d (gtab RW RX RY hγ j l) = Hd γ d (gtab RW RX RY hγ j 0) + Hd γ d (gtab RW RX RY hγ 0 l) -
        Hd γ d (gtab RW RX RY hγ 0 0))
    (hd : ∃ k : ℕ, k < γ ∧ d.getD k 0 ≠ 0)
    (hnc : (Dsum γ d ≠ 0 ∧ |Dsum γ d| < p ∧ 2 ≤ X.card) ∨ (Dsum γ d ≠ 0 ∧ ∃ l, 2 ≤ RY.L l) ∨
      (Dsum γ d = 0 ∧ ∀ k : ℕ, k < γ → ∃ j l : ℤ, gtab RW RX RY hγ j l % γ = k)) : False := by
  obtain ⟨hfc, hgc⟩ := hR p Z X Y hZ hr (fH RW RX RY hγ d) (gH RW RX RY hγ d)
    (height_additive RW RX RY hγ d hav hα hβ hmix)
  rcases hnc with ⟨hD, hDp, hX2⟩ | ⟨hD, l, hl⟩ | ⟨hD, hall⟩
  · obtain ⟨x, hx, x', hx', hne⟩ := one_lt_card.1 (by omega : 1 < X.card)
    obtain ⟨n, j, hn, h1, h2⟩ := RX.exists_lift hx
    obtain ⟨n', j', hn', h1', h2'⟩ := RX.exists_lift hx'
    have e := hfc x hx x' hx'
    rw [fH_eq RW RX RY hγ d hx hn h1 h2, fH_eq RW RX RY hγ d hx' hn' h1' h2'] at e
    have e' : Dsum γ d * (n - n') = p * (uF RW RX RY hγ d j - uF RW RX RY hγ d j') := by
      have := (Int.cast_inj (α := ℚ)).1 e; linarith
    have hpd : (p : ℤ) ∣ Dsum γ d * (n - n') := ⟨_, e'⟩
    rcases (Int.Prime.dvd_mul' (Fact.out : p.Prime) hpd) with h | h
    · obtain ⟨t, ht⟩ := h
      rcases eq_or_ne t 0 with rfl | ht0
      · simp at ht; exact hD ht
      · have h1 : 1 ≤ |t| := Int.one_le_abs ht0
        have h2 : |Dsum γ d| = p * |t| := by
          rw [ht, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ p)]
        nlinarith
    · apply hne
      rw [← hn, ← hn']
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (by
        obtain ⟨t, ht⟩ := h; exact ⟨-t, by linarith⟩)
  · have hy := RY.S_mem l
    have hy' : (((RY.S l + 1 : ℤ)) : ZMod p) ∈ Y := (RY.mem _).2 ⟨l, by omega, by omega⟩
    have e := hgc _ hy _ hy'
    rw [gH_eq RW RX RY hγ d hy rfl le_rfl (by have := RY.pos l; omega),
      gH_eq RW RX RY hγ d (n := RY.S l + 1) (l := l) hy' rfl (by omega) (by omega)] at e
    have := (Int.cast_inj (α := ℚ)).1 e
    apply hD; linear_combination this
  · obtain ⟨k₀, hk₀, hdk⟩ := hd
    have hper : ∀ n q : ℤ, Hd γ d (n + γ * q) = Hd γ d n := fun n q => by
      rw [Hd_add_mul hγ, hD, zero_mul, add_zero]
    have hmod : ∀ n : ℤ, Hd γ d n = Hd γ d (n % γ) := fun n => by
      have e := Int.emod_add_ediv_mul n γ
      conv_lhs => rw [← e, mul_comm]
      exact hper _ _
    obtain ⟨j₁, l₁, e₁⟩ := hall k₀ hk₀
    obtain ⟨j₂, l₂, e₂⟩ := hall ((k₀ + 1) % γ) (Nat.mod_lt _ hγ)
    have hH : Hd γ d (gtab RW RX RY hγ j₁ l₁) ≠ Hd γ d (gtab RW RX RY hγ j₂ l₂) := by
      rw [hmod (gtab RW RX RY hγ j₁ l₁), hmod (gtab RW RX RY hγ j₂ l₂), e₁, e₂]
      intro hc
      have hs := Hd_succ hγ d k₀ hk₀
      have : Hd γ d (((k₀ + 1) % γ : ℕ) : ℤ) = Hd γ d ((k₀ : ℤ) + 1) := by
        rw [hmod ((k₀ : ℤ) + 1)]; congr 1
      rw [this] at hc
      exact hdk (by linarith)
    have hx1 := RX.S_mem j₁; have hx2 := RX.S_mem j₂
    have hy1 := RY.S_mem l₁; have hy2 := RY.S_mem l₂
    have ef := hfc _ hx1 _ hx2
    have eg := hgc _ hy1 _ hy2
    rw [fH_eq RW RX RY hγ d hx1 rfl le_rfl (by have := RX.pos j₁; omega),
      fH_eq RW RX RY hγ d hx2 rfl le_rfl (by have := RX.pos j₂; omega)] at ef
    rw [gH_eq RW RX RY hγ d hy1 rfl le_rfl (by have := RY.pos l₁; omega),
      gH_eq RW RX RY hγ d hy2 rfl le_rfl (by have := RY.pos l₂; omega)] at eg
    have ef' := (Int.cast_inj (α := ℚ)).1 ef
    have eg' := (Int.cast_inj (α := ℚ)).1 eg
    rw [hD] at ef' eg'
    have s1 := sep RW RX RY hγ d hα hβ hmix j₁ l₁
    have s2 := sep RW RX RY hγ d hα hβ hmix j₂ l₂
    have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    apply hH
    rw [s1, s2]
    have h1 : uF RW RX RY hγ d j₁ = uF RW RX RY hγ d j₂ := by
      have := mul_left_cancel₀ hp0.ne' (by linarith : (p : ℤ) * uF RW RX RY hγ d j₁ = p * uF RW RX RY hγ d j₂)
      exact this
    have h2 : vF RW RX RY hγ d l₁ = vF RW RX RY hγ d l₂ :=
      mul_left_cancel₀ hp0.ne' (by linarith : (p : ℤ) * vF RW RX RY hγ d l₁ = p * vF RW RX RY hγ d l₂)
    rw [h1, h2]

end BridgePlan.Finite2
