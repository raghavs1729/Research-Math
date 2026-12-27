import P.Bridge.HalfB.TwoI

/-!
# Block `HalfB`: Lemma w8b-twosides, case (d)

`q = −1`, `ΣP = 0`, all counts `h`. `d_reduce`: every `s ∈ F_V` is `< m_V = 2h − β'_V`; at most one
`H` is not an interval; if all are, the tips are common interval tips (excluded by (a)); otherwise,
with `H_X` the exception, `β'_Y = β'_Z = 0`, all `d_V = h − 1`, `L_Y = L_Z`, `e_Y = 0`.
`interior_eq`: then `V_Y = V_Z` on the interior: if `X` has outliers (`d1`), the slack positions of the
pairs `(X, Z)` and `(X, Y)` are the same set; otherwise (`d2`) the clusters of `Y` and `Z` give the same
`Jo − [0, h − 1]`, hence the same clusters, hence the same holes.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity HalfAI

namespace Config

variable {p : ℕ} {K : Config p}

/-- **Case (d), counting**. -/
theorem d_reduce {N : ℤ} (hw : K.Window N) (hn : 0 ≤ N) (hq1 : K.q = -1)
    (hP0 : ∀ V, K.P N V = 0) {h : ℤ} (hh : ∀ V, K.h N V = h) (h2 : 2 ≤ h)
    (hbet : ∀ V, 0 ≤ K.bet N V) (heps : ∀ V, 0 ≤ K.eps N V) (he : ∀ V, 0 ≤ K.e V)
    (hFN : ∀ V, ∀ s ∈ K.FF N V, s ≤ N) :
    CommonProg K N 1 ∨ ∃ X, (∀ v, v ∈ K.H N (j3 X) ↔ 0 ≤ v ∧ v ≤ h - 1) ∧
      (∀ v, v ∈ K.H N (k3 X) ↔ 0 ≤ v ∧ v ≤ h - 1) ∧ (∀ V, K.d N V = h - 1) ∧
      K.L (j3 X) = K.L (k3 X) ∧ K.e (j3 X) = 0 := by
  have hPt : K.Ptot N = 0 := by unfold Ptot; rw [hP0 0, hP0 1, hP0 2]; rfl
  have hm : ∀ V, K.m V = 2 * h - K.bet N V := by
    intro V
    have := oA hw V
    rw [hP0, hPt, hh, hq1] at this
    have e : K.m V = K.D V - K.q := rfl
    rw [e, hq1]; linarith
  have hlt : ∀ V, ∀ s ∈ K.FF N V, s < 2 * h - K.bet N V := fun V s hs => by
    rw [← hm]; exact FF_lt_m (hP0 V) (hFN V) hs
  have io : ∀ V, (∀ v, v ∈ K.H N V ↔ 0 ≤ v ∧ v ≤ h - 1) ∨ ∃ v ∈ K.H N V, h ≤ v := by
    intro V; have := interval_or (n := N) (K := K) V; rw [hh] at this; exact this
  -- two non-intervals are impossible
  have two : ∀ X, (∃ v ∈ K.H N (j3 X), h ≤ v) → (∃ v ∈ K.H N (k3 X), h ≤ v) → False := by
    rintro X ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    have := hlt X (a + b) (mem_add.2 ⟨a, ha, b, hb, rfl⟩)
    have := hbet X; omega
  -- one non-interval
  have one : ∀ X, (∃ v ∈ K.H N X, h ≤ v) → (∀ v, v ∈ K.H N (j3 X) ↔ 0 ≤ v ∧ v ≤ h - 1) →
      (∀ v, v ∈ K.H N (k3 X) ↔ 0 ≤ v ∧ v ≤ h - 1) →
      ∃ X, (∀ v, v ∈ K.H N (j3 X) ↔ 0 ≤ v ∧ v ≤ h - 1) ∧
        (∀ v, v ∈ K.H N (k3 X) ↔ 0 ≤ v ∧ v ≤ h - 1) ∧ (∀ V, K.d N V = h - 1) ∧
        K.L (j3 X) = K.L (k3 X) ∧ K.e (j3 X) = 0 := by
    rintro X ⟨a, ha, ha'⟩ hY hZ
    have hY1 : h - 1 ∈ K.H N (j3 X) := (hY _).2 ⟨by omega, le_refl _⟩
    have hZ1 : h - 1 ∈ K.H N (k3 X) := (hZ _).2 ⟨by omega, le_refl _⟩
    have fY : h - 1 + a ∈ K.FF N (j3 X) := by
      unfold FF; rw [j3_k3, k3_j3]; exact mem_add.2 ⟨h - 1, hZ1, a, ha, rfl⟩
    have fZ : a + (h - 1) ∈ K.FF N (k3 X) := by
      unfold FF; rw [j3_k3', k3_k3]; exact mem_add.2 ⟨a, ha, h - 1, hY1, rfl⟩
    have bY := hlt _ _ fY; have bZ := hlt _ _ fZ
    have b0Y : K.bet N (j3 X) = 0 := by have := hbet (j3 X); omega
    have b0Z : K.bet N (k3 X) = 0 := by have := hbet (k3 X); omega
    have eY : K.bet N (j3 X) = K.e (j3 X) + K.eps N (k3 X) + K.eps N X := by
      show K.e (j3 X) + K.eps N (j3 (j3 X)) + K.eps N (k3 (j3 X)) = _; rw [j3_k3, k3_j3]
    have eZ : K.bet N (k3 X) = K.e (k3 X) + K.eps N X + K.eps N (j3 X) := by
      show K.e (k3 X) + K.eps N (j3 (k3 X)) + K.eps N (k3 (k3 X)) = _; rw [j3_k3', k3_k3]
    have := he (j3 X); have := he (k3 X)
    have := heps X; have := heps (j3 X); have := heps (k3 X)
    have hE0 : ∀ V, K.eps N V = 0 := by
      intro V
      have : V = X ∨ V = j3 X ∨ V = k3 X := by fin_cases V <;> fin_cases X <;> simp [j3, k3]
      rcases this with rfl | rfl | rfl <;> omega
    refine ⟨X, hY, hZ, fun V => ?_, ?_, by omega⟩
    · have := hE0 V; unfold eps at this; rw [hh] at this; omega
    · have mY := hm (j3 X); have mZ := hm (k3 X)
      have dY : K.D (j3 X) = K.L (k3 X) + K.L X - p := by
        show K.L (j3 (j3 X)) + K.L (k3 (j3 X)) - p = _; rw [j3_k3, k3_j3]
      have dZ : K.D (k3 X) = K.L X + K.L (j3 X) - p := by
        show K.L (j3 (k3 X)) + K.L (k3 (k3 X)) - p = _; rw [j3_k3', k3_k3]
      have e1 : K.m (j3 X) = K.D (j3 X) - K.q := rfl
      have e2 : K.m (k3 X) = K.D (k3 X) - K.q := rfl
      omega
  rcases io 0 with i0 | i0 <;> rcases io 1 with i1 | i1 <;> rcases io 2 with i2 | i2
  · left
    intro V v
    rw [hh, one_mul]
    have : (1 : ℤ) ∣ v := one_dvd v
    have hV : V = 0 ∨ V = 1 ∨ V = 2 := by fin_cases V <;> simp
    rcases hV with rfl | rfl | rfl
    · rw [i0]; tauto
    · rw [i1]; tauto
    · rw [i2]; tauto
  · exact Or.inr (one 2 i2 i0 i1)
  · exact Or.inr (one 1 i1 i2 i0)
  · exact absurd (two 0 i1 i2) id
  · exact Or.inr (one 0 i0 i1 i2)
  · exact absurd (two 1 i2 i0) id
  · exact absurd (two 2 i0 i1) id
  · exact absurd (two 0 i1 i2) id

end Config

namespace Two

variable {p : ℕ} {c : LiftCfg p} {w : ℤ} {m : ℕ}

/-- Membership in `Dset`. -/
theorem mem_Dset' {K : Config p} {n : ℤ} {a b : Fin 3} {u : ℤ} :
    u ∈ K.Dset n a b ↔ u ∈ K.J n ∧ u ∉ K.V n a ∧ K.Qs - u ∉ K.V n b := by
  simp only [Config.Dset, mem_filter]

theorem V_sub_J {K : Config p} {n : ℤ} {a : Fin 3} {u : ℤ} (hu : u ∈ K.V n a) : u ∈ K.J n :=
  (mem_filter.1 hu).2

/-- A slack set equal to a `Dset` by counting. -/
theorem TS.slack_eq [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z)
    (hXZ : X ≠ Z) (hY : ∃ y, IsOut c w Y y)
    (hd : c.toConfig.d (Out.tsN c w) X ≤ c.toConfig.h (Out.tsN c w) X - 1) :
    slackT c w Y (c.toConfig.H (Out.tsN c w) X) = c.toConfig.Dset (Out.tsN c w) Y Z := by
  have hs := hT.slack_sub h hl hXY hYZ hXZ
  have hc := (hT.slack_card h hl (X := X) hY).2
  have hD := c.toConfig.card_D (Out.tsN c w) hXY hYZ hXZ
  apply eq_of_subset_of_card_le hs
  rw [card_slackT]
  have : ((c.toConfig.Dset (Out.tsN c w) Y Z).card : ℤ) ≤ (holes c w Y (c.toConfig.H (Out.tsN c w) X)).card := by
    omega
  exact_mod_cast this

/-- **Case (d1)**: `X` has outliers. -/
theorem TS.d1 [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z)
    (hXZ : X ≠ Z) (hX : ∃ y, IsOut c w X y)
    (hHYZ : c.toConfig.H (Out.tsN c w) Y = c.toConfig.H (Out.tsN c w) Z)
    (hdY : c.toConfig.d (Out.tsN c w) Y ≤ c.toConfig.h (Out.tsN c w) Y - 1)
    (hdZ : c.toConfig.d (Out.tsN c w) Z ≤ c.toConfig.h (Out.tsN c w) Z - 1) :
    ∀ u ∈ c.toConfig.J (Out.tsN c w), u ∈ c.toConfig.V (Out.tsN c w) Y ↔
      u ∈ c.toConfig.V (Out.tsN c w) Z := by
  have e1 := hT.slack_eq h hl (X := Y) (Y := X) (Z := Z) (Ne.symm hXY) hXZ hYZ hX hdY
  have e2 := hT.slack_eq h hl (X := Z) (Y := X) (Z := Y) (Ne.symm hXZ) hXY (Ne.symm hYZ) hX hdZ
  rw [hHYZ, e2] at e1
  intro u hu
  have hw' : c.toConfig.Qs - u ∈ c.toConfig.J (Out.tsN c w) := by
    simp only [Config.J, mem_Icc] at hu ⊢; omega
  have hu' : c.toConfig.Qs - (c.toConfig.Qs - u) = u := by ring
  by_cases hX' : c.toConfig.Qs - u ∈ c.toConfig.V (Out.tsN c w) X
  · have a := Config.V_disj hXY hX'; have b := Config.V_disj hXZ hX'
    rw [hu'] at a b; tauto
  · have := congrArg (fun T => c.toConfig.Qs - u ∈ T) e1
    simp only [mem_Dset', hu'] at this
    tauto

/-- `Jo Y − H ⊆ Jo Z − H` in the situation of case (d2). -/
theorem TS.d2_sub [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hL : c.L Y = c.L Z) {H : Finset ℤ} (hH : ∀ v ∈ H, 0 ≤ v ∧ v ≤ w) (h0 : (0 : ℤ) ∈ H)
    (eY : slackT c w Y H = c.toConfig.Dset (Out.tsN c w) Y X)
    (eZ : slackT c w Z H = c.toConfig.Dset (Out.tsN c w) Z X) :
    Jo c w Y + H.image (fun v => -v) ⊆ Jo c w Z + H.image (fun v => -v) := by
  set K := c.toConfig with hK
  set N := Out.tsN c w with hN
  intro u hu
  obtain ⟨hreg, hJ⟩ := hT.mem_sub h hl hH hu
  have hw0 := hT.w0
  have hLY : K.L Y = c.L Y := rfl
  have hLZ : K.L Z = c.L Z := rfl
  have u0 : 0 ≤ u := by have := hreg.1; have : (0 : ℤ) ≤ p := by positivity
                        omega
  have uL : u ≤ c.L Y := by have := hreg.2; omega
  -- the deficit of `u` is in `K`
  have kd : K.Qs - (K.L Y - u) ∉ K.V N X := by
    by_cases huY : u ∈ c.S Y
    · have hv : K.L Y - u ∈ K.V N Y := (Config.mem_V_iff u0 uL hJ).2 huY
      exact Config.V_disj (Ne.symm hXY) hv
    · have : K.L Y - u ∈ slackT c w Y H :=
        mem_image.2 ⟨u, mem_filter.2 ⟨hu, huY⟩, rfl⟩
      rw [eY] at this
      exact (mem_Dset'.1 this).2.2
  by_cases huZ : u ∈ c.S Z
  · exact mem_add.2 ⟨u, mem_Jo.2 ⟨huZ, hreg.1, by rw [← hL]; exact hreg.2⟩, -0,
      mem_image.2 ⟨0, h0, rfl⟩, by ring⟩
  · have hD : K.L Z - u ∈ K.Dset N Z X := by
      refine mem_Dset'.2 ⟨?_, ?_, ?_⟩
      · rw [hLZ, ← hL]; exact hJ
      · rw [Config.mem_V_iff u0 (by rw [hLZ, ← hL]; exact uL) (by rw [hLZ, ← hL]; exact hJ)]
        exact huZ
      · rw [hLZ, ← hL]; exact kd
    rw [← eZ] at hD
    obtain ⟨u', hu', e⟩ := mem_image.1 hD
    have : u' = u := by
      have : c.L Z - u' = c.L Z - u := e
      linarith
    rw [← this]; exact (mem_filter.1 hu').1

/-- `V_Y` from the slack positions of `(Y, X)`. -/
theorem charV {K : Config p} {n : ℤ} {X Y : Fin 3} (hYX : Y ≠ X) {u : ℤ} (hu : u ∈ K.J n) :
    u ∈ K.V n Y ↔ K.Qs - u ∉ K.V n X ∧ u ∉ K.Dset n Y X := by
  constructor
  · intro hv
    exact ⟨Config.V_disj hYX hv, fun hd => (mem_Dset'.1 hd).2.1 hv⟩
  · rintro ⟨a, b⟩
    by_contra hv
    exact b (mem_Dset'.2 ⟨hu, hv, a⟩)

/-- **Case (d2)**: `Y` and `Z` have outliers, with interval tips `[0, h − 1]`, `d_Y = d_Z = h − 1`
and `L_Y = L_Z`. -/
theorem TS.d2 [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z)
    (hXZ : X ≠ Z) (hY : ∃ y, IsOut c w Y y) (hZ : ∃ y, IsOut c w Z y) {hh : ℤ} (h2 : 2 ≤ hh)
    (hHYZ : c.toConfig.H (Out.tsN c w) Y = c.toConfig.H (Out.tsN c w) Z)
    (hHi : ∀ v, v ∈ c.toConfig.H (Out.tsN c w) Y ↔ 0 ≤ v ∧ v ≤ hh - 1)
    (hhY : c.toConfig.h (Out.tsN c w) Y = hh) (hhZ : c.toConfig.h (Out.tsN c w) Z = hh)
    (hdY : c.toConfig.d (Out.tsN c w) Y = hh - 1) (hdZ : c.toConfig.d (Out.tsN c w) Z = hh - 1)
    (hL : c.L Y = c.L Z) :
    ∀ u ∈ c.toConfig.J (Out.tsN c w), u ∈ c.toConfig.V (Out.tsN c w) Y ↔
      u ∈ c.toConfig.V (Out.tsN c w) Z := by
  classical
  set K := c.toConfig with hK
  set N := Out.tsN c w with hN
  set H := K.H N Y with hHdef
  have hN0 : 0 ≤ N := by have := hT.w0; have := hT.W1; simp only [hN, Out.tsN]; omega
  have hHw : ∀ v ∈ H, 0 ≤ v ∧ v ≤ w := fun v hv =>
    ⟨Config.H_nonneg hv, Out.H_le_w hT.m1 hT.good hT.w0 hT.size Y hv⟩
  have h0 : (0 : ℤ) ∈ H := Config.zero_mem_H hN0 Y
  have eY : slackT c w Y H = K.Dset N Y X := by
    have := hT.slack_eq h hl (X := Z) (Y := Y) (Z := X) (Ne.symm hYZ) (Ne.symm hXY) (Ne.symm hXZ) hY
      (by rw [hdZ, hhZ])
    rwa [← hHYZ] at this
  have eZ : slackT c w Z H = K.Dset N Z X :=
    hT.slack_eq h hl (X := Y) (Y := Z) (Z := X) hYZ (Ne.symm hXZ) (Ne.symm hXY) hZ (by rw [hdY, hhY])
  have hM : Jo c w Y + H.image (fun v => -v) = Jo c w Z + H.image (fun v => -v) :=
    subset_antisymm (hT.d2_sub h hl hXY hXZ hL hHw h0 eY eZ)
      (hT.d2_sub h hl hXZ hXY hL.symm hHw h0 eZ eY)
  -- the counts
  have cY := (hT.slack_card h hl (X := Z) hY).1
  rw [← hHYZ] at cY
  have cZ := (hT.slack_card h hl (X := Y) hZ).1
  have dY : ((holes c w Y H).card : ℤ) = hh - 1 := by
    rw [← card_slackT, eY, K.card_D N (Ne.symm hYZ) (Ne.symm hXY) (Ne.symm hXZ), hdZ]
  have dZ : ((holes c w Z H).card : ℤ) = hh - 1 := by
    rw [← card_slackT, eZ, K.card_D N hYZ (Ne.symm hXZ) (Ne.symm hXY), hdY]
  have hHn : H.image (fun v => -v) = Icc (-(hh - 1)) 0 := by
    ext v
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩; have := (hHi a).1 ha; omega
    · intro hv; exact ⟨-v, (hHi _).2 ⟨by omega, by omega⟩, by ring⟩
  rw [hHn] at hM cY cZ
  have hJY : (Jo c w Y).Nonempty := by obtain ⟨y, hy⟩ := hY; exact ⟨y, mem_Jo.2 hy⟩
  have hJZ : (Jo c w Z).Nonempty := by obtain ⟨y, hy⟩ := hZ; exact ⟨y, mem_Jo.2 hy⟩
  have eJ : Jo c w Y = Jo c w Z :=
    Config.eq_of_sub_eq hJY hJZ (k := hh - 1) (by omega) (by rw [cY, dY]) (by rw [cZ, dZ]) hM
  -- the holes agree
  have eH : holes c w Y H = holes c w Z H := by
    ext u
    simp only [holes, mem_filter]
    rw [show Jo c w Z + H.image (fun v => -v) = Jo c w Y + H.image (fun v => -v) by
      first | exact hM.symm | (rw [hHn]; exact hM.symm)]
    constructor
    · rintro ⟨hu, huS⟩
      refine ⟨hu, fun huZ => huS ?_⟩
      have hreg := (hT.mem_sub h hl hHw hu).1
      have : u ∈ Jo c w Z := mem_Jo.2 ⟨huZ, hreg.1, by rw [← hL]; exact hreg.2⟩
      rw [← eJ] at this; exact (mem_Jo.1 this).1
    · rintro ⟨hu, huS⟩
      refine ⟨hu, fun huY => huS ?_⟩
      have hreg := (hT.mem_sub h hl hHw hu).1
      have : u ∈ Jo c w Y := mem_Jo.2 ⟨huY, hreg.1, hreg.2⟩
      rw [eJ] at this; exact (mem_Jo.1 this).1
  have eD : K.Dset N Y X = K.Dset N Z X := by
    rw [← eY, ← eZ]; unfold slackT; rw [eH, hL]
  intro u hu
  rw [charV (Ne.symm hXY) hu, charV (Ne.symm hXZ) hu, eD]

end Two

end BridgePlan.HalfB
