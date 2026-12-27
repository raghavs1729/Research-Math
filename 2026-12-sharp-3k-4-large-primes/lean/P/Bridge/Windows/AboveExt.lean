import P.Bridge.Windows.AboveEdge

/-!
# Above four: Lemma pe56 and Lemma exterior (w5 `lem:pe56`, `lem:exterior`)

Notation: `σ = S(D) - S(0)`, `E = 3 - σ` (exterior mass), `Δ_A = 2 - a`, `g = L - D`,
`C(x) = 2F_B(x) - x`.
* `pe56`: for `-d ∈ A_*`, `0 < d ≤ b`: `C(d) ≥ -Δ_A + 2E` or `d - F_B(d) ≤ Δ_A - E`.
* `ext_mid`: no point `-d ∈ A_*` with `g ≤ d ≤ b`.
* `ext_small`: a point `-d ∈ A_*` with `0 < d < g` has `d ≤ Δ_A` and `F_B(d) ≤ E`.
* `exterior`: every point of `A_*` is, modulo `L`, in `[0,a]`, or `-d` with `0 < d ≤ Δ_A`,
  `F_B(d) ≤ E`, or `a + d` with `0 < d ≤ Δ_A`, `B(b) - B(b-d) ≤ E`.
-/

open Set

namespace BridgePlan.Above

namespace Kept

variable {C : Cfg} {a b : ℝ} (h : Kept C a b)
include h

/-- `s = f_B + J_B` on `[0, z]`. -/
lemma S_eq_on_z {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htz : t ≤ zU C (a + b)) :
    C.S t - C.S s = (C.B t - C.B s) + (PJA C.swap b a t - PJA C.swap b a s) := by
  obtain ⟨z0, zh, -, -⟩ := h.zU_props
  obtain ⟨w0, wh, -, -⟩ := h.wV_props
  obtain ⟨e1, e2⟩ := h.edge
  have ma := min_le_left a b; have mb := min_le_right a b
  rw [PJA_swap, PJA_swap]
  have f1 : PV C (a + b) (b - s) = PV C (a + b) b := h.PV_flat (by linarith) (by linarith)
  have f2 : PV C (a + b) (b - t) = PV C (a + b) b := h.PV_flat (by linarith) (by linarith)
  rw [f1, f2]
  unfold PU
  rw [clamp_of_mem hs (by linarith), clamp_of_mem (by linarith) (by linarith)]
  unfold Sbar; ring

/-- **Lemma pe56.** -/
theorem pe56 {d : ℝ} (hd0 : 0 < d) (hdb : d ≤ b) (hx : -d ∈ C.As) :
    -(2 - a) + 2 * (3 - (C.S (a + b) - C.S 0)) ≤ 2 * (C.B d - C.B 0) - d ∨
      d - (C.B d - C.B 0) ≤ (2 - a) - (3 - (C.S (a + b) - C.S 0)) := by
  obtain ⟨z0, zh, zle, -⟩ := h.zU_props
  obtain ⟨w0, wh, wle, -⟩ := h.wV_props
  obtain ⟨e1, e2⟩ := h.edge
  set z := zU C (a + b)
  set w := wV C (a + b)
  have ma := min_le_left a b; have mb := min_le_right a b
  have hmA := h.rem_A
  have hmB := h.swap.rem_A
  have endA := h.PJA_end
  have endB := h.swap.PJA_end
  rw [show C.swap.S = C.S from rfl, add_comm b a] at endB
  have zA := h.PJA_zero
  have zB := h.swap.PJA_zero
  -- the translate bound integrated over `[0, v]`
  have tb : ∀ v, 0 ≤ v → v ≤ z → C.B (v + d) - C.B d ≤ (C.B v - C.B 0) + PJA C.swap b a v := by
    intro v hv0 hvz
    have d1 := C.domA (-d) hx 0 v hv0
    rw [show v - -d = v + d by ring, show (0 : ℝ) - -d = d by ring] at d1
    have := h.S_eq_on_z le_rfl hv0 hvz
    rw [zB] at this; linarith
  set v := min z (b - d)
  have hv0 : 0 ≤ v := le_min z0 (by linarith)
  have hvz : v ≤ z := min_le_left _ _
  have hvb : v ≤ b - d := min_le_right _ _
  rcases le_or_gt (b - w) (v + d) with hcase | hcase
  · left
    have p4b := h.pe4b hcase (by linarith)
    have p4a := h.pe4a hv0 hvz
    have t := tb v hv0 hvz
    -- disjointness of initial and terminal intervals
    have dA := hmA ⟨z0, by linarith⟩ ⟨by linarith, by linarith⟩ (show z ≤ a - w by linarith)
    have dB := hmB ⟨z0, by linarith⟩ ⟨by linarith, by linarith⟩ (show z ≤ b - w by linarith)
    linarith
  · right
    have hvz' : v = z := by
      by_contra hne
      have : v = b - d := by
        rcases min_choice z (b - d) with h1 | h1
        · exact absurd h1 hne
        · exact h1
      linarith
    rw [hvz'] at hcase
    have t := tb z z0 le_rfl
    have fU : PU C (a + b) z = PU C (a + b) (z + d) := h.PU_flat le_rfl (by linarith)
    have fV : PV C (a + b) (b - z) = PV C (a + b) (b - (z + d)) :=
      (h.PV_flat (by linarith) (by linarith)).symm
    have jB : PJA C.swap b a (z + d) - PJA C.swap b a z = d - (C.B (z + d) - C.B z) := by
      rw [PJA_swap, PJA_swap, fU, fV]; ring
    have m := hmB ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (show z + d ≤ b by linarith)
    linarith

/-- The exterior mass bounds the `S`-mass on `[-g, 0]`. -/
lemma S_ext {x y : ℝ} (h1 : a + b - C.L ≤ x) (hxy : x ≤ y) (h2 : y ≤ 0) :
    C.S y - C.S x ≤ 3 - (C.S (a + b) - C.S 0) := by
  have p := C.perS (a + b - C.L)
  rw [sub_add_cancel] at p
  have := C.monoS h1; have := C.monoS h2
  linarith

/-- **No point `-d ∈ A_*` with `g ≤ d ≤ b` when `U` has mass on `(d - g, d)`.** -/
lemma ext_mid_U {d : ℝ} (hgd : C.L - (a + b) ≤ d) (hdb : d ≤ b) (hx : -d ∈ C.As)
    (hU : PU C (a + b) (d - (C.L - (a + b))) < PU C (a + b) d) : False := by
  obtain ⟨z0, zh, zle, -⟩ := h.zU_props
  obtain ⟨w0, wh, wle, -⟩ := h.wV_props
  obtain ⟨e1, e2⟩ := h.edge
  set z := zU C (a + b)
  set w := wV C (a + b)
  set g := C.L - (a + b) with hg
  set t := d - g with ht
  have ma := min_le_left a b; have mb := min_le_right a b
  have ha1 := h.ha1; have ha2 := h.ha2; have hb1 := h.hb1; have hb2 := h.hb2
  have hL := h.L4
  have hg0 : 2 - a + (2 - b) < g := by linarith
  have hσ3 := h.sigma_le
  have hmA := h.rem_A
  have hmB := h.swap.rem_A
  have endA := h.PJA_end
  have endB := h.swap.PJA_end
  rw [show C.swap.S = C.S from rfl, add_comm b a] at endB
  have zB := h.swap.PJA_zero
  have ht0 : 0 ≤ t := by linarith
  -- `F_B(d) - F_B(t) ≤ E`
  have hBE : C.B d - C.B t ≤ 3 - (C.S (a + b) - C.S 0) := by
    have d1 := C.domA (-d) hx (t - d) 0 (by linarith)
    rw [show (0 : ℝ) - -d = d by ring, show t - d - -d = t by ring] at d1
    have := h.S_ext (x := t - d) (y := 0) (by linarith) (by linarith) le_rfl
    linarith
  -- the second alternative of (pe56) fails
  have hp := h.pe56 (by linarith) hdb hx
  have lt := C.lipB 0 t ht0
  rcases hp with hp | hp
  swap; · linarith
  -- the least point of `supp U` in `[t, d]`
  set Z := Icc t d ∩ {x | InSupp (PU C (a + b)) x}
  have hZc : IsCompact Z := isCompact_Icc.inter_right (isClosed_supp (PU_mono C _))
  have hZne : Z.Nonempty := by
    obtain ⟨x, hx', hs⟩ := exists_supp_of_lt (PU_mono C _) (PU_cont C _) (by linarith) hU
    exact ⟨x, ⟨hx'.1.le, hx'.2.le⟩, hs⟩
  set u := sInf Z
  have hu : u ∈ Z := hZc.sInf_mem hZne
  have huz : u ≤ z := zle u hu.2
  have cPU : PU C (a + b) t = PU C (a + b) u := by
    apply eq_of_no_supp (PU_mono C _) (PU_cont C _) hu.1.1
    intro x hx' hs
    have := csInf_le hZc.bddBelow (show x ∈ Z from ⟨⟨hx'.1.le, by linarith [hx'.2, hu.1.2]⟩, hs⟩)
    linarith [hx'.2]
  have fV1 : PV C (a + b) (b - t) = PV C (a + b) b := h.PV_flat (by linarith [hu.1.1]) (by linarith)
  have fV2 : PV C (a + b) (b - u) = PV C (a + b) b := h.PV_flat (by linarith) (by linarith [hu.1.1])
  have fV3 : PV C (a + b) (a - u) = PV C (a + b) a := h.PV_flat (by linarith) (by linarith [hu.1.1])
  have p := h.pe2U hu.2
  have mB0 := hmB ⟨le_rfl, by linarith⟩ ⟨ht0, by linarith⟩ ht0
  have mA1 := hmA ⟨by linarith [hu.1.1], by linarith⟩ ⟨by linarith [h.ha1], le_rfl⟩ (show u ≤ a by linarith)
  have mBu := C.monoB hu.1.1
  rw [zB] at mB0
  rw [PJA_swap] at mB0
  unfold PJA at mA1 endA
  rw [fV3] at mA1
  have := C.monoB (show u ≤ d by linarith [hu.1.2])
  have := C.lipB u d hu.1.2
  rw [fV1, cPU] at mB0
  linarith

/-- The `V`-case, by reflection. -/
lemma ext_mid_V {d : ℝ} (hgd : C.L - (a + b) ≤ d) (hdb : d ≤ b) (hx : -d ∈ C.As)
    (hV : PV C (a + b) (b - d) < PV C (a + b) (b - (d - (C.L - (a + b))))) : False := by
  have hL := h.L4
  apply h.reflect.ext_mid_U (d := b + (C.L - (a + b)) - d) (by show _ ≤ _; simp only [Cfg.refl_L]; linarith)
    (by linarith)
  · rw [Cfg.refl_As]
    have := C.perAs (-d) 1 hx
    rw [show a - -(b + (C.L - (a + b)) - d) = -d + ((1 : ℤ) : ℝ) * C.L by push_cast; ring]
    exact this
  · rw [Cfg.refl_L, show PU (C.refl a b) (a + b) = PV C (a + b) from funext (PU_refl C a b)]
    rw [show b + (C.L - (a + b)) - d - (C.L - (a + b)) = b - d by ring,
      show b + (C.L - (a + b)) - d = b - (d - (C.L - (a + b))) by ring]
    exact hV

/-- **No point `-d ∈ A_*` with `g ≤ d ≤ b`.** -/
theorem ext_mid {d : ℝ} (hgd : C.L - (a + b) ≤ d) (hdb : d ≤ b) (hx : -d ∈ C.As) : False := by
  have hL := h.L4
  have hσ3 := h.sigma_le
  have ha1 := h.ha1; have ha2 := h.ha2; have hb1 := h.hb1; have hb2 := h.hb2
  set g := C.L - (a + b) with hg
  have hg0 : 2 - a + (2 - b) < g := by linarith
  have hdg : 0 ≤ d - g := by linarith
  rcases (PU_mono C (a + b) (show d - g ≤ d by linarith)).lt_or_eq with hU | hU
  · exact h.ext_mid_U hgd hdb hx hU
  rcases (PV_mono C (a + b) (show b - d ≤ b - (d - g) by linarith)).lt_or_eq with hV | hV
  · exact h.ext_mid_V hgd hdb hx hV
  -- both flat: then `F_B(d) - F_B(d - g) > E`
  have hmB := h.swap.rem_A
  have endB := h.swap.PJA_end
  rw [show C.swap.S = C.S from rfl, add_comm b a] at endB
  have zB := h.swap.PJA_zero
  have m1 := hmB ⟨hdg, by linarith⟩ ⟨by linarith, hdb⟩ (show d - g ≤ d by linarith)
  have m2 := hmB ⟨by linarith, hdb⟩ ⟨by linarith [h.hb1], le_rfl⟩ hdb
  have m0 := hmB ⟨le_rfl, by linarith [h.hb1]⟩ ⟨hdg, by linarith⟩ hdg
  have key : PJA C.swap b a d - PJA C.swap b a (d - g) = g - (C.B d - C.B (d - g)) := by
    rw [PJA_swap, PJA_swap, hU, ← hV]; ring
  rw [zB] at m0
  have d1 := C.domA (-d) hx (d - g - d) 0 (by linarith)
  rw [show (0 : ℝ) - -d = d by ring, show d - g - d - -d = d - g by ring] at d1
  have := h.S_ext (x := d - g - d) (y := 0) (by linarith) (by linarith) le_rfl
  linarith

/-- **Small exterior points of `A_*`.** -/
theorem ext_small {d : ℝ} (hd0 : 0 < d) (hdg : d < C.L - (a + b)) (hx : -d ∈ C.As) :
    d ≤ 2 - a ∧ C.B d - C.B 0 ≤ 3 - (C.S (a + b) - C.S 0) := by
  have hσ := h.hσ
  have hL := h.L4
  have hBE : ∀ y, 0 ≤ y → y ≤ d → C.B y - C.B 0 ≤ 3 - (C.S (a + b) - C.S 0) := by
    intro y hy0 hyd
    have d1 := C.domA (-d) hx (-d) (y - d) (by linarith)
    rw [show y - d - -d = y by ring, show -d - -d = 0 by ring] at d1
    have := h.S_ext (x := -d) (y := y - d) (by linarith) (by linarith) (by linarith)
    linarith
  have hdb : d < b := by
    by_contra hle; push Not at hle
    have := hBE b (by linarith [h.hb1]) hle
    rw [h.massB] at this; linarith
  have hB := hBE d hd0.le le_rfl
  refine ⟨?_, hB⟩
  rcases h.pe56 hd0 hdb.le hx with hp | hp <;> linarith [h.sigma_le]

/-- **Lemma exterior.** -/
theorem exterior {x : ℝ} (hx : x ∈ C.As) : ∃ j : ℤ, (0 ≤ x + j * C.L ∧ x + j * C.L ≤ a) ∨
    (∃ d, x + j * C.L = -d ∧ 0 < d ∧ d ≤ 2 - a ∧ C.B d - C.B 0 ≤ 3 - (C.S (a + b) - C.S 0)) ∨
    (∃ d, x + j * C.L = a + d ∧ 0 < d ∧ d ≤ 2 - a ∧
      C.B b - C.B (b - d) ≤ 3 - (C.S (a + b) - C.S 0)) := by
  have hL := h.L4
  obtain ⟨j, hj1, hj2⟩ := C.rep (a - C.L) x
  set w := x + j * C.L with hw
  have hwA : w ∈ C.As := C.perAs x j hx
  rcases le_or_gt 0 w with hw0 | hw0
  · exact ⟨j, Or.inl ⟨hw0, by linarith⟩⟩
  set d := -w with hd
  set g := C.L - (a + b) with hg
  have hdx : -d ∈ C.As := by rw [hd, neg_neg]; exact hwA
  rcases lt_or_ge d g with hdg | hdg
  · obtain ⟨h1, h2⟩ := h.ext_small (by linarith) hdg hdx
    exact ⟨j, Or.inr (Or.inl ⟨d, by simp only [d]; ring, by linarith, h1, h2⟩)⟩
  rcases le_or_gt d b with hdb | hdb
  · exact (h.ext_mid hdg hdb hdx).elim
  -- reflect: the point `a + d''`, `d'' = b + g - d`
  set d'' := b + g - d with hd''def
  have hd''0 : 0 ≤ d'' := by simp only [d'', d, g]; linarith
  rcases hd''0.lt_or_eq with hpos | hzero
  · have hx'' : -d'' ∈ (C.refl a b).As := by
      rw [Cfg.refl_As]
      have := C.perAs w 1 hwA
      rw [show a - -d'' = w + ((1 : ℤ) : ℝ) * C.L by simp only [d'', d, g]; push_cast; ring]
      exact this
    obtain ⟨h1, h2⟩ := h.reflect.ext_small hpos (by show _ < _; simp only [Cfg.refl_L]; linarith) hx''
    rw [Cfg.refl_B, Cfg.refl_B, Cfg.refl_S, Cfg.refl_S] at h2
    simp only [sub_zero, sub_self] at h2
    refine ⟨j + 1, Or.inr (Or.inr ⟨d'', ?_, hpos, h1, by linarith⟩)⟩
    simp only [d'', d, g]; push_cast; ring
  · refine ⟨j + 1, Or.inl ⟨?_, ?_⟩⟩
    · have : w + C.L = a := by linarith
      push_cast; linarith [h.ha1]
    · have : w + C.L = a := by linarith
      push_cast; linarith

end Kept

end BridgePlan.Above
