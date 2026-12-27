import P.Bridge.Windows.EqAbsCase1

/-!
# Lemma equalspans, analytic part: Case 1, the shape `f = 1_K` and the tripling

With the data `Case1 C z`:
* `Case1.left`: if `f = 0` on an interval `(z - η, z)`, then equality in (D2) at `z` gives `f = 1` on
  `(0, η)`; a hole `u` of `ℓ dx` just after `z` gives `f = 0` on `(z, u)`, so `gam < 0` on `(z, 2)`
  (convexity), `r₁ = 0` there and `s = f` on `(z, 2)`; with `b₁` the end of the vacant interval after
  `z`, the points of `(b₁, 2)` are in `A_*` and (D1) with `1_{(0,η)} ≤ f` gives `s = 1`, so `f = 1`, on
  `(b₁, 2)`, and `b₁ = 1 + z/2` by the mass; on `(0, z)` the last point `σ` of the support satisfies
  `σ ≤ z/2` ((D1) from a support point `y ∈ (z/2, σ)` into the vacant `(z, b₁)`); so
  `f = 1_K`, `K = [0, z/2] ∪ [1 + z/2, 2]` (w5's `K`, in full units), contrary to `tripling`
  (applied to `C` if `z ≥ 1`, to the reflected configuration if `z < 1`);
* `Case1.right`: the vacant interval on the right of `z`, by reflection;
* `Case1.of_gap`: the gap of `Gaps` gives a vacant interval adjacent to `z` (monotonicity on each
  side of `z`).
-/

open Set

namespace BridgePlan.Above

namespace EqAbs

/-- Steps of length `e` not increasing a monotone function make it not increase on `[a, b]`. -/
lemma flat_of_steps {Ψ : ℝ → ℝ} (hm : Monotone Ψ) {a b e : ℝ} (he : 0 < e) (hab : e ≤ b - a)
    (hstep : ∀ p, a ≤ p → p + e ≤ b → Ψ (p + e) ≤ Ψ p) : Ψ b ≤ Ψ a := by
  have ind : ∀ n : ℕ, a + n * e ≤ b → Ψ (a + n * e) ≤ Ψ a := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have hn0 : (0 : ℝ) ≤ n * e := by positivity
      have hn' : a + n * e ≤ b := by nlinarith
      have := hstep (a + n * e) (by linarith) (by linarith)
      rw [show a + (n + 1) * e = a + n * e + e by ring]
      exact this.trans (ih hn')
  have hk1 : (⌊(b - a) / e⌋₊ : ℝ) * e ≤ b - a := by
    have := Nat.floor_le (div_nonneg (show (0:ℝ) ≤ b - a by linarith) he.le); rwa [le_div_iff₀ he] at this
  have hk2 : b - a < (⌊(b - a) / e⌋₊ + 1) * e := by
    have := Nat.lt_floor_add_one ((b - a) / e); rwa [div_lt_iff₀ he] at this
  have s1 := hstep (b - e) (by linarith) (by linarith)
  rw [sub_add_cancel] at s1
  have s2 := hm (show b - e ≤ a + ⌊(b - a) / e⌋₊ * e by linarith)
  have s3 := ind ⌊(b - a) / e⌋₊ (by linarith)
  linarith

lemma A_sub (C : Cfg) (x y : ℝ) : C.A x - C.A y = F C x - F C y := by unfold F; ring

namespace Case1

variable {C : Cfg} {z : ℝ} (h : Setup C) (hc : Case1 C z)
include h hc

/-- **Case 1 with the vacant interval on the left of `z`.** -/
theorem left {η : ℝ} (hη : 0 < η) (hηz : η ≤ z) (hflat : F C (z - η) = F C z) : False := by
  have z0 := hc.z0
  have z2 := hc.z2
  have hL := C.hL
  have Fz : F C z = z / 2 := by have := hc.gz; unfold gam at this; linarith
  have F2 := h.F_two
  -- `f = 1` on `(0, η)`
  have Fη : F C η = η := by
    have := h.eqU hc.sU z0.le z2.le hc.gz (x := 0) (y := η) le_rfl hη.le hηz
    rw [sub_zero, F_zero] at this; linarith
  have Ffull : ∀ w, 0 ≤ w → w ≤ η → F C w = w := by
    intro w hw0 hw
    have := full_sub (F_monotone C) (fun x y hxy => F_lip C hxy)
      (show F C η - F C 0 = η - 0 by rw [F_zero]; linarith) (le_refl 0) hw0 hw
    rw [F_zero] at this; linarith
  -- `f = 0` on `(z, u)` for a hole `u` just after `z`
  obtain ⟨u, hu, hsu⟩ := hc.accU (min η (2 - z)) (lt_min hη (by linarith))
  have hu1 := hu.1
  have hu2 := hu.2
  have m1 := min_le_left η (2 - z)
  have m2 := min_le_right η (2 - z)
  have Fu : F C u = F C z := by
    have := h.holeU hsu (by linarith) (x := z) (y := u) (by linarith) hu1.le le_rfl
    rw [sub_self, F_zero, Ffull (u - z) (by linarith) (by linarith)] at this
    have := F_mono C hu1.le; linarith
  -- `gam < 0` on `(z, 2)`
  have negR : ∀ x, z < x → x < 2 → gam C x < 0 := by
    intro x hx1 hx2
    rcases le_or_gt x u with hxu | hxu
    · have e2 := F_mono C hxu
      unfold gam; linarith
    · have c := chordR z2.le hc.monoR (x := u) (y := x) (w := 2) hu1.le hxu.le hx2.le le_rfl
      rw [Fu, Fz, F2] at c
      unfold gam
      by_contra hcon; push Not at hcon
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 - u by linarith) (show 0 ≤ 2 * F C x - x by linarith),
        mul_pos (show (0 : ℝ) < u - z by linarith) (show (0 : ℝ) < 2 - x by linarith)]
  -- no hole of `r₁ dx` in `(z, 2)`: `s = f` there
  have flatV : ∀ x y, z ≤ x → x ≤ y → y ≤ 2 → Sbar C (x + 2) = Sbar C (y + 2) := by
    intro x y hx hxy hy
    apply eq_of_no_supp (Sbar_mono C) (Sbar_cont C) (by linarith)
    intro w hw hs
    have := h.signV (v := w - 2) (by rwa [show 2 + (w - 2) = w by ring]) (by linarith [hw.1])
      (by linarith [hw.2])
    have := negR (w - 2) (by linarith [hw.1]) (by linarith [hw.2])
    linarith
  have sF : ∀ x y, z ≤ x → x ≤ y → y ≤ 2 → C.S y - C.S x = F C y - F C x := by
    intro x y hx hxy hy
    have i := h.ident (by linarith) hxy hy
    have := flatV x y hx hxy hy
    have e : Sbar C y - Sbar C x = (y - x) - (C.S y - C.S x) := by unfold Sbar; ring
    linarith
  -- the end `b₁` of the vacant interval after `z`
  have hKc : IsCompact (Icc z 2 ∩ {x | F C x = F C z}) :=
    isCompact_Icc.inter_right (isClosed_eq (F_cont C) continuous_const)
  have hKne : (Icc z 2 ∩ {x | F C x = F C z}).Nonempty := ⟨z, ⟨le_rfl, z2.le⟩, rfl⟩
  have hb1 := hKc.sSup_mem hKne
  obtain ⟨b1, hb1def⟩ : ∃ b1, b1 = sSup (Icc z 2 ∩ {x | F C x = F C z}) := ⟨_, rfl⟩
  rw [← hb1def] at hb1
  have hub : ∀ x ∈ Icc z 2 ∩ {x | F C x = F C z}, x ≤ b1 := fun x hx => by
    rw [hb1def]; exact le_csSup hKc.bddAbove hx
  have b1u : u ≤ b1 := hub u ⟨⟨hu1.le, by linarith⟩, Fu⟩
  have Fb1 : F C b1 = F C z := hb1.2
  have b1z : z ≤ b1 := hb1.1.1
  have b12 : b1 ≤ 2 := hb1.1.2
  have b1lt : b1 < 2 := by
    rcases b12.lt_or_eq with h1 | h1
    · exact h1
    · rw [h1, F2, Fz] at Fb1; linarith
  have above : ∀ x, b1 < x → x ≤ 2 → F C z < F C x := by
    intro x hx1 hx2
    have := F_mono C (show z ≤ x by linarith)
    rcases this.lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (hub x ⟨⟨by linarith, hx2⟩, h1.symm⟩) (not_le.2 hx1)
  have incR : ∀ x, b1 < x → x ≤ 2 → ∀ e, 0 < e → F C (x - e) < F C x := by
    intro x hx1 hx2 e he
    by_contra hle; push Not at hle
    obtain ⟨e', he'0, he'e, he'b⟩ : ∃ e', 0 < e' ∧ e' ≤ e ∧ e' ≤ x - b1 :=
      ⟨min e (x - b1), lt_min he (by linarith), min_le_left _ _, min_le_right _ _⟩
    have fl : F C x ≤ F C (x - e') := by
      have := F_mono C (show x - e ≤ x - e' by linarith); linarith
    have := flat_of_steps (F_monotone C) he'0 he'b (fun p hp hpe => by
      have := hc.monoR (x - e' - p) (by linarith) p (p + e') (by linarith) (by linarith)
        (by linarith)
      rw [show p + e' + (x - e' - p) = x by ring, show p + (x - e' - p) = x - e' by ring] at this
      linarith)
    have := above x hx1 hx2
    linarith
  have suppR : ∀ x, b1 < x → x < 2 → x ∈ C.As := by
    intro x hx1 hx2
    apply C.suppA
    intro ε hε
    have i := incR x hx1 hx2.le ε hε
    unfold F at i
    linarith [C.monoA (show x ≤ x + ε by linarith)]
  -- `s = 1` on `(b₁, 2)`
  have Sfull_pt : ∀ x, b1 < x → x < 2 → C.S (x + η) - C.S x = η := by
    intro x hx1 hx2
    have := h.domF (Or.inl (suppR x hx1 hx2)) (u := x) (v := x + η) (by linarith)
      (by rw [sub_self]) (by rw [show x + η - x = η by ring]; linarith)
    rw [sub_self, show x + η - x = η by ring, F_zero, Fη] at this
    have := C.lipS x (x + η) (by linarith)
    linarith
  have SfullR : C.S 2 - C.S b1 = 2 - b1 := by
    apply le_antisymm (C.lipS b1 2 b12)
    apply le_of_forall_pos_le_add
    intro e he
    obtain ⟨e', he'0, he'e, he'b⟩ : ∃ e', 0 < e' ∧ e' ≤ e ∧ e' < 2 - b1 :=
      ⟨min e ((2 - b1) / 2), lt_min he (by linarith), min_le_left _ _,
        by have := min_le_right e ((2 - b1) / 2); linarith⟩
    obtain ⟨s, hs0, hsη, hs2⟩ : ∃ s, 0 < s ∧ s ≤ η ∧ s ≤ 2 - (b1 + e') :=
      ⟨min η (2 - (b1 + e')), lt_min hη (by linarith), min_le_left _ _, min_le_right _ _⟩
    have := flat_of_steps (Ψ := Sbar C) (Sbar_mono C) hs0 hs2 (fun p hp hps => by
      have f := Sfull_pt p (by linarith) (by linarith)
      have := full_sub C.monoS C.lipS (show C.S (p + η) - C.S p = (p + η) - p by linarith)
        (le_refl p) (show p ≤ p + s by linarith) (show p + s ≤ p + η by linarith)
      unfold Sbar; linarith)
    unfold Sbar at this
    have := C.monoS (show b1 ≤ b1 + e' by linarith)
    linarith
  have FfullR : F C 2 - F C b1 = 2 - b1 := by have := sF b1 2 b1z b12 le_rfl; linarith
  have hb1v : b1 = 1 + z / 2 := by rw [F2, Fb1, Fz] at FfullR; linarith
  have SflatM : C.S b1 = C.S z := by have := sF z b1 le_rfl b1z b12; linarith
  -- the last support point `σ` of `f` in `[0, z]`
  have hK2c : IsCompact (Icc 0 z ∩ {x | F C x = F C z}) :=
    isCompact_Icc.inter_right (isClosed_eq (F_cont C) continuous_const)
  have hK2ne : (Icc 0 z ∩ {x | F C x = F C z}).Nonempty :=
    ⟨z - η, ⟨by linarith, by linarith⟩, hflat⟩
  have hσ := hK2c.sInf_mem hK2ne
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = sInf (Icc 0 z ∩ {x | F C x = F C z}) := ⟨_, rfl⟩
  rw [← hσdef] at hσ
  have hlb : ∀ x ∈ Icc 0 z ∩ {x | F C x = F C z}, σ ≤ x := fun x hx => by
    rw [hσdef]; exact csInf_le hK2c.bddBelow hx
  have σle : σ ≤ z - η := hlb _ ⟨⟨by linarith, by linarith⟩, hflat⟩
  have Fσ : F C σ = F C z := hσ.2
  have σ0 : 0 ≤ σ := hσ.1.1
  have below : ∀ p, 0 ≤ p → p < σ → F C p < F C z := by
    intro p hp0 hp
    have := F_mono C (show p ≤ z by linarith)
    rcases this.lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (hlb p ⟨⟨hp0, by linarith⟩, h1⟩) (not_le.2 hp)
  have incL : ∀ p, 0 ≤ p → p < σ → ∀ e, 0 < e → F C p < F C (p + e) := by
    intro p hp0 hp e he
    by_contra hle; push Not at hle
    obtain ⟨e', he'0, he'e, he'σ⟩ : ∃ e', 0 < e' ∧ e' ≤ e ∧ e' ≤ σ - p :=
      ⟨min e (σ - p), lt_min he (by linarith), min_le_left _ _, min_le_right _ _⟩
    have fl : F C (p + e') ≤ F C p := by
      have := F_mono C (show p + e' ≤ p + e by linarith); linarith
    have := flat_of_steps (F_monotone C) he'0 he'σ (fun q hq hqe => by
      have := hc.monoL (q - p) (by linarith) p (p + e') hp0 (by linarith) (by linarith)
      rw [show p + e' + (q - p) = q + e' by ring, show p + (q - p) = q by ring] at this
      linarith)
    have := below p hp0 hp
    linarith
  -- `σ ≤ z/2`
  have σhalf : σ ≤ z / 2 := by
    by_contra hlt; push Not at hlt
    obtain ⟨y, hy1, hy2⟩ : ∃ y, z / 2 < y ∧ y < σ := ⟨(z / 2 + σ) / 2, by linarith, by linarith⟩
    have hyA : y ∈ C.As := by
      apply C.suppA
      intro ε hε
      have i := incL y (by linarith) hy2 ε hε
      unfold F at i
      linarith [C.monoA (show y - ε ≤ y by linarith)]
    have dm := h.domF (Or.inl hyA) (u := z) (v := b1) b1z (by linarith) (by linarith)
    rw [SflatM, sub_self] at dm
    obtain ⟨w, hw1, hw2, hw3⟩ : ∃ w, z - y < w ∧ w ≤ σ ∧ w ≤ b1 - y :=
      ⟨min σ (b1 - y), lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
    have i := incL (z - y) (by linarith) (by linarith) (w - (z - y)) (by linarith)
    rw [show z - y + (w - (z - y)) = w by ring] at i
    have := F_mono C hw3
    linarith
  have Fhalf : F C (z / 2) = z / 2 := by
    have := F_mono C σhalf; have := F_mono C (show z / 2 ≤ z by linarith)
    linarith
  -- the tripling
  have AB := fun {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) => h.AB hu huv hv
  have Ab1 : C.A b1 = C.A (z / 2) := by
    have := A_sub C b1 (z / 2); rw [Fb1, Fz, Fhalf] at this; linarith
  have Bb1 : C.B b1 = C.B (z / 2) := by
    have := AB (show 0 ≤ z / 2 by linarith) (show z / 2 ≤ b1 by linarith) (by linarith); linarith
  have A2 : C.A 2 - C.A b1 = 2 - b1 := by rw [A_sub]; exact FfullR
  have B2 : C.B 2 - C.B b1 = 2 - b1 := by rw [AB (by linarith) (by linarith) le_rfl]; exact A2
  have A1 : C.A (z / 2) - C.A 0 = z / 2 := by rw [A_sub, F_zero]; linarith
  have B1 : C.B (z / 2) - C.B 0 = z / 2 := by rw [AB le_rfl (by linarith) (by linarith)]; exact A1
  rcases le_or_gt 1 z with hz1 | hz1
  · rw [hb1v] at Ab1 Bb1 A2 B2
    exact tripling C 2 (z / 2) (1 + z / 2) le_rfl (by linarith) (by ring) (by linarith)
      (by linarith) (by linarith) (by linarith) A1 Ab1 A2 B1 Bb1 B2
  · -- reflected
    have hr := h.refl
    have ABr := fun {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) => hr.AB hu huv hv
    have e1 : F (C.refl 2 2) (1 - z / 2) = 1 - z / 2 := by
      rw [h.F_refl, show 2 - (1 - z / 2) = b1 by rw [hb1v]; ring, Fb1, Fz]
    have e2 : F (C.refl 2 2) (2 - z / 2) = 1 - z / 2 := by
      rw [h.F_refl, show 2 - (2 - z / 2) = z / 2 by ring, Fhalf]
    have e3 : F (C.refl 2 2) 2 = 1 := by rw [h.F_refl, sub_self, F_zero, sub_zero]
    have A1' : (C.refl 2 2).A (1 - z / 2) - (C.refl 2 2).A 0 = 1 - z / 2 := by
      rw [A_sub, F_zero]; linarith
    have A2' : (C.refl 2 2).A (2 - z / 2) = (C.refl 2 2).A (1 - z / 2) := by
      have := A_sub (C.refl 2 2) (2 - z / 2) (1 - z / 2); rw [e1, e2] at this; linarith
    have A3' : (C.refl 2 2).A 2 - (C.refl 2 2).A (2 - z / 2) = 2 - (2 - z / 2) := by
      rw [A_sub, e2, e3]; ring
    have B1' : (C.refl 2 2).B (1 - z / 2) - (C.refl 2 2).B 0 = 1 - z / 2 := by
      rw [ABr le_rfl (by linarith) (by linarith)]; exact A1'
    have B2' : (C.refl 2 2).B (2 - z / 2) = (C.refl 2 2).B (1 - z / 2) := by
      have := ABr (show 0 ≤ 1 - z / 2 by linarith) (show 1 - z / 2 ≤ 2 - z / 2 by linarith)
        (by linarith)
      linarith
    have B3' : (C.refl 2 2).B 2 - (C.refl 2 2).B (2 - z / 2) = 2 - (2 - z / 2) := by
      rw [ABr (by linarith) (by linarith) le_rfl]; exact A3'
    exact tripling (C.refl 2 2) 2 (1 - z / 2) (2 - z / 2) le_rfl (by linarith) (by ring)
      (by linarith) (by linarith) (by linarith) (by linarith) A1' A2' A3' B1' B2' B3'


/-- **Case 1 with the vacant interval on the right of `z`** (reflection). -/
theorem right {η : ℝ} (hη : 0 < η) (hηz : z + η ≤ 2) (hflat : F C (z + η) = F C z) : False := by
  apply Case1.left h.refl (hc.refl h) hη (by linarith) ?_
  rw [h.F_refl, h.F_refl, show 2 - (2 - z - η) = z + η by ring, show 2 - (2 - z) = z by ring, hflat]

/-- **Case 1 is impossible** (the gap gives a vacant interval adjacent to `z`). -/
theorem of_gap : False := by
  obtain ⟨t, ht0, ht2, hflat, -⟩ := h.gapF
  have hL := C.hL
  have z0 := hc.z0
  have z2 := hc.z2
  rcases le_total (t + (C.L - 4)) z with h1 | h1
  · apply Case1.left h hc (η := C.L - 4) (by linarith) (by linarith)
    have := hc.monoL (z - (t + (C.L - 4))) (by linarith) t (t + (C.L - 4)) ht0 (by linarith)
      (by linarith)
    rw [show t + (C.L - 4) + (z - (t + (C.L - 4))) = z by ring,
      show t + (z - (t + (C.L - 4))) = z - (C.L - 4) by ring, hflat, sub_self] at this
    have := F_mono C (show z - (C.L - 4) ≤ z by linarith)
    linarith
  rcases le_or_gt z t with h2 | h2
  · apply Case1.right h hc (η := C.L - 4) (by linarith) (by linarith)
    have := hc.monoR (t - z) (by linarith) z (z + (C.L - 4)) le_rfl (by linarith) (by linarith)
    rw [show z + (C.L - 4) + (t - z) = t + (C.L - 4) by ring, show z + (t - z) = t by ring, hflat,
      sub_self] at this
    have := F_mono C (show z ≤ z + (C.L - 4) by linarith)
    linarith
  · apply Case1.left h hc (η := z - t) (by linarith) (by linarith)
    rw [show z - (z - t) = t by ring]
    have := F_mono C h2.le
    have := F_mono C h1
    linarith

end Case1

end EqAbs

end BridgePlan.Above
