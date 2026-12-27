import P.Bridge.Windows.AboveHoles

/-!
# Above four: Lemma remainders (w5 `lem:remainders`)

`J_A = 1 - f_A - U - V(a - ·) ≥ 0` on `(0,a)` with `∫ J_A = Δ_B - E`, and likewise `J_B`.
Primitives: `PJA x = x - F_A(x) - PU x - (PV a - PV (a - x))` is monotone on `[0,a]` and
`PJA a = σ - 1 - b` (`σ = S(D) - S(0)`, so `Δ_B - E = σ - 1 - b`).

The proof follows w5: `U ≤ 1 - f_A` and `V(a - ·) ≤ 1 - f_A` by (D1) at `0, b ∈ B_*`; the two supports
meet in finitely many points (contacts of the two kinds are `k`-separated, `k = a - b`). Monotonicity
off a finite set plus continuity gives monotonicity (`monotoneOn_off_finite`).
-/

open Set

namespace BridgePlan.Above

/-! ### Monotonicity off a finite set -/

theorem monotoneOn_of_inner {Ψ : ℝ → ℝ} (hc : Continuous Ψ) {u v : ℝ}
    (h : ∀ u' v', u < u' → v' < v → MonotoneOn Ψ (Icc u' v')) : MonotoneOn Ψ (Icc u v) := by
  intro x hx y hy hxy
  rcases hxy.lt_or_eq with hxy | rfl
  swap; · rfl
  set d := (y - x) / 2
  have hd : 0 < d := by simp only [d]; linarith
  have hε : Filter.Tendsto (fun n : ℕ => d * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul d
  have h1 : Filter.Tendsto (fun n : ℕ => Ψ (x + d * (1 / ((n : ℝ) + 1)))) Filter.atTop (nhds (Ψ x)) :=
    (hc.tendsto x).comp (by simpa using (tendsto_const_nhds (x := x)).add hε)
  have h2 : Filter.Tendsto (fun n : ℕ => Ψ (y - d * (1 / ((n : ℝ) + 1)))) Filter.atTop (nhds (Ψ y)) :=
    (hc.tendsto y).comp (by simpa using (tendsto_const_nhds (x := y)).sub hε)
  apply le_of_tendsto_of_tendsto h1 h2
  filter_upwards with n
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hq1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn
  have hq0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have e1 : d * (1 / ((n : ℝ) + 1)) ≤ d := by nlinarith
  have e2 : 0 < d * (1 / ((n : ℝ) + 1)) := by nlinarith
  have := h (x + d * (1 / ((n : ℝ) + 1)) / 2) (y - d * (1 / ((n : ℝ) + 1)) / 2)
    (by linarith [hx.1]) (by linarith [hy.2])
  exact this ⟨by linarith, by simp only [d] at *; linarith⟩ ⟨by simp only [d] at *; linarith, by linarith⟩
    (by simp only [d] at *; linarith)

/-- Locally monotone off a finite set, continuous: monotone. -/
theorem monotoneOn_off_finite {Ψ : ℝ → ℝ} (hc : Continuous Ψ) (t : Finset ℝ) :
    ∀ {u v : ℝ}, (∀ x ∈ Ioo u v, x ∉ t → ∃ δ > 0, ∀ y z, y ∈ Icc u v → z ∈ Icc u v → y ≤ z →
      x - δ < y → z < x + δ → Ψ y ≤ Ψ z) → MonotoneOn Ψ (Icc u v) := by
  classical
  induction t using Finset.strongInduction with
  | H t ih =>
    intro u v h
    by_cases hex : ∃ p ∈ t, p ∈ Ioo u v
    · obtain ⟨p, hpt, hp⟩ := hex
      have m1 := ih (t.erase p) (Finset.erase_ssubset hpt) (u := u) (v := p) (by
        intro x hx hxt
        obtain ⟨δ, hδ, hδm⟩ := h x ⟨hx.1, hx.2.trans hp.2⟩ (fun h' => hxt
          (Finset.mem_erase.2 ⟨ne_of_lt hx.2, h'⟩))
        refine ⟨min δ (p - x), lt_min hδ (by linarith [hx.2]), fun y z hy hz hyz h1 h2 => ?_⟩
        exact hδm y z ⟨hy.1, hy.2.trans hp.2.le⟩ ⟨hz.1, hz.2.trans hp.2.le⟩ hyz
          (by linarith [min_le_left δ (p - x)]) (by linarith [min_le_left δ (p - x)]))
      have m2 := ih (t.erase p) (Finset.erase_ssubset hpt) (u := p) (v := v) (by
        intro x hx hxt
        obtain ⟨δ, hδ, hδm⟩ := h x ⟨hp.1.trans hx.1, hx.2⟩ (fun h' => hxt
          (Finset.mem_erase.2 ⟨ne_of_gt hx.1, h'⟩))
        refine ⟨min δ (x - p), lt_min hδ (by linarith [hx.1]), fun y z hy hz hyz h1 h2 => ?_⟩
        exact hδm y z ⟨hp.1.le.trans hy.1, hy.2⟩ ⟨hp.1.le.trans hz.1, hz.2⟩ hyz
          (by linarith [min_le_left δ (x - p)]) (by linarith [min_le_left δ (x - p)]))
      intro x hx y hy hxy
      rcases le_total y p with hyp | hyp
      · exact m1 ⟨hx.1, hxy.trans hyp⟩ ⟨hy.1, hyp⟩ hxy
      rcases le_total x p with hxp | hxp
      · exact (m1 ⟨hx.1, hxp⟩ ⟨hp.1.le, le_rfl⟩ hxp).trans (m2 ⟨le_rfl, hp.2.le⟩ ⟨hyp, hy.2⟩ hyp)
      · exact m2 ⟨hxp, hx.2⟩ ⟨hyp, hy.2⟩ hxy
    · push Not at hex
      apply monotoneOn_of_inner hc
      intro u' v' hu' hv'
      apply mono_of_local
      intro x hx
      by_cases hxuv : x ∈ Ioo u v
      · obtain ⟨δ, hδ, hδm⟩ := h x hxuv (fun h' => hex x h' hxuv)
        refine ⟨δ, hδ, fun y z hy hz hyz h1 h2 => hδm y z ⟨by linarith [hy.1], by linarith [hy.2]⟩
          ⟨by linarith [hz.1], by linarith [hz.2]⟩ hyz h1 h2⟩
      · exfalso; apply hxuv; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- A separated subset of a bounded interval is finite. -/
theorem finite_of_sep {T : Set ℝ} {k M : ℝ} (hk : 0 < k) (hb : ∀ x ∈ T, 0 ≤ x ∧ x ≤ M)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x < y → k ≤ y - x) : T.Finite := by
  apply Set.Finite.of_finite_image (f := fun x => ⌊x / k⌋₊)
  · apply (Set.finite_Iic ⌊M / k⌋₊).subset
    rintro _ ⟨x, hx, rfl⟩
    exact Nat.floor_mono (div_le_div_of_nonneg_right (hb x hx).2 hk.le)
  · intro x hx y hy hxy
    by_contra hne
    simp only at hxy
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hsep x hx y hy hlt
      have h1 : x / k + 1 ≤ y / k := by rw [div_add_one hk.ne', div_le_div_iff_of_pos_right hk]; linarith
      have h2 := Nat.floor_mono h1
      rw [Nat.floor_add_one (div_nonneg (hb x hx).1 hk.le)] at h2
      omega
    · have := hsep y hy x hx hlt
      have h1 : y / k + 1 ≤ x / k := by rw [div_add_one hk.ne', div_le_div_iff_of_pos_right hk]; linarith
      have h2 := Nat.floor_mono h1
      rw [Nat.floor_add_one (div_nonneg (hb y hy).1 hk.le)] at h2
      omega

lemma clamp_ge_of_lt {h z : ℝ} (hc : clamp h z < h) : z ≤ clamp h z := by
  unfold clamp at *; simp only [min_def, max_def] at *; split_ifs at * <;> linarith

lemma clamp_le_of_pos {h z : ℝ} (hc : 0 < clamp h z) : clamp h z ≤ z := by
  unfold clamp at *; simp only [min_def, max_def] at *; split_ifs at * <;> linarith

/-! ### The remainder `J_A` -/

/-- Primitive of `J_A`. -/
def PJA (C : Cfg) (a b x : ℝ) : ℝ :=
  x - (C.A x - C.A 0) - PU C (a + b) x - (PV C (a + b) a - PV C (a + b) (a - x))

namespace Kept

variable {C : Cfg} {a b : ℝ} (h : Kept C a b)
include h

/-- `U ≤ 1 - f_A`. -/
lemma PU_dom {x y : ℝ} (hxy : x ≤ y) :
    PU C (a + b) y - PU C (a + b) x ≤ (y - x) - (C.A y - C.A x) := by
  have hh0 := h.hh0
  unfold PU
  set cx := clamp (a + b - 2) x
  set cy := clamp (a + b - 2) y
  have hc : cx ≤ cy := clamp_mono _ hxy
  rcases hc.lt_or_eq with hc | hc
  · have hcy : cx < a + b - 2 := lt_of_lt_of_le hc (clamp_le hh0)
    have hcx0 : 0 < cy := lt_of_le_of_lt (clamp_nonneg _ _) hc
    have h1 : x ≤ cx := clamp_ge_of_lt hcy
    have h2 : cy ≤ y := clamp_le_of_pos hcx0
    have d1 := C.domB 0 h.eB0 cx cy hc.le
    simp only [sub_zero] at d1
    have := sub_mono_of_lip C.lipA h1 hc.le h2
    unfold Sbar; linarith
  · rw [hc]; have := C.lipA x y hxy; linarith

/-- `V(a - ·) ≤ 1 - f_A`. -/
lemma PV_dom {x y : ℝ} (hxy : x ≤ y) :
    PV C (a + b) (a - x) - PV C (a + b) (a - y) ≤ (y - x) - (C.A y - C.A x) := by
  have hh0 := h.hh0
  unfold PV
  set cx := clamp (a + b - 2) (a - x)
  set cy := clamp (a + b - 2) (a - y)
  have hc : cy ≤ cx := clamp_mono _ (by linarith)
  rcases hc.lt_or_eq with hc | hc
  · have hcy : cy < a + b - 2 := lt_of_lt_of_le hc (clamp_le hh0)
    have hcx0 : 0 < cx := lt_of_le_of_lt (clamp_nonneg _ _) hc
    have h1 : a - y ≤ cy := clamp_ge_of_lt hcy
    have h2 : cx ≤ a - x := clamp_le_of_pos hcx0
    have d1 := C.domB b h.eBb (a + b - cx) (a + b - cy) (by linarith)
    rw [show a + b - cy - b = a - cy by ring, show a + b - cx - b = a - cx by ring] at d1
    have := sub_mono_of_lip C.lipA (show x ≤ a - cx by linarith) (show a - cx ≤ a - cy by linarith)
      (show a - cy ≤ y by linarith)
    unfold Sbar; linarith
  · rw [hc]; have := C.lipA x y hxy; linarith

/-- Local monotonicity of `PJA` where one of the two supports is absent. -/
lemma PJA_local {x₀ : ℝ} (hx : ¬ (InSupp (PU C (a + b)) x₀ ∧ InSupp (PV C (a + b)) (a - x₀))) :
    ∃ δ > 0, ∀ y z, y ≤ z → x₀ - δ < y → z < x₀ + δ → PJA C a b y ≤ PJA C a b z := by
  rw [not_and_or] at hx
  rcases hx with hU | hV
  · simp only [InSupp, not_forall, not_lt] at hU
    obtain ⟨ε, hε, hle⟩ := hU
    refine ⟨ε, hε, fun y z hyz h1 h2 => ?_⟩
    have c1 := PU_mono C (a + b) (show x₀ - ε ≤ y by linarith)
    have c2 := PU_mono C (a + b) hyz
    have c3 := PU_mono C (a + b) (show z ≤ x₀ + ε by linarith)
    have := h.PV_dom hyz
    unfold PJA; linarith
  · simp only [InSupp, not_forall, not_lt] at hV
    obtain ⟨ε, hε, hle⟩ := hV
    refine ⟨ε, hε, fun y z hyz h1 h2 => ?_⟩
    have c1 := PV_mono C (a + b) (show a - x₀ - ε ≤ a - z by linarith)
    have c2 := PV_mono C (a + b) (show a - z ≤ a - y by linarith)
    have c3 := PV_mono C (a + b) (show a - y ≤ a - x₀ + ε by linarith)
    have := h.PU_dom hyz
    unfold PJA; linarith

/-- `PJA a = Δ_B - E`. -/
lemma PJA_end : PJA C a b a = C.S (a + b) - C.S 0 - 1 - b := by
  have hh0 := h.hh0
  have ht := h.UV_total
  unfold PJA
  have e1 : PU C (a + b) a = PU C (a + b) (a + b - 2) := by
    unfold PU; rw [clamp_of_ge hh0 h.hha, clamp_of_mem hh0 le_rfl]
  have e2 : PV C (a + b) a = PV C (a + b) (a + b - 2) := by
    unfold PV; rw [clamp_of_ge hh0 h.hha, clamp_of_mem hh0 le_rfl]
  have e3 : PV C (a + b) (a - a) = 0 := by
    unfold PV; rw [sub_self, clamp_of_le le_rfl, sub_zero, sub_self]
  rw [e1, e2, e3, h.massA]
  linarith

lemma PJA_zero : PJA C a b 0 = 0 := by
  unfold PJA PU
  rw [clamp_of_le le_rfl, sub_self, sub_zero, sub_self]; ring

/-! ### Contacts -/

/-- Contacts of the first kind (`u + v = b`, `b ≤ a`). -/
lemma contact1 (hba : b ≤ a) {u : ℝ} (hu : InSupp (PU C (a + b)) u)
    (hv : InSupp (PV C (a + b)) (b - u)) :
    a = 2 ∧ C.A (u + (a - b)) - C.A u = a - b ∧ (C.A u - C.A 0) + (C.B u - C.B 0) = u ∧
      (∀ u', u < u' → u' ≤ u + (a - b) → ¬ InSupp (PU C (a + b)) u') ∧
      (∀ q', u - (a - b) < q' → q' < u → ¬ InSupp (PV C (a + b)) (b - q')) := by
  have p1 := h.pe2U hu
  have p2 := h.pe2V hv
  rw [show a - (b - u) = u + (a - b) by ring, show b - (b - u) = u by ring] at p2
  have l := C.lipA u (u + (a - b)) (by linarith)
  have ha2 : a = 2 := by linarith [h.ha2]
  have hfull : C.A (u + (a - b)) - C.A u = a - b := by linarith
  refine ⟨ha2, hfull, by linarith, ?_, ?_⟩
  · intro u' h1 h2 hs
    obtain ⟨-, -, hs'⟩ := h.supp_PU hs
    have hi := hole_ineq C hs' h1.le (by linarith [h.L4, h.ha2, h.hb1])
    have hA : C.A u' - C.A u = u' - u := full_sub C.monoA C.lipA (by rw [hfull]; ring) le_rfl h1.le h2
    rw [show u' - u = u' - u from rfl, sub_self] at hi
    have := h.B_pos0 ha2 (show 0 < u' - u by linarith)
    linarith
  · intro q' h1 h2 hs
    obtain ⟨-, -, hs'⟩ := h.supp_PV hs
    rw [show a + b - (b - q') = a + q' by ring] at hs'
    have hi := hole_ineq C hs' (show u ≤ u + (a - b) by linarith) (by linarith [h.L4, h.ha2, h.hb1])
    rw [hfull] at hi
    -- `B` flat on `[b + q' - u, b + (a - b) + q' - u]`, which contains a neighbourhood of `b`
    have hflat : C.B (a + q' - u) ≤ C.B (a + q' - (u + (a - b))) := by linarith
    rw [show a + q' - (u + (a - b)) = b - (u - q') by ring] at hflat
    have m := C.monoB (show b ≤ a + q' - u by linarith)
    have := h.B_posb ha2 (show 0 < u - q' by linarith)
    linarith

/-- Contacts of the second kind (`u + v = a`, `b ≤ a`). -/
lemma contact2 (hba : b ≤ a) {u : ℝ} (hu : InSupp (PU C (a + b)) u)
    (hv : InSupp (PV C (a + b)) (a - u)) :
    a = 2 ∧ C.B (u - (a - b)) = C.B u ∧ (C.A u - C.A 0) + (C.B u - C.B 0) = u := by
  have p1 := h.pe2U hu
  have p2 := h.pe2V hv
  rw [show a - (a - u) = u by ring, show b - (a - u) = u - (a - b) by ring] at p2
  have m := C.monoB (show u - (a - b) ≤ u by linarith)
  have ha2 : a = 2 := by linarith [h.ha2]
  exact ⟨ha2, by linarith, by linarith⟩

lemma type1_finite (hba : b ≤ a) :
    {u | InSupp (PU C (a + b)) u ∧ InSupp (PV C (a + b)) (b - u)}.Finite := by
  by_cases hne : {u | InSupp (PU C (a + b)) u ∧ InSupp (PV C (a + b)) (b - u)}.Nonempty
  · obtain ⟨u₀, hu₀, hv₀⟩ := hne
    have ha2 := (h.contact1 hba hu₀ hv₀).1
    have hb2 : b < 2 := by
      have := h.hmin; rw [ha2, min_eq_right h.hb2] at this; exact this
    apply finite_of_sep (k := a - b) (M := a + b - 2) (by linarith)
    · intro x hx; exact ⟨(h.supp_PU hx.1).1, (h.supp_PU hx.1).2.1⟩
    · intro x hx y hy hxy
      by_contra hlt; push Not at hlt
      exact (h.contact1 hba hx.1 hx.2).2.2.2.1 y hxy (by linarith) hy.1
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact Set.finite_empty

lemma type2_finite (hba : b ≤ a) :
    {u | InSupp (PU C (a + b)) u ∧ InSupp (PV C (a + b)) (a - u)}.Finite := by
  by_cases hne : {u | InSupp (PU C (a + b)) u ∧ InSupp (PV C (a + b)) (a - u)}.Nonempty
  · obtain ⟨u₀, hu₀, hv₀⟩ := hne
    have ha2 := (h.contact2 hba hu₀ hv₀).1
    have hb2 : b < 2 := by
      have := h.hmin; rw [ha2, min_eq_right h.hb2] at this; exact this
    apply finite_of_sep (k := a - b) (M := a + b - 2) (by linarith)
    · intro x hx; exact ⟨(h.supp_PU hx.1).1, (h.supp_PU hx.1).2.1⟩
    · intro u hu u' hu' huu'
      by_contra hlt; push Not at hlt
      obtain ⟨-, hBu, heq⟩ := h.contact2 hba hu.1 hu.2
      obtain ⟨-, hBu', heq'⟩ := h.contact2 hba hu'.1 hu'.2
      obtain ⟨hu0, -, hsu⟩ := h.supp_PU hu.1
      obtain ⟨-, hu'h, hsu'⟩ := h.supp_PU hu'.1
      set ρ := u' - u with hρ
      have hρ0 : 0 < ρ := by linarith
      -- `B` flat on `[u, u']`
      have hBflat : C.B u = C.B u' := by
        have := C.monoB (show u' - (a - b) ≤ u by linarith)
        have := C.monoB huu'.le
        linarith
      have hL := h.L4
      have eqU : ∀ x y, 0 ≤ x → x ≤ y → y ≤ u →
          (C.A y - C.A x) + (C.B (u - x) - C.B (u - y)) = y - x := fun x y h1 h2 h3 =>
        hole_eq_sub C hsu h1 h2 h3 (by linarith [h.ha2, h.hb2]) (by
          rw [sub_zero, sub_self]; linarith)
      have eqU' : ∀ x y, 0 ≤ x → x ≤ y → y ≤ u' →
          (C.A y - C.A x) + (C.B (u' - x) - C.B (u' - y)) = y - x := fun x y h1 h2 h3 =>
        hole_eq_sub C hsu' h1 h2 h3 (by linarith [h.ha2, h.hb2]) (by
          rw [sub_zero, sub_self]; linarith)
      -- `A` full on `[0, ρ]`
      have hA0 : C.A ρ - C.A 0 = ρ := by
        have := eqU' 0 ρ le_rfl hρ0.le (by linarith)
        rw [sub_zero, show u' - ρ = u by ring, ← hBflat] at this; linarith
      -- shift invariance
      have hshift : ∀ x y, 0 ≤ x → x ≤ y → y ≤ u →
          C.A (y + ρ) - C.A (x + ρ) = C.A y - C.A x := by
        intro x y h1 h2 h3
        have e1 := eqU x y h1 h2 h3
        have e2 := eqU' (x + ρ) (y + ρ) (by linarith) (by linarith) (by linarith)
        rw [show u' - (x + ρ) = u - x by ring, show u' - (y + ρ) = u - y by ring] at e2
        linarith
      -- `A` full on `[0, u']` by induction
      have hind : ∀ j : ℕ, C.A (min (j * ρ) u') - C.A 0 = min (j * ρ) u' := by
        intro j
        induction j with
        | zero => simp only [Nat.cast_zero, zero_mul, min_eq_left (by linarith : (0 : ℝ) ≤ u')]; ring
        | succ j ih =>
          set t := min (((j + 1 : ℕ) : ℝ) * ρ) u'
          have ht0 : 0 ≤ t := le_min (by positivity) (by linarith)
          rcases le_total t ρ with htρ | htρ
          · have := full_sub C.monoA C.lipA (show C.A ρ - C.A 0 = ρ - 0 by linarith) le_rfl ht0 htρ
            linarith
          · have htu : t ≤ u' := min_le_right _ _
            have htj : t - ρ ≤ min (j * ρ) u' := by
              apply le_min
              · have := min_le_left (((j + 1 : ℕ) : ℝ) * ρ) u'
                have e : ((j + 1 : ℕ) : ℝ) * ρ = j * ρ + ρ := by push_cast; ring
                linarith
              · linarith
            have hj0 : 0 ≤ min ((j : ℝ) * ρ) u' := le_min (by positivity) (by linarith)
            have e1 := hshift 0 (t - ρ) le_rfl (by linarith) (by linarith)
            rw [zero_add, sub_add_cancel] at e1
            have e2 := full_sub C.monoA C.lipA (show C.A (min ((j : ℝ) * ρ) u') - C.A 0 =
              min ((j : ℝ) * ρ) u' - 0 by linarith) le_rfl (by linarith) htj
            linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (u' / ρ)
      have hmin : min ((N : ℝ) * ρ) u' = u' := min_eq_right (by
        rw [div_lt_iff₀ hρ0] at hN; linarith)
      have hfull := hind N
      rw [hmin] at hfull
      have := eqU' 0 u' le_rfl (by linarith) le_rfl
      rw [sub_zero, sub_self] at this
      have := h.B_pos0 ha2 (show 0 < u' by linarith)
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact Set.finite_empty

lemma PJA_cont : Continuous (PJA C a b) := by
  unfold PJA
  exact ((continuous_id.sub (C.contA.sub continuous_const)).sub (PU_cont C _)).sub
    (continuous_const.sub ((PV_cont C _).comp (continuous_const.sub continuous_id)))

/-- The contact set of `U` and `V(a - ·)` is finite. -/
lemma TA_finite : {u | InSupp (PU C (a + b)) u ∧ InSupp (PV C (a + b)) (a - u)}.Finite := by
  rcases le_total b a with hba | hab
  · exact h.type2_finite hba
  · have := h.swap.type1_finite hab
    rwa [add_comm b a] at this

/-- **Lemma remainders** for `A`: `J_A ≥ 0`. -/
theorem rem_A : MonotoneOn (PJA C a b) (Icc 0 a) := by
  apply monotoneOn_off_finite h.PJA_cont h.TA_finite.toFinset
  intro x _ hxt
  rw [Set.Finite.mem_toFinset] at hxt
  obtain ⟨δ, hδ, hδm⟩ := h.PJA_local hxt
  exact ⟨δ, hδ, fun y z _ _ hyz h1 h2 => hδm y z hyz h1 h2⟩

/-- Increments of `J_A` are between `0` and its total `Δ_B - E`. -/
theorem rem_A_bounds {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (hya : y ≤ a) :
    0 ≤ PJA C a b y - PJA C a b x ∧
      PJA C a b y - PJA C a b x ≤ C.S (a + b) - C.S 0 - 1 - b := by
  have hm := h.rem_A
  have ha0 : (0 : ℝ) ≤ a := by linarith [h.ha1]
  have m1 := hm ⟨h0, hxy.trans hya⟩ ⟨h0.trans hxy, hya⟩ hxy
  have m2 := hm ⟨le_rfl, ha0⟩ ⟨h0, hxy.trans hya⟩ h0
  have m3 := hm ⟨h0.trans hxy, hya⟩ ⟨ha0, le_rfl⟩ hya
  rw [h.PJA_zero] at m2
  rw [h.PJA_end] at m3
  constructor <;> linarith

/-- **Lemma remainders** for `B` (through the exchange). -/
theorem rem_B_bounds {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    0 ≤ PJA C.swap b a y - PJA C.swap b a x ∧
      PJA C.swap b a y - PJA C.swap b a x ≤ C.S (a + b) - C.S 0 - 1 - a := by
  have := h.swap.rem_A_bounds h0 hxy hyb
  rwa [show C.swap.S = C.S from rfl, add_comm b a] at this

end Kept

lemma PJA_swap (C : Cfg) (a b x : ℝ) :
    PJA C.swap b a x = x - (C.B x - C.B 0) - PU C (a + b) x - (PV C (a + b) b - PV C (a + b) (b - x)) := by
  unfold PJA; rw [add_comm b a]; rfl


end BridgePlan.Above
