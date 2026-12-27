import P.Bridge.Windows.AboveNR2

/-!
# Above four: Lemma noreversal, part 3 (reflection, the right half, the blocks)

For a gap pair `(q,u)` (then `a = b`):
* `refl_gap`: the reflected configuration has the gap pair `(a - u, a - q)`;
* `noQ_right`: `Q ∩ (q,a) = ∅`; `shift_right`: `f` nondecreasing on `(q,a)` (both by reflection);
* `s_eq_f`: `s = f` on `(u,a)`;
* `right_block`: there is `c ∈ (u, a]` with `f = 0` on `(u,c)` and `f = 1` on `(c,a)`;
* `left_block`: there is `α₁ ∈ [0, q)` with `f = 1` on `(0,α₁)` and `f = 0` on `(α₁, q)`.
-/

open Set

namespace BridgePlan.Above

namespace Kept

variable {C : Cfg} {a b : ℝ} (h : Kept C a b)
include h

/-- Gap pairs pass to the reflected configuration. -/
theorem refl_gap (hab : a = b) {q u : ℝ} (hu : InSupp (PU C (a + b)) u)
    (hq : InSupp (PV C (a + b)) (b - q)) (hqu : q < u)
    (gU : ∀ x ∈ Ioo q u, ¬ InSupp (PU C (a + b)) x)
    (gQ : ∀ x ∈ Ioo q u, ¬ InSupp (PV C (a + b)) (b - x)) :
    InSupp (PU (C.refl a b) (a + b)) (b - q) ∧ InSupp (PV (C.refl a b) (a + b)) (b - (b - u)) ∧
      b - u < b - q ∧ (∀ x ∈ Ioo (b - u) (b - q), ¬ InSupp (PU (C.refl a b) (a + b)) x) ∧
      (∀ x ∈ Ioo (b - u) (b - q), ¬ InSupp (PV (C.refl a b) (a + b)) (b - x)) := by
  have e1 : PU (C.refl a b) (a + b) = PV C (a + b) := funext (PU_refl C a b)
  have e2 : PV (C.refl a b) (a + b) = PU C (a + b) := funext (PV_refl C a b)
  rw [e1, e2]
  refine ⟨hq, by rwa [sub_sub_cancel], by linarith, fun x hx hs => ?_, fun x hx hs => ?_⟩
  · exact gQ (b - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by rwa [sub_sub_cancel])
  · exact gU (b - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ hs

/-- `Q ∩ (q, a) = ∅`. -/
theorem noQ_right (hba : b ≤ a) {q u : ℝ} (hu : InSupp (PU C (a + b)) u)
    (hq : InSupp (PV C (a + b)) (b - q)) (hqu : q < u)
    (gU : ∀ x ∈ Ioo q u, ¬ InSupp (PU C (a + b)) x)
    (gQ : ∀ x ∈ Ioo q u, ¬ InSupp (PV C (a + b)) (b - x)) :
    ∀ y ∈ Ioo q a, ¬ InSupp (PV C (a + b)) (b - y) := by
  obtain ⟨hab, -⟩ := h.gap_facts hba hu hq hqu gU gQ
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.refl_gap hab hu hq hqu gU gQ
  have := h.reflect.noU_left (by rw [hab]) r1 r2 r3 r4 r5
  intro y hy hs
  have e1 : PU (C.refl a b) (a + b) = PV C (a + b) := funext (PU_refl C a b)
  rw [e1] at this
  exact this (b - y) ⟨by linarith [hy.2, hab], by linarith [hy.1]⟩ hs

/-- `f` is nondecreasing on `(q, a)`. -/
theorem shift_right (hba : b ≤ a) {q u : ℝ} (hu : InSupp (PU C (a + b)) u)
    (hq : InSupp (PV C (a + b)) (b - q)) (hqu : q < u)
    (gU : ∀ x ∈ Ioo q u, ¬ InSupp (PU C (a + b)) x)
    (gQ : ∀ x ∈ Ioo q u, ¬ InSupp (PV C (a + b)) (b - x)) :
    ∀ t, 0 ≤ t → ∀ X Y, q ≤ X → X ≤ Y → Y + t ≤ a →
      C.A Y - C.A X ≤ C.A (Y + t) - C.A (X + t) := by
  obtain ⟨hab, -⟩ := h.gap_facts hba hu hq hqu gU gQ
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.refl_gap hab hu hq hqu gU gQ
  have := h.reflect.shift_left (by rw [hab]) r1 r2 r3 r4 r5
  intro t ht X Y hX hXY hY
  have := this t ht (a - (Y + t)) (a - (X + t)) (by linarith) (by linarith) (by linarith [hab])
  rw [Cfg.refl_A, Cfg.refl_A, Cfg.refl_A, Cfg.refl_A] at this
  rw [show a - (a - (X + t) + t) = X by ring, show a - (a - (Y + t) + t) = Y by ring,
    show a - (a - (X + t)) = X + t by ring, show a - (a - (Y + t)) = Y + t by ring] at this
  linarith

/-- `s = f` on `(u, a)`. -/
theorem s_eq_f (hba : b ≤ a) {q u : ℝ} (hu : InSupp (PU C (a + b)) u)
    (hq : InSupp (PV C (a + b)) (b - q)) (hqu : q < u)
    (gU : ∀ x ∈ Ioo q u, ¬ InSupp (PU C (a + b)) x)
    (gQ : ∀ x ∈ Ioo q u, ¬ InSupp (PV C (a + b)) (b - x)) :
    ∀ x y, u ≤ x → x ≤ y → y ≤ a → C.S y - C.S x = C.A y - C.A x := by
  obtain ⟨hab, hσ, hd, hAuq, hBuq, eqAB, e1, e2⟩ := h.gap_facts hba hu hq hqu gU gQ
  have hQ := h.noQ_right hba hu hq hqu gU gQ
  obtain ⟨hu0, huh, hsu⟩ := h.supp_PU hu
  obtain ⟨hv0, hvh, -⟩ := h.supp_PV hq
  have hh0 := h.hh0
  have hua : u ≤ a := by linarith [h.hha]
  -- `PJA` is flat on `[u, a]`
  have cU : PU C (a + b) q = PU C (a + b) u :=
    eq_of_no_supp (PU_mono C _) (PU_cont C _) hqu.le gU
  have cV : PV C (a + b) (a - u) = PV C (a + b) (a - q) := by
    apply eq_of_no_supp (PV_mono C _) (PV_cont C _) (by linarith)
    intro x hx hs
    exact gQ (a - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by rwa [show b - (a - x) = x by rw [← hab]; ring])
  have hq0 : 0 ≤ q := by linarith [h.ha2]
  have totA : PJA C a b u - PJA C a b q = PJA C a b a - PJA C a b 0 := by
    rw [h.PJA_end, h.PJA_zero]; unfold PJA; rw [cU, cV, hAuq]; linarith
  obtain ⟨-, fA2⟩ := h.flat_out h.rem_A hq0 hqu.le hua totA
  have hm := h.rem_A
  -- `V(a - ·)` vanishes on `(u, a)`
  have cV2 : ∀ x y, u ≤ x → x ≤ y → y ≤ a → PV C (a + b) (a - x) = PV C (a + b) (a - y) := by
    intro x y hx hxy hy
    symm
    apply eq_of_no_supp (PV_mono C _) (PV_cont C _) (by linarith)
    intro z hz hs
    exact hQ (b - z) ⟨by linarith [hz.2, hab], by linarith [hz.1, hab]⟩ (by rwa [sub_sub_cancel])
  -- `PJA` constant on `[u, a]`
  have cJ : ∀ x, u ≤ x → x ≤ a → PJA C a b x = PJA C a b u := by
    intro x hx hxa
    have m1 := hm ⟨by linarith, hua⟩ ⟨by linarith, hxa⟩ hx
    have m2 := hm ⟨by linarith, hxa⟩ ⟨by linarith [h.ha1], le_rfl⟩ hxa
    linarith
  intro x y hx hxy hy
  have j1 := cJ x hx (hxy.trans hy)
  have j2 := cJ y (hx.trans hxy) hy
  have v := cV2 x y hx hxy hy
  unfold PJA at j1 j2
  -- `(y - x) - (A y - A x) = PU y - PU x`
  have key : (y - x) - (C.A y - C.A x) = PU C (a + b) y - PU C (a + b) x := by linarith
  -- split at `h = a + b - 2`
  have dom : ∀ s t, s ≤ t → C.A t - C.A s ≤ C.S t - C.S s := fun s t hst => by
    have := C.domB 0 h.eB0 s t hst; simpa using this
  rcases le_total y (a + b - 2) with hyh | hyh
  · unfold PU at key
    rw [clamp_of_mem (x := x) (by linarith) (by linarith), clamp_of_mem (x := y) (by linarith) hyh] at key
    unfold Sbar at key; linarith
  rcases le_total x (a + b - 2) with hxh | hxh
  · unfold PU at key
    rw [clamp_of_mem (x := x) (by linarith) hxh, clamp_of_ge hh0 hyh] at key
    unfold Sbar at key
    have d2 := dom x (a + b - 2) hxh
    have d1 := dom (a + b - 2) y hyh
    have l1 := C.lipS (a + b - 2) y hyh
    have l2 := C.lipA (a + b - 2) y hyh
    linarith
  · unfold PU at key
    rw [clamp_of_ge hh0 hxh, clamp_of_ge hh0 hyh] at key
    have d1 := dom x y hxy
    have l1 := C.lipS x y hxy
    linarith

/-- **The right block**: `f = 0` on `(u, c)`, `f = 1` on `(c, a)`, `c > u`. -/
theorem right_block (hba : b ≤ a) {q u : ℝ} (hu : InSupp (PU C (a + b)) u)
    (hq : InSupp (PV C (a + b)) (b - q)) (hqu : q < u)
    (gU : ∀ x ∈ Ioo q u, ¬ InSupp (PU C (a + b)) x)
    (gQ : ∀ x ∈ Ioo q u, ¬ InSupp (PV C (a + b)) (b - x)) :
    ∃ c, u < c ∧ c ≤ a ∧ C.A c = C.A u ∧ C.A a - C.A c = a - c := by
  obtain ⟨hab, hσ, hd, hAuq, hBuq, eqAB, e1, e2⟩ := h.gap_facts hba hu hq hqu gU gQ
  have hsr := h.shift_right hba hu hq hqu gU gQ
  have hseq := h.s_eq_f hba hu hq hqu gU gQ
  have hacc := h.accum hu hqu gU
  obtain ⟨hu0, huh, hsu⟩ := h.supp_PU hu
  obtain ⟨hv0, hvh, -⟩ := h.supp_PV hq
  have hh0 := h.hh0
  have ha2 : a < 2 := by have := h.hmin; rw [← hab, min_self] at this; exact this
  have hua : u < a := by linarith
  have hq0 : 0 ≤ q := by linarith
  set Δ := 2 - a with hΔ
  have hFΔ : C.A Δ - C.A 0 = Δ := by
    have := hole_eq_sub C hsu le_rfl (show 0 ≤ Δ by linarith) (show Δ ≤ u by linarith)
      (by linarith [h.L4]) (by rw [sub_zero, sub_self]; linarith)
    rw [sub_zero, show u - Δ = q by linarith, hBuq] at this
    linarith
  have hFu : C.A u - C.A 0 = u / 2 := by have := eqAB u hu0 hua.le; linarith
  have hAa := h.massA
  -- the least support point after `u`
  set Z := Icc u a ∩ {x | InSupp C.A x}
  have hZc : IsCompact Z := isCompact_Icc.inter_right (isClosed_supp C.monoA)
  have hZne : Z.Nonempty := by
    obtain ⟨x, hx, hs⟩ := exists_supp_of_lt C.monoA C.contA hua.le (by linarith)
    exact ⟨x, ⟨hx.1.le, hx.2.le⟩, hs⟩
  set c := sInf Z
  have hcZ : c ∈ Z := hZc.sInf_mem hZne
  have hAcu : C.A c = C.A u := by
    symm; apply eq_of_no_supp C.monoA C.contA hcZ.1.1
    intro x hx hs
    have := csInf_le hZc.bddBelow (show x ∈ Z from ⟨⟨hx.1.le, by linarith [hx.2, hcZ.1.2]⟩, hs⟩)
    linarith [hx.2]
  -- support points on `(c, a)`
  have suppAB : ∀ x ∈ Ioo c a, InSupp C.A x ∧ InSupp C.B x := by
    intro x hx
    obtain ⟨z, hzZ, hzx⟩ := (csInf_lt_iff hZc.bddBelow hZne).1 hx.1
    have hzq : q < z := by linarith [hzZ.1.1]
    have key : ∀ ε > 0, ∃ η, 0 < η ∧ η ≤ ε ∧ 0 ≤ x - η ∧ x + η ≤ a ∧
        C.A (x - η) < C.A (x + η) := by
      intro ε hε
      set η := min ε (min (x - z) (min (a - x) (z - q))) / 2 with hηdef
      have hη : 0 < η := by
        have : 0 < min ε (min (x - z) (min (a - x) (z - q))) :=
          lt_min hε (lt_min (by linarith) (lt_min (by linarith [hx.2]) (by linarith)))
        positivity
      have m1 := min_le_left ε (min (x - z) (min (a - x) (z - q)))
      have m2 := (min_le_right ε (min (x - z) (min (a - x) (z - q)))).trans (min_le_left _ _)
      have m3 := (min_le_right ε (min (x - z) (min (a - x) (z - q)))).trans
        ((min_le_right _ _).trans (min_le_left _ _))
      have m4 := (min_le_right ε (min (x - z) (min (a - x) (z - q)))).trans
        ((min_le_right _ _).trans (min_le_right _ _))
      have hs := hzZ.2 η hη
      have := hsr (x - z) (by linarith) (z - η) (z + η) (by linarith) (by linarith) (by linarith)
      rw [show z + η + (x - z) = x + η by ring, show z - η + (x - z) = x - η by ring] at this
      exact ⟨η, hη, by linarith, by linarith, by linarith, by linarith⟩
    constructor
    · intro ε hε
      obtain ⟨η, hη, hηε, -, -, hlt⟩ := key ε hε
      exact lt_of_le_of_lt (C.monoA (by linarith)) (lt_of_lt_of_le hlt (C.monoA (by linarith)))
    · intro ε hε
      obtain ⟨η, hη, hηε, h1, h2, hlt⟩ := key ε hε
      have q1 := eqAB (x - η) h1 (by linarith)
      have q2 := eqAB (x + η) (by linarith) h2
      have : C.B (x - η) < C.B (x + η) := by linarith
      exact lt_of_le_of_lt (C.monoB (by linarith)) (lt_of_lt_of_le this (C.monoB (by linarith)))
  -- `S` full on `[x, x + Δ]` for `x ∈ (c, a)`
  have Sfull : ∀ x ∈ Ioo c a, C.S (x + Δ) - C.S x = Δ := by
    intro x hx
    have := C.domB x (C.suppB x (suppAB x hx).2) x (x + Δ) (by linarith)
    rw [sub_self, show x + Δ - x = Δ by ring] at this
    have := C.lipS x (x + Δ) (by linarith)
    linarith
  -- hence `S` full on `[y', a]` for `y' > c`, then on `[c, a]`
  have Sfull2 : ∀ y', c < y' → y' ≤ a → C.S a - C.S y' = a - y' := by
    intro y' hy' hya
    have hmo : MonotoneOn (fun t => - Sbar C t) (Icc y' a) := by
      apply mono_of_local
      intro z _
      refine ⟨Δ / 2, by linarith, fun z1 z2 hz1 hz2 h12 h1 h2 => ?_⟩
      rcases hz1.2.lt_or_eq with hlt | heq
      · have hf := Sfull z1 ⟨by linarith [hz1.1], hlt⟩
        have := full_sub C.monoS C.lipS (show C.S (z1 + Δ) - C.S z1 = z1 + Δ - z1 by linarith)
          le_rfl h12 (by linarith)
        simp only [Sbar]; linarith
      · have : z2 = a := le_antisymm hz2.2 (heq ▸ h12)
        rw [heq, this]
    have := hmo ⟨le_rfl, hya⟩ ⟨hya, le_rfl⟩ hya
    have := Sbar_mono C hya
    simp only [Sbar] at *; linarith
  have hca : c < a := by
    by_contra hle; push Not at hle
    have hca' : c = a := le_antisymm hcZ.1.2 hle
    rw [hca'] at hAcu; linarith
  have Sca : C.S a - C.S c = a - c := by
    apply le_antisymm (C.lipS c a hcZ.1.2)
    apply le_of_forall_pos_le_add
    intro δ hδ
    set y' := min (c + δ) a
    have hy1 : c < y' := lt_min (by linarith) hca
    have := Sfull2 y' hy1 (min_le_right _ _)
    have := C.monoS hy1.le
    have := min_le_left (c + δ) a
    linarith
  have hAca : C.A a - C.A c = a - c := by
    have := hseq c a hcZ.1.1 hcZ.1.2 le_rfl; linarith
  -- `c > u`
  have hcu : u < c := by
    rcases hcZ.1.1.lt_or_eq with hlt | heq
    · exact hlt
    exfalso
    have hcu' : c = u := heq.symm
    obtain ⟨u', ⟨h1, h2⟩, hs'⟩ := hacc ((a - u) / 2) (by linarith)
    obtain ⟨-, hu'h, -⟩ := h.supp_PU hs'
    -- `PU` is constant on `[u, a]`
    have cPU : ∀ x, u ≤ x → x ≤ a → PU C (a + b) x = PU C (a + b) u := by
      intro x hx hxa
      unfold PU
      have hcl : u ≤ clamp (a + b - 2) x ∧ clamp (a + b - 2) x ≤ a :=
        ⟨by rw [← clamp_of_mem hu0 huh]; exact clamp_mono _ hx, by linarith [clamp_le (x := x) hh0, h.hha]⟩
      have e : C.S a - C.S (clamp (a + b - 2) x) = a - clamp (a + b - 2) x := by
        exact full_sub C.monoS C.lipS Sca (by rw [hcu']; exact hcl.1) hcl.2 le_rfl
      have e' : C.S a - C.S u = a - u := by rw [← hcu']; exact Sca
      rw [clamp_of_mem hu0 huh]; unfold Sbar; linarith
    set δ := min (u' - u) (a - u') / 2
    have hδ : 0 < δ := by
      have : 0 < min (u' - u) (a - u') := lt_min (by linarith) (by linarith)
      positivity
    have := hs' δ hδ
    rw [cPU (u' - δ) (by linarith [min_le_left (u' - u) (a - u')]) (by linarith),
      cPU (u' + δ) (by linarith) (by linarith [min_le_right (u' - u) (a - u')])] at this
    exact lt_irrefl _ this
  exact ⟨c, hcu, hcZ.1.2, hAcu, hAca⟩

/-- **The left block** (reflection of the right block). -/
theorem left_block (hba : b ≤ a) {q u : ℝ} (hu : InSupp (PU C (a + b)) u)
    (hq : InSupp (PV C (a + b)) (b - q)) (hqu : q < u)
    (gU : ∀ x ∈ Ioo q u, ¬ InSupp (PU C (a + b)) x)
    (gQ : ∀ x ∈ Ioo q u, ¬ InSupp (PV C (a + b)) (b - x)) :
    ∃ α₁, 0 ≤ α₁ ∧ α₁ < q ∧ C.A α₁ = C.A q ∧ C.A α₁ - C.A 0 = α₁ := by
  obtain ⟨hab, -⟩ := h.gap_facts hba hu hq hqu gU gQ
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.refl_gap hab hu hq hqu gU gQ
  obtain ⟨c', h1, h2, h3, h4⟩ := h.reflect.right_block (by rw [hab]) r1 r2 r3 r4 r5
  rw [Cfg.refl_A, Cfg.refl_A] at h3
  rw [Cfg.refl_A, Cfg.refl_A, sub_self] at h4
  refine ⟨a - c', by linarith, by linarith [hab], ?_, by linarith⟩
  rw [show a - (b - q) = q by rw [hab]; ring] at h3
  linarith

end Kept

end BridgePlan.Above
