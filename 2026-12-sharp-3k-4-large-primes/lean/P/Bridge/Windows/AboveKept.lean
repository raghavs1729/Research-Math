import P.Bridge.Windows.AboveP0

/-!
# Above four: the hypotheses kept in the main case

`Kept C a b` is w5's list "Hypotheses kept below": spans `[0,a]`, `[0,b]` (`1 ≤ a, b ≤ 2`) carrying the
masses, the four ends in `A_*`, `B_*`, `E < 1` (written `2 < S(a+b) - S 0`), `min(a,b) < 2`, and the
support condition when one span is `2`. It is preserved by exchanging `A` and `B` (`Kept.swap`) and by
the reflection `A ↦ a - A`, `B ↦ b - B`, `S ↦ D - S` (`Kept.reflect`).

Also: `Sbar x = x - S x` (primitive of `1 - s`; holes are its support points), basic facts on
primitives with support in a span, and the propagation of equality in (D2) to subintervals.
-/

open Set

namespace BridgePlan.Above

/-- The hypotheses kept (w5, "Hypotheses kept below"). -/
structure Kept (C : Cfg) (a b : ℝ) : Prop where
  ha1 : 1 ≤ a
  ha2 : a ≤ 2
  hb1 : 1 ≤ b
  hb2 : b ≤ 2
  massA : C.A a - C.A 0 = 1
  massB : C.B b - C.B 0 = 1
  eA0 : (0 : ℝ) ∈ C.As
  eAa : a ∈ C.As
  eB0 : (0 : ℝ) ∈ C.Bs
  eBb : b ∈ C.Bs
  hσ : 2 < C.S (a + b) - C.S 0
  hmin : min a b < 2
  sA : a = 2 → InSupp C.B 0 ∧ InSupp C.B b
  sB : b = 2 → InSupp C.A 0 ∧ InSupp C.A a

theorem Kept.of_spans {C : Cfg} {a b : ℝ} (h : Spans C a b) (hmin : min a b < 2)
    (hσ : 2 < C.S (a + b) - C.S 0) : Kept C a b :=
  ⟨h.ha1, h.ha2, h.hb1, h.hb2, h.massA, h.massB, C.suppA 0 h.sA0, C.suppA a h.sAa,
    C.suppB 0 h.sB0, C.suppB b h.sBb, hσ, hmin, fun _ => ⟨h.sB0, h.sBb⟩, fun _ => ⟨h.sA0, h.sAa⟩⟩

theorem Kept.swap {C : Cfg} {a b : ℝ} (h : Kept C a b) : Kept C.swap b a :=
  ⟨h.hb1, h.hb2, h.ha1, h.ha2, h.massB, h.massA, h.eB0, h.eBb, h.eA0, h.eAa,
    by show 2 < C.S (b + a) - C.S 0; rw [add_comm]; exact h.hσ,
    by rw [min_comm]; exact h.hmin, h.sB, h.sA⟩

/-- The reflected configuration `A ↦ a - A`, `B ↦ b - B`. -/
def Cfg.refl (C : Cfg) (a b : ℝ) : Cfg := C.reflect.translate (-a) (-b)

lemma Cfg.refl_A (C : Cfg) (a b x : ℝ) : (C.refl a b).A x = - C.A (a - x) := by
  show -C.A (-(x + -a)) = _; ring_nf
lemma Cfg.refl_B (C : Cfg) (a b x : ℝ) : (C.refl a b).B x = - C.B (b - x) := by
  show -C.B (-(x + -b)) = _; ring_nf
lemma Cfg.refl_S (C : Cfg) (a b x : ℝ) : (C.refl a b).S x = - C.S (a + b - x) := by
  show -C.S (-(x + (-a + -b))) = _; ring_nf
lemma Cfg.refl_As (C : Cfg) (a b x : ℝ) : x ∈ (C.refl a b).As ↔ a - x ∈ C.As := by
  show -(x + -a) ∈ C.As ↔ _; ring_nf
lemma Cfg.refl_Bs (C : Cfg) (a b x : ℝ) : x ∈ (C.refl a b).Bs ↔ b - x ∈ C.Bs := by
  show -(x + -b) ∈ C.Bs ↔ _; ring_nf
lemma Cfg.refl_L (C : Cfg) (a b : ℝ) : (C.refl a b).L = C.L := rfl

lemma inSupp_neg {Ψ : ℝ → ℝ} {c : ℝ} (h : InSupp Ψ (c - 0)) : InSupp (fun x => - Ψ (c - x)) 0 := by
  intro ε hε
  have := h ε hε
  simp only [sub_zero] at this ⊢
  rw [show c - (0 - ε) = c + ε by ring, show c - (0 + ε) = c - ε by ring]; linarith

lemma inSupp_neg' {Ψ : ℝ → ℝ} {c : ℝ} (h : InSupp Ψ 0) : InSupp (fun x => - Ψ (c - x)) c := by
  intro ε hε
  have := h ε hε
  simp only
  rw [show c - (c - ε) = 0 + ε by ring, show c - (c + ε) = 0 - ε by ring]; linarith

theorem Kept.reflect {C : Cfg} {a b : ℝ} (h : Kept C a b) : Kept (C.refl a b) a b := by
  refine ⟨h.ha1, h.ha2, h.hb1, h.hb2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.hmin, ?_, ?_⟩
  · rw [Cfg.refl_A, Cfg.refl_A, sub_self, sub_zero]; linarith [h.massA]
  · rw [Cfg.refl_B, Cfg.refl_B, sub_self, sub_zero]; linarith [h.massB]
  · rw [Cfg.refl_As, sub_zero]; exact h.eAa
  · rw [Cfg.refl_As, sub_self]; exact h.eA0
  · rw [Cfg.refl_Bs, sub_zero]; exact h.eBb
  · rw [Cfg.refl_Bs, sub_self]; exact h.eB0
  · rw [Cfg.refl_S, Cfg.refl_S, sub_self, sub_zero]; linarith [h.hσ]
  · intro ha
    obtain ⟨h1, h2⟩ := h.sA ha
    have e : (C.refl a b).B = fun x => - C.B (b - x) := funext (Cfg.refl_B C a b)
    rw [e]
    exact ⟨inSupp_neg (by rwa [sub_zero]), inSupp_neg' h1⟩
  · intro hb
    obtain ⟨h1, h2⟩ := h.sB hb
    have e : (C.refl a b).A = fun x => - C.A (a - x) := funext (Cfg.refl_A C a b)
    rw [e]
    exact ⟨inSupp_neg (by rwa [sub_zero]), inSupp_neg' h1⟩

/-! ### Basic facts -/

namespace Kept

variable {C : Cfg} {a b : ℝ} (h : Kept C a b)
include h

lemma L4 : 4 < C.L := C.hL

/-- `A` is flat outside its span: on `[a - L, 0]` and on `[a, L]`. -/
lemma A_left {x : ℝ} (h1 : a - C.L ≤ x) (h2 : x ≤ 0) : C.A x = C.A 0 := by
  have p := C.perA (a - C.L)
  rw [sub_add_cancel] at p
  have := C.monoA h1; have := C.monoA h2; have := h.massA
  linarith

lemma A_right {x : ℝ} (h1 : a ≤ x) (h2 : x ≤ C.L) : C.A x = C.A a := by
  have p := C.perA 0
  rw [zero_add] at p
  have := C.monoA h1; have := C.monoA h2; have := h.massA
  linarith

lemma B_left {x : ℝ} (h1 : b - C.L ≤ x) (h2 : x ≤ 0) : C.B x = C.B 0 := h.swap.A_left h1 h2
lemma B_right {x : ℝ} (h1 : b ≤ x) (h2 : x ≤ C.L) : C.B x = C.B b := h.swap.A_right h1 h2

/-- `B` increases right after `0` when `a = 2`. -/
lemma B_pos0 (ha : a = 2) {ε : ℝ} (hε : 0 < ε) : C.B 0 < C.B ε := by
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  have h1 := (h.sA ha).1 δ hδ0
  have hL := h.L4
  have h2 : C.B (0 - δ) = C.B 0 := h.B_left (by linarith [h.hb2]) (by linarith)
  have h3 := C.monoB (show 0 + δ ≤ ε by linarith)
  linarith

/-- `B` increases right before `b` when `a = 2`. -/
lemma B_posb (ha : a = 2) {ε : ℝ} (hε : 0 < ε) : C.B (b - ε) < C.B b := by
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  have h1 := (h.sA ha).2 δ hδ0
  have hL := h.L4
  have h2 : C.B (b + δ) = C.B b := h.B_right (by linarith) (by linarith [h.hb2])
  have h3 := C.monoB (show b - ε ≤ b - δ by linarith)
  linarith

end Kept

/-- Primitive of `1 - s`. -/
def Sbar (C : Cfg) (x : ℝ) : ℝ := x - C.S x

lemma Sbar_mono (C : Cfg) : Monotone (Sbar C) := fun x y hxy => by
  have := C.lipS x y hxy; unfold Sbar; linarith

lemma Sbar_cont (C : Cfg) : Continuous (Sbar C) := continuous_id.sub C.contS

lemma Sbar_lip (C : Cfg) {x y : ℝ} (hxy : x ≤ y) : Sbar C y - Sbar C x ≤ y - x := by
  have := C.monoS hxy; unfold Sbar; linarith

/-- Holes are the support points of `Sbar`. -/
lemma hole_iff (C : Cfg) (q : ℝ) :
    InSupp (Sbar C) q ↔ ∀ ε > 0, C.S (q + ε) - C.S (q - ε) < 2 * ε := by
  constructor <;> intro h ε hε <;> have := h ε hε <;> unfold Sbar at * <;> linarith

/-- (D2) at a hole, as an increment inequality. -/
lemma hole_ineq (C : Cfg) {q : ℝ} (hq : InSupp (Sbar C) q) {u v : ℝ} (huv : u ≤ v)
    (hvu : v ≤ u + C.L) : (C.A v - C.A u) + (C.B (q - u) - C.B (q - v)) ≤ v - u :=
  C.hole q ((hole_iff C q).1 hq) u v huv hvu

/-- Equality in (D2) on an interval propagates to its subintervals. -/
lemma hole_eq_sub (C : Cfg) {q : ℝ} (hq : InSupp (Sbar C) q) {u v x y : ℝ} (hux : u ≤ x)
    (hxy : x ≤ y) (hyv : y ≤ v) (hvu : v ≤ u + C.L)
    (heq : (C.A v - C.A u) + (C.B (q - u) - C.B (q - v)) = v - u) :
    (C.A y - C.A x) + (C.B (q - x) - C.B (q - y)) = y - x := by
  have h1 := hole_ineq C hq hux (by linarith)
  have h2 := hole_ineq C hq hxy (by linarith)
  have h3 := hole_ineq C hq hyv (by linarith)
  linarith

end BridgePlan.Above
