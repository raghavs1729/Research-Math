import P.Bridge.Finite.TorusParity
import P.Bridge.Finite.TorusRuns
import P.Bridge.Finite.SpRigid

/-!
# TORUS, part 3: the height and the two-run lemma (w9-torus.tex, Lemma `w9-height`, `lem:torus`)

* `potential`: on a finite `D ⊆ ℤ/p` with the edges `x → x + π(δ)`, `δ ∈ Δ`, an integer linear form
  `h` vanishing on the displacements of closed walks of colour `π⁻¹(D)` integrates to `H : ℤ/p → ℤ`
  with `H(x + π δ) − H(x) = h(δ)` (one base point per class of the walk relation).
* `two_rows_false`: for a zero-avoiding trio with `A = π(P)`, `π` injective on `P`, one of `(A, B)`,
  `(A, C)` carries an integer additive height nonconstant on `A` (Lemmas `w9-line`, `w9-height`);
  the rigidity hypotheses exclude it.
* `torus_r1`: an extremal failure with `r ≥ 1` has at least three runs in every direction, from
  `rigid_rational` (2.1(i)) at the same prime. `torus_r1_proof`: the same from the named
  inputs of `rigid_rational_proof`.
-/

open Finset Relation

namespace BridgePlan.Finite.Torus

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- `π(x, y) = x + t y`. -/
def piZ (t : ZMod p) (z : ℤ × ℤ) : ZMod p := (z.1 : ZMod p) + t * (z.2 : ZMod p)

theorem piZ_add (t : ZMod p) (a b : ℤ × ℤ) : piZ t (a + b) = piZ t a + piZ t b := by
  unfold piZ; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem piZ_sub (t : ZMod p) (a b : ℤ × ℤ) : piZ t (a - b) = piZ t a - piZ t b := by
  unfold piZ; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem piZ_neg (t : ZMod p) (a : ℤ × ℤ) : piZ t (-a) = -piZ t a := by
  unfold piZ; simp only [Prod.fst_neg, Prod.snd_neg]; push_cast; ring

theorem piZ_smul (t : ZMod p) (k : ℤ) (a : ℤ × ℤ) : piZ t (k • a) = k * piZ t a := by
  unfold piZ; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; push_cast; ring

/-- The colour `π⁻¹(D)`. -/
def Kc (t : ZMod p) (D : Finset (ZMod p)) (z : ℤ × ℤ) : Prop := piZ t z ∈ D

theorem kc_inv (t : ZMod p) (D : Finset (ZMod p)) {l : ℤ × ℤ} (hl : piZ t l = 0) (z : ℤ × ℤ)
    (k : ℤ) : Kc t D (z + k • l) ↔ Kc t D z := by
  unfold Kc; rw [piZ_add, piZ_smul, hl, mul_zero, add_zero]

theorem rtg_translate {u v : ℤ} (t : ZMod p) (D : Finset (ZMod p)) {l : ℤ × ℤ} (hl : piZ t l = 0)
    {a b : ℤ × ℤ} (h : ReflTransGen (Step u v (Kc t D)) a b) :
    ReflTransGen (Step u v (Kc t D)) (a + l) (b + l) :=
  (ReflTransGen.lift (p := Step u v (Kc t D)) (fun z => z + l)
    (fun a b h => ⟨by have := (kc_inv t D hl a 1).2 h.1; simpa using this,
      by have := (kc_inv t D hl b 1).2 h.2.1; simpa using this,
      by simp only; rw [add_sub_add_right_eq_sub]; exact h.2.2⟩) _ _ h :)

/-- The canonical lift `(x.val, 0)`. -/
def liftZ (x : ZMod p) : ℤ × ℤ := ((x.val : ℤ), 0)

theorem piZ_liftZ (t x : ZMod p) : piZ t (liftZ x) = x := by
  unfold piZ liftZ; simp

/-- A choice of an element that depends only on the set. -/
noncomputable def chooseF (S : Finset (ZMod p)) : ZMod p :=
  if h : S.Nonempty then h.choose else 0

theorem chooseF_mem {S : Finset (ZMod p)} (h : S.Nonempty) : chooseF S ∈ S := by
  unfold chooseF; rw [dif_pos h]; exact h.choose_spec

/-- **Integration of a form along the graph** (the height `H` of w9-torus.tex). -/
theorem potential {u v : ℤ} (t : ZMod p) (D : Finset (ZMod p)) (h1 h2 : ℤ)
    (hvan : ∀ z z', ReflTransGen (Step u v (Kc t D)) z z' → piZ t z' = piZ t z →
      h1 * (z' - z).1 + h2 * (z' - z).2 = 0) :
    ∃ H : ZMod p → ℤ, ∀ x ∈ D, ∀ δ, Dstep u v δ → x + piZ t δ ∈ D →
      H (x + piZ t δ) - H x = h1 * δ.1 + h2 * δ.2 := by
  classical
  let rel : ZMod p → ZMod p → Prop := fun x y =>
    ∃ z, piZ t z = y ∧ ReflTransGen (Step u v (Kc t D)) (liftZ x) z
  have rrefl : ∀ x, rel x x := fun x => ⟨liftZ x, piZ_liftZ t x, ReflTransGen.refl⟩
  have rsymm : ∀ x y, rel x y → rel y x := by
    rintro x y ⟨z, hz, hr⟩
    have hl : piZ t (liftZ y - z) = 0 := by rw [piZ_sub, piZ_liftZ, hz, sub_self]
    have := rtg_translate t D hl hr
    rw [show z + (liftZ y - z) = liftZ y by abel] at this
    exact ⟨liftZ x + (liftZ y - z), by rw [piZ_add, hl, add_zero, piZ_liftZ], rtg_symm this⟩
  have rtrans : ∀ x y w, rel x y → rel y w → rel x w := by
    rintro x y w ⟨z, hz, hr⟩ ⟨z', hz', hr'⟩
    have hl : piZ t (z - liftZ y) = 0 := by rw [piZ_sub, piZ_liftZ, hz, sub_self]
    have := rtg_translate t D hl hr'
    rw [show liftZ y + (z - liftZ y) = z by abel] at this
    exact ⟨z' + (z - liftZ y), by rw [piZ_add, hl, add_zero, hz'], hr.trans this⟩
  let cls : ZMod p → Finset (ZMod p) := fun x => univ.filter (rel x)
  have cls_eq : ∀ x y, rel x y → cls x = cls y := by
    intro x y hxy
    ext w
    simp only [cls, mem_filter, mem_univ, true_and]
    exact ⟨fun h => rtrans _ _ _ (rsymm _ _ hxy) h, fun h => rtrans _ _ _ hxy h⟩
  let rep : ZMod p → ZMod p := fun x => chooseF (cls x)
  have rep_rel : ∀ x, rel (rep x) x := by
    intro x
    have : rep x ∈ cls x := chooseF_mem ⟨x, by simp [cls, rrefl x]⟩
    simp only [cls, mem_filter, mem_univ, true_and] at this
    exact rsymm _ _ this
  have hz : ∀ x, ∃ z, piZ t z = x ∧ ReflTransGen (Step u v (Kc t D)) (liftZ (rep x)) z :=
    fun x => rep_rel x
  choose ζ hζ1 hζ2 using hz
  refine ⟨fun x => h1 * (ζ x).1 + h2 * (ζ x).2, fun x hx δ hδ hx' => ?_⟩
  have stp : ∀ z, piZ t z = x → Step u v (Kc t D) z (z + δ) := by
    intro z hzx
    refine ⟨by unfold Kc; rw [hzx]; exact hx, by unfold Kc; rw [piZ_add, hzx]; exact hx', ?_⟩
    rw [add_sub_cancel_left]; exact hδ
  have hrel : rel x (x + piZ t δ) :=
    ⟨liftZ x + δ, by rw [piZ_add, piZ_liftZ], ReflTransGen.single (stp _ (piZ_liftZ t x))⟩
  have hrep : rep (x + piZ t δ) = rep x := by
    simp only [rep]; rw [cls_eq _ _ hrel]
  have w1 : ReflTransGen (Step u v (Kc t D)) (liftZ (rep x)) (ζ x + δ) :=
    (hζ2 x).tail (stp _ (hζ1 x))
  have w2 := hζ2 (x + piZ t δ)
  rw [hrep] at w2
  have w3 := (rtg_symm w1).trans w2
  have := hvan _ _ w3 (by rw [hζ1, piZ_add, hζ1])
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at this
  linarith

theorem pset_sub {u v : ℤ} (huv : v ≤ u) {z z' : ℤ × ℤ} (hz : Pset u v z) (hz' : Pset u v z')
    (hne : z ≠ z') : Dstep u v (z - z') := by
  have : z.1 ≠ z'.1 ∨ z.2 ≠ z'.2 := by
    by_contra hc; push_neg at hc; exact hne (Prod.ext hc.1 hc.2)
  unfold Pset at hz hz'
  simp only [Dstep, Prod.fst_sub, Prod.snd_sub]
  omega

/-- **The two-run lemma, core** (Lemmas `w9-disjoint`–`w9-height`). -/
theorem two_rows_false {u v : ℤ} (huv : v ≤ u) (hv : 1 ≤ v) (hu : 2 ≤ u) (t : ZMod p)
    {A B C : Finset (ZMod p)} (hav : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a + b + c ≠ 0)
    (hA : ∀ a, a ∈ A ↔ ∃ z, Pset u v z ∧ piZ t z = a)
    (hinj : ∀ z z', Pset u v z → Pset u v z' → piZ t z = piZ t z' → z = z')
    (hRB : ∀ f g : ZMod p → ℤ, (∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a + b = a' + b' →
      f a + g b = f a' + g b') → ∀ a ∈ A, ∀ a' ∈ A, f a = f a')
    (hRC : ∀ f g : ZMod p → ℤ, (∀ a ∈ A, ∀ a' ∈ A, ∀ c ∈ C, ∀ c' ∈ C, a + c = a' + c' →
      f a + g c = f a' + g c') → ∀ a ∈ A, ∀ a' ∈ A, f a = f a') : False := by
  classical
  set CW : Finset (ZMod p) := C.image (fun c => -c) with hCW
  have F : ∀ z z', Kc t CW z → Kc t B z' → ¬ Pset u v (z - z') := by
    intro z z' hw hb hP
    obtain ⟨c, hc, hce⟩ := mem_image.1 hw
    have ha : piZ t (z - z') ∈ A := (hA _).2 ⟨_, hP, rfl⟩
    apply hav _ ha _ hb c hc
    rw [piZ_sub, ← hce]; ring
  -- closed walks
  have line' : ∀ l μ zb zw, piZ t l = 0 → piZ t μ = 0 →
      ReflTransGen (Step u v (Kc t B)) zb (zb + l) → ReflTransGen (Step u v (Kc t CW)) zw (zw + μ) →
      l.1 * μ.2 - l.2 * μ.1 = 0 :=
    fun l μ zb zw hl hμ hb hw => line F (kc_inv t B hl) (kc_inv t CW hμ) hb hw
  -- the form `h` and the colour
  have choice : ∃ (D : Finset (ZMod p)) (h1 h2 : ℤ), (D = B ∨ D = CW) ∧ (h1 ≠ 0 ∨ h2 ≠ 0) ∧
      ∀ z z', ReflTransGen (Step u v (Kc t D)) z z' → piZ t z' = piZ t z →
        h1 * (z' - z).1 + h2 * (z' - z).2 = 0 := by
    have toW : ∀ {K : Finset (ZMod p)} {z z' : ℤ × ℤ}, ReflTransGen (Step u v (Kc t K)) z z' →
        ReflTransGen (Step u v (Kc t K)) z (z + (z' - z)) := by
      intro K z z' h; rwa [add_sub_cancel]
    have hl0 : ∀ {z z' : ℤ × ℤ}, piZ t z' = piZ t z → piZ t (z' - z) = 0 := by
      intro z z' e; rw [piZ_sub, e, sub_self]
    by_cases hB2 : ∃ zb l zb' l', piZ t l = 0 ∧ piZ t l' = 0 ∧
        ReflTransGen (Step u v (Kc t B)) zb (zb + l) ∧ ReflTransGen (Step u v (Kc t B)) zb' (zb' + l') ∧
        l.1 * l'.2 - l.2 * l'.1 ≠ 0
    · obtain ⟨zb, l, zb', l', hl, hl', hw, hw', hdet⟩ := hB2
      refine ⟨CW, 1, 0, Or.inr rfl, Or.inl one_ne_zero, fun z z' hr he => ?_⟩
      have e1 := line' l (z' - z) zb z hl (hl0 he) hw (toW hr)
      have e2 := line' l' (z' - z) zb' z hl' (hl0 he) hw' (toW hr)
      have : (z' - z).1 * (l.1 * l'.2 - l.2 * l'.1) = 0 := by linear_combination l'.1 * e1 - l.1 * e2
      rcases mul_eq_zero.1 this with h | h
      · rw [h]; ring
      · exact absurd h hdet
    · push_neg at hB2
      by_cases hne : ∃ zb l, piZ t l = 0 ∧ ReflTransGen (Step u v (Kc t B)) zb (zb + l) ∧ l ≠ 0
      · obtain ⟨zb, l, hl, hw, hl0'⟩ := hne
        refine ⟨B, l.2, -l.1, Or.inl rfl, ?_, fun z z' hr he => ?_⟩
        · by_contra hc; push_neg at hc
          exact hl0' (Prod.ext (by simpa using hc.2) hc.1)
        · have := hB2 zb l z (z' - z) hl (hl0 he) hw (toW hr)
          linear_combination -this
      · push_neg at hne
        refine ⟨B, 1, 0, Or.inl rfl, Or.inl one_ne_zero, fun z z' hr he => ?_⟩
        have := hne z (z' - z) (hl0 he) (toW hr)
        rw [this]; simp
  obtain ⟨D, h1, h2, hD, hh, hvan⟩ := choice
  obtain ⟨H, hH⟩ := potential t D h1 h2 hvan
  -- the height on `A`
  let σ : ZMod p → ℤ × ℤ := fun a => if hh : ∃ z, Pset u v z ∧ piZ t z = a then hh.choose else 0
  have hσ : ∀ a ∈ A, Pset u v (σ a) ∧ piZ t (σ a) = a := by
    intro a ha
    have hh := (hA a).1 ha
    simp only [σ, dif_pos hh]
    exact hh.choose_spec
  have hσz : ∀ z, Pset u v z → σ (piZ t z) = z := by
    intro z hz
    have := hσ (piZ t z) ((hA _).2 ⟨z, hz, rfl⟩)
    exact hinj _ _ this.1 hz this.2
  let f : ZMod p → ℤ := fun a => h1 * (σ a).1 + h2 * (σ a).2
  have edge : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ x, x ∈ D → x + (a - a') ∈ D →
      H (x + (a - a')) - H x = f a - f a' := by
    intro a ha a' ha' hne x hx hx'
    obtain ⟨p1, e1⟩ := hσ a ha
    obtain ⟨p2, e2⟩ := hσ a' ha'
    have hne' : σ a ≠ σ a' := fun e => hne (by rw [← e1, ← e2, e])
    have hd := pset_sub huv p1 p2 hne'
    have hpd : piZ t (σ a - σ a') = a - a' := by rw [piZ_sub, e1, e2]
    have := hH x hx _ hd (by rw [hpd]; exact hx')
    rw [hpd] at this
    rw [this]
    simp only [f, Prod.fst_sub, Prod.snd_sub]
    ring
  have hfc : ∀ a ∈ A, ∀ a' ∈ A, f a = f a' := by
    rcases hD with rfl | rfl
    · refine hRB f H ?_
      intro a ha a' ha' b hb b' hb' hs
      by_cases hne : a = a'
      · subst hne
        have : b = b' := add_left_cancel hs
        subst this; rfl
      · have hb'e : b' = b + (a - a') := by linear_combination -hs
        have := edge a ha a' ha' hne b hb (by rw [← hb'e]; exact hb')
        rw [← hb'e] at this
        linarith
    · refine hRC f (fun c => -H (-c)) ?_
      intro a ha a' ha' c hc c' hc' hs
      by_cases hne : a = a'
      · subst hne
        have : c = c' := add_left_cancel hs
        subst this; rfl
      · have hm : -c' ∈ C.image (fun c => -c) := mem_image.2 ⟨c', hc', rfl⟩
        have hce : -c = -c' + (a - a') := by linear_combination -hs
        have := edge a ha a' ha' hne (-c') hm (by rw [← hce]; exact mem_image.2 ⟨c, hc, rfl⟩)
        rw [← hce] at this
        linarith
  have P0 : Pset u v (0, 0) := Or.inl ⟨rfl, le_refl _, by omega⟩
  have P1 : Pset u v (1, 0) := Or.inl ⟨rfl, by norm_num, by omega⟩
  have P2 : Pset u v (0, 1) := Or.inr ⟨rfl, le_refl _, by omega⟩
  have m0 := (hA _).2 ⟨_, P0, rfl⟩
  have m1 := (hA _).2 ⟨_, P1, rfl⟩
  have m2 := (hA _).2 ⟨_, P2, rfl⟩
  have e1 := hfc _ m1 _ m0
  have e2 := hfc _ m2 _ m0
  simp only [f, hσz _ P0, hσz _ P1, hσz _ P2] at e1 e2
  rcases hh with hh | hh
  · exact hh (by linarith)
  · exact hh (by linarith)

/-- The rational rigidity statement (`rigid_rational`, 2.1(i)) at the prime `p`. -/
def RigidRatAt (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ A B C : Finset (ZMod p), Extremal A B C → 1 ≤ trioR A B C → ∀ f g : ZMod p → ℚ,
    (∀ x ∈ B, ∀ x' ∈ B, ∀ y ∈ C, ∀ y' ∈ C, x + y = x' + y' → f x + g y = f x' + g y') →
    (∀ x ∈ B, ∀ x' ∈ B, f x = f x') ∧ (∀ y ∈ C, ∀ y' ∈ C, g y = g y')

theorem rigidRatAt_of_planner (hR : BridgePlan.rigid_rationalStatement) : RigidRatAt p :=
  fun _ _ _ h hr f g hfg => hR h hr f g hfg

theorem rigidRatAt_proof (hV : VosperHyp p) (hI : IntDiamHyp) (hN : NoIntIsoHyp p) :
    RigidRatAt p :=
  fun _ _ _ h hr f g hfg => rigid_rational_proof hV hI hN h hr f g hfg

/-- Integer heights on the pair `(Y, Z)` of an extremal failure are constant on `Y`. -/
theorem int_rigid (hR : RigidRatAt p) {X Y Z : Finset (ZMod p)} (h : Extremal X Y Z)
    (hr : 1 ≤ trioR X Y Z) (f g : ZMod p → ℤ)
    (hfg : ∀ a ∈ Y, ∀ a' ∈ Y, ∀ b ∈ Z, ∀ b' ∈ Z, a + b = a' + b' → f a + g b = f a' + g b') :
    ∀ a ∈ Y, ∀ a' ∈ Y, f a = f a' := by
  intro a ha a' ha'
  have := (hR X Y Z h hr (fun x => (f x : ℚ)) (fun x => (g x : ℚ)) (fun x hx x' hx' y hy y' hy' e => by
    have := hfg x hx x' hx' y hy y' hy' e; exact_mod_cast this)).1 a ha a' ha'
  exact_mod_cast this

/-- The rows `P` as a finite set. -/
def Pfin (u v : ℕ) : Finset (ℤ × ℤ) :=
  (range u).image (fun i : ℕ => ((i : ℤ), (0 : ℤ))) ∪ (range v).image (fun j : ℕ => ((j : ℤ), (1 : ℤ)))

theorem mem_Pfin {u v : ℕ} {z : ℤ × ℤ} : z ∈ Pfin u v ↔ Pset u v z := by
  unfold Pfin Pset
  simp only [mem_union, mem_image, mem_range]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · left; simp only [true_and]; omega
    · right; simp only [true_and]; omega
  · rintro (⟨h2, h0, h1⟩ | ⟨h2, h0, h1⟩)
    · left; exact ⟨z.1.toNat, by omega, Prod.ext (by simp; omega) (by simp [h2])⟩
    · right; exact ⟨z.1.toNat, by omega, Prod.ext (by simp; omega) (by simp [h2])⟩

theorem card_Pfin (u v : ℕ) : (Pfin u v).card = u + v := by
  unfold Pfin
  rw [card_union_of_disjoint, card_image_of_injective, card_image_of_injective, card_range,
    card_range]
  · intro i j e; simpa using e
  · intro i j e; simpa using e
  · rw [disjoint_left]
    intro z h1 h2
    obtain ⟨i, -, rfl⟩ := mem_image.1 h1
    obtain ⟨j, -, e⟩ := mem_image.1 h2
    simp only [Prod.mk.injEq] at e
    omega

/-- **TORUS** (2.2 `torus`) for `r ≥ 1`, from `rigid_rational` at the same prime. -/
theorem torus_r1 (hR : RigidRatAt p) {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 1 ≤ trioR A B C) (d : ZMod p) (hd : d ≠ 0) : 3 ≤ BridgePlan.runs A d := by
  classical
  by_contra hlt
  push_neg at hlt
  -- dilation by `d⁻¹`
  have h1 := h.affine hd 0 0 0 (by ring)
  have hr1 : 1 ≤ trioR (A.image (aff d 0)) (B.image (aff d 0)) (C.image (aff d 0)) := by
    rw [trioR_aff A B C hd]; exact hr
  have hruns : BridgePlan.runs (A.image (aff d 0)) 1 ≤ 2 := by
    rw [runs_aff A hd 0 1, mul_one]; omega
  set A1 := A.image (aff d 0)
  set B1 := B.image (aff d 0)
  set C1 := C.image (aff d 0)
  obtain ⟨⟨hAne, hBne, hCne, -, hcA, -, -⟩, -⟩ := h1.bad
  have hδ : 0 ≤ delta (trioR A1 B1 C1) A1 B1 C1 := by unfold delta; split_ifs <;> norm_num
  have hB1 : 1 ≤ B1.card := card_pos.2 hBne
  have hC1 : 1 ≤ C1.card := card_pos.2 hCne
  have hp : (p : ℤ) = trioR A1 B1 C1 + A1.card + B1.card + C1.card := by unfold trioR; ring
  obtain ⟨s, t, u, v, huv, hv, hu, huvc, hmem⟩ :=
    two_runs_decomp (X := A1) (by omega) (by omega) hruns
  -- translation by `−s`
  have h2 := h1.affine one_ne_zero s 0 (-s) (by ring)
  have hr2 := trioR_aff A1 B1 C1 (one_ne_zero (α := ZMod p)) s 0 (-s)
  set A2 := A1.image (aff 1 s)
  set B2 := B1.image (aff 1 0)
  set C2 := C1.image (aff 1 (-s))
  have hav := h2.bad.1.2.2.2.1
  have hA2 : ∀ a, a ∈ A2 ↔ ∃ z, Pset u v z ∧ piZ t z = a := by
    intro a
    rw [mem_image_aff one_ne_zero, one_mul, hmem]
    constructor
    · rintro (⟨i, hi, e⟩ | ⟨j, hj, e⟩)
      · refine ⟨((i : ℤ), 0), Or.inl ⟨rfl, by omega, by omega⟩, ?_⟩
        unfold piZ; push_cast; linear_combination -e
      · refine ⟨((j : ℤ), 1), Or.inr ⟨rfl, by omega, by omega⟩, ?_⟩
        unfold piZ; push_cast; linear_combination -e
    · rintro ⟨z, hz, rfl⟩
      rcases hz with ⟨h2, h0, h1⟩ | ⟨h2, h0, h1⟩
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
        refine Or.inl ⟨n, by omega, ?_⟩
        unfold piZ; rw [h2, hn]; push_cast; ring
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
        refine Or.inr ⟨n, by omega, ?_⟩
        unfold piZ; rw [h2, hn]; push_cast; ring
  have hcard2 : A2.card = u + v := by
    rw [card_image_aff A1 one_ne_zero, ← huvc]
  have himg : A2 = (Pfin u v).image (piZ t) := by
    ext a; rw [hA2, mem_image]
    constructor
    · rintro ⟨z, hz, e⟩; exact ⟨z, mem_Pfin.2 hz, e⟩
    · rintro ⟨z, hz, e⟩; exact ⟨z, mem_Pfin.1 hz, e⟩
  have hinjOn : Set.InjOn (piZ t) (Pfin u v) := by
    rw [← card_image_iff, ← himg, hcard2, card_Pfin]
  have hinj : ∀ z z', Pset u v z → Pset u v z' → piZ t z = piZ t z' → z = z' :=
    fun z z' hz hz' e => hinjOn (mem_Pfin.2 hz) (mem_Pfin.2 hz') e
  have hr2' : 1 ≤ trioR A2 B2 C2 := by rw [hr2]; exact hr1
  refine two_rows_false (u := (u : ℤ)) (v := (v : ℤ)) (by omega) (by omega) (by omega) t
    (fun a ha b hb c hc => hav a ha b hb c hc) hA2 hinj ?_ ?_
  · intro f g hfg
    exact int_rigid hR h2.swap23.swap12
      (by rw [trioR_swap12, trioR_swap23]; exact hr2') f g hfg
  · intro f g hfg
    exact int_rigid hR h2.swap12 (by rw [trioR_swap12]; exact hr2') f g hfg

/-- **TORUS** for `r ≥ 1` from the named inputs of `rigid_rational_proof`. -/
theorem torus_r1_proof (hV : VosperHyp p) (hI : IntDiamHyp) (hN : NoIntIsoHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C) (d : ZMod p)
    (hd : d ≠ 0) : 3 ≤ BridgePlan.runs A d :=
  torus_r1 (rigidRatAt_proof hV hI hN) h hr d hd

end BridgePlan.Finite.Torus
