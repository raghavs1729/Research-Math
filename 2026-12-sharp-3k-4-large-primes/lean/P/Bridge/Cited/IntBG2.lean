import P.Bridge.Cited.IntBG1
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.LinearCombination

/-!
# The integer `3k − 4` theorem in the forms used, from one cited statement

* `ThmAHyp`: Theorem A of Bardaji–Grynkiewicz (Integers 10 (2010), A28, p. 336), hypothesis (i), quoted
  there from D. J. Grynkiewicz, O. Serra, *The Freiman 3k − 2 theorem: distinct summands* (preprint, their
  reference [6]). This is the cited input. `gcd*(A + B) = 1` is written `gcd((A + B) − (A + B)) = 1`
  (`gcd(X − x₀) = gcd(X − X)`), `δ(A, B) = 1` iff `x + A ⊆ B` for some `x` (`dl`).
* `thm1`: their Theorem 1 (proved in `IntBG1.lean`), unnormalized.
* `cor2`: their Corollary 2 (i), from `ThmAHyp` and `thm1`.
* `intDiam`, `integerAP`, `int3k4`: the bodies of the finite block's `IntDiamHyp`, `IntegerAP`,
  `Int3k4Hyp`, from `ThmAHyp` (the paper's Lemma `lem:integer`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.BG

open Classical in
/-- `δ(A, B)` of Bardaji–Grynkiewicz. -/
noncomputable def dl (A B : Finset ℤ) : ℤ := if ∃ x : ℤ, A.image (· + x) ⊆ B then 1 else 0

theorem dl_nonneg (A B : Finset ℤ) : 0 ≤ dl A B := by unfold dl; split_ifs <;> norm_num
theorem dl_le (A B : Finset ℤ) : dl A B ≤ 1 := by unfold dl; split_ifs <;> norm_num

/-- **Theorem A (i)** of Bardaji–Grynkiewicz (Grynkiewicz–Serra), the cited input. -/
def ThmAHyp : Prop :=
  ∀ (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty),
    ((A + B) - (A + B)).gcd id = 1 → B.max' hB - B.min' hB ≤ A.max' hA - A.min' hA →
    ((A + B).card : ℤ) ≤ A.card + B.card - 3 + min ((B.card : ℤ) - dl A B) (A.card - dl B A) →
    A.max' hA - A.min' hA ≤ A.card + (((A + B).card : ℤ) - A.card - B.card + 1) - 1 ∧
    B.max' hB - B.min' hB ≤ min (A.card : ℤ) B.card + (((A + B).card : ℤ) - A.card - B.card + 1) - 1

theorem sumdiff (X Y : Finset ℤ) : (X + Y) - (X + Y) = (X - X) + (Y - Y) := by
  ext d
  simp only [mem_sub, mem_add]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, _, ⟨x', hx', y', hy', rfl⟩, rfl⟩
    exact ⟨x - x', ⟨x, hx, x', hx', rfl⟩, y - y', ⟨y, hy, y', hy', rfl⟩, by ring⟩
  · rintro ⟨_, ⟨x, hx, x', hx', rfl⟩, _, ⟨y, hy, y', hy', rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, x' + y', ⟨x', hx', y', hy', rfl⟩, by ring⟩

/-- **Theorem 1** of Bardaji–Grynkiewicz. -/
theorem thm1 {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hd : B.max' hB - B.min' hB ≤ A.max' hA - A.min' hA)
    (hdA : A.max' hA - A.min' hA ≤ A.card + B.card - 3)
    (hs : ((A + B).card : ℤ) ≤ A.card + 2 * B.card - 3 - dl A B) :
    ∃ c : ℤ, ∀ i : ℤ, 0 ≤ i → i < A.card + B.card - 1 → c + i ∈ A + B := by
  set m := A.min' hA; set n := B.min' hB
  set M := A.max' hA - m; set N := B.max' hB - n
  set A' := A.image (· - m); set B' := B.image (· - n)
  have cA : A'.card = A.card := card_image_of_injective _ (fun a b e => by simpa using e)
  have cB : B'.card = B.card := card_image_of_injective _ (fun a b e => by simpa using e)
  have hsum : A + B = (A' + B').image (· + (m + n)) := by
    ext z; simp only [mem_add, mem_image, A', B']
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨(a - m) + (b - n), ⟨a - m, ⟨a, ha, rfl⟩, b - n, ⟨b, hb, rfl⟩, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, by ring⟩
  have cS : (A' + B').card = (A + B).card := by
    rw [hsum, card_image_of_injective _ (fun a b e => by simpa using e)]
  have hDA : ∀ a ∈ A', 0 ≤ a ∧ a ≤ M := by
    intro a ha; obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    exact ⟨by have := A.min'_le x hx; omega, by have := A.le_max' x hx; omega⟩
  have hDB : ∀ b ∈ B', 0 ≤ b ∧ b ≤ N := by
    intro b hb; obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    exact ⟨by have := B.min'_le x hx; omega, by have := B.le_max' x hx; omega⟩
  have hM0 : 0 ≤ M := by have := A.min'_le _ (A.max'_mem hA); omega
  have hcA := card_add_hc hDA (by omega)
  have hD : D A' B' M N := by
    refine ⟨hDA, hDB, mem_image.2 ⟨m, A.min'_mem hA, by ring⟩,
      mem_image.2 ⟨A.max' hA, A.max'_mem hA, rfl⟩, mem_image.2 ⟨n, B.min'_mem hB, by ring⟩,
      mem_image.2 ⟨B.max' hB, B.max'_mem hB, rfl⟩, by omega, ?_, ?_, ?_⟩
    · rw [cA] at hcA; rw [cB]; omega
    · have := dl_nonneg A B; rw [cS, cA, cB]; omega
    · intro hsub
      have : dl A B = 1 := by
        unfold dl; rw [if_pos]
        refine ⟨n - m, fun z hz => ?_⟩
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
        obtain ⟨b, hb, e⟩ := mem_image.1 (hsub (mem_image.2 ⟨a, ha, rfl⟩))
        rw [show a + (n - m) = b by linarith]; exact hb
      rw [cS, cA, cB]; omega
  obtain ⟨c, hc⟩ := hD.long
  refine ⟨c + (m + n), fun i h0 hi => ?_⟩
  rw [hsum]
  refine mem_image.2 ⟨c + i, hc i h0 (by rw [cA, cB]; exact hi), by ring⟩

/-- The core of Corollary 2 (i), with `gcd = 1` and `diam B ≤ diam A`. -/
theorem cor_core (hT : ThmAHyp) {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hg : ((A + B) - (A + B)).gcd id = 1) (hd : B.max' hB - B.min' hB ≤ A.max' hA - A.min' hA)
    (hi : ((A + B).card : ℤ) ≤ A.card + B.card - 3 + min ((B.card : ℤ) - dl A B) (A.card - dl B A)) :
    ∃ c : ℤ, ∀ i : ℤ, 0 ≤ i → i < A.card + B.card - 1 → c + i ∈ A + B := by
  obtain ⟨h1, -⟩ := hT A B hA hB hg hd hi
  have h2 := min_le_left ((B.card : ℤ) - dl A B) (A.card - dl B A)
  have h3 : ((A + B).card : ℤ) ≤ A.card + 2 * B.card - 3 - dl A B := by linarith
  have h4 := dl_nonneg A B
  exact thm1 hA hB hd (by linarith) h3

/-! ### Scaling by the gcd -/

theorem scale_eq {X : Finset ℤ} {x0 g : ℤ} (hg : 0 < g) (hd : ∀ x ∈ X, g ∣ x - x0) :
    X = (X.image (fun x => (x - x0) / g)).image (fun y => x0 + g * y) := by
  rw [image_image]
  conv_lhs => rw [← image_id (s := X)]
  refine image_congr fun x hx => ?_
  simp only [Function.comp, id]
  rw [Int.mul_ediv_cancel' (hd x hx)]; ring

theorem aff_inj {x0 g : ℤ} (hg : 0 < g) : Function.Injective (fun y : ℤ => x0 + g * y) := by
  intro a b e; simp only at e
  exact mul_left_cancel₀ hg.ne' (by linarith)

/-- `δ` pulls forward along a common affine map. -/
theorem dl_aff {A' B' : Finset ℤ} {a0 b0 g : ℤ} (hg : 0 < g) :
    dl A' B' ≤ dl (A'.image (fun y => a0 + g * y)) (B'.image (fun y => b0 + g * y)) := by
  unfold dl
  split_ifs with h1 h2 <;> norm_num
  apply h2
  obtain ⟨t, ht⟩ := h1
  refine ⟨b0 - a0 + g * t, fun z hz => ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := by simpa only [mem_image] using hz
  have hw := ht (mem_image.2 ⟨y, hy, rfl⟩)
  exact mem_image.2 ⟨y + t, hw, by ring⟩

/-- **Corollary 2 (i)** of Bardaji–Grynkiewicz. -/
theorem cor2 (hT : ThmAHyp) {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hi : ((A + B).card : ℤ) ≤ A.card + B.card - 3 + min ((B.card : ℤ) - dl A B) (A.card - dl B A)) :
    ∃ c e : ℤ, 0 < e ∧ ∀ i : ℤ, 0 ≤ i → i < A.card + B.card - 1 → c + i * e ∈ A + B := by
  obtain ⟨a0, ha0⟩ := hA; obtain ⟨b0, hb0⟩ := hB
  set D := (A - A) + (B - B)
  set g := D.gcd id with hgdef
  have hgD : ∀ d ∈ D, g ∣ d := fun d hd => Finset.gcd_dvd hd
  have hg0 : 0 ≤ g := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  have hdA : ∀ a ∈ A, g ∣ a - a0 := fun a ha =>
    hgD _ (mem_add.2 ⟨a - a0, mem_sub.2 ⟨a, ha, a0, ha0, rfl⟩, 0, mem_sub.2 ⟨b0, hb0, b0, hb0, by ring⟩,
      by ring⟩)
  have hdB : ∀ b ∈ B, g ∣ b - b0 := fun b hb =>
    hgD _ (mem_add.2 ⟨0, mem_sub.2 ⟨a0, ha0, a0, ha0, by ring⟩, b - b0, mem_sub.2 ⟨b, hb, b0, hb0, rfl⟩,
      by ring⟩)
  rcases hg0.lt_or_eq with hgp | hgz
  · set A' := A.image (fun x => (x - a0) / g)
    set B' := B.image (fun x => (x - b0) / g)
    have eA : A = A'.image (fun y => a0 + g * y) := scale_eq hgp hdA
    have eB : B = B'.image (fun y => b0 + g * y) := scale_eq hgp hdB
    have cA : A.card = A'.card := by conv_lhs => rw [eA]
                                     exact card_image_of_injective _ (aff_inj hgp)
    have cB : B.card = B'.card := by conv_lhs => rw [eB]
                                     exact card_image_of_injective _ (aff_inj hgp)
    have eS : A + B = (A' + B').image (fun y => (a0 + b0) + g * y) := by
      rw [eA, eB]
      ext z; simp only [mem_add, mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by ring⟩
    have cS : (A + B).card = (A' + B').card := by
      rw [eS]; exact card_image_of_injective _ (aff_inj hgp)
    have d1 : dl A' B' ≤ dl A B := by rw [eA, eB]; exact dl_aff hgp
    have d2 : dl B' A' ≤ dl B A := by rw [eA, eB]; exact dl_aff hgp
    have hA'n : A'.Nonempty := ⟨_, mem_image_of_mem _ ha0⟩
    have hB'n : B'.Nonempty := ⟨_, mem_image_of_mem _ hb0⟩
    -- the scaled pair has gcd one
    have hg1 : ((A' + B') - (A' + B')).gcd id = 1 := by
      rw [sumdiff]
      set g' := ((A' - A') + (B' - B')).gcd id
      have hg'0 : 0 ≤ g' := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
      have hdiv : g * g' ∣ g := by
        apply Finset.dvd_gcd
        intro d hd
        obtain ⟨_, hx, _, hy, rfl⟩ := mem_add.1 hd
        obtain ⟨x1, hx1, x2, hx2, rfl⟩ := mem_sub.1 hx
        obtain ⟨y1, hy1, y2, hy2, rfl⟩ := mem_sub.1 hy
        rw [eA] at hx1 hx2; rw [eB] at hy1 hy2
        obtain ⟨u1, hu1, rfl⟩ := mem_image.1 hx1; obtain ⟨u2, hu2, rfl⟩ := mem_image.1 hx2
        obtain ⟨v1, hv1, rfl⟩ := mem_image.1 hy1; obtain ⟨v2, hv2, rfl⟩ := mem_image.1 hy2
        have : g' ∣ (u1 - u2) + (v1 - v2) := Finset.gcd_dvd (f := id)
          (mem_add.2 ⟨u1 - u2, mem_sub.2 ⟨u1, hu1, u2, hu2, rfl⟩, v1 - v2,
            mem_sub.2 ⟨v1, hv1, v2, hv2, rfl⟩, rfl⟩)
        obtain ⟨k, hk⟩ := this
        exact ⟨k, by simp only [id]; linear_combination g * hk⟩
      obtain ⟨k, hk⟩ := hdiv
      have : g' * k = 1 := by
        have : g * (g' * k) = g * 1 := by rw [mul_one]; linear_combination -hk
        exact mul_left_cancel₀ hgp.ne' this
      rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h | h
      · exact h
      · omega
    have hi' : ((A' + B').card : ℤ) ≤ A'.card + B'.card - 3 +
        min ((B'.card : ℤ) - dl A' B') (A'.card - dl B' A') := by
      rw [← cA, ← cB, ← cS]
      have := min_le_min (show (B.card : ℤ) - dl A B ≤ B.card - dl A' B' by linarith)
        (show (A.card : ℤ) - dl B A ≤ A.card - dl B' A' by linarith)
      linarith
    obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ i : ℤ, 0 ≤ i → i < A'.card + B'.card - 1 → c + i ∈ A' + B' := by
      rcases le_total (B'.max' hB'n - B'.min' hB'n) (A'.max' hA'n - A'.min' hA'n) with h | h
      · exact cor_core hT hA'n hB'n hg1 h hi'
      · have := cor_core hT hB'n hA'n (by rw [add_comm]; exact hg1) h (by
          rw [add_comm B' A', min_comm]; linarith)
        rw [add_comm B' A'] at this
        obtain ⟨c, hc⟩ := this
        exact ⟨c, fun i h0 h1 => hc i h0 (by linarith)⟩
    refine ⟨a0 + b0 + g * c, g, hgp, fun i h0 h1 => ?_⟩
    rw [eS]
    exact mem_image.2 ⟨c + i, hc i h0 (by rw [← cA, ← cB]; exact h1), by ring⟩
  · -- `g = 0`: singletons
    have h1 : ∀ a ∈ A, a = a0 := fun a ha => by
      have := hdA a ha; rw [← hgz, zero_dvd_iff] at this; linarith
    have h2 : ∀ b ∈ B, b = b0 := fun b hb => by
      have := hdB b hb; rw [← hgz, zero_dvd_iff] at this; linarith
    have cA : A.card ≤ 1 := card_le_one.2 fun x hx y hy => by rw [h1 x hx, h1 y hy]
    have cB : B.card ≤ 1 := card_le_one.2 fun x hx y hy => by rw [h2 x hx, h2 y hy]
    refine ⟨a0 + b0, 1, one_pos, fun i h0 hi' => ?_⟩
    have : i = 0 := by omega
    subst this
    simpa using add_mem_add ha0 hb0

/-! ### The bodies of the finite block's integer inputs -/

open Classical in
/-- The paper's hypothesis implies hypothesis (i) of Bardaji–Grynkiewicz (proof of `lem:integer`). -/
theorem bg_i_of {U V : Finset ℤ}
    (h : ((U + V).card : ℤ) ≤ U.card + V.card + min (U.card : ℤ) V.card - 3 -
      (if ∃ t, V = U.image (· + t) then 1 else 0)) :
    ((U + V).card : ℤ) ≤ U.card + V.card - 3 + min ((V.card : ℤ) - dl U V) (U.card - dl V U) := by
  have tr : ∀ {X Y : Finset ℤ} {x : ℤ}, X.image (· + x) ⊆ Y → X.card ≤ Y.card := fun {X Y x} hs => by
    have := card_le_card hs
    rwa [card_image_of_injective _ (add_left_injective x)] at this
  have h0 := dl_nonneg U V; have h0' := dl_nonneg V U
  rcases lt_trichotomy U.card V.card with hl | he | hl
  · have hz : dl V U = 0 := by
      unfold dl; rw [if_neg]; rintro ⟨x, hx⟩; have := tr hx; omega
    have hp : ¬ ∃ t, V = U.image (· + t) := by
      rintro ⟨t, rfl⟩; rw [card_image_of_injective _ (add_left_injective t)] at hl; omega
    rw [if_neg hp] at h
    have := dl_le U V
    rw [min_eq_left (by omega)] at h
    rw [hz, min_eq_right (by omega)]; linarith
  · have hiff : ∀ {X Y : Finset ℤ}, X.card = Y.card → ((∃ x, X.image (· + x) ⊆ Y) ↔
        ∃ t, Y = X.image (· + t)) := by
      intro X Y hc
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x, (eq_of_subset_of_card_le hx ?_).symm⟩
        rw [card_image_of_injective _ (add_left_injective x)]; omega
      · rintro ⟨t, rfl⟩; exact ⟨t, subset_refl _⟩
    have e1 : dl U V = if ∃ t, V = U.image (· + t) then 1 else 0 := by
      unfold dl; simp only [hiff he]
    have e2 : dl V U = if ∃ t, V = U.image (· + t) then 1 else 0 := by
      unfold dl
      rw [show (∃ x, V.image (· + x) ⊆ U) ↔ ∃ t, V = U.image (· + t) from (hiff he.symm).trans ?_]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨-t, ?_⟩
        rw [image_image]
        conv_lhs => rw [← image_id (s := V)]
        refine image_congr fun x _ => ?_
        simp
      · rintro ⟨t, rfl⟩
        refine ⟨-t, ?_⟩
        rw [image_image]
        conv_lhs => rw [← image_id (s := U)]
        refine image_congr fun x _ => ?_
        simp
    rw [e1, e2, ← he, min_self]
    rw [he, min_self] at h
    rw [he]; linarith
  · have hz : dl U V = 0 := by
      unfold dl; rw [if_neg]; rintro ⟨x, hx⟩; have := tr hx; omega
    have hp : ¬ ∃ t, V = U.image (· + t) := by
      rintro ⟨t, rfl⟩; rw [card_image_of_injective _ (add_left_injective t)] at hl; omega
    rw [if_neg hp] at h
    have := dl_le V U
    rw [min_eq_right (by omega)] at h
    rw [hz, min_eq_left (by omega)]; linarith

open Classical in
/-- Verbatim body of `Finite.IntegerAP`. -/
def IntegerAPBody : Prop :=
  ∀ U V : Finset ℤ, U.Nonempty → V.Nonempty →
    ((U + V).card : ℤ) ≤ U.card + V.card + min (U.card : ℤ) V.card - 3 -
      (if ∃ t, V = U.image (· + t) then 1 else 0) →
    ∃ c e : ℤ, 0 < e ∧ ∀ i : ℕ, i + 1 < U.card + V.card → c + i * e ∈ U + V

theorem integerAP (hT : ThmAHyp) : IntegerAPBody := by
  intro U V hU hV h
  obtain ⟨c, e, he, hc⟩ := cor2 hT hU hV (bg_i_of h)
  exact ⟨c, e, he, fun i hi => hc i (by positivity) (by omega)⟩

open Classical in
/-- Verbatim body of `Finite.IntDiamHyp`. -/
def IntDiamBody : Prop :=
  ∀ (U V : Finset ℤ) (hU : U.Nonempty) (hV : V.Nonempty),
    (U - U + (V - V)).gcd id = 1 →
    V.max' hV - V.min' hV ≤ U.max' hU - U.min' hU →
    ((U + V).card : ℤ) ≤ U.card + V.card + min (U.card : ℤ) V.card - 3 -
      (if ∃ t : ℤ, V = U.image (· + t) then 1 else 0) →
    U.max' hU - U.min' hU ≤ (U + V).card - V.card

theorem intDiam (hT : ThmAHyp) : IntDiamBody := by
  intro U V hU hV hg hd h
  obtain ⟨h1, -⟩ := hT U V hU hV (by rw [sumdiff]; exact hg) hd (bg_i_of h)
  linarith

open Classical in
/-- Verbatim body of `Finite.Int3k4Hyp`. -/
def Int3k4Body : Prop :=
  ∀ (U V : Finset ℤ) (hU : U.Nonempty) (hV : V.Nonempty),
    (U - U + (V - V)).gcd id = 1 →
    V.max' hV - V.min' hV ≤ U.max' hU - U.min' hU →
    ∀ δ : ℕ, δ = (if (∃ t : ℤ, U.image (· + t) ⊆ V) ∨ (∃ t : ℤ, V.image (· + t) ⊆ U) then 1 else 0) →
    ((U + V).card : ℤ) ≤ U.card + V.card + min U.card V.card - 3 - δ →
    U.max' hU - U.min' hU ≤ (U + V).card - V.card ∧
    V.max' hV - V.min' hV ≤ (U + V).card - U.card ∧
    ∃ a : ℤ, ∀ i : ℕ, i < U.card + V.card - 1 → a + i ∈ U + V

open Classical in
theorem int3k4 (hT : ThmAHyp) : Int3k4Body := by
  intro U V hU hV hg hd δ hδ h
  have hp : ((U + V).card : ℤ) ≤ U.card + V.card + min (U.card : ℤ) V.card - 3 -
      (if ∃ t, V = U.image (· + t) then 1 else 0) := by
    split_ifs with ht
    · have : δ = 1 := by
        rw [hδ, if_pos]; obtain ⟨t, rfl⟩ := ht; exact Or.inl ⟨t, subset_refl _⟩
      subst this; push_cast at h; omega
    · have : (δ : ℤ) ≥ 0 := by positivity
      push_cast at h; omega
  have hi := bg_i_of hp
  have hg' : ((U + V) - (U + V)).gcd id = 1 := by rw [sumdiff]; exact hg
  obtain ⟨h1, h2⟩ := hT U V hU hV hg' hd hi
  obtain ⟨a, ha⟩ := cor_core hT hU hV hg' hd hi
  have := min_le_right (U.card : ℤ) V.card
  refine ⟨by linarith, by linarith, a, fun i hi' => ha i (by positivity) ?_⟩
  have : 1 ≤ U.card := hU.card_pos
  omega

end BridgePlan.Cited.BG

#print axioms BridgePlan.Cited.BG.integerAP
#print axioms BridgePlan.Cited.BG.intDiam
#print axioms BridgePlan.Cited.BG.int3k4
