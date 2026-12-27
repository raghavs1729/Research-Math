import P.Bridge.Extremal.Hyps
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Counting lemmas for the rigidity of integer pairs (`PairRigid`)

Levels of an `F_p`-valued height, the two compressions, and two consequences of the integer theorem (`unit step ⇒ diameter bound`).
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Pointwise

namespace BridgePlan.Rigid

open LowDensity

/-- A set of `k` points of `[0, n)` with `n + 2 ≤ 2k` has two consecutive points. -/
theorem exists_unit_step (S : Finset ℤ) (n : ℕ) (hS : ∀ x ∈ S, 0 ≤ x ∧ x < n)
    (hn : n + 2 ≤ 2 * S.card) : ∃ x, x ∈ S ∧ x + 1 ∈ S := by
  by_contra h
  push Not at h
  have hinj : Set.InjOn (fun x : ℤ => x.toNat / 2) (S : Set ℤ) := by
    intro x hx y hy e
    simp only at e
    have h1 := hS x hx; have h2 := hS y hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have : y = x + 1 := by omega
      exact h x hx (this ▸ hy)
    · have : x = y + 1 := by omega
      exact h y hy (this ▸ hx)
  have hsub : S.image (fun x : ℤ => x.toNat / 2) ⊆ Finset.range ((n + 1) / 2) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have := hS x hx
    rw [Finset.mem_range]; omega
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
  omega

/-- The integer theorem with a unit step on one side: the common difference is `1`, so
the larger set has diameter at most `|X + Y| − |Y|`. -/
theorem diam_of_unit (hI : IntThreeKFour) (X Y : Finset ℤ) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hle : Y.card ≤ X.card)
    (hr : ((X + Y).card : ℤ) - X.card - Y.card ≤
      (Y.card : ℤ) - 3 - (open Classical in if ∃ t : ℤ, X = Y.image (fun x => x + t) then 1 else 0))
    (hu : (∃ u, u ∈ X ∧ u + 1 ∈ X) ∨ (∃ u, u ∈ Y ∧ u + 1 ∈ Y)) :
    ∀ x ∈ X, ∀ x' ∈ X, x' - x ≤ ((X + Y).card : ℤ) - Y.card := by
  obtain ⟨g, a₀, b₀, -, nA, nB, -, hg, hnA, -, -, hXs, hYs, -⟩ :=
    hI X Y hX hY hle (((X + Y).card : ℤ) - X.card - Y.card) (by ring) hr
  have hg1 : g = 1 := by
    apply Int.eq_one_of_dvd_one hg.le
    rcases hu with ⟨u, hu, hu'⟩ | ⟨u, hu, hu'⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hXs hu)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (hXs hu')
      exact ⟨(j : ℤ) - i, by linear_combination hi - hj⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hYs hu)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (hYs hu')
      exact ⟨(j : ℤ) - i, by linear_combination hi - hj⟩
  subst hg1
  intro x hx x' hx'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hXs hx)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hXs hx')
  have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj
  omega

variable {p : ℕ} [Fact p.Prime]

/-- Level set of `φ` on `X`. -/
def lev (φ : ℤ → ZMod p) (X : Finset ℤ) (α : ZMod p) : Finset ℤ := X.filter (fun x => φ x = α)

/-- Row `k` of the first compression: the levels with more than `k` points. -/
def rows (φ : ℤ → ZMod p) (X : Finset ℤ) (k : ℕ) : Finset (ZMod p) :=
  (X.image φ).filter (fun α => k < (lev φ X α).card)

/-- Row `t` of the second compression. -/
def Tset (φ χ : ℤ → ZMod p) (X Y : Finset ℤ) (t : ℕ) : Finset (ZMod p) :=
  (Finset.range (t + 1)).biUnion (fun k => rows φ X k + rows χ Y (t - k))

/-- The part of `X + Y` at height `w`. -/
def Qset (φ χ : ℤ → ZMod p) (X Y : Finset ℤ) (w : ZMod p) : Finset ℤ :=
  ((X.image φ ×ˢ Y.image χ).filter (fun q => q.1 + q.2 = w)).biUnion
    (fun q => lev φ X q.1 + lev χ Y q.2)

/-- Height property. -/
def IsHeight (φ χ : ℤ → ZMod p) (X Y : Finset ℤ) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, x + y = x' + y' → φ x + χ y = φ x' + χ y'

theorem mem_lev {φ : ℤ → ZMod p} {X : Finset ℤ} {α : ZMod p} {x : ℤ} :
    x ∈ lev φ X α ↔ x ∈ X ∧ φ x = α := Finset.mem_filter

theorem rows_zero (φ : ℤ → ZMod p) (X : Finset ℤ) : rows φ X 0 = X.image φ := by
  apply Finset.filter_true_of_mem
  intro α hα
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hα
  exact Finset.card_pos.mpr ⟨x, mem_lev.mpr ⟨hx, rfl⟩⟩

theorem rows_subset (φ : ℤ → ZMod p) (X : Finset ℤ) (k : ℕ) : rows φ X k ⊆ X.image φ :=
  Finset.filter_subset _ _

theorem card_lev_le (φ : ℤ → ZMod p) (X : Finset ℤ) (α : ZMod p) : (lev φ X α).card ≤ X.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem rows_eq_empty (φ : ℤ → ZMod p) (X : Finset ℤ) {k : ℕ} (hk : X.card ≤ k) :
    rows φ X k = ∅ := by
  apply Finset.filter_false_of_mem
  intro α _
  have := card_lev_le φ X α; omega

theorem card_rows_le (φ : ℤ → ZMod p) (X : Finset ℤ) (k : ℕ) : (rows φ X k).card ≤ X.card :=
  (Finset.card_le_card (rows_subset φ X k)).trans Finset.card_image_le

/-- `Σ_k |R_k| = |X|`. -/
theorem sum_card_rows (φ : ℤ → ZMod p) (X : Finset ℤ) (H : ℕ) (hH : X.card ≤ H) :
    ∑ k ∈ Finset.range H, (rows φ X k).card = X.card := by
  classical
  have e1 : ∀ k, (rows φ X k).card = ∑ α ∈ X.image φ, if k < (lev φ X α).card then 1 else 0 :=
    fun k => Finset.card_filter _ _
  simp_rw [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ α, (∑ k ∈ Finset.range H, if k < (lev φ X α).card then 1 else 0) =
      (lev φ X α).card := by
    intro α
    rw [← Finset.card_filter]
    have : (Finset.range H).filter (fun k => k < (lev φ X α).card) =
        Finset.range (lev φ X α).card := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]
      have := card_lev_le φ X α; omega
    rw [this, Finset.card_range]
  simp_rw [e2]
  rw [Finset.card_eq_sum_card_image φ X]
  rfl

theorem Qset_subset (φ χ : ℤ → ZMod p) (X Y : Finset ℤ) (w : ZMod p) : Qset φ χ X Y w ⊆ X + Y := by
  intro z hz
  obtain ⟨q, -, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
  exact Finset.add_mem_add (mem_lev.mp hx).1 (mem_lev.mp hy).1

theorem mem_Qset_val {φ χ : ℤ → ZMod p} {X Y : Finset ℤ} {w : ZMod p} {z : ℤ}
    (hz : z ∈ Qset φ χ X Y w) : ∃ x ∈ X, ∃ y ∈ Y, z = x + y ∧ φ x + χ y = w := by
  obtain ⟨q, hq, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
  have hw := (Finset.mem_filter.mp hq).2
  rw [mem_lev] at hx hy
  exact ⟨x, hx.1, y, hy.1, rfl, by rw [hx.2, hy.2, hw]⟩

/-- Compression 1: the parts at different heights are disjoint, so their sizes add up to at most
`|X + Y|`. -/
theorem sum_card_Qset_le {φ χ : ℤ → ZMod p} {X Y : Finset ℤ} (hh : IsHeight φ χ X Y)
    (W : Finset (ZMod p)) : ∑ w ∈ W, (Qset φ χ X Y w).card ≤ (X + Y).card := by
  classical
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun w _ => Qset_subset φ χ X Y w)
  · intro w _ w' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, hx, y, hy, rfl, hw⟩ := mem_Qset_val hz
    obtain ⟨x', hx', y', hy', e, hw'⟩ := mem_Qset_val hz'
    exact hne (by rw [← hw, ← hw', hh x hx x' hx' y hy y' hy' e])

/-- Integer Cauchy–Davenport inside one height. -/
theorem card_Qset_ge {φ χ : ℤ → ZMod p} {X Y : Finset ℤ} {α γ : ZMod p} (hα : α ∈ X.image φ)
    (hγ : γ ∈ Y.image χ) :
    (lev φ X α).card + (lev χ Y γ).card - 1 ≤ (Qset φ χ X Y (α + γ)).card := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hα
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hγ
  have h1 : (lev φ X (φ x)).Nonempty := ⟨x, mem_lev.mpr ⟨hx, rfl⟩⟩
  have h2 : (lev χ Y (χ y)).Nonempty := ⟨y, mem_lev.mpr ⟨hy, rfl⟩⟩
  refine (cauchy_davenport_add_of_linearOrder_isCancelAdd h1 h2).trans (Finset.card_le_card ?_)
  intro z hz
  exact Finset.mem_biUnion.mpr ⟨(φ x, χ y), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy⟩, rfl⟩, hz⟩

theorem Tset_subset (φ χ : ℤ → ZMod p) (X Y : Finset ℤ) (t : ℕ) :
    Tset φ χ X Y t ⊆ X.image φ + Y.image χ :=
  Finset.biUnion_subset.mpr fun _ _ =>
    Finset.add_subset_add (rows_subset φ X _) (rows_subset χ Y _)

/-- A height `w` occurs in at most `|Q_w|` rows of the second compression. -/
theorem lt_card_Qset_of_mem_Tset {φ χ : ℤ → ZMod p} {X Y : Finset ℤ} {t : ℕ} {w : ZMod p}
    (hw : w ∈ Tset φ χ X Y t) : t < (Qset φ χ X Y w).card := by
  obtain ⟨k, hk, hw⟩ := Finset.mem_biUnion.mp hw
  have hk := Finset.mem_range.mp hk
  obtain ⟨α, hα, γ, hγ, rfl⟩ := Finset.mem_add.mp hw
  have h1 := (Finset.mem_filter.mp hα).2
  have h2 := (Finset.mem_filter.mp hγ).2
  have := card_Qset_ge (rows_subset φ X k hα) (rows_subset χ Y _ hγ)
  omega

/-- Compression 2: `Σ_t |T_t| ≤ |X + Y|`. -/
theorem sum_card_Tset_le {φ χ : ℤ → ZMod p} {X Y : Finset ℤ} (hh : IsHeight φ χ X Y) (L : ℕ) :
    ∑ t ∈ Finset.range L, (Tset φ χ X Y t).card ≤ (X + Y).card := by
  classical
  set W := X.image φ + Y.image χ
  have e1 : ∀ t, (Tset φ χ X Y t).card = ∑ w ∈ W, if w ∈ Tset φ χ X Y t then 1 else 0 := by
    intro t
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Tset_subset φ χ X Y t)]
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun w _ => ?_) (sum_card_Qset_le hh W)
  rw [← Finset.card_filter]
  calc _ ≤ (Finset.range (Qset φ χ X Y w).card).card := Finset.card_le_card (by
          intro t ht
          exact Finset.mem_range.mpr (lt_card_Qset_of_mem_Tset (Finset.mem_filter.mp ht).2))
    _ = _ := Finset.card_range _

/-- Cauchy–Davenport mod `p` in the second compression. -/
theorem card_Tset_ge {φ χ : ℤ → ZMod p} {X Y : Finset ℤ} {k j : ℕ}
    (hk : (rows φ X k).Nonempty) (hj : (rows χ Y j).Nonempty) (hp : (Tset φ χ X Y (k + j)).card < p) :
    (rows φ X k).card + (rows χ Y j).card - 1 ≤ (Tset φ χ X Y (k + j)).card := by
  have hsub : rows φ X k + rows χ Y j ⊆ Tset φ χ X Y (k + j) := by
    intro z hz
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    rwa [show k + j - k = j by omega]
  have cd := ZMod.cauchy_davenport (Fact.out : p.Prime) hk hj
  have := Finset.card_le_card hsub
  omega

end BridgePlan.Rigid

namespace BridgePlan

/-- Rigidity of integer pairs in the 3k−4 range (named hypothesis). Viewing
`X, Y` in `ZMod p` (no pair sum wraps), the hypotheses are those of `(eq:pairhyp)` of the paper part
`w4.tex`: `|Y| ≥ 4`, `|X + Y| ≤ min(p − 2, |X| + 2|Y| − 3)`, `−4` for
translates; the conclusion is Theorem `thm:heights` (b) there (every `F_p`-valued additive height is a
multiple of `(x − x₀, y − y₀)` up to constants), whose written proof was checked in
the integer rigidity argument. -/
def PairRigid : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X Y : Finset ℤ), X.Nonempty → Y.Nonempty →
    (∀ x ∈ X, 0 ≤ x) → (∀ y ∈ Y, 0 ≤ y) → (∀ x ∈ X, ∀ y ∈ Y, x + y < p) →
    Y.card ≤ X.card → 4 ≤ Y.card → (X + Y).card + 2 ≤ p →
    (∃ x, x ∈ X ∧ x + 1 ∈ X) →
    ((X + Y).card : ℤ) - X.card - Y.card ≤
      (Y.card : ℤ) - 3 - (open Classical in if ∃ t : ℤ, X = Y.image (fun x => x + t) then 1 else 0) →
    ∀ F G : ℤ → ZMod p,
      (∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, x + y = x' + y' → F x + G y = F x' + G y') →
      ∃ β γ δ : ZMod p, (∀ x ∈ X, F x = β + (x : ZMod p) * δ) ∧ (∀ y ∈ Y, G y = γ + (y : ZMod p) * δ)

/-- Two images of a finite set have equal size when the two maps have the same fibres. -/
theorem card_image_eq_of_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (φ : α → β) (ψ : α → γ) (h : ∀ a ∈ s, ∀ b ∈ s, φ a = φ b ↔ ψ a = ψ b) :
    (s.image φ).card = (s.image ψ).card := by
  classical
  set T := s.image (fun a => (φ a, ψ a))
  have e1 : s.image φ = T.image Prod.fst := by rw [Finset.image_image]; rfl
  have e2 : s.image ψ = T.image Prod.snd := by rw [Finset.image_image]; rfl
  have memT : ∀ q ∈ T, ∃ a ∈ s, q = (φ a, ψ a) := fun q hq => by
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hq; exact ⟨a, ha, he.symm⟩
  have k1 : (T.image Prod.fst).card = T.card := by
    refine Finset.card_image_of_injOn fun q hq q' hq' e => ?_
    obtain ⟨a, ha, rfl⟩ := memT q hq
    obtain ⟨b, hb, rfl⟩ := memT q' hq'
    have e' : φ a = φ b := e
    rw [e', (h a ha b hb).mp e']
  have k2 : (T.image Prod.snd).card = T.card := by
    refine Finset.card_image_of_injOn fun q hq q' hq' e => ?_
    obtain ⟨a, ha, rfl⟩ := memT q hq
    obtain ⟨b, hb, rfl⟩ := memT q' hq'
    have e' : ψ a = ψ b := e
    rw [e', (h a ha b hb).mpr e']
  rw [e1, e2, k1, k2]

end BridgePlan
