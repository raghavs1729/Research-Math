import P.Bridge.Windows.Remote1
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Remote points, finite part 2: the contact facts of one side (w5 4.7, "Contacts", (tw3), (tw4))

Three sides of integers, each the union of a *first part* `A` (in `[lo₁, hi₁]`, walls `N₁ < N₁'`),
a *second part* `B` (in `[lo₂, hi₂]`, walls `N₂ < N₂'`) and a *remote part* `R` (in `[loR, hiR]`),
avoiding the sums `Q` and `Q + p`. `Geom` collects the numerical conditions on the windows (they say
that the integers used by each contact lie below, resp. above, the walls; on the grids they hold by the
geometry of the limit shape, w5 "fix integer walls ... with a fixed small `ε`").

`side_facts`: for one side `X` (the other two `Y`, `Z`): the two contact slacks (w5 `𝖺_X, 𝖻_X ≥ 0`),
the two remote contacts (w5 (tw3)), the hole count (w5 (tw4)) and the full windows in the equality cases.
-/

namespace BridgePlan.Windows.Remote

open Finset
open scoped Pointwise

theorem contact_end {P₂ P₃ : Finset ℤ} {Q m₁ hi₂ hi₃ N₂ N₃ : ℤ} (h₂ : ∀ y ∈ P₂, y ≤ hi₂)
    (h₃ : ∀ z ∈ P₃, z ≤ hi₃) (hN₂ : N₂ ≤ hi₂ + 1) (hN₃ : N₃ ≤ hi₃ + 1)
    (hav : ∀ y ∈ P₂, ∀ z ∈ P₃, m₁ + y + z ≠ Q) (r₂ : N₂ ≤ Q - m₁ - hi₃) (r₃ : N₃ ≤ Q - m₁ - hi₂) :
    m₁ + fEff P₂ N₂ + fEff P₃ N₃ ≤ Q - 1 := by
  have := contact (P₂ := neg P₂) (P₃ := neg P₃) (Q := -Q) (m₁ := -m₁) (lo₂ := -hi₂) (lo₃ := -hi₃)
    (N₂ := -N₂) (N₃ := -N₃) (fun x hx => by have := h₂ _ (mem_neg.1 hx); omega)
    (fun x hx => by have := h₃ _ (mem_neg.1 hx); omega) (by omega) (by omega)
    (fun y hy z hz hs => hav _ (mem_neg.1 hy) _ (mem_neg.1 hz) (by omega)) (by omega) (by omega)
  rw [sEff_neg, sEff_neg] at this
  omega

/-- Numerical conditions on the windows. -/
structure Geom (p Q lo₁ N₁ N₁' hi₁ lo₂ N₂ N₂' hi₂ loR hiR : ℤ) : Prop where
  w1 : lo₁ ≤ N₁ + 1
  w2 : lo₂ ≤ N₂ + 1
  w3 : N₁' ≤ hi₁ + 1
  w4 : N₂' ≤ hi₂ + 1
  w5 : N₁ < N₁'
  w6 : N₂ < N₂'
  s1 : Q - lo₁ - lo₂ ≤ N₂
  s2 : Q ≤ N₁ + lo₂ + lo₂
  s3 : Q - lo₂ - lo₂ ≤ N₁
  e1 : N₁' ≤ Q - hi₁ - hi₂
  e2 : N₂' ≤ Q - hi₁ - hi₁
  r1 : Q - loR - lo₁ ≤ N₁
  r2 : N₂' ≤ Q + p - hiR - hi₂
  t1 : N₁ < Q + p - hiR - hiR
  t2 : Q + p - loR - loR < N₁'

/-- `P` lies in `[lo, hi]`. -/
def InW (P : Finset ℤ) (lo hi : ℤ) : Prop := ∀ x ∈ P, lo ≤ x ∧ x ≤ hi

lemma mA {A B R : Finset ℤ} {x : ℤ} (h : x ∈ A) : x ∈ A ∪ B ∪ R :=
  Finset.mem_union_left _ (Finset.mem_union_left _ h)
lemma mB {A B R : Finset ℤ} {x : ℤ} (h : x ∈ B) : x ∈ A ∪ B ∪ R :=
  Finset.mem_union_left _ (Finset.mem_union_right _ h)
lemma mR {A B R : Finset ℤ} {x : ℤ} (h : x ∈ R) : x ∈ A ∪ B ∪ R := Finset.mem_union_right _ h

lemma card_le_span {R : Finset ℤ} (h : R.Nonempty) : (R.card : ℤ) ≤ R.max' h - R.min' h + 1 := by
  have hs : R ⊆ Finset.Icc (R.min' h) (R.max' h) := fun x hx =>
    Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
  have := Finset.card_le_card hs
  have hmm := Finset.min'_le R _ (Finset.max'_mem R h)
  rw [Int.card_Icc] at this
  omega

/-- **The facts of one side** `X` (the others `Y`, `Z`). -/
theorem side_facts {p Q lo₁ N₁ N₁' hi₁ lo₂ N₂ N₂' hi₂ loR hiR : ℤ}
    (g : Geom p Q lo₁ N₁ N₁' hi₁ lo₂ N₂ N₂' hi₂ loR hiR)
    {AX BX RX AY BY RY AZ BZ RZ : Finset ℤ}
    (hAX : InW AX lo₁ hi₁) (hAY : InW AY lo₁ hi₁) (hAZ : InW AZ lo₁ hi₁)
    (hBX : InW BX lo₂ hi₂) (hBY : InW BY lo₂ hi₂) (hBZ : InW BZ lo₂ hi₂)
    (hRX : InW RX loR hiR) (hRY : InW RY loR hiR) (hRZ : InW RZ loR hiR)
    (hav : ∀ x ∈ AX ∪ BX ∪ RX, ∀ y ∈ AY ∪ BY ∪ RY, ∀ z ∈ AZ ∪ BZ ∪ RZ,
      x + y + z ≠ Q ∧ x + y + z ≠ Q + p) :
    Q + 1 ≤ sEff AX N₁ + sEff BY N₂ + sEff BZ N₂ ∧
    fEff BX N₂' + fEff AY N₁' + fEff AZ N₁' ≤ Q - 1 ∧
    (∀ ρ ∈ RX, Q + 1 ≤ ρ + sEff AY N₁ + sEff AZ N₁) ∧
    (∀ ρ ∈ RX, ρ + fEff BY N₂' + fEff BZ N₂' ≤ Q + p - 1) ∧
    (RY.Nonempty → RZ.Nonempty → (RY.card : ℤ) + RZ.card - 1 ≤ holes AX N₁ N₁') ∧
    (sEff AX N₁ + sEff BY N₂ + sEff BZ N₂ ≤ Q + 1 →
      AX.filter (· ≤ N₁) = Finset.Icc (sEff AX N₁) N₁) ∧
    (sEff AY N₁ + sEff BX N₂ + sEff BZ N₂ ≤ Q + 1 →
      BX.filter (· ≤ N₂) = Finset.Icc (sEff BX N₂) N₂) ∧
    (Q - 1 ≤ fEff BY N₂' + fEff AX N₁' + fEff AZ N₁' →
      AX.filter (N₁' ≤ ·) = Finset.Icc N₁' (fEff AX N₁')) ∧
    (Q - 1 ≤ fEff BX N₂' + fEff AY N₁' + fEff AZ N₁' →
      BX.filter (N₂' ≤ ·) = Finset.Icc N₂' (fEff BX N₂')) := by
  have lo : ∀ {P : Finset ℤ} {a b : ℤ}, InW P a b → ∀ x ∈ P, a ≤ x := fun h x hx => (h x hx).1
  have hi : ∀ {P : Finset ℤ} {a b : ℤ}, InW P a b → ∀ x ∈ P, x ≤ b := fun h x hx => (h x hx).2
  -- avoidance in the orders used
  have avA : ∀ x ∈ AX, ∀ y ∈ BY, ∀ z ∈ BZ, x + y + z ≠ Q := fun x hx y hy z hz =>
    (hav x (mA hx) y (mB hy) z (mB hz)).1
  have avB : ∀ x ∈ BX, ∀ y ∈ AY, ∀ z ∈ AZ, x + y + z ≠ Q := fun x hx y hy z hz =>
    (hav x (mB hx) y (mA hy) z (mA hz)).1
  have avB' : ∀ x ∈ BX, ∀ y ∈ AY, ∀ z ∈ BZ, x + y + z ≠ Q := fun x hx y hy z hz =>
    (hav x (mB hx) y (mA hy) z (mB hz)).1
  have avA' : ∀ x ∈ AX, ∀ y ∈ AZ, ∀ z ∈ BY, x + y + z ≠ Q := fun x hx y hy z hz h =>
    (hav x (mA hx) z (mB hz) y (mA hy)).1 (by rw [← h]; ring)
  refine ⟨contact_eff (lo hAX) (lo hBY) (lo hBZ) g.w2 g.w2 avA (by linarith [g.s1])
      (by linarith [g.s1]) g.s2,
    contact_end_eff (hi hBX) (hi hAY) (hi hAZ) g.w3 g.w3 avB (by linarith [g.e1])
      (by linarith [g.e1]) (by linarith [g.e2]),
    fun ρ hρ => contact (lo hAY) (lo hAZ) g.w1 g.w1
      (fun y hy z hz => (hav ρ (mR hρ) y (mA hy) z (mA hz)).1)
      (by have := (hRX ρ hρ).1; linarith [g.r1]) (by have := (hRX ρ hρ).1; linarith [g.r1]),
    fun ρ hρ => contact_end (hi hBY) (hi hBZ) g.w4 g.w4
      (fun y hy z hz => (hav ρ (mR hρ) y (mB hy) z (mB hz)).2)
      (by have := (hRX ρ hρ).2; linarith [g.r2]) (by have := (hRX ρ hρ).2; linarith [g.r2]),
    ?_,
    fun h => full_eff (lo hAX) (lo hBY) (lo hBZ) g.w2 g.w2 avA (by linarith [g.s1])
      (by linarith [g.s1]) h,
    fun h => full_eff (lo hBX) (lo hAY) (lo hBZ) g.w1 g.w2 avB' (by linarith [g.s3])
      (by linarith [g.s1]) (by linarith),
    fun h => full_end_eff (hi hAX) (hi hAZ) (hi hBY) g.w3 g.w4 avA' (by linarith [g.e1])
      (by linarith [g.e2]) (by linarith),
    fun h => full_end_eff (hi hBX) (hi hAY) (hi hAZ) g.w3 g.w3 avB (by linarith [g.e1])
      (by linarith [g.e1]) h⟩
  -- (tw4): the holes `Q + p - ρ - ρ'`
  intro hY hZ
  have cd := cauchy_davenport_add_of_linearOrder_isCancelAdd hY hZ
  have hdisj : Disjoint (AX.filter (fun x => N₁ < x ∧ x < N₁'))
      ((RY + RZ).image (fun σ => Q + p - σ)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨ρ, hρ, ρ', hρ', rfl⟩ := Finset.mem_add.1 hσ
    exact (hav _ (mA (Finset.mem_filter.1 hx).1) ρ (mR hρ) ρ' (mR hρ')).2 (by ring)
  have hsub : AX.filter (fun x => N₁ < x ∧ x < N₁') ∪ (RY + RZ).image (fun σ => Q + p - σ) ⊆
      Finset.Ioo N₁ N₁' := by
    refine Finset.union_subset (fun x hx => Finset.mem_Ioo.2 (Finset.mem_filter.1 hx).2) ?_
    intro x hx
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨ρ, hρ, ρ', hρ', rfl⟩ := Finset.mem_add.1 hσ
    have := hRY ρ hρ; have := hRZ ρ' hρ'
    exact Finset.mem_Ioo.2 ⟨by linarith [g.t1], by linarith [g.t2]⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _
    (fun a b h => by simpa using h), Int.card_Ioo] at hc
  have := g.w5
  unfold holes nM
  omega

end BridgePlan.Windows.Remote
