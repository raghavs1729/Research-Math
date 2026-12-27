import P.Bridge.Finite.LNoBasic
import P.Bridge.Finite.LLm2e
import P.Bridge.Finite.LNamed
import P.Bridge.Finite.W4bNoHeight

/-!
# Critical splitting (step (iii) of the no-neighbour case): heights

Tools for `CritSplitHyp`: a residue height modulo `k ∣ l` on the reductions of `(A, B)` is excluded
(`N3.noRes`); coset heights (`coset_res`, `coset_res'`); position heights for two progressions of a
common generating difference (`pos_res`); `A ∪ B` meets a nonzero class modulo every `g ≥ 2`, `g ∣ l`
(`N3.gen_cls`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

theorem resHeight_swapC {n : ℤ} {U V : Finset ℤ} (h : ResHeight n V U) : ResHeight n U V := by
  obtain ⟨f, g, hfg, hnc⟩ := h
  refine ⟨g, f, fun x hx x' hx' y hy y' hy' e => ?_, hnc.symm⟩
  have := hfg y hy y' hy' x hx x' hx' (by rwa [add_comm y x, add_comm y' x'])
  linarith

/-- A coset height: `X` inside the subgroup of index `g`, `Y` meeting two classes. -/
theorem coset_res {X Y : Finset ℤ} {n g : ℤ} (hgn : g ∣ n) (hX : ∀ x ∈ X, x % g = 0)
    (hY : ∃ y ∈ Y, ∃ y' ∈ Y, y % g ≠ y' % g) : ResHeight n X Y := by
  refine ⟨fun _ => 0, fun y => ((y % g : ℤ) : ℚ), fun x hx x' hx' y hy y' hy' e => ?_, Or.inr ?_⟩
  · have e' : (x + y) % g = (x' + y') % g := by
      rw [← Int.emod_emod_of_dvd (x + y) hgn, e, Int.emod_emod_of_dvd _ hgn]
    rw [Int.add_emod, hX x hx, Int.add_emod x', hX x' hx', zero_add, zero_add,
      Int.emod_emod_of_dvd _ (dvd_refl g), Int.emod_emod_of_dvd _ (dvd_refl g)] at e'
    simp only [zero_add]; exact_mod_cast e'
  · obtain ⟨y, hy, y', hy', hne⟩ := hY
    exact ⟨y, hy, y', hy', fun e => hne (by simp only at e; exact_mod_cast e)⟩

theorem coset_res' {X Y : Finset ℤ} {n g : ℤ} (hgn : g ∣ n) (hY : ∀ y ∈ Y, y % g = 0)
    (hX : ∃ x ∈ X, ∃ x' ∈ X, x % g ≠ x' % g) : ResHeight n X Y :=
  resHeight_swapC (coset_res hgn hY hX)

/-- Position heights for two progressions of a common generating difference. -/
theorem pos_res {X Y : Finset ℤ} {n d d' sX sY : ℤ} (hn : 0 < n) (hd' : d * d' ≡ 1 [ZMOD n])
    (hXi : ∀ x ∈ X, ((sX - x) * d') % n < X.card) (hYi : ∀ y ∈ Y, ((sY - y) * d') % n < Y.card)
    (hc : (X.card : ℤ) + Y.card ≤ n) (hX2 : 2 ≤ X.card) (hXb : ∀ x ∈ X, 0 ≤ x ∧ x < n) :
    ResHeight n X Y := by
  refine ⟨fun x => ((((sX - x) * d') % n : ℤ) : ℚ), fun y => ((((sY - y) * d') % n : ℤ) : ℚ),
    ?_, ?_⟩
  · intro x hx x' hx' y hy y' hy' e
    have hxy : x + y ≡ x' + y' [ZMOD n] := e
    have h1 : ((sX - x) * d') % n + ((sY - y) * d') % n ≡ (sX + sY - (x + y)) * d' [ZMOD n] := by
      have := (Int.mod_modEq ((sX - x) * d') n).add (Int.mod_modEq ((sY - y) * d') n)
      rw [show (sX - x) * d' + (sY - y) * d' = (sX + sY - (x + y)) * d' by ring] at this
      exact this
    have h2 : ((sX - x') * d') % n + ((sY - y') * d') % n ≡ (sX + sY - (x' + y')) * d' [ZMOD n] := by
      have := (Int.mod_modEq ((sX - x') * d') n).add (Int.mod_modEq ((sY - y') * d') n)
      rw [show (sX - x') * d' + (sY - y') * d' = (sX + sY - (x' + y')) * d' by ring] at this
      exact this
    have h3 : (sX + sY - (x + y)) * d' ≡ (sX + sY - (x' + y')) * d' [ZMOD n] :=
      (Int.ModEq.sub_left _ hxy).mul_right _
    have h4 := (h1.trans h3).trans h2.symm
    have b1 := hXi x hx; have b2 := hYi y hy; have b3 := hXi x' hx'; have b4 := hYi y' hy'
    have p1 := Int.emod_nonneg ((sX - x) * d') hn.ne'
    have p2 := Int.emod_nonneg ((sY - y) * d') hn.ne'
    have p3 := Int.emod_nonneg ((sX - x') * d') hn.ne'
    have p4 := Int.emod_nonneg ((sY - y') * d') hn.ne'
    have := eq_of_dvd_of_bounds (m := n) (by omega) (by omega) (by omega) (by omega)
      (Int.ModEq.dvd h4.symm)
    simp only
    exact_mod_cast this
  · left
    obtain ⟨x, hx, x', hx', hne⟩ := one_lt_card.1 (show 1 < X.card by omega)
    refine ⟨x, hx, x', hx', fun e => hne ?_⟩
    have e' : ((sX - x) * d') % n = ((sX - x') * d') % n := by simp only at e; exact_mod_cast e
    have h1 : (sX - x) * d' * d ≡ (sX - x') * d' * d [ZMOD n] := Int.ModEq.mul_right d e'
    have h2 : sX - x ≡ sX - x' [ZMOD n] := by
      have a1 : (sX - x) * d' * d ≡ (sX - x) * 1 [ZMOD n] := by
        rw [show (sX - x) * d' * d = (sX - x) * (d * d') by ring]; exact hd'.mul_left _
      have a2 : (sX - x') * d' * d ≡ (sX - x') * 1 [ZMOD n] := by
        rw [show (sX - x') * d' * d = (sX - x') * (d * d') by ring]; exact hd'.mul_left _
      simpa using (a1.symm.trans h1).trans a2
    have := Int.ModEq.dvd h2
    have hxb := hXb x hx; have hxb' := hXb x' hx'
    exact eq_of_dvd_of_bounds hxb.1 hxb.2 hxb'.1 hxb'.2 (by
      rw [show sX - x' - (sX - x) = x - x' by ring] at this; exact this)

namespace N3

variable {l m a b p q w : ℤ} {A B : Finset ℤ} (h : N3 l m a b p q w A B)
include h

/-- No residue height modulo a divisor of `l` (rigidity, `l ∈ A`). -/
theorem noRes {k : ℤ} (hk : 0 < k) (hkl : k ∣ l) (hR : ResHeight k (resid A k) (resid B k)) :
    False := by
  have hkn : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk.le
  have hH := hasHeightMod_of_res (A := A) (B := B) (k := k.toNat) (by omega) (by rw [hkn]; exact hR)
  have hl := h.lpos
  exact lemmaNoHeight l A B k.toNat (by omega) h.nb.lq.ld.h0A h.nb.lq.ld.hlA (by rw [hkn]; exact hkl)
    h.nb.lq.ld.hR hH

/-- A residue height modulo `l` on `(A', B')` is excluded. -/
theorem noRes' (hR : ResHeight l (resid A l) (resid B l)) : False :=
  h.noRes (by have := h.lpos; omega) (dvd_refl l) hR

/-- `A ∪ B` generates: not all residues lie in the subgroup of index `g ≥ 2`. -/
theorem gen_cls {g : ℤ} (hg : 2 ≤ g) (hgl : g ∣ l) (hA : ∀ x ∈ resid A l, x % g = 0)
    (hB : ∀ y ∈ resid B l, y % g = 0) : False := by
  have hdiv : ∀ z ∈ A ∪ B, g ∣ z := by
    intro z hz
    apply Int.dvd_of_emod_eq_zero
    rcases mem_union.1 hz with hz | hz
    · have := hA _ (mem_resid.2 ⟨z, hz, rfl⟩); rwa [Int.emod_emod_of_dvd _ hgl] at this
    · have := hB _ (mem_resid.2 ⟨z, hz, rfl⟩); rwa [Int.emod_emod_of_dvd _ hgl] at this
  have hg1 : g ∣ (A ∪ B).gcd id := Finset.dvd_gcd (fun z hz => hdiv z hz)
  rw [h.nb.lq.ld.hgcd] at hg1
  have := Int.le_of_dvd one_pos hg1
  omega

end N3

end BridgePlan.Finite
