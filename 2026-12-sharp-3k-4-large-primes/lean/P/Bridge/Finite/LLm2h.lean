import P.Bridge.Finite.LLm2d
import P.Bridge.Finite.LLm2f
import P.Bridge.Finite.LLm2g
import P.Bridge.Finite.LNamed
import P.Bridge.Finite.W4bNoHeight

/-!
# Lemma L, the case `l = m − 2`: conclusion (w4b l.1259–1270)

Aperiodic end: `S` misses two residues `q₁ ≠ q₂`; with `d = q₂ − q₁` both reductions have at most one
`d`-end. If `gcd(d, n) = 1`, both are progressions of difference `d` and the positions give a height
modulo `n` (index sums at most `n − 3`), excluded by rigidity (`lemmaNoHeight`, `n ∈ A`). Otherwise
`nongen_false` (with the run bounds of `B mod n`). The periodic case is `P2.false`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace M2

variable {l m a b p : ℤ} {A B : Finset ℤ} (h : M2 l m a b p A B)
include h

/-- The positions height in the generator case. -/
theorem gen_height {n d d' sA sB : ℤ} (hn : 0 < n) (hd' : d * d' ≡ 1 [ZMOD n])
    (hA : ∀ x ∈ resid A n, ((sA - x) * d') % n < (resid A n).card)
    (hB : ∀ y ∈ resid B n, ((sB - y) * d') % n < (resid B n).card)
    (hc : ((resid A n).card : ℤ) + (resid B n).card + 1 = n) (hA2 : 2 ≤ (resid A n).card) :
    ResHeight n (resid A n) (resid B n) := by
  refine ⟨fun x => ((((sA - x) * d') % n : ℤ) : ℚ), fun y => ((((sB - y) * d') % n : ℤ) : ℚ),
    ?_, ?_⟩
  · intro x hx x' hx' y hy y' hy' e
    have hxy : x + y ≡ x' + y' [ZMOD n] := e
    have h1 : ((sA - x) * d') % n + ((sB - y) * d') % n ≡ (sA + sB - (x + y)) * d' [ZMOD n] := by
      have := (Int.mod_modEq ((sA - x) * d') n).add (Int.mod_modEq ((sB - y) * d') n)
      rw [show (sA - x) * d' + (sB - y) * d' = (sA + sB - (x + y)) * d' by ring] at this
      exact this
    have h2 : ((sA - x') * d') % n + ((sB - y') * d') % n ≡ (sA + sB - (x' + y')) * d' [ZMOD n] := by
      have := (Int.mod_modEq ((sA - x') * d') n).add (Int.mod_modEq ((sB - y') * d') n)
      rw [show (sA - x') * d' + (sB - y') * d' = (sA + sB - (x' + y')) * d' by ring] at this
      exact this
    have h3 : (sA + sB - (x + y)) * d' ≡ (sA + sB - (x' + y')) * d' [ZMOD n] :=
      (Int.ModEq.sub_left _ hxy).mul_right _
    have h4 := (h1.trans h3).trans h2.symm
    have b1 := hA x hx; have b2 := hB y hy; have b3 := hA x' hx'; have b4 := hB y' hy'
    have p1 := Int.emod_nonneg ((sA - x) * d') hn.ne'
    have p2 := Int.emod_nonneg ((sB - y) * d') hn.ne'
    have p3 := Int.emod_nonneg ((sA - x') * d') hn.ne'
    have p4 := Int.emod_nonneg ((sB - y') * d') hn.ne'
    have := eq_of_dvd_of_bounds (m := n) (by omega) (by omega) (by omega) (by omega)
      (Int.ModEq.dvd h4.symm)
    simp only
    exact_mod_cast this
  · left
    obtain ⟨x, hx, x', hx', hne⟩ := one_lt_card.1 (show 1 < (resid A n).card by omega)
    refine ⟨x, hx, x', hx', fun e => hne ?_⟩
    have e' : ((sA - x) * d') % n = ((sA - x') * d') % n := by simp only at e; exact_mod_cast e
    have h1 : (sA - x) * d' * d ≡ (sA - x') * d' * d [ZMOD n] := Int.ModEq.mul_right d e'
    have h2 : sA - x ≡ sA - x' [ZMOD n] := by
      have a1 : (sA - x) * d' * d ≡ (sA - x) * 1 [ZMOD n] := by
        rw [show (sA - x) * d' * d = (sA - x) * (d * d') by ring]; exact hd'.mul_left _
      have a2 : (sA - x') * d' * d ≡ (sA - x') * 1 [ZMOD n] := by
        rw [show (sA - x') * d' * d = (sA - x') * (d * d') by ring]; exact hd'.mul_left _
      simpa using (a1.symm.trans h1).trans a2
    have := Int.ModEq.dvd h2
    have hxb := resid_bd hn hx; have hxb' := resid_bd hn hx'
    exact eq_of_dvd_of_bounds hxb.1 hxb.2 hxb'.1 hxb'.2 (by
      rw [show sA - x' - (sA - x) = x - x' by ring] at this; exact this)

set_option maxHeartbeats 1600000 in
/-- **The case `l = m − 2` is impossible.** -/
theorem false (hK : KneserRes) : False := by
  rcases h.kneser_case hK with hb | ⟨hk, K, t, hP⟩
  swap
  · exact hP.false
  obtain ⟨ha, hab, hm, hl, hm26⟩ := h.basics
  obtain ⟨hba, h3B, hnB, hS, hρ⟩ := h.aper_data hb
  have hA := h.cardA; have hB := h.cardB
  have hε2 : ((({0, 3} : Finset ℤ)).filter (fun y => y ∈ B ∧ y + (m - 3) ∈ B)).card ≤ 2 := by
    have := card_filter_le ({0, 3} : Finset ℤ) (fun y => y ∈ B ∧ y + (m - 3) ∈ B)
    rw [card_pair (by norm_num)] at this; exact this
  have hB' : ((resid B (m - 3)).card : ℤ) = a - 2 := by omega
  obtain ⟨n, hn⟩ : ∃ n, n = m - 3 := ⟨_, rfl⟩
  rw [← hn] at hA hB' hS hb
  have hnp : 0 < n := by omega
  -- the two missing residues
  have hSI : resid (A + B) n ⊆ Ico 0 n := fun z hz => mem_Ico.2 (resid_bd hnp hz)
  have hmiss : (Ico 0 n \ resid (A + B) n).card = 2 := by
    have := card_sdiff_add_card_eq_card hSI
    rw [Int.card_Ico, sub_zero] at this
    have : (((Ico 0 n \ resid (A + B) n).card + (resid (A + B) n).card : ℕ) : ℤ) =
      ((n.toNat : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; omega
  obtain ⟨q1, q2, hq12, hqe⟩ := card_eq_two.1 hmiss
  have hq1 : q1 ∈ Ico 0 n \ resid (A + B) n := by rw [hqe]; simp
  have hq2 : q2 ∈ Ico 0 n \ resid (A + B) n := by rw [hqe]; simp
  obtain ⟨hq1a, hq1b⟩ := mem_sdiff.1 hq1
  obtain ⟨hq2a, hq2b⟩ := mem_sdiff.1 hq2
  have hq1' := mem_Ico.1 hq1a; have hq2' := mem_Ico.1 hq2a
  have hnot : ∀ q, q ∉ resid (A + B) n → ∀ x ∈ resid A n, ∀ y ∈ resid B n, (x + y) % n ≠ q := by
    intro q hq x hx y hy e
    apply hq
    rw [← resid_add]
    exact mem_resid.2 ⟨x + y, add_mem_add hx hy, e⟩
  have hnot' : ∀ q, q ∉ resid (A + B) n → ∀ y ∈ resid B n, ∀ x ∈ resid A n, (y + x) % n ≠ q :=
    fun q hq y hy x hx => by rw [add_comm]; exact hnot q hq x hx y hy
  have hAb : ∀ x ∈ resid A n, 0 ≤ x ∧ x < n := fun x hx => resid_bd hnp hx
  have hBb : ∀ x ∈ resid B n, 0 ≤ x ∧ x < n := fun x hx => resid_bd hnp hx
  have hEB := ends_le_one hnp hAb hBb (by omega) hq1' hq2' (hnot q1 hq1b) (hnot q2 hq2b)
  have hEA := ends_le_one hnp hBb hAb (by omega) hq1' hq2' (hnot' q1 hq1b) (hnot' q2 hq2b)
  set d := (q2 - q1) % n with hd
  have hd0 : 0 < d := by
    have := Int.emod_nonneg (q2 - q1) hnp.ne'
    by_contra hc
    have hz : (q2 - q1) % n = 0 := by omega
    have := eq_of_dvd_of_bounds hq2'.1 hq2'.2 hq1'.1 hq1'.2 (Int.dvd_of_emod_eq_zero hz)
    exact hq12 this.symm
  have hdn : d < n := Int.emod_lt_of_pos _ hnp
  by_cases hg : Int.gcd d n = 1
  · -- generator: the positions height
    set d' := Int.gcdA d n
    have hd' : d * d' ≡ 1 [ZMOD n] := by
      have hb := Int.gcd_eq_gcd_ab d n
      rw [hg] at hb
      show (d * d') % n = 1 % n
      rw [show d * d' = 1 + n * (-(Int.gcdB d n)) by push_cast at hb; linarith,
        Int.add_mul_emod_self_left]
    have hs : ∀ X : Finset ℤ, (cends X n d).card ≤ 1 → ∃ s, ∀ e ∈ cends X n d, e = s := by
      intro X hX
      by_cases hne : (cends X n d).Nonempty
      · obtain ⟨e0, he0⟩ := hne
        exact ⟨e0, fun e he => card_le_one.1 hX e he e0 he0⟩
      · exact ⟨0, fun e he => absurd ⟨e, he⟩ hne⟩
    obtain ⟨sA, hsA⟩ := hs _ hEA
    obtain ⟨sB, hsB⟩ := hs _ hEB
    have hR := h.gen_height hnp hd' (fun x hx => ap_index hnp hAb hg hd' hsA hx)
      (fun y hy => ap_index hnp hBb hg hd' hsB hy) (by omega) (by omega)
    have hkn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hnp.le
    have hH := hasHeightMod_of_res (A := A) (B := B) (k := n.toNat) (by omega) (by rw [hkn]; exact hR)
    exact lemmaNoHeight n A B n.toNat hnp h.ld.h0A (by rw [hn]; exact h.An) (by rw [hkn])
      h.ld.hR hH
  · -- not a generator
    have hS1 := h.cstarts_le h3B hnB hρ
    have hE1 := h.cends_le h3B hnB hρ
    rw [← hn] at hS1 hE1
    exact nongen_false (X := resid B n) (by omega) hBb (by omega) hd0 hdn hg hEB hS1 hE1

end M2

/-- **`NoNbLm2Hyp`** (the case `l = m − 2` of Lemma L), from Kneser. -/
theorem noNbLm2_proof (hK : KneserRes) :
    ∀ (l m a b p : ℤ) (A B : Finset ℤ), LD l m a b p A B → 1 ∉ B → m - 1 ∉ B → l = m - 2 →
      FewRuns A B m := by
  intro l m a b p A B hLD h1 hm1 hl
  by_contra hnf
  exact (M2.mk hLD h1 hm1 hl hnf).false hK

end BridgePlan.Finite
