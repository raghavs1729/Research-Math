import P.Bridge.Finite.W4bLStatement
import P.Bridge.Finite.Common

/-!
# Lemma L: data and preliminaries (w4b.tex, proof of `lem:w4b-L`, "Preliminaries")

`LD` collects the hypotheses of `LemmaL`. Basic facts: `T ⊆ [0, l + m]`, the missing residue `q`
modulo `m` (`1 ≤ q < m`, `q, q + m ∉ T`), identity `eq:w4b-modm` in the form "for `s ∉ A`, `s ≠ q`,
exactly one of `s`, `s + m` is in `T`", and the window count modulo `p = 2m − 3`: exactly two of the
pairs `{s, s + p}`, `s ∈ {0, 1, 2}`, lie in `T`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

/-- The hypotheses of Lemma L. -/
structure LD (l m a b p : ℤ) (A B : Finset ℤ) : Prop where
  ha : 13 ≤ a
  hA : InIcc A l
  hB : InIcc B m
  h0A : 0 ∈ A
  hlA : l ∈ A
  h0B : 0 ∈ B
  hmB : m ∈ B
  hl1 : m - 2 ≤ l
  hl2 : l < m
  hcA : (A.card : ℤ) = a
  hcB : (B.card : ℤ) = b
  hab : a ≤ b
  hm : m = a + b
  hp : p = 2 * m - 3
  hT : ((A + B).card : ℤ) = m + a - 1
  hTp : ((resid (A + B) p).card : ℤ) + 2 = (A + B).card
  hres : ((resid (A + B) m).card : ℤ) = m - 1
  hdb : ∀ s, 0 ≤ s → s < m → s ∉ A → ¬ (s ∈ A + B ∧ s + m ∈ A + B)
  hgcd : (A ∪ B).gcd id = 1
  hR : Rigid A B

/-- Window count: for `T ⊆ [0, p + 2]`, `p ≥ 3`, reduction modulo `p` loses exactly the number of
pairs `{s, s + p} ⊆ T`, `s ∈ {0, 1, 2}`. -/
theorem card_window (T : Finset ℤ) (p : ℤ) (hp : 3 ≤ p) (hT : ∀ x ∈ T, 0 ≤ x ∧ x ≤ p + 2) :
    (T.card : ℤ) = (resid T p).card +
      ((({0, 1, 2} : Finset ℤ)).filter (fun s => s ∈ T ∧ s + p ∈ T)).card := by
  set T1 := T.filter (· < p)
  set T2 := (T.filter (fun x => p ≤ x)).image (· - p)
  have hsplit : T.card = T1.card + (T.filter (fun x => p ≤ x)).card := by
    rw [← card_filter_add_card_filter_not (s := T) (p := (· < p))]
    congr 2; ext x; simp
  have hc2 : T2.card = (T.filter (fun x => p ≤ x)).card :=
    card_image_of_injective _ (fun x y e => by simpa using e)
  have hres : resid T p = T1 ∪ T2 := by
    ext s
    simp only [resid, mem_image, mem_union, T1, T2, mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := hT x hx
      by_cases h : x < p
      · left; rw [Int.emod_eq_of_lt (by omega) h]; exact ⟨hx, h⟩
      · right; refine ⟨x, ⟨hx, by omega⟩, ?_⟩
        exact (emod_eq_of_dvd (r := x - p) (by omega) (by omega) ⟨1, by ring⟩).symm
    · rintro (⟨hx, h⟩ | ⟨x, ⟨hx, h⟩, rfl⟩)
      · have := hT s hx
        exact ⟨s, hx, Int.emod_eq_of_lt (by omega) h⟩
      · have := hT x hx
        exact ⟨x, hx, emod_eq_of_dvd (by omega) (by omega) ⟨1, by ring⟩⟩
  have hinter : T1 ∩ T2 = (({0, 1, 2} : Finset ℤ)).filter (fun s => s ∈ T ∧ s + p ∈ T) := by
    ext s
    simp only [mem_inter, T1, T2, mem_filter, mem_image, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hs, -⟩, x, ⟨hx, hpx⟩, rfl⟩
      have := hT x hx; have := hT _ hs
      refine ⟨by omega, hs, by rwa [show x - p + p = x by ring]⟩
    · rintro ⟨h012, hs, hsp⟩
      have := hT s hs
      exact ⟨⟨hs, by omega⟩, s + p, ⟨hsp, by omega⟩, by ring⟩
  have := card_union_add_card_inter T1 T2
  rw [← hres, hinter, hc2] at this
  omega

set_option linter.unusedSectionVars false

/-- The case `1, m − 1 ∉ B` of Lemma L. -/
def NoNbHyp : Prop :=
  ∀ (l m a b p : ℤ) (A B : Finset ℤ), LD l m a b p A B → 1 ∉ B → m - 1 ∉ B → ¬ FewRuns A B m →
    ∃ w : ℤ, ∀ s : ℤ, s % p ∉ resid (A + B) p → ∃ j, 0 ≤ j ∧ j ≤ l - 1 ∧ (w - j - s) % p = 0

namespace LD

variable {l m a b p : ℤ} {A B : Finset ℤ} (h : LD l m a b p A B)
include h

theorem mem_T {x y : ℤ} (hx : x ∈ A) (hy : y ∈ B) : x + y ∈ A + B := add_mem_add hx hy

theorem A_bd {x : ℤ} (hx : x ∈ A) : 0 ≤ x ∧ x ≤ m - 1 := by
  have := h.hA x hx; have := h.hl2; omega

theorem T_bd {s : ℤ} (hs : s ∈ A + B) : 0 ≤ s ∧ s ≤ l + m := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
  have := h.hA x hx; have := h.hB y hy; omega

theorem m_ge : 26 ≤ m := by have := h.ha; have := h.hab; have := h.hm; omega

theorem inA {s : ℤ} (hs : s ∈ A) : s ∈ A + B ∧ s + m ∈ A + B :=
  ⟨by simpa using h.mem_T hs h.h0B, h.mem_T hs h.hmB⟩

theorem mem_resid_m {s : ℤ} (h0 : 0 ≤ s) (h1 : s < m) :
    s ∈ resid (A + B) m ↔ (s ∈ A + B ∨ s + m ∈ A + B) := by
  constructor
  · intro hs
    obtain ⟨t, ht, e⟩ := mem_image.1 hs
    have := h.T_bd ht; have := h.hl2
    by_cases htm : t < m
    · left; rw [Int.emod_eq_of_lt (by omega) htm] at e; rwa [← e]
    · right
      have : t % m = t - m := emod_eq_of_dvd (by omega) (by omega) ⟨1, by ring⟩
      rw [this] at e; rwa [← e, show t - m + m = t by ring]
  · rintro (hs | hs)
    · exact mem_image.2 ⟨s, hs, Int.emod_eq_of_lt h0 h1⟩
    · exact mem_image.2 ⟨s + m, hs, emod_eq_of_dvd h0 h1 ⟨1, by ring⟩⟩

/-- The missing residue `q`. -/
theorem exists_q : ∃ q, 1 ≤ q ∧ q < m ∧ q ∉ A + B ∧ q + m ∉ A + B ∧
    ∀ s, 0 ≤ s → s < m → s ≠ q → (s ∈ A + B ∨ s + m ∈ A + B) := by
  have hsub : resid (A + B) m ⊆ Ico 0 m := by
    intro s hs
    obtain ⟨t, -, rfl⟩ := mem_image.1 hs
    have := h.m_ge
    exact mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hc : ((Ico 0 m \ resid (A + B) m).card : ℤ) = 1 := by
    rw [card_sdiff_of_subset hsub]
    have := h.hres; have := h.m_ge
    simp only [Int.card_Ico, sub_zero]
    have h1 := card_le_card hsub
    simp only [Int.card_Ico, sub_zero] at h1
    omega
  obtain ⟨q, hq⟩ := card_eq_one.1 (by exact_mod_cast hc)
  have hqm : q ∈ Ico 0 m \ resid (A + B) m := by rw [hq]; exact mem_singleton_self q
  obtain ⟨hq1, hq2⟩ := mem_sdiff.1 hqm
  obtain ⟨hq0, hqm'⟩ := mem_Ico.1 hq1
  rw [h.mem_resid_m hq0 hqm'] at hq2
  push Not at hq2
  refine ⟨q, ?_, hqm', hq2.1, hq2.2, ?_⟩
  · by_contra hq; have : q = 0 := by omega
    subst this; exact hq2.1 (by simpa using h.mem_T h.h0A h.h0B)
  · intro s hs0 hs1 hsq
    by_contra hn
    have : s ∈ Ico 0 m \ resid (A + B) m :=
      mem_sdiff.2 ⟨mem_Ico.2 ⟨hs0, hs1⟩, fun hr => hn ((h.mem_resid_m hs0 hs1).1 hr)⟩
    rw [hq] at this
    exact hsq (mem_singleton.1 this)

theorem window : ((({0, 1, 2} : Finset ℤ)).filter
    (fun s => s ∈ A + B ∧ s + p ∈ A + B)).card = 2 := by
  have := card_window (A + B) p (by have := h.m_ge; have := h.hp; omega) (fun x hx => by
    have := h.T_bd hx; have := h.hp; have := h.hl2; omega)
  have := h.hTp
  omega

end LD

end BridgePlan.Finite
