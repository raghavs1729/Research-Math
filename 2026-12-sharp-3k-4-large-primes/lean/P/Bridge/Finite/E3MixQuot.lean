import P.Bridge.Finite.E3MixClass
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Lemma E3, mixed case, `g = gcd(d, m) = 2f + 1 ≥ 3`

`k = m/g = 2t`. `k = 2`: the class of `α` is `{α}`, `F + G₀ ⊆ U` (`G₀` = full classes without `β`'s),
Kneser in `ℤ/g` gives a period dividing `2f + 1` and `f` or `f + 1`: impossible. `k ≥ 4`: `F + F ⊆ U`
(Cauchy–Davenport in `ℤ` and pigeonhole: two sums with one residue modulo `m`); for `f ≥ 3` Kneser is
impossible as before; for `f = 1` (`g = 3`) and `f = 2` (`g = 5`, `U` a three-term progression) there
is an explicit nonconstant height modulo `g`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Fermat modulo 5 for a difference of two distinct residues. -/
theorem fermat5 (x1 x2 : ℤ) (h1 : 0 ≤ x1 ∧ x1 < 5) (h2 : 0 ≤ x2 ∧ x2 < 5) (h12 : x1 ≠ x2) :
    (5 : ℤ) ∣ (x2 - x1) ^ 4 - 1 := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = x2 - x1 := ⟨_, rfl⟩
  rw [← hδ]
  have : -4 ≤ δ ∧ δ ≤ 4 ∧ δ ≠ 0 := by omega
  obtain ⟨hl, hu, hne⟩ := this
  interval_cases δ <;> first | omega | norm_num

/-- Positions along `{2x₁, x₁ + x₂, 2x₂}` in `ℤ/5`: `p(z) = ((z − 2x₁)(x₂ − x₁)³) mod 5` takes
the values `0, 1, 2` on that set and is additive there. -/
theorem pos5 (x1 x2 c : ℤ) (h1 : 0 ≤ x1 ∧ x1 < 5) (h2 : 0 ≤ x2 ∧ x2 < 5)
    (hc : 0 ≤ c ∧ c < 5) (h12 : x1 ≠ x2) (h1c : x1 ≠ c) (h2c : x2 ≠ c)
    (s11 : (x1 + x1) % 5 = c ∨ (x1 + x1) % 5 = x1 ∨ (x1 + x1) % 5 = x2)
    (s12 : (x1 + x2) % 5 = c ∨ (x1 + x2) % 5 = x1 ∨ (x1 + x2) % 5 = x2)
    (s22 : (x2 + x2) % 5 = c ∨ (x2 + x2) % 5 = x1 ∨ (x2 + x2) % 5 = x2) :
    (∀ z, (z % 5 = c ∨ z % 5 = x1 ∨ z % 5 = x2) →
      0 ≤ ((z - 2 * x1) * (x2 - x1) ^ 3) % 5 ∧ ((z - 2 * x1) * (x2 - x1) ^ 3) % 5 ≤ 2) ∧
    ((x1 - 2 * x1) * (x2 - x1) ^ 3) % 5 ≠ ((x2 - 2 * x1) * (x2 - x1) ^ 3) % 5 := by
  have hF := fermat5 x1 x2 h1 h2 h12
  set E := (x2 - x1) ^ 3 with hE
  have hE4 : (x2 - x1) * E = (x2 - x1) ^ 4 := by rw [hE]; ring
  constructor
  · intro z hz
    have hz' : z % 5 = (x1 + x1) % 5 ∨ z % 5 = (x1 + x2) % 5 ∨ z % 5 = (x2 + x2) % 5 := by omega
    have hb := Int.emod_nonneg ((z - 2 * x1) * E) (by norm_num : (5 : ℤ) ≠ 0)
    refine ⟨hb, ?_⟩
    have hdz := dvd_sub_emod 5 z
    rcases hz' with e | e | e
    · rw [emod_eq_of_dvd (r := 0) le_rfl (by norm_num) (by
        have := dvd_sub hdz (dvd_sub_emod 5 (x1 + x1)); rw [e] at this
        rw [show (z - 2 * x1) * E - 0 = (z - z % 5 - (x1 + x1 - (x1 + x1) % 5)) * E by rw [e]; ring]
        exact dvd_mul_of_dvd_left (by rwa [← e] at this ⊢) E)]
      norm_num
    · rw [emod_eq_of_dvd (r := 1) (by norm_num) (by norm_num) (by
        have d2 := dvd_sub_emod 5 (x1 + x2)
        rw [show (z - 2 * x1) * E - 1 = (z - z % 5 - (x1 + x2 - (x1 + x2) % 5)) * E +
          ((x2 - x1) ^ 4 - 1) by rw [e, ← hE4]; ring]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_sub hdz d2) E) hF)] <;> norm_num
    · rw [emod_eq_of_dvd (r := 2) (by norm_num) (by norm_num) (by
        have d2 := dvd_sub_emod 5 (x2 + x2)
        rw [show (z - 2 * x1) * E - 2 = (z - z % 5 - (x2 + x2 - (x2 + x2) % 5)) * E +
          2 * ((x2 - x1) ^ 4 - 1) by rw [e, ← hE4]; ring]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_sub hdz d2) E) (dvd_mul_of_dvd_right hF 2))] <;> norm_num
  · intro he
    have := dvd_sub (dvd_sub_emod 5 ((x1 - 2 * x1) * E)) (dvd_sub_emod 5 ((x2 - 2 * x1) * E))
    rw [he, show (x1 - 2 * x1) * E - (x2 - 2 * x1) * E % 5 - ((x2 - 2 * x1) * E -
      (x2 - 2 * x1) * E % 5) = -((x2 - x1) ^ 4 - 1) - 1 by rw [← hE4]; ring] at this
    have h1' := dvd_add this hF
    rw [show -((x2 - x1) ^ 4 - 1) - 1 + ((x2 - x1) ^ 4 - 1) = -1 by ring] at h1'
    omega

theorem pos5_add (x1 x2 a b u v : ℤ) (ha : 0 ≤ ((a - 2 * x1) * (x2 - x1) ^ 3) % 5 ∧
      ((a - 2 * x1) * (x2 - x1) ^ 3) % 5 ≤ 2)
    (hb : 0 ≤ ((b - 2 * x1) * (x2 - x1) ^ 3) % 5 ∧ ((b - 2 * x1) * (x2 - x1) ^ 3) % 5 ≤ 2)
    (hu : 0 ≤ ((u - 2 * x1) * (x2 - x1) ^ 3) % 5 ∧ ((u - 2 * x1) * (x2 - x1) ^ 3) % 5 ≤ 2)
    (hv : 0 ≤ ((v - 2 * x1) * (x2 - x1) ^ 3) % 5 ∧ ((v - 2 * x1) * (x2 - x1) ^ 3) % 5 ≤ 2)
    (e : (a + b) % 5 = (u + v) % 5) :
    ((a - 2 * x1) * (x2 - x1) ^ 3) % 5 + ((b - 2 * x1) * (x2 - x1) ^ 3) % 5 =
      ((u - 2 * x1) * (x2 - x1) ^ 3) % 5 + ((v - 2 * x1) * (x2 - x1) ^ 3) % 5 := by
  set E := (x2 - x1) ^ 3
  have hd : (5 : ℤ) ∣ (a + b) - (u + v) := by
    have := dvd_sub (dvd_sub_emod 5 (a + b)) (dvd_sub_emod 5 (u + v))
    rwa [e, show a + b - (u + v) % 5 - (u + v - (u + v) % 5) = a + b - (u + v) by ring] at this
  have := dvd_add (dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_left hd E)
    (dvd_sub_emod 5 ((u - 2 * x1) * E))) (dvd_sub_emod 5 ((a - 2 * x1) * E)))
    (dvd_sub_emod 5 ((b - 2 * x1) * E))) (dvd_sub_emod 5 ((v - 2 * x1) * E))
  rw [show (a + b - (u + v)) * E + ((u - 2 * x1) * E - (u - 2 * x1) * E % 5) -
      ((a - 2 * x1) * E - (a - 2 * x1) * E % 5) - ((b - 2 * x1) * E - (b - 2 * x1) * E % 5) +
      ((v - 2 * x1) * E - (v - 2 * x1) * E % 5) =
      ((a - 2 * x1) * E % 5 + (b - 2 * x1) * E % 5) - ((u - 2 * x1) * E % 5 + (v - 2 * x1) * E % 5)
    by ring] at this
  omega

namespace E3P

variable {m α β q q' : ℤ} {W : Finset ℤ} (h : E3P m α β q q' W)
include h

theorem mixed_quot (hK : KneserRes) (d : ℤ) (hdm : ¬ m ∣ d)
    (hS1 : ∀ v ∈ W.erase m, v ≠ α → (v - d) % m ∈ W.erase m) (hS2 : (α - d) % m ∉ W.erase m)
    (hg2 : 2 ≤ (Int.gcd d m : ℤ)) :
    ∃ n : ℕ, n ∣ m.toNat ∧ HasHeightMod (W.erase α) (W.erase β) n := by
  obtain ⟨f, t, hgf, hkt, ht1, hf1, hcl, hcF, hcLα⟩ := h.mixed_classes d hdm hS1 hS2 hg2
  obtain ⟨hLb, hcL, hinR⟩ := h.L_data
  have hm := h.hm; have hm0 := h.mpos
  have hα1 := h.α1; have hα2 := h.α2; have hβ1 := h.β1; have hβ2 := h.β2
  set L := W.erase m with hL
  set g : ℤ := (Int.gcd d m : ℤ) with hg
  have hgm : g ∣ m := Int.gcd_dvd_right _ _
  have hg0 : 0 < g := by omega
  have hmg : m = g * (2 * t) := by rw [← hkt]; exact (Int.mul_ediv_cancel' hgm).symm
  set cα := α % g with hcα
  have hcαb : 0 ≤ cα ∧ cα < g := ⟨Int.emod_nonneg _ hg0.ne', Int.emod_lt_of_pos _ hg0⟩
  set F := L.filter (fun v => v % g ≠ cα ∧ v < g) with hF
  set Lα := L.filter (fun v => v % g = cα) with hLα
  have hcF' : (F.card : ℤ) = f := hcF
  have hcLα' : (Lα.card : ℤ) = t := hcLα
  have hFb : ∀ c ∈ F, c ∈ L ∧ 0 ≤ c ∧ c < g ∧ c ≠ cα := by
    intro c hc
    obtain ⟨hcL', hcc, hcg⟩ := mem_filter.1 hc
    have h0 := (hLb c hcL').1
    exact ⟨hcL', h0, hcg, by rwa [Int.emod_eq_of_lt h0 hcg] at hcc⟩
  -- the elements of a full class
  have hfull : ∀ c ∈ F, ∀ j : ℤ, 0 ≤ j → j < 2 * t → c + j * g ∈ W ∧ c + j * g ≠ α ∧ c + j * g < m := by
    intro c hc j hj0 hj1
    obtain ⟨hcL', h0, hcg, hcc⟩ := hFb c hc
    have hlt : c + j * g < m := by rw [hmg]; nlinarith
    have hmem := hcl c hcL' (by rwa [Int.emod_eq_of_lt h0 hcg]) j
    rw [Int.emod_eq_of_lt (by nlinarith) hlt] at hmem
    refine ⟨(mem_erase.1 hmem).2, fun e => hcc ?_, hlt⟩
    rw [hcα, ← e, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 hcg]
  -- residues of `Λ` fall in `F ∪ {cα}`
  have hU : ∀ v ∈ L, v % g = cα ∨ v % g ∈ F := by
    intro v hv
    by_cases e : v % g = cα
    · exact .inl e
    · right
      have := hcl v hv e (-(v / g))
      rw [show v + -(v / g) * g = v % g by rw [Int.emod_def]; ring,
        Int.emod_eq_of_lt (Int.emod_nonneg _ hg0.ne') (by have := Int.emod_lt_of_pos v hg0; nlinarith)]
        at this
      exact mem_filter.2 ⟨this, by rwa [Int.emod_emod_of_dvd _ (dvd_refl g)], Int.emod_lt_of_pos _ hg0⟩
  have hresL : ∀ w ∈ W, w % m ∈ L := by
    intro w hw
    have := h.mem_le hw
    rcases lt_or_eq_of_le this.2 with e | e
    · rw [Int.emod_eq_of_lt this.1 e]; exact mem_erase.2 ⟨by omega, hw⟩
    · rw [e, Int.emod_self]; exact mem_erase.2 ⟨by omega, h.h0⟩
  have hresU : ∀ w ∈ W, w % g = cα ∨ w % g ∈ F := by
    intro w hw
    have := hU _ (hresL w hw)
    rwa [Int.emod_emod_of_dvd _ hgm] at this
  have hcαF : cα ∉ F := fun hc => (hFb cα hc).2.2.2 rfl
  -- two sums with one residue modulo `m` put the class of the sum in `U`
  have hsumU : ∀ s1 s2, s1 ∈ W.erase α + W.erase β → s2 ∈ W.erase α + W.erase β → s1 < s2 →
      s1 % m = s2 % m → s1 % g = cα ∨ s1 % g ∈ F := by
    intro s1 s2 h1 h2 hlt he
    have hb : ∀ s ∈ W.erase α + W.erase β, 0 ≤ s ∧ s ≤ 2 * m := by
      intro s hs
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hs
      have := h.mem_le (mem_erase.1 hu).2; have := h.mem_le (mem_erase.1 hv).2; constructor <;> omega
    have hb1 := hb s1 h1; have hb2 := hb s2 h2
    have hd := dvd_sub (dvd_sub_emod m s2) (dvd_sub_emod m s1)
    rw [he, show s2 - s2 % m - (s1 - s2 % m) = s2 - s1 by ring] at hd
    obtain ⟨c, hc⟩ := hd
    have hc1 : c = 1 ∨ c = 2 := by
      rcases (show c ≤ 0 ∨ c = 1 ∨ c = 2 ∨ 3 ≤ c by omega) with e | e | e | e
      · nlinarith
      · exact .inl e
      · exact .inr e
      · nlinarith
    rcases hc1 with rfl | rfl
    · have h3 := h.two_reps h1 (by rw [show s1 + m = s2 by linarith]; exact h2)
      have hr : s1 % m ∈ L := mem_erase.2 ⟨by have := Int.emod_lt_of_pos s1 hm0; omega, h3⟩
      have := hU _ hr
      rwa [Int.emod_emod_of_dvd _ hgm] at this
    · have e1 : s1 = 0 := by omega
      rw [e1]
      have := hU 0 (mem_erase.2 ⟨by omega, h.h0⟩)
      exact this
  -- Kneser excludes `F + G ⊆ U` with `|F| + |G| ≥ 2f − 1`, `|U| = f + 1`, `g = 2f + 1`
  have kneser_ex : ∀ G : Finset ℤ, G ⊆ F → 3 ≤ G.card →
      (∀ x ∈ F, ∀ y ∈ G, (x + y) % g = cα ∨ (x + y) % g ∈ F) → False := by
    intro G hGF hcG hsum
    have hGne : G.Nonempty := card_pos.1 (by omega)
    have hFne : F.Nonempty := card_pos.1 (by omega)
    have hFb' : ∀ x ∈ F, 0 ≤ x ∧ x < g := fun x hx => ⟨(hFb x hx).2.1, (hFb x hx).2.2.1⟩
    have hGb : ∀ y ∈ G, 0 ≤ y ∧ y < g := fun y hy => hFb' y (hGF hy)
    obtain ⟨hk, hk0, hkg, hkS, -, hkb⟩ := hK g F G hg0 hFne hGne hFb' hGb
    set S0 := (F + G).image (· % g)
    have hS0U : S0 ⊆ insert cα F := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hu
      rcases hsum x hx y hy with e | e
      · rw [e]; exact mem_insert_self _ _
      · exact mem_insert_of_mem e
    have hS0le := card_le_card hS0U
    rw [card_insert_of_notMem hcαF] at hS0le
    have hS0ge : (F.card : ℤ) ≤ S0.card := by
      obtain ⟨y0, hy0⟩ := hGne
      have hsub : F.image (fun x => (x + y0) % g) ⊆ S0 := fun z hz => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz; exact mem_image.2 ⟨x + y0, add_mem_add hx hy0, rfl⟩
      have := card_le_card hsub
      rw [card_image_of_injOn] at this
      · exact_mod_cast this
      · intro x hx x' hx' e
        simp only at e
        have h1 := hFb' x hx; have h2 := hFb' x' hx'
        apply eq_of_dvd_of_bounds h1.1 h1.2 h2.1 h2.2
        have d1 := dvd_sub_emod g (x + y0); have d2 := dvd_sub_emod g (x' + y0)
        rw [e] at d1
        have := dvd_sub d1 d2
        rwa [show x + y0 - (x' + y0) % g - (x' + y0 - (x' + y0) % g) = x - x' by ring] at this
    have hkle : hk ≤ S0.card := Int.le_of_dvd (by omega) hkS
    -- `hk` divides `2f + 1` and `f` or `f + 1`
    have hk1 : hk ∣ 1 := by
      rcases (show (S0.card : ℤ) = f ∨ (S0.card : ℤ) = f + 1 by omega) with e | e
      · rw [e] at hkS
        have := dvd_sub hkg (dvd_mul_of_dvd_right hkS 2)
        rwa [hgf, show 2 * f + 1 - 2 * f = 1 by ring] at this
      · rw [e] at hkS
        have := dvd_sub (dvd_mul_of_dvd_right hkS 2) hkg
        rwa [hgf, show 2 * (f + 1) - (2 * f + 1) = 1 by ring] at this
    have := Int.le_of_dvd (by norm_num) hk1
    omega
  -- the two cases `k = 2`, `k ≥ 4`
  rcases (show t = 1 ∨ 2 ≤ t by omega) with ht | ht
  · -- `k = 2`: `Lα = {α}`
    exfalso
    have hLα1 : ∀ v ∈ L, v % g = cα → v = α := by
      intro v hv hvc
      have hαLα : α ∈ Lα := mem_filter.2 ⟨mem_erase.2 ⟨by omega, h.αW⟩, rfl⟩
      have hvLα : v ∈ Lα := mem_filter.2 ⟨hv, hvc⟩
      have := card_le_one.1 (show Lα.card ≤ 1 by omega) v hvLα α hαLα
      exact this
    have hβF : β % g ∈ F := by
      rcases hU β (mem_erase.2 ⟨by omega, h.βW⟩) with e | e
      · exact absurd (hLα1 β (mem_erase.2 ⟨by omega, h.βW⟩) e).symm h.αβ
      · exact e
    have hcG : ((F.erase (β % g)).card : ℤ) = f - 1 := by
      rw [card_erase_of_mem hβF]; have := card_pos.2 ⟨_, hβF⟩; omega
    have hm2g : m = 2 * g := by rw [hmg, ht]; ring
    have hf5 : 5 ≤ f := by omega
    refine kneser_ex (F.erase (β % g)) (erase_subset _ _) (by omega) ?_
    intro x hx y hy
    obtain ⟨hyβ, hyF⟩ := mem_erase.1 hy
    have hx0 := hfull x hx 0 le_rfl (by omega); have hx1 := hfull x hx 1 (by omega) (by omega)
    have hy0 := hfull y hyF 0 le_rfl (by omega); have hy1 := hfull y hyF 1 (by omega) (by omega)
    simp only [zero_mul, add_zero, one_mul] at hx0 hx1 hy0 hy1
    have hyb := hFb y hyF
    have hyβ' : y ≠ β := fun e => hyβ (by rw [← e, Int.emod_eq_of_lt hyb.2.1 hyb.2.2.1])
    have hyβ'' : y + g ≠ β := fun e => hyβ (by rw [← e, Int.add_emod_right, Int.emod_eq_of_lt hyb.2.1 hyb.2.2.1])
    have hs1 : x + y ∈ W.erase α + W.erase β :=
      add_mem_add (mem_erase.2 ⟨hx0.2.1, hx0.1⟩) (mem_erase.2 ⟨hyβ', hy0.1⟩)
    have hs2 : x + y + 2 * g ∈ W.erase α + W.erase β := by
      have := add_mem_add (mem_erase.2 ⟨hx1.2.1, hx1.1⟩) (mem_erase.2 ⟨hyβ'', hy1.1⟩)
      rwa [show x + g + (y + g) = x + y + 2 * g by ring] at this
    have := hsumU (x + y) (x + y + 2 * g) hs1 hs2 (by omega)
      (by rw [show x + y + 2 * g = x + y + 1 * m by rw [hmg, ht]; ring, Int.add_mul_emod_self_right])
    exact this
  -- `k ≥ 4`: `F + F ⊆ U`
  have hFF : ∀ x ∈ F, ∀ y ∈ F, (x + y) % g = cα ∨ (x + y) % g ∈ F := by
    intro x hx y hy
    have hinj : ∀ c : ℤ, Set.InjOn (fun j : ℕ => c + j * g) (range (2 * t).toNat) := by
      intro c j _ j' _ e
      simp only at e
      have : (j : ℤ) * g = j' * g := by linarith
      exact_mod_cast mul_right_cancel₀ hg0.ne' this
    have hAx : ((range (2 * t).toNat).image (fun j : ℕ => x + j * g)).card = (2 * t).toNat := by
      rw [card_image_of_injOn (hinj x), card_range]
    have hBy : (2 * t).toNat - 1 ≤
        (((range (2 * t).toNat).image (fun j : ℕ => y + j * g)).erase β).card := by
      have := card_image_of_injOn (hinj y) (s := range (2 * t).toNat)
      rw [card_range] at this
      rw [card_erase_eq_ite]; split_ifs <;> omega
    set Ax := (range (2 * t).toNat).image (fun j : ℕ => x + j * g)
    set By := ((range (2 * t).toNat).image (fun j : ℕ => y + j * g)).erase β
    have hAxA : Ax ⊆ W.erase α := by
      intro z hz; obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
      rw [mem_range] at hj
      have := hfull x hx j (by omega) (by omega)
      exact mem_erase.2 ⟨this.2.1, this.1⟩
    have hByB : By ⊆ W.erase β := by
      intro z hz
      obtain ⟨hzβ, hz'⟩ := mem_erase.1 hz
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hz'
      rw [mem_range] at hj
      exact mem_erase.2 ⟨hzβ, (hfull y hy j (by omega) (by omega)).1⟩
    have hAxne : Ax.Nonempty := card_pos.1 (by omega)
    have hByne : By.Nonempty := card_pos.1 (by omega)
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hAxne hByne
    -- pigeonhole into the residue class of `x + y`
    have hmaps : Set.MapsTo (· % m) (Ax + By : Finset ℤ) (cls m g (x + y)) := by
      intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 (mem_coe.1 hz)
      obtain ⟨j, -, rfl⟩ := mem_image.1 hu
      obtain ⟨j', -, rfl⟩ := mem_image.1 (mem_of_mem_erase hv)
      show (x + ↑j * g + (y + ↑j' * g)) % m ∈ (cls m g (x + y) : Set ℤ)
      have hlt := Int.emod_lt_of_pos (x + ↑j * g + (y + ↑j' * g)) hm0
      refine mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 ⟨Int.emod_nonneg _ hm0.ne', by omega⟩, ?_⟩)
      rw [Int.emod_emod_of_dvd _ hgm, show x + ↑j * g + (y + ↑j' * g) = x + y + (j + j') * g by ring,
        Int.add_mul_emod_self_right]
    have hcls := card_cls (c := x + y) hg0 hgm hm0
    rw [hkt] at hcls
    obtain ⟨s1, hs1, s2, hs2, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by omega) hmaps
    have hs1T : s1 ∈ W.erase α + W.erase β := add_subset_add hAxA hByB hs1
    have hs2T : s2 ∈ W.erase α + W.erase β := add_subset_add hAxA hByB hs2
    have hmod1 : s1 % g = (x + y) % g := by
      have := hmaps (mem_coe.2 hs1); rw [mem_coe, cls, mem_filter] at this
      rw [← Int.emod_emod_of_dvd s1 hgm]; exact this.2
    have hmod2 : s2 % g = (x + y) % g := by
      have := hmaps (mem_coe.2 hs2); rw [mem_coe, cls, mem_filter] at this
      rw [← Int.emod_emod_of_dvd s2 hgm]; exact this.2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hsumU s1 s2 hs1T hs2T hlt he; rwa [hmod1] at this
    · have := hsumU s2 s1 hs2T hs1T hlt he.symm; rwa [hmod2] at this
  have hAmem : ∀ v ∈ L, v ≠ α → v ∈ W.erase α := fun v hv hvα => mem_erase.2 ⟨hvα, (mem_erase.1 hv).2⟩
  have hdvd : ∀ n : ℕ, (n : ℤ) = g → n ∣ m.toNat := by
    intro n hn
    obtain ⟨c, hc⟩ := hgm
    have hc0 : 0 < c := by nlinarith
    refine ⟨c.toNat, ?_⟩
    have : ((m.toNat : ℕ) : ℤ) = ((n * c.toNat : ℕ) : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg hm0.le, Int.toNat_of_nonneg hc0.le, hc, hn]
    exact_mod_cast this
  rcases (show f = 1 ∨ f = 2 ∨ 3 ≤ f by omega) with hf | hf | hf
  · -- `g = 3`: the height `[class of α]`
    have hg3 : g = 3 := by omega
    obtain ⟨c1, hc1⟩ := card_eq_one.1 (show F.card = 1 by omega)
    have hc1F : c1 ∈ F := by rw [hc1]; exact mem_singleton_self _
    obtain ⟨hc1L, hc10, hc1g, hc1α⟩ := hFb c1 hc1F
    have hres : ∀ w ∈ W, w % 3 = cα ∨ w % 3 = c1 := by
      intro w hw
      rcases hresU w hw with e | e
      · left; rwa [hg3] at e
      · right; rw [hc1, mem_singleton] at e; rwa [hg3] at e
    rw [hg3] at hcαb hc1g hcα
    refine ⟨3, hdvd 3 (by rw [hg3]; norm_num), hasHeightMod_of 3 (by norm_num)
      (fun z => if z = cα then (1 : ℚ) else 0) (fun z => if z = cα then (1 : ℚ) else 0) ?_ ?_⟩
    · intro x hx x' hx' y hy y' hy' e
      push_cast at e ⊢
      have r1 := hres x (mem_erase.1 hx).2; have r2 := hres x' (mem_erase.1 hx').2
      have r3 := hres y (mem_erase.1 hy).2; have r4 := hres y' (mem_erase.1 hy').2
      split_ifs <;> norm_num <;> omega
    · -- `c1` and an element `≠ α` of the class of `α`
      obtain ⟨v, hv⟩ : (Lα.erase α).Nonempty := by
        rw [← card_pos, card_erase_of_mem (show α ∈ Lα from mem_filter.2 ⟨mem_erase.2 ⟨by omega, h.αW⟩, rfl⟩)]
        omega
      obtain ⟨hvα, hvLα⟩ := mem_erase.1 hv
      obtain ⟨hvL, hvc⟩ := mem_filter.1 hvLα
      have hc1α' : c1 ≠ α := fun e => hc1α (by rw [hcα, ← e, Int.emod_eq_of_lt hc10 hc1g])
      refine ⟨c1, hAmem c1 hc1L hc1α', v, hAmem v hvL hvα, ?_⟩
      push_cast
      have e1 : c1 % 3 = c1 := Int.emod_eq_of_lt hc10 hc1g
      rw [hg3] at hvc
      split_ifs <;> norm_num <;> omega
  · -- `g = 5`: positions along the progression `U = {2x₁, x₁ + x₂, 2x₂}`
    have hg5 : g = 5 := by omega
    obtain ⟨x1, x2, hx12, hF2⟩ := card_eq_two.1 (show F.card = 2 by omega)
    have hx1F : x1 ∈ F := by rw [hF2]; simp
    have hx2F : x2 ∈ F := by rw [hF2]; simp
    obtain ⟨hx1L, hx10, hx1g, hx1α⟩ := hFb x1 hx1F
    obtain ⟨hx2L, hx20, hx2g, hx2α⟩ := hFb x2 hx2F
    have s11 := hFF x1 hx1F x1 hx1F; have s12 := hFF x1 hx1F x2 hx2F
    have s22 := hFF x2 hx2F x2 hx2F
    rw [hF2, mem_insert, mem_singleton] at s11 s12 s22
    have hres : ∀ w ∈ W, w % 5 = cα ∨ w % 5 = x1 ∨ w % 5 = x2 := by
      intro w hw
      rcases hresU w hw with e | e
      · left; rwa [hg5] at e
      · right; rw [hF2, mem_insert, mem_singleton] at e; rwa [hg5] at e
    rw [hg5] at hcαb hx1g hx2g hcα s11 s12 s22
    obtain ⟨hpos, hpne⟩ := pos5 x1 x2 cα ⟨hx10, hx1g⟩ ⟨hx20, hx2g⟩ hcαb hx12 hx1α hx2α s11 s12 s22
    refine ⟨5, hdvd 5 (by rw [hg5]; norm_num), hasHeightMod_of 5 (by norm_num)
      (fun z => ((((z - 2 * x1) * (x2 - x1) ^ 3) % 5 : ℤ) : ℚ))
      (fun z => ((((z - 2 * x1) * (x2 - x1) ^ 3) % 5 : ℤ) : ℚ)) ?_ ?_⟩
    · intro x hx x' hx' y hy y' hy' e
      push_cast at e ⊢
      have r1 := hres x (mem_erase.1 hx).2; have r2 := hres x' (mem_erase.1 hx').2
      have r3 := hres y (mem_erase.1 hy).2; have r4 := hres y' (mem_erase.1 hy').2
      have m5 : ∀ w : ℤ, (w % 5) % 5 = w % 5 := fun w => Int.emod_emod_of_dvd _ (dvd_refl 5)
      have e' : (x % 5 + y % 5) % 5 = (x' % 5 + y' % 5) % 5 := by
        rw [← Int.add_emod, ← Int.add_emod]; exact e
      have := pos5_add x1 x2 (x % 5) (y % 5) (x' % 5) (y' % 5)
        (hpos _ (by rwa [m5])) (hpos _ (by rwa [m5])) (hpos _ (by rwa [m5])) (hpos _ (by rwa [m5])) e'
      exact_mod_cast this
    · have hx1α' : x1 ≠ α := fun e => hx1α (by rw [hcα, ← e, Int.emod_eq_of_lt hx10 hx1g])
      have hx2α' : x2 ≠ α := fun e => hx2α (by rw [hcα, ← e, Int.emod_eq_of_lt hx20 hx2g])
      refine ⟨x1, hAmem x1 hx1L hx1α', x2, hAmem x2 hx2L hx2α', ?_⟩
      push_cast
      rw [Int.emod_eq_of_lt hx10 hx1g, Int.emod_eq_of_lt hx20 hx2g]
      exact_mod_cast hpne
  · exact (kneser_ex F (subset_refl _) (by omega) hFF).elim

end E3P

end BridgePlan.Finite
