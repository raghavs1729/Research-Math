import P.Bridge.Finite.SH6
import P.Bridge.Finite.Runs

/-!
# `lem:thshort`: reflection and assembly

`refl m A = {m − x : x ∈ A}`. The threshold configuration, the pair count of the loss and the run
counts are invariant (`W.TC.reflect`, `coll_reflect`, `zruns_reflect`), and the class `q` missing
from `2A` becomes `m − q` (`D_reflect`).
`short_false` (w4.tex `lem:thshort`): with `m = 2a − 1`, two missing classes are impossible
(`two_missing`); with one missing class `q` and `t` the fixed point of `x ↦ q − x`, a missing
neighbour is impossible (`OM.nb_false`, for `m − 1 ∉ A` after reflection) and so are both neighbours
(`OM.both_false`, after reflection if `q` is odd).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The reflection `x ↦ m − x`. -/
def refl (m : ℤ) (A : Finset ℤ) : Finset ℤ := A.image (fun x => m - x)

theorem mem_refl {m : ℤ} {A : Finset ℤ} {x : ℤ} : x ∈ refl m A ↔ m - x ∈ A := by
  unfold refl; rw [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [sub_sub_cancel]
  · intro h; exact ⟨m - x, h, by ring⟩

theorem card_refl (m : ℤ) (A : Finset ℤ) : (refl m A).card = A.card :=
  card_image_of_injective _ (fun x y e => by simpa using e)

theorem mem_refl_add {m : ℤ} {A : Finset ℤ} {s : ℤ} :
    s ∈ refl m A + refl m A ↔ 2 * m - s ∈ A + A := by
  simp only [mem_add, mem_refl]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨m - x, hx, m - y, hy, by ring⟩
  · rintro ⟨x, hx, y, hy, e⟩
    exact ⟨m - x, by rwa [sub_sub_cancel], m - y, by rwa [sub_sub_cancel], by linarith⟩

theorem card_refl_add (m : ℤ) (A : Finset ℤ) :
    (refl m A + refl m A).card = (A + A).card := by
  have : refl m A + refl m A = (A + A).image (fun s => 2 * m - s) := by
    ext s; rw [mem_refl_add, mem_image]
    constructor
    · intro h; exact ⟨2 * m - s, h, by ring⟩
    · rintro ⟨u, hu, rfl⟩; rwa [sub_sub_cancel]
  rw [this]; exact card_image_of_injective _ (fun x y e => by simpa using e)

theorem zruns_reflect (m : ℤ) (A : Finset ℤ) (d : ℤ) : zruns (refl m A) d = zruns A d := by
  rw [zruns_eq_zends A d]
  unfold zruns zends
  have : (refl m A).filter (fun x => x - d ∉ refl m A) =
      (A.filter (fun x => x + d ∉ A)).image (fun x => m - x) := by
    ext x; simp only [mem_filter, mem_image, mem_refl]
    constructor
    · rintro ⟨hx, hxd⟩
      exact ⟨m - x, ⟨hx, by rwa [show m - x + d = m - (x - d) by ring]⟩, by ring⟩
    · rintro ⟨y, ⟨hy, hyd⟩, rfl⟩
      exact ⟨by rwa [sub_sub_cancel], by rwa [show m - (m - y - d) = y + d by ring]⟩
  rw [this]; exact card_image_of_injective _ (fun x y e => by simpa using e)

/-- The pair count of the loss is invariant. -/
theorem coll_reflect (m p : ℤ) (A : Finset ℤ) (hA : InIcc A m) :
    ((refl m A + refl m A).filter (fun s => p ≤ s ∧ s - p ∈ refl m A + refl m A)).card =
      ((A + A).filter (fun s => p ≤ s ∧ s - p ∈ A + A)).card := by
  have hT : ∀ s ∈ A + A, 0 ≤ s ∧ s ≤ 2 * m := by
    intro s hs; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
    have := hA x hx; have := hA y hy; constructor <;> omega
  have hT' : ∀ s ∈ refl m A + refl m A, 0 ≤ s ∧ s ≤ 2 * m := by
    intro s hs; have := hT _ (mem_refl_add.1 hs); constructor <;> omega
  apply le_antisymm
  · refine card_le_card_of_injOn (fun s => 2 * m - s + p) (fun s hs => ?_) (fun x _ y _ e => by
      simp only at e; linarith)
    obtain ⟨hs, hps, hsp⟩ := mem_filter.1 hs
    have b := hT' s hs
    refine mem_filter.2 ⟨?_, by show p ≤ 2 * m - s + p; omega, ?_⟩
    · have := mem_refl_add.1 hsp; rwa [show 2 * m - (s - p) = 2 * m - s + p by ring] at this
    · rw [show 2 * m - s + p - p = 2 * m - s by ring]; exact mem_refl_add.1 hs
  · refine card_le_card_of_injOn (fun s => 2 * m - s + p) (fun s hs => ?_) (fun x _ y _ e => by
      simp only at e; linarith)
    obtain ⟨hs, hps, hsp⟩ := mem_filter.1 hs
    have b := hT s hs
    refine mem_filter.2 ⟨?_, by show p ≤ 2 * m - s + p; omega, ?_⟩
    · rw [mem_refl_add, show 2 * m - (2 * m - s + p) = s - p by ring]; exact hsp
    · rw [show 2 * m - s + p - p = 2 * m - s by ring, mem_refl_add, sub_sub_cancel]; exact hs

namespace W.TC

variable {m a : ℤ} {A : Finset ℤ} (h : W.TC m a A)
include h

/-- **The threshold configuration is invariant under reflection.** -/
theorem reflect : W.TC m a (refl m A) := by
  have hm0 := h.mpos
  refine ⟨h.ha, fun x hx => ?_, mem_refl.2 (by simpa using h.hmA), mem_refl.2 (by simpa using h.h0),
    by rw [card_refl]; exact h.hc, ?_, by rw [card_refl_add]; exact h.h2A, fun f hf => ?_, h.hm2⟩
  · have := h.hA _ (mem_refl.1 hx); constructor <;> omega
  · -- `gcd = 1`
    set g := (refl m A).gcd id with hgdef
    have hgm : g ∣ m := Finset.gcd_dvd (mem_refl.2 (by simpa using h.h0))
    have hdiv : g ∣ A.gcd id := by
      apply Finset.dvd_gcd
      intro x hx
      have h1 : g ∣ m - x := Finset.gcd_dvd (mem_refl.2 (by rwa [sub_sub_cancel]))
      have := dvd_sub hgm h1
      simpa using this
    rw [h.hgcd] at hdiv
    have hnn : 0 ≤ g := by
      rw [hgdef]
      have := Finset.normalize_gcd (s := refl m A) (f := (id : ℤ → ℤ))
      rw [← this, ← Int.abs_eq_normalize]; exact abs_nonneg _
    exact Int.eq_one_of_dvd_one hnn hdiv
  · -- heights
    obtain ⟨c, μ, hcμ⟩ := h.hF (fun x => f (m - x)) (by
      intro x hx y hy x' hx' y' hy' e
      exact hf _ (mem_refl.2 (by rwa [sub_sub_cancel])) _ (mem_refl.2 (by rwa [sub_sub_cancel]))
        _ (mem_refl.2 (by rwa [sub_sub_cancel])) _ (mem_refl.2 (by rwa [sub_sub_cancel]))
        (by linarith))
    refine ⟨-c, c * m + μ, fun x hx => ?_⟩
    have := hcμ (m - x) (mem_refl.1 hx)
    simp only [sub_sub_cancel] at this
    rw [this]; push_cast; ring

/-- The missing class reflects. -/
theorem D_reflect {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + A) m) :
    (m - q) % m ∉ resid (refl m A + refl m A) m := by
  intro hmem
  obtain ⟨s, hs, es⟩ := mem_resid.1 hmem
  apply hqD
  refine mem_resid.2 ⟨2 * m - s, mem_refl_add.1 hs, ?_⟩
  have e1 : s ≡ m - q [ZMOD m] := by unfold Int.ModEq; rw [es]
  have e2 : 2 * m - s ≡ 2 * m - (m - q) [ZMOD m] := (Int.ModEq.refl _).sub e1
  rw [show 2 * m - (m - q) = q + m * 1 by ring] at e2
  unfold Int.ModEq at e2
  rw [e2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hq0 hqm]

end W.TC

set_option maxHeartbeats 3200000 in
/-- **`lem:thshort`**: the threshold configuration with `m = 2a − 1` is impossible. -/
theorem short_false (hK : KneserRes) {m a e p : ℤ} {A : Finset ℤ} (h : W.TC m a A)
    (hm : m = 2 * a - 1) (hpo : p % 2 = 1) (hp1 : 2 * m - e ≤ p) (hp2 : p ≤ 2 * m - e + 1)
    (he2 : 2 ≤ e) (hcoll : (((A + A).filter (fun s => p ≤ s ∧ s - p ∈ A + A)).card : ℤ) = e)
    (hruns : ∀ d, 1 ≤ d → d ≤ m → 4 ≤ zruns A d) : False := by
  -- the general shape: `|D| = m − 1` with missing `q`, or two missing classes
  have shape : ∀ B : Finset ℤ, W.TC m a B → ∃ q, 0 ≤ q ∧ q < m ∧ q ∉ resid (B + B) m ∧
      ((resid (B + B) m).card : ℤ) = m - 1 := by
    intro B hB
    have hm0 := hB.mpos
    have hkn := hB.kneser hK
    have hcnt := hB.count
    have hβ := betaR_nonneg' (B + B) m (resid B m)
    have hsub : resid (B + B) m ⊆ Ico 0 m := fun s hs => mem_Ico.2 (resid_bd hm0 hs)
    have hc : ((Ico 0 m \ resid (B + B) m).card : ℤ) = m - (resid (B + B) m).card := by
      have h1 := card_sdiff_add_card_eq_card hsub
      have h3 : ((Ico 0 m).card : ℤ) = m := by rw [Int.card_Ico]; omega
      omega
    rcases (show ((resid (B + B) m).card : ℤ) = m - 1 ∨ ((resid (B + B) m).card : ℤ) = m - 2 by
      omega) with e1 | e1
    · obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (Ico 0 m \ resid (B + B) m).card by omega)
      obtain ⟨hq1, hq2⟩ := mem_sdiff.1 hq
      exact ⟨q, (mem_Ico.1 hq1).1, (mem_Ico.1 hq1).2, hq2, e1⟩
    · exfalso
      obtain ⟨q, q', hqq, he⟩ := card_eq_two.1 (show (Ico 0 m \ resid (B + B) m).card = 2 by omega)
      have hq : q ∈ Ico 0 m \ resid (B + B) m := by rw [he]; simp
      have hq' : q' ∈ Ico 0 m \ resid (B + B) m := by rw [he]; simp
      obtain ⟨hq1, hq2⟩ := mem_sdiff.1 hq
      obtain ⟨hq1', hq2'⟩ := mem_sdiff.1 hq'
      exact hB.two_missing hK hm (mem_Ico.1 hq1).1 (mem_Ico.1 hq1).2 (mem_Ico.1 hq1').1
        (mem_Ico.1 hq1').2 hqq hq2 hq2'
  -- the fixed point of `x ↦ q − x`
  have fixp : ∀ q, 0 ≤ q → q < m → ∃ t, 0 ≤ t ∧ t < m ∧ (2 * t) % m = q := by
    intro q h0 h1
    rcases Int.emod_two_eq_zero_or_one q with e | e
    · exact ⟨q / 2, by omega, by omega, by rw [show 2 * (q / 2) = q by omega,
        Int.emod_eq_of_lt h0 h1]⟩
    · refine ⟨(q + m) / 2, by omega, by omega, ?_⟩
      rw [show 2 * ((q + m) / 2) = q + m * 1 by omega, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt h0 h1]
  have hm0 := h.mpos
  have hA := h.hA
  have hR := h.reflect
  have hcollR : ((((refl m A) + (refl m A)).filter
      (fun s => p ≤ s ∧ s - p ∈ refl m A + refl m A)).card : ℤ) = e := by
    rw [coll_reflect m p A hA]; exact hcoll
  have hrunsR : ∀ d, 1 ≤ d → d ≤ m → 4 ≤ zruns (refl m A) d := fun d h1 h2 => by
    rw [zruns_reflect]; exact hruns d h1 h2
  obtain ⟨q, hq0, hqm, hqD, hD⟩ := shape A h
  obtain ⟨t, ht0, htm, h2t⟩ := fixp q hq0 hqm
  have om : OM A m a q t := ⟨h, hm, hq0, hqm, hqD, hD, ht0, htm, h2t⟩
  -- `q ≠ 0`
  have hq0' : q ≠ 0 := by
    intro e0; apply hqD; rw [e0]
    exact mem_resid.2 ⟨0 + 0, add_mem_add h.h0 h.h0, by simp⟩
  -- the reflected data
  have hqR : (m - q) % m ∉ resid (refl m A + refl m A) m := h.D_reflect hq0 hqm hqD
  obtain ⟨q2, hq20, hq2m, hq2D, hD2⟩ := shape (refl m A) hR
  have hq2 : q2 = m - q := by
    by_contra hne
    have hmq : (m - q) % m = m - q := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmq] at hqR
    -- `|D'| = m − 1` but two classes are missing
    have hsub : resid (refl m A + refl m A) m ⊆ ((Ico 0 m).erase q2).erase (m - q) := by
      intro s hs
      refine mem_erase.2 ⟨fun e1 => hqR (e1 ▸ hs), mem_erase.2 ⟨fun e1 => hq2D (e1 ▸ hs),
        mem_Ico.2 (resid_bd hm0 hs)⟩⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hne, mem_Ico.2 ⟨by omega, by omega⟩⟩),
      card_erase_of_mem (mem_Ico.2 ⟨hq20, hq2m⟩), Int.card_Ico] at this
    omega
  subst hq2
  obtain ⟨t2, ht20, ht2m, h2t2⟩ := fixp (m - q) hq20 hq2m
  have omR : OM (refl m A) m a (m - q) t2 := ⟨hR, hm, hq20, hq2m, hq2D, hD2, ht20, ht2m, h2t2⟩
  by_cases h1A : (1 : ℤ) ∈ A
  · by_cases hm1A : m - 1 ∈ A
    · rcases Int.emod_two_eq_zero_or_one q with e | e
      · exact om.both_false (hruns 1 le_rfl (by omega)) h1A hm1A e
      · exact omR.both_false (hrunsR 1 le_rfl (by omega)) (mem_refl.2 hm1A)
          (mem_refl.2 (by rwa [sub_sub_cancel])) (by omega)
    · exact omR.nb_false hpo hp1 hp2 he2 hcollR (fun h1 => hm1A (mem_refl.1 h1))
  · exact om.nb_false hpo hp1 hp2 he2 hcoll h1A

end BridgePlan.Finite
