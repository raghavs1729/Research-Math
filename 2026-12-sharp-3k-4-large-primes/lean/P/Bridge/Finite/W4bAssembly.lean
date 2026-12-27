import P.Bridge.Finite.W4bEqual
import P.Bridge.Finite.W4bHyps

/-!
# 2.3e: loss two is impossible (`BridgePlan.loss_ne_twoStatement`) from named inputs

Inputs, as in w4b.tex §`sec:w4b-inputs` and the plan: part (i) of `prop:loss` (`LossGeTwoHyp`), part
(ii) (`ThresholdHyp`, THRESHOLD), (I2)–(I4) at loss two (`NormLiftHyp`, MINIMUM), Prop. `fourruns`
(`FourRunsHyp`, block B2/B2c), saturation of an extremal failure (`SaturatedHyp`, lowdensity's
`Extremal.saturated`), Prop E0 (`PropE0`), the integer `3k − 4` lemma (`IntegerAP`), Kneser
(`KneserRes`), and the unequal-diameter case (`UnequalHyp`: (I5) with Lemma `lem:w4b-L` and its three
exclusions). The equal-diameter case is proved (`equal_diam`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

theorem rigid_swap {A B : Finset ℤ} (h : Rigid A B) : Rigid B A := by
  intro f g hfg
  obtain ⟨c, μ, ν, hf, hg⟩ := h g f (fun x hx x' hx' y hy y' hy' e => by
    have := hfg y hy y' hy' x hx x' hx' (by linarith); linarith)
  exact ⟨c, ν, μ, hg, hf⟩

theorem translate_of_image_eq {S1 S2 : Finset (ZMod p)} {u t t' : ZMod p} (hu : u ≠ 0)
    (h : S1.image (aff u t) = S2.image (aff u t')) : S1 = S2.image (· + (t - t')) := by
  ext x
  constructor
  · intro hx
    have : aff u t x ∈ S2.image (aff u t') := h ▸ mem_image_of_mem _ hx
    obtain ⟨y, hy, e⟩ := mem_image.1 this
    refine mem_image.2 ⟨y, hy, ?_⟩
    unfold aff at e
    have := mul_left_cancel₀ (inv_ne_zero hu) e
    linear_combination this
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have : aff u t' y ∈ S1.image (aff u t) := h.symm ▸ mem_image_of_mem _ hy
    obtain ⟨x, hx', e⟩ := mem_image.1 this
    have := mul_left_cancel₀ (inv_ne_zero hu) e
    rw [show y + (t - t') = x by linear_combination -this]; exact hx'

/-- The equal-diameter case in `ZMod p` terms. -/
theorem equal_core (hAP : IntegerAP) (hK : KneserRes) (hE0 : PropE0)
    (S1 S2 : Finset (ZMod p)) (a b c r : ℤ) (hS1 : (S1.card : ℤ) = a) (hS2 : (S2.card : ℤ) = b)
    (har : a = r + 3) (hr : 10 ≤ r) (hab : a ≤ b) (hbc : b ≤ c) (hp : (p : ℤ) = a + b + c + r)
    (hsat : ((S1 + S2).card : ℤ) = p - c)
    (hnt : ∀ s, S1 ≠ S2.image (· + s))
    (hfr : ∀ d : ZMod p, d ≠ 0 → 4 ≤ runs S1 d ∧ 4 ≤ runs S2 d)
    (A B : Finset ℤ) (m : ℤ) (u t t' : ZMod p) (hu : u ≠ 0)
    (hA : InIcc A m) (hB : InIcc B m) (h0A : 0 ∈ A) (hmA : m ∈ A) (h0B : 0 ∈ B) (hmB : m ∈ B)
    (hgcd : (A ∪ B).gcd id = 1) (hLA : IsLift A (S1.image (aff u t)))
    (hLB : IsLift B (S2.image (aff u t'))) (hloss : ((A + B).card : ℤ) - (S1 + S2).card = 2)
    (hR : Rigid A B) (hb1 : b ≤ a + 1) : False := by
  have hpp := (Fact.out : p.Prime)
  have hcA : (A.card : ℤ) = a := by
    rw [hLA.2, card_image_of_injective _ (aff_injective hu t)]; exact hS1
  have hcB : (B.card : ℤ) = b := by
    rw [hLB.2, card_image_of_injective _ (aff_injective hu t')]; exact hS2
  have himg := image_add_aff A B S1 S2 u t t' hLA.1 hLB.1
  have hres : (((A + B).image (· % (p : ℤ))).card : ℤ) = (S1 + S2).card := by
    rw [card_resid_eq (p := p), himg, card_image_of_injective _ (aff_injective hu _)]
  have hAB : A ≠ B := by
    intro e
    rw [e] at hLA
    exact hnt (t - t') (translate_of_image_eq hu (hLA.1.symm.trans hLB.1))
  have hpodd : (p : ℤ) % 2 = 1 := by
    rcases hpp.eq_two_or_odd with e | e
    · exfalso; rw [e] at hp; push_cast at hp; omega
    · exact_mod_cast e
  obtain ⟨⟨d, hd1, hdm, hrd⟩, hmp⟩ := equal_diam hAP hK hE0 p m a b c A B (by omega) hab hbc hb1
    (by omega) hpodd hA hB h0A h0B hmA hmB hcA hcB (by omega) (by omega) hAB hgcd hR
  -- `d ≢ 0` modulo `p`
  have hdp : ((d.toNat : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdv
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hd' : ((d.toNat : ℕ) : ℤ) = d := Int.toNat_of_nonneg (by omega)
  rcases hrd with hrd | hrd
  · have h1 := runs_image_le (p := p) A (d.toNat : ℤ)
    rw [hd', hLA.1, runs_aff S1 hu t] at h1
    have h2 := (hfr (u * ((d.toNat : ℕ) : ZMod p)) (mul_ne_zero hu hdp)).1
    have : ((d : ℤ) : ZMod p) = ((d.toNat : ℕ) : ZMod p) := by
      rw [← hd']; push_cast; rfl
    rw [this] at h1
    omega
  · have h1 := runs_image_le (p := p) B (d.toNat : ℤ)
    rw [hd', hLB.1, runs_aff S2 hu t'] at h1
    have h2 := (hfr (u * ((d.toNat : ℕ) : ZMod p)) (mul_ne_zero hu hdp)).2
    have : ((d : ℤ) : ZMod p) = ((d.toNat : ℕ) : ZMod p) := by
      rw [← hd']; push_cast; rfl
    rw [this] at h1
    omega

theorem delta_nonneg (r : ℤ) (X Y Z : Finset (ZMod p)) : 0 ≤ delta r X Y Z := by
  unfold delta; split_ifs <;> norm_num

/-- The equal-diameter case, with the lift `A` of the smaller side `X`. -/
theorem equal_case (hAP : IntegerAP) (hK : KneserRes) (hE0 : PropE0) (hT : ThresholdHyp p)
    (hF : FourRunsHyp p) (hS : SaturatedHyp p)
    {X Y Z : Finset (ZMod p)} (h : Extremal X Y Z) (hab : X.card ≤ Y.card) (hbc : Y.card ≤ Z.card)
    (hr : 10 ≤ trioR X Y Z) (U' V' : Finset ℤ) (hU : IsLift U' X) (hV : IsLift V' Y)
    (hl2 : loss U' V' X Y = 2) (A B : Finset ℤ) (m : ℤ) (u t t' : ZMod p)
    (hN : IsNormLift X Y 2 A B m m u t t') (hR : Rigid A B) (hsz : (B.card : ℤ) ≤ trioR X Y Z + 4) :
    False := by
  obtain ⟨hu, hA, hB, h0A, hmA, h0B, hmB, -, hgcd, hLA, hLB, hloss⟩ := hN
  have hth := hT X Y Z h hab hbc hr U' V' hU hV
  rw [hl2] at hth
  have hadm := h.bad.1.2.2.2.2.1
  have hδ := delta_nonneg (trioR X Y Z) X Y Z
  have hnt : ∀ s, X ≠ Y.image (· + s) := by
    intro s e
    have : delta (trioR X Y Z) X Y Z = 1 := by
      unfold delta; rw [if_pos (Or.inl ⟨by omega, Or.inl ⟨s, e⟩⟩)]
    omega
  have hcY : (Y.card : ℤ) = (B.card : ℤ) := by
    rw [hLB.2, card_image_of_injective _ (aff_injective hu t')]
  exact equal_core hAP hK hE0 X Y X.card Y.card Z.card (trioR X Y Z) rfl rfl (by omega) hr
    (by exact_mod_cast hab) (by exact_mod_cast hbc) (by unfold trioR; ring) (hS X Y Z h)
    hnt (hF X Y Z h) A B m u t t' hu hA hB h0A hmA h0B hmB hgcd hLA hLB hloss hR (by omega)

theorem IsNormLift.swap_eq {X Y : Finset (ZMod p)} {e : ℤ} {A B : Finset ℤ} {m : ℤ} {u t t' : ZMod p}
    (h : IsNormLift Y X e A B m m u t t') : IsNormLift X Y e B A m m u t' t := by
  obtain ⟨hu, hA, hB, h0A, hmA, h0B, hmB, -, hgcd, hLA, hLB, hloss⟩ := h
  exact ⟨hu, hB, hA, h0B, hmB, h0A, hmA, le_rfl, by rw [union_comm]; exact hgcd, hLB, hLA,
    by rw [add_comm B A, add_comm X Y]; exact hloss⟩

/-- **2.3e** (`loss_ne_two`) from the named inputs. -/
theorem loss_ne_two_of (hAP : IntegerAP) (hK : KneserRes) (hE0 : PropE0) (hT : ThresholdHyp p)
    (hF : FourRunsHyp p) (hS : SaturatedHyp p) (hN : NormLiftHyp p) (hUn : UnequalHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 := by
  intro hl2
  obtain ⟨A', B', l, m, u, t, t', hor, hR, hsz⟩ := hN A B C h hab hbc hr ⟨U', V', hU, hV, hl2⟩
  have hlm : l ≤ m := by rcases hor with h' | h' <;> exact h'.2.2.2.2.2.2.2.1
  rcases lt_or_eq_of_le hlm with hlt | rfl
  · exact hUn A B C h hab hbc hr A' B' l m u t t' hor hR hlt
  · obtain ⟨-, hsB⟩ := hsz rfl
    obtain ⟨hsA, -⟩ := hsz rfl
    rcases hor with h' | h'
    · exact equal_case hAP hK hE0 hT hF hS h hab hbc hr U' V' hU hV hl2 A' B' l u t t' h' hR hsB
    · exact equal_case hAP hK hE0 hT hF hS h hab hbc hr U' V' hU hV hl2 B' A' l u t' t h'.swap_eq
        (rigid_swap hR) hsA

end BridgePlan.Finite
