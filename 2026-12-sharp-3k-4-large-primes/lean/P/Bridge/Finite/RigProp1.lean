import P.Bridge.Finite.RigCols2
import P.Bridge.Finite.RigComp

/-!
# RIGID: the translation step of `prop:rigid`

For an integer additive height `(f, g)` on `(X, Y)` put `A = {(f x, x)}`, `B = {(g y, y)}` in
`ℤ × ℤ/p`; the fibres are the levels `X_i`, `Y_j`, and `A + B ≅ X + Y`. If the compressions agree
(`ccomp A = ccomp B`, i.e. `|X_i| = |Y_i|`), `|X + Y| = |2 ccomp A|`, and the maximizing graph has a
hub, then `Y` is a translate of `X` (`rig_translate`, w4.tex l.462–470): on a maximizing pair
`X_i + Y_j = X_j + Y_i` is the whole level of `X + Y`; on a loop Vosper makes `Y_i = X_i + τ_i`; on
an edge `τ_i = τ_j` because `ℤ/p` has no proper periodic sets.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- An integer additive height on `(X, Y)`. -/
def IntHeight (X Y : Finset (ZMod p)) (f g : ZMod p → ℤ) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, x + y = x' + y' → f x + g y = f x' + g y'

/-- The graph of a height. -/
def hgraph (X : Finset (ZMod p)) (f : ZMod p → ℤ) : Finset (ℤ × ZMod p) :=
  X.image (fun x => (f x, x))

theorem mem_hgraph {X : Finset (ZMod p)} {f : ZMod p → ℤ} {z : ℤ × ZMod p} :
    z ∈ hgraph X f ↔ z.2 ∈ X ∧ f z.2 = z.1 := by
  unfold hgraph; rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨hx, rfl⟩
  · rintro ⟨hx, he⟩; exact ⟨z.2, hx, Prod.ext he rfl⟩

theorem card_hgraph (X : Finset (ZMod p)) (f : ZMod p → ℤ) : (hgraph X f).card = X.card :=
  card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)

theorem mem_cfib_hgraph {X : Finset (ZMod p)} {f : ZMod p → ℤ} {i : ℤ} {x : ZMod p} :
    x ∈ cfib (hgraph X f) i ↔ x ∈ X ∧ f x = i := by
  rw [mem_cfib, mem_hgraph]

theorem cfib_hgraph_sub (X : Finset (ZMod p)) (f : ZMod p → ℤ) (i : ℤ) :
    cfib (hgraph X f) i ⊆ X := fun x hx => (mem_cfib_hgraph.1 hx).1

theorem card_hgraph_add {X Y : Finset (ZMod p)} {f g : ZMod p → ℤ} (h : IntHeight X Y f g) :
    (hgraph X f + hgraph Y g).card = (X + Y).card := by
  have himg : (hgraph X f + hgraph Y g).image Prod.snd = X + Y := by
    ext w; simp only [mem_image, mem_add]
    constructor
    · rintro ⟨_, ⟨z, hz, z', hz', rfl⟩, rfl⟩
      exact ⟨z.2, (mem_hgraph.1 hz).1, z'.2, (mem_hgraph.1 hz').1, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨(f x, x) + (g y, y), ⟨(f x, x), mem_hgraph.2 ⟨hx, rfl⟩, (g y, y),
        mem_hgraph.2 ⟨hy, rfl⟩, rfl⟩, rfl⟩
  rw [← himg, card_image_of_injOn]
  intro w hw w' hw' he
  rw [mem_coe, mem_add] at hw hw'
  obtain ⟨z, hz, z', hz', rfl⟩ := hw
  obtain ⟨u, hu, u', hu', rfl⟩ := hw'
  rw [mem_hgraph] at hz hz' hu hu'
  simp only [Prod.snd_add] at he
  refine Prod.ext ?_ he
  simp only [Prod.fst_add]
  rw [← hz.2, ← hz'.2, ← hu.2, ← hu'.2]
  exact h _ hz.1 _ hu.1 _ hz'.1 _ hu'.1 he

theorem cfib_hgraph_add_sub (X Y : Finset (ZMod p)) (f g : ZMod p → ℤ) (t : ℤ) :
    cfib (hgraph X f + hgraph Y g) t ⊆ X + Y := by
  intro w hw
  rw [mem_cfib, mem_add] at hw
  obtain ⟨z, hz, z', hz', he⟩ := hw
  rw [mem_hgraph] at hz hz'
  have := congrArg Prod.snd he
  simp only [Prod.snd_add] at this
  rw [← this]; exact add_mem_add hz.1 hz'.1

/-- Cauchy–Davenport for the levels inside `X + Y`. -/
theorem hgraph_cd {X Y : Finset (ZMod p)} {f g : ZMod p → ℤ} (hs : (X + Y).card + 2 ≤ p)
    (u v : ℤ) (hu : (cfib (hgraph X f) u).Nonempty) (hv : (cfib (hgraph Y g) v).Nonempty) :
    (cfib (hgraph X f) u).card + (cfib (hgraph Y g) v).card ≤
      (cfib (hgraph X f) u + cfib (hgraph Y g) v).card + 1 := by
  have hcd := ZMod.cauchy_davenport (Fact.out : p.Prime) hu hv
  have h1 : (cfib (hgraph X f) u + cfib (hgraph Y g) v).card ≤ (X + Y).card :=
    card_le_card (add_subset_add (cfib_hgraph_sub X f u) (cfib_hgraph_sub Y g v))
  have : min p ((cfib (hgraph X f) u).card + (cfib (hgraph Y g) v).card - 1) =
      (cfib (hgraph X f) u).card + (cfib (hgraph Y g) v).card - 1 := by
    rcases le_total p ((cfib (hgraph X f) u).card + (cfib (hgraph Y g) v).card - 1) with h | h
    · rw [min_eq_left h] at hcd; omega
    · exact min_eq_right h
  rw [this] at hcd
  omega

theorem hgraph_cd' {X Y : Finset (ZMod p)} {f g : ZMod p → ℤ} (hs : (X + Y).card + 2 ≤ p)
    (u v : ℤ) (hu : (cfib (hgraph X f) u).Nonempty) (hv : (cfib (hgraph Y g) v).Nonempty) :
    (cfib (hgraph X f) u).card + (cfib (hgraph Y g) v).card ≤
      (cfib (hgraph X f + hgraph Y g) (u + v)).card + 1 := by
  have := hgraph_cd hs u v hu hv
  have := card_le_card (cfib_add_sub (hgraph X f) (hgraph Y g) u v)
  omega

theorem cfib_card_eq_of_ccomp {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    [DecidableEq H] {A B : Finset (G × H)} (h : ccomp A = ccomp B) (u : G) :
    (cfib A u).card = (cfib B u).card := by
  have key : ∀ k : ℤ, (0 ≤ k ∧ k < (cfib A u).card) ↔ (0 ≤ k ∧ k < (cfib B u).card) := by
    intro k
    have := congrArg (fun S => (u, k) ∈ S) h
    simp only [mem_ccomp, eq_iff_iff] at this
    exact this
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (key (cfib A u).card).2 ⟨by positivity, by exact_mod_cast hlt⟩; omega
  · have := (key (cfib B u).card).1 ⟨by positivity, by exact_mod_cast hgt⟩; omega

/-- **The translation step of `prop:rigid`.** -/
theorem rig_translate (hV : VosperHyp p) {X Y : Finset (ZMod p)} {f g : ZMod p → ℤ}
    (hfg : IntHeight X Y f g) (hs : (X + Y).card + 2 ≤ p)
    (heq : ccomp (hgraph X f) = ccomp (hgraph Y g))
    (hcard : (X + Y).card = (ccomp (hgraph X f) + ccomp (hgraph X f)).card)
    (hhub : Hub (X.image f) (fun i => (cfib (hgraph X f) i).card)) :
    IsTranslate X Y := by
  set A := hgraph X f with hA
  set B := hgraph Y g with hB
  set I := X.image f with hI
  set n : ℤ → ℕ := fun i => (cfib A i).card with hn
  have hnB : ∀ j, (cfib B j).card = n j := fun j => (cfib_card_eq_of_ccomp heq j).symm
  have memI : ∀ i, (cfib A i).Nonempty → i ∈ I := by
    rintro i ⟨x, hx⟩
    rw [mem_cfib_hgraph] at hx
    exact mem_image.2 ⟨x, hx.1, hx.2⟩
  have neB : ∀ j, (cfib B j).Nonempty → (cfib A j).Nonempty := by
    intro j hj; rw [← card_pos] at hj ⊢; rw [hnB j] at hj; exact hj
  have neA : ∀ i ∈ I, (cfib A i).Nonempty := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
    exact ⟨x, mem_cfib_hgraph.2 ⟨hx, rfl⟩⟩
  have neB' : ∀ i ∈ I, (cfib B i).Nonempty := by
    intro i hi; rw [← card_pos, hnB i, hn]; exact card_pos.2 (neA i hi)
  -- the compressions of `A + B`
  have hcd : ∀ u v, (cfib A u).Nonempty → (cfib B v).Nonempty →
      (cfib A u).card + (cfib B v).card ≤ (cfib (A + B) (u + v)).card + 1 :=
    fun u v hu hv => hgraph_cd' hs u v hu hv
  have hsub := ccomp_add_sub hcd
  have hAB : ccomp (A + B) = ccomp A + ccomp B := by
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [card_ccomp, card_hgraph_add hfg, hcard, ← heq]
  -- maximizing pairs fill their level
  have hfill : ∀ i ∈ I, ∀ j ∈ I, MaxPair I n i j →
      cfib A i + cfib B j = cfib (A + B) (i + j) ∧ (cfib (A + B) (i + j)).card + 1 = n i + n j := by
    intro i hi j hj hmax
    have hpi : 1 ≤ n i := card_pos.2 (neA i hi)
    have hup : (cfib (A + B) (i + j)).card + 1 ≤ n i + n j := by
      by_contra hcon
      push_neg at hcon
      have hk : ((i + j, ((cfib (A + B) (i + j)).card : ℤ) - 1) : ℤ × ℤ) ∈ ccomp (A + B) := by
        rw [mem_ccomp]; simp only; constructor <;> omega
      rw [hAB] at hk
      have := ccomp_add_col_le (n i + n j) (i + j) (fun u v huv hu hv => by
        rw [hnB v]
        exact hmax u (memI u hu) v (memI v (neB v hv)) huv) _ hk
      omega
    have hlow : n i + n j ≤ (cfib A i + cfib B j).card + 1 := by
      have := hgraph_cd (f := f) (g := g) hs i j (neA i hi) (neB' j hj)
      rw [hnB j] at this; exact this
    have hsub' := cfib_add_sub A B i j
    have := card_le_card hsub'
    exact ⟨eq_of_subset_of_card_le hsub' (by omega), by omega⟩
  -- translations on the levels
  have htr : ∀ i ∈ I, ∃ τ : ZMod p, cfib B i = (cfib A i).image (· + τ) := by
    intro i hi
    have hni := card_pos.2 (neA i hi)
    rcases Nat.lt_or_ge (n i) 2 with h1 | h2
    · obtain ⟨x, hx⟩ := card_eq_one.1 (show (cfib A i).card = 1 by simp only [hn] at h1; omega)
      obtain ⟨y, hy⟩ := card_eq_one.1 (show (cfib B i).card = 1 by rw [hnB]; simp only [hn] at h1 ⊢; omega)
      exact ⟨y - x, by rw [hx, hy, image_singleton]; congr 1; ring⟩
    · obtain ⟨c, -, hloop, -⟩ := hhub
      have hmax := hloop i hi h2
      obtain ⟨hfl, hcl⟩ := hfill i hi i hi hmax
      have hXY : (cfib A i + cfib B i).card ≤ (X + Y).card := by
        rw [hfl]; exact card_le_card (cfib_hgraph_add_sub X Y f g _)
      obtain ⟨e, u, v, he, hAu, hBv⟩ := hV (cfib A i) (cfib B i) h2 (by rw [hnB]; exact h2)
        (by rw [hfl, hnB]; exact hcl) (by omega)
      refine ⟨v - u, ?_⟩
      rw [hBv, hAu, hnB, image_image]
      congr 1; funext k; simp only [Function.comp]; ring
  choose! τ hτ using htr
  -- edges carry equal translations
  have hedge : ∀ i ∈ I, ∀ j ∈ I, MaxPair I n i j → τ i = τ j := by
    intro i hi j hj hmax
    obtain ⟨hf1, hc1⟩ := hfill i hi j hj hmax
    obtain ⟨hf2, -⟩ := hfill j hj i hi hmax.symm
    rw [add_comm j i] at hf2
    set W := cfib A i + cfib A j with hW
    have hshift : ∀ w ∈ W, w + τ j ∈ cfib (A + B) (i + j) := by
      intro w hw
      obtain ⟨a, ha, a', ha', rfl⟩ := mem_add.1 hw
      rw [← hf1, hτ j hj]
      exact mem_add.2 ⟨a, ha, a' + τ j, mem_image_of_mem _ ha', by beta_reduce; ring⟩
    by_contra hne
    apply period_false (S := W) (d := τ j - τ i)
    · obtain ⟨a, ha⟩ := neA i hi
      obtain ⟨a', ha'⟩ := neA j hj
      exact ⟨a + a', add_mem_add ha ha'⟩
    · have h1 : (W.image (· + τ j)).card ≤ (cfib (A + B) (i + j)).card := by
        apply card_le_card
        intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
        exact hshift w hw
      rw [card_image_of_injective _ (add_left_injective _)] at h1
      have h2 : (cfib (A + B) (i + j)).card ≤ (X + Y).card :=
        card_le_card (cfib_hgraph_add_sub X Y f g (i + j))
      omega
    · exact sub_ne_zero.2 (Ne.symm hne)
    · intro w hw
      have := hshift w hw
      rw [← hf2, hτ i hi] at this
      obtain ⟨b, hb, c', hc', he⟩ := mem_add.1 this
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hc'
      have : w + (τ j - τ i) = c + b := by linear_combination -he
      rw [this]
      exact add_mem_add hc hb
  -- the hub
  obtain ⟨c, hcI, -, hpath⟩ := hhub
  have hall : ∀ i ∈ I, τ i = τ c := by
    intro i hi
    rcases hpath i hi with rfl | h | ⟨j, hj, h1, h2⟩
    · rfl
    · exact hedge i hi c hcI h
    · rw [hedge i hi j hj h1, hedge j hj c hcI h2]
  -- `Y = X + τ c`
  have hYX : Y = X.image (· + τ c) := by
    ext y
    constructor
    · intro hy
      have hyB : y ∈ cfib B (g y) := mem_cfib_hgraph.2 ⟨hy, rfl⟩
      have hgI := memI _ (neB _ ⟨y, hyB⟩)
      rw [hτ _ hgI, hall _ hgI] at hyB
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hyB
      exact mem_image_of_mem _ (cfib_hgraph_sub X f _ hx)
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      have hfI : f x ∈ I := mem_image_of_mem _ hx
      have : x + τ (f x) ∈ cfib B (f x) := by
        rw [hτ _ hfI]; exact mem_image_of_mem _ (mem_cfib_hgraph.2 ⟨hx, rfl⟩)
      rw [hall _ hfI] at this
      exact cfib_hgraph_sub Y g _ this
  refine ⟨-τ c, ?_⟩
  rw [hYX, image_image]
  conv_lhs => rw [← image_id (s := X)]
  congr 1; funext x; simp

end BridgePlan.Finite
