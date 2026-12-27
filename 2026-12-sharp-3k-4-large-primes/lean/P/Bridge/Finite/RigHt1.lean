import P.Bridge.Finite.RigProp2

/-!
# RIGID: Theorem `thm:heights`, the double compression

For a modular additive height `(F, G)` on `(X, Y)` and `c ∈ ℤ/p` put `α(z) = (z − c F z, F z)`,
`β(w) = (w − c G w, G w)`, `X' = α(X)`, `Y' = β(Y)` (w4.tex l.488–497); `X' + Y' ≅ X + Y`. Compress
the fibres over the first coordinate (`X''`), then the rows (`X''' ⊆ ℤ²`); the projection step makes
`X''' = Y'''`, and row `0` gives `|U + V| = 2m − 1` for the first-coordinate sets `U, V`, so by
Vosper `U, V` are progressions with a common difference (`heights_UV`, l.498–515).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- A modular additive height on `(X, Y)`. -/
def ModHeight (X Y : Finset (ZMod p)) (F G : ZMod p → ZMod p) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, x + y = x' + y' → F x + G y = F x' + G y'

/-- The map `α`. -/
def alphaMap (c : ZMod p) (F : ZMod p → ZMod p) (z : ZMod p) : ZMod p × ZMod p := (z - c * F z, F z)

theorem alphaMap_inj (c : ZMod p) (F : ZMod p → ZMod p) : Function.Injective (alphaMap c F) := by
  intro z z' h
  simp only [alphaMap, Prod.mk.injEq] at h
  have := h.1; rw [h.2] at this; linear_combination this

theorem card_alpha_add {X Y : Finset (ZMod p)} {F G : ZMod p → ZMod p} (h : ModHeight X Y F G)
    (c : ZMod p) : (X.image (alphaMap c F) + Y.image (alphaMap c G)).card = (X + Y).card := by
  have himg : (X.image (alphaMap c F) + Y.image (alphaMap c G)).image (fun q => q.1 + c * q.2) =
      X + Y := by
    ext w; simp only [mem_image, mem_add]
    constructor
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, _, ⟨z', hz', rfl⟩, rfl⟩, rfl⟩
      exact ⟨z, hz, z', hz', by simp [alphaMap]; ring⟩
    · rintro ⟨z, hz, z', hz', rfl⟩
      exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, _, ⟨z', hz', rfl⟩, rfl⟩, by simp [alphaMap]; ring⟩
  rw [← himg, card_image_of_injOn]
  intro q hq q' hq' he
  rw [mem_coe, mem_add] at hq hq'
  obtain ⟨_, ⟨z, hz, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩ := by simpa only [mem_image] using hq
  obtain ⟨_, ⟨z', hz', rfl⟩, _, ⟨w', hw', rfl⟩, rfl⟩ := by simpa only [mem_image] using hq'
  simp only [alphaMap, Prod.fst_add, Prod.snd_add] at he
  have hsum : z + w = z' + w' := by linear_combination he
  have hh := h z hz z' hz' w hw w' hw' hsum
  simp only [alphaMap, Prod.mk_add_mk, Prod.mk.injEq]
  exact ⟨by linear_combination hsum - c * hh, hh⟩

theorem cfib_card_le_card {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    [DecidableEq H] (A : Finset (G × H)) (u : G) : (cfib A u).card ≤ A.card := by
  unfold cfib
  exact le_trans card_image_le (card_le_card (filter_subset _ _))

/-- Cauchy–Davenport for fibres in `ℤ/p` inside a sumset with at most `p − 2` elements. -/
theorem cd_fibres {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset (G × ZMod p)}
    (hs : (A + B).card + 2 ≤ p) (u v : G) (hu : (cfib A u).Nonempty) (hv : (cfib B v).Nonempty) :
    (cfib A u).card + (cfib B v).card ≤ (cfib (A + B) (u + v)).card + 1 := by
  have hcd := ZMod.cauchy_davenport (Fact.out : p.Prime) hu hv
  have h1 := card_le_card (cfib_add_sub A B u v)
  have h2 := cfib_card_le_card (A + B) (u + v)
  have : min p ((cfib A u).card + (cfib B v).card - 1) = (cfib A u).card + (cfib B v).card - 1 := by
    rcases le_total p ((cfib A u).card + (cfib B v).card - 1) with h | h
    · rw [min_eq_left h] at hcd; omega
    · exact min_eq_right h
  rw [this] at hcd
  omega

theorem card_swap_add {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    [DecidableEq H] (A B : Finset (G × H)) :
    (A.image Prod.swap + B.image Prod.swap).card = (A + B).card := by
  have : A.image Prod.swap + B.image Prod.swap = (A + B).image Prod.swap := by
    ext w; simp only [mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  rw [this, card_image_of_injective _ Prod.swap_injective]

theorem mem_cfib_swap {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    [DecidableEq H] {A : Finset (G × H)} {k : H} {u : G} :
    u ∈ cfib (A.image Prod.swap) k ↔ (u, k) ∈ A := by
  rw [mem_cfib, mem_image]
  constructor
  · rintro ⟨q, hq, he⟩
    have : q = (u, k) := by rw [← Prod.swap_swap q, he]; rfl
    rwa [← this]
  · intro h; exact ⟨(u, k), h, rfl⟩

/-- **Double compression and the first coordinates.** -/
theorem heights_UV (hV : VosperHyp p) (hI : IntDiamHyp) {X Y : Finset (ZMod p)}
    (hXY : PairHyp X Y) {F G : ZMod p → ZMod p} (hFG : ModHeight X Y F G) (c : ZMod p)
    (hfib2 : ∃ u, 2 ≤ (cfib (X.image (alphaMap c F)) u).card)
    (hUV : 2 ≤ ((X.image (alphaMap c F)).image Prod.fst).card ∨
      2 ≤ ((Y.image (alphaMap c G)).image Prod.fst).card) :
    ∃ e u0 v0 : ZMod p, e ≠ 0 ∧ 2 ≤ ((X.image (alphaMap c F)).image Prod.fst).card ∧
      ((X.image (alphaMap c F)).image Prod.fst).card =
        ((Y.image (alphaMap c G)).image Prod.fst).card ∧
      (X.image (alphaMap c F)).image Prod.fst =
        (range ((X.image (alphaMap c F)).image Prod.fst).card).image
          (fun k : ℕ => u0 + (k : ZMod p) * e) ∧
      (Y.image (alphaMap c G)).image Prod.fst =
        (range ((X.image (alphaMap c F)).image Prod.fst).card).image
          (fun k : ℕ => v0 + (k : ZMod p) * e) := by
  obtain ⟨h4X, h4Y, hsp, hsb, -⟩ := hXY
  set X1 := X.image (alphaMap c F) with hX1
  set Y1 := Y.image (alphaMap c G) with hY1
  have hX1c : X1.card = X.card := card_image_of_injective _ (alphaMap_inj c F)
  have hY1c : Y1.card = Y.card := card_image_of_injective _ (alphaMap_inj c G)
  have hs1 : (X1 + Y1).card = (X + Y).card := card_alpha_add hFG c
  -- first compression
  set X2 := ccomp X1 with hX2
  set Y2 := ccomp Y1 with hY2
  have hsub2 : X2 + Y2 ⊆ ccomp (X1 + Y1) :=
    ccomp_add_sub (fun u v hu hv => cd_fibres (by omega) u v hu hv)
  have hs2 : (X2 + Y2).card ≤ (X + Y).card := by
    rw [← hs1, ← card_ccomp (X1 + Y1)]; exact card_le_card hsub2
  -- second compression (rows)
  set X3 := X2.image Prod.swap with hX3
  set Y3 := Y2.image Prod.swap with hY3
  have hs3 : (X3 + Y3).card = (X2 + Y2).card := card_swap_add X2 Y2
  set X4 := ccomp X3 with hX4
  set Y4 := ccomp Y3 with hY4
  have hsub4 : X4 + Y4 ⊆ ccomp (X3 + Y3) :=
    ccomp_add_sub (fun u v hu hv => cd_fibres (by omega) u v hu hv)
  have hs4 : (X4 + Y4).card ≤ (X3 + Y3).card := by
    rw [← card_ccomp (X3 + Y3)]; exact card_le_card hsub4
  have hX4c : X4.card = X.card := by
    rw [hX4, card_ccomp, hX3, card_image_of_injective _ Prod.swap_injective, hX2, card_ccomp, hX1c]
  have hY4c : Y4.card = Y.card := by
    rw [hY4, card_ccomp, hY3, card_image_of_injective _ Prod.swap_injective, hY2, card_ccomp, hY1c]
  -- rows of the compressions
  have row0 : ∀ {Z1 : Finset (ZMod p × ZMod p)},
      cfib ((ccomp Z1).image Prod.swap) 0 = Z1.image Prod.fst := by
    intro Z1; ext u
    rw [mem_cfib_swap, mem_ccomp, mem_image]
    simp only [le_refl, true_and, Nat.cast_pos, card_pos]
    constructor
    · rintro ⟨h, hh⟩; exact ⟨(u, h), mem_cfib.1 hh, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨q.2, mem_cfib.2 (by simpa using hq)⟩
  have hX3_0 : cfib X3 0 = X1.image Prod.fst := row0
  have hY3_0 : cfib Y3 0 = Y1.image Prod.fst := row0
  have nonneg : ∀ {Z1 : Finset (ZMod p × ZMod p)}, ∀ z ∈ ccomp ((ccomp Z1).image Prod.swap),
      0 ≤ z.1 ∧ 0 ≤ z.2 := by
    intro Z1 z hz
    rw [mem_ccomp] at hz
    refine ⟨?_, hz.1⟩
    have hne : (cfib ((ccomp Z1).image Prod.swap) z.1).Nonempty := by rw [← card_pos]; omega
    obtain ⟨u, hu⟩ := hne
    rw [mem_cfib_swap, mem_ccomp] at hu
    exact hu.1
  have memX4 : ∀ z, z ∈ X4 ↔ 0 ≤ z.2 ∧ z.2 < (cfib X3 z.1).card := fun z => mem_ccomp
  have memY4 : ∀ z, z ∈ Y4 ↔ 0 ≤ z.2 ∧ z.2 < (cfib Y3 z.1).card := fun z => mem_ccomp
  have hXn : X.Nonempty := by rw [← card_pos]; omega
  have hYn : Y.Nonempty := by rw [← card_pos]; omega
  have hX10 : 1 ≤ (cfib X3 0).card := by
    rw [hX3_0]; obtain ⟨x, hx⟩ := hXn
    exact card_pos.2 ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hx)⟩
  have hY10 : 1 ≤ (cfib Y3 0).card := by
    rw [hY3_0]; obtain ⟨x, hx⟩ := hYn
    exact card_pos.2 ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hx)⟩
  have h00X : ((0 : ℤ), (0 : ℤ)) ∈ X4 := (memX4 _).2 ⟨le_rfl, by simp only; omega⟩
  have h00Y : ((0 : ℤ), (0 : ℤ)) ∈ Y4 := (memY4 _).2 ⟨le_rfl, by simp only; omega⟩
  have hX11 : 1 ≤ (cfib X3 1).card := by
    obtain ⟨u, hu⟩ := hfib2
    refine card_pos.2 ⟨u, ?_⟩
    rw [hX3, mem_cfib_swap, hX2, mem_ccomp]
    simp only; constructor <;> omega
  have h10X : ((1 : ℤ), (0 : ℤ)) ∈ X4 := (memX4 _).2 ⟨le_rfl, by simp only; omega⟩
  -- the projection step
  set Bd : ℤ := X.card + Y.card with hBd
  have bX : ∀ z ∈ X4, 0 ≤ z.2 ∧ z.2 < Bd := by
    intro z hz
    have := (memX4 z).1 hz
    have := cfib_card_le_card X3 z.1
    have hX3c : X3.card = X.card := by
      rw [hX3, card_image_of_injective _ Prod.swap_injective, hX2, card_ccomp, hX1c]
    rw [hX3c] at this
    constructor <;> omega
  have bY : ∀ z ∈ Y4, 0 ≤ z.2 ∧ z.2 < Bd := by
    intro z hz
    have := (memY4 z).1 hz
    have := cfib_card_le_card Y3 z.1
    have hY3c : Y3.card = Y.card := by
      rw [hY3, card_image_of_injective _ Prod.swap_injective, hY2, card_ccomp, hY1c]
    rw [hY3c] at this
    constructor <;> omega
  have hstep : (∃ z ∈ X4, (z.1, z.2 + 1) ∈ X4) ∨ (∃ z ∈ Y4, (z.1, z.2 + 1) ∈ Y4) := by
    rcases hUV with h | h
    · left; refine ⟨(0, 0), h00X, (memX4 _).2 ⟨by norm_num, ?_⟩⟩
      rw [hX3_0]; simp only; omega
    · right; refine ⟨(0, 0), h00Y, (memY4 _).2 ⟨by norm_num, ?_⟩⟩
      rw [hY3_0]; simp only; omega
  have hdiff : (∃ z ∈ X4, ∃ z' ∈ X4, z.1 ≠ z'.1) ∨ (∃ z ∈ Y4, ∃ z' ∈ Y4, z.1 ≠ z'.1) :=
    Or.inl ⟨(0, 0), h00X, (1, 0), h10X, by norm_num⟩
  have hsP : ((X4 + Y4).card : ℤ) ≤ X4.card + Y4.card + min (X4.card : ℤ) Y4.card - 3 := by
    rw [hX4c, hY4c]
    have : (X4 + Y4).card ≤ (X + Y).card := by omega
    have : ((X4 + Y4).card : ℤ) ≤ (X + Y).card := by exact_mod_cast this
    linarith
  obtain ⟨⟨τ, hτ⟩, hPQe⟩ := proj_translate hI X4 Y4 ⟨_, h00X⟩ ⟨_, h00Y⟩ Bd bX bY hstep hdiff hsP
  -- `τ = 0`
  have hτ0 : τ = 0 := by
    have h1 : τ ∈ Y4 := by rw [hτ]; exact mem_image.2 ⟨0, h00X, by simp⟩
    have h2 : (0 : ℤ × ℤ) - τ ∈ X4 := by
      have := h00Y; rw [hτ, mem_image_add_iff] at this; exact this
    have n1 := nonneg τ h1
    have n2 := nonneg _ h2
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at n2
    exact Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega)
  have hXY4 : X4 = Y4 := by
    rw [hτ, hτ0]; conv_lhs => rw [← image_id (s := X4)]
    congr 1; funext z; simp
  have hm : (X1.image Prod.fst).card = (Y1.image Prod.fst).card := by
    rw [← hX3_0, ← hY3_0]; exact cfib_card_eq_of_ccomp hXY4 0
  set m := (X1.image Prod.fst).card with hmdef
  have hm2 : 2 ≤ m := by rcases hUV with h | h <;> omega
  have hXc : X.card = Y.card := by rw [← hX4c, ← hY4c, hXY4]
  -- the compressions of `X3 + Y3`
  have hfull : ccomp (X3 + Y3) = X4 + Y4 := by
    refine (eq_of_subset_of_card_le hsub4 ?_).symm
    rw [card_ccomp, hs3]
    rw [hX4c, hY4c, ← hXc, min_self] at hPQe
    have : ((X + Y).card : ℤ) ≤ X.card + Y.card + min (X.card : ℤ) Y.card - 3 := hsb
    rw [← hXc, min_self] at this
    have : (X2 + Y2).card ≤ (X + Y).card := hs2
    omega
  -- row `0` of `X3 + Y3`
  have hrow : (cfib (X3 + Y3) 0).card + 1 ≤ 2 * m := by
    by_contra hcon
    push_neg at hcon
    have hk : ((0 : ℤ), ((cfib (X3 + Y3) 0).card : ℤ) - 1) ∈ ccomp (X3 + Y3) := by
      rw [mem_ccomp]; simp only; constructor <;> omega
    rw [hfull] at hk
    have := ccomp_add_col_le (2 * m) 0 (fun u v huv hu hv => by
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      rw [hX3, mem_cfib_swap, hX2, mem_ccomp] at ha
      rw [hY3, mem_cfib_swap, hY2, mem_ccomp] at hb
      have hu0 : u = 0 := by simp only at ha hb; omega
      have hv0 : v = 0 := by simp only at ha hb; omega
      rw [hu0, hv0, hX3_0, hY3_0, ← hm]; omega) _ hk
    omega
  have hUV0 : X1.image Prod.fst + Y1.image Prod.fst ⊆ cfib (X3 + Y3) 0 := by
    rw [← hX3_0, ← hY3_0]
    have := cfib_add_sub X3 Y3 0 0
    rwa [add_zero] at this
  have hUne : (X1.image Prod.fst).Nonempty := by rw [← card_pos]; omega
  have hVne : (Y1.image Prod.fst).Nonempty := by rw [← card_pos]; omega
  have hcdUV := ZMod.cauchy_davenport (Fact.out : p.Prime) hUne hVne
  have hle1 := card_le_card hUV0
  have hle2 : (cfib (X3 + Y3) 0).card ≤ (X + Y).card := by
    have := cfib_card_le_card (X3 + Y3) 0; omega
  have hmin : min p ((X1.image Prod.fst).card + (Y1.image Prod.fst).card - 1) =
      (X1.image Prod.fst).card + (Y1.image Prod.fst).card - 1 := by
    rcases le_total p ((X1.image Prod.fst).card + (Y1.image Prod.fst).card - 1) with h | h
    · rw [min_eq_left h] at hcdUV; omega
    · exact min_eq_right h
  rw [hmin] at hcdUV
  obtain ⟨e, u0, v0, he, hU, hV'⟩ := hV (X1.image Prod.fst) (Y1.image Prod.fst) hm2
    (by omega) (by omega) (by omega)
  refine ⟨e, u0, v0, he, hm2, hm, hU, ?_⟩
  rw [hV', ← hm]

end BridgePlan.Finite
