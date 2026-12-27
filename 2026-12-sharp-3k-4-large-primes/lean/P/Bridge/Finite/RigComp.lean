import P.Bridge.Finite.RigDefs

/-!
# RIGID: compression of fibred sets

For `A ⊆ G × H` the compression `ccomp A ⊆ G × ℤ` replaces the fibre of `A` over `u` by the integer
interval `[0, |A_u| − 1]` (w4.tex eq. `(compress)` and the two compressions in the proof of
`thm:heights`). If the fibres satisfy Cauchy–Davenport inside `A + B`, then
`ccomp A + ccomp B ⊆ ccomp (A + B)` (`ccomp_add_sub`), hence `|ccomp A + ccomp B| ≤ |A + B|`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

/-- The fibre of `A` over `u`. -/
def cfib (A : Finset (G × H)) (u : G) : Finset H := (A.filter (fun z => z.1 = u)).image Prod.snd

/-- The compression of `A`. -/
def ccomp (A : Finset (G × H)) : Finset (G × ℤ) :=
  (A.image Prod.fst).biUnion (fun u => (range (cfib A u).card).image (fun k : ℕ => (u, (k : ℤ))))

theorem mem_cfib {A : Finset (G × H)} {u : G} {h : H} : h ∈ cfib A u ↔ (u, h) ∈ A := by
  unfold cfib
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨z, ⟨hz, rfl⟩, rfl⟩; exact hz
  · intro hh; exact ⟨(u, h), ⟨hh, rfl⟩, rfl⟩

theorem card_cfib (A : Finset (G × H)) (u : G) :
    (cfib A u).card = (A.filter (fun z => z.1 = u)).card := by
  unfold cfib
  apply card_image_of_injOn
  intro z hz z' hz' he
  simp only [coe_filter, Set.mem_setOf_eq] at hz hz'
  exact Prod.ext (hz.2.trans hz'.2.symm) he

theorem mem_ccomp {A : Finset (G × H)} {z : G × ℤ} :
    z ∈ ccomp A ↔ 0 ≤ z.2 ∧ z.2 < (cfib A z.1).card := by
  obtain ⟨u, k⟩ := z
  unfold ccomp
  simp only [mem_biUnion, mem_image, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨u', -, k', hk', rfl, rfl⟩
    exact ⟨by positivity, by exact_mod_cast hk'⟩
  · rintro ⟨h0, hk⟩
    have hne : (cfib A u).Nonempty := by
      rw [← card_pos]; omega
    obtain ⟨h, hh⟩ := hne
    refine ⟨u, ⟨(u, h), mem_cfib.1 hh, rfl⟩, k.toNat, ?_, rfl, Int.toNat_of_nonneg h0⟩
    omega

theorem card_ccomp (A : Finset (G × H)) : (ccomp A).card = A.card := by
  unfold ccomp
  rw [card_biUnion]
  · rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := A.image Prod.fst)
      (fun z hz => mem_image_of_mem _ hz)]
    refine sum_congr rfl (fun u _ => ?_)
    rw [card_image_of_injective _ (fun a b h => by simpa using h), card_range, card_cfib]
  · intro u _ u' _ hne
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    obtain ⟨k, -, rfl⟩ := mem_image.1 hz
    obtain ⟨k', -, he⟩ := mem_image.1 hz'
    exact hne (congrArg Prod.fst he).symm

theorem cfib_add_sub (A B : Finset (G × H)) (u v : G) :
    cfib A u + cfib B v ⊆ cfib (A + B) (u + v) := by
  intro h hh
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hh
  rw [mem_cfib] at hx hy ⊢
  exact mem_add.2 ⟨_, hx, _, hy, rfl⟩

/-- Compression is monotone under sums when the fibres satisfy Cauchy–Davenport in `A + B`. -/
theorem ccomp_add_sub {A B : Finset (G × H)}
    (hcd : ∀ u v, (cfib A u).Nonempty → (cfib B v).Nonempty →
      (cfib A u).card + (cfib B v).card ≤ (cfib (A + B) (u + v)).card + 1) :
    ccomp A + ccomp B ⊆ ccomp (A + B) := by
  intro z hz
  obtain ⟨⟨u, k⟩, hk, ⟨v, k'⟩, hk', rfl⟩ := mem_add.1 hz
  rw [mem_ccomp] at hk hk' ⊢
  simp only at hk hk'
  have h1 : (cfib A u).Nonempty := by rw [← card_pos]; omega
  have h2 : (cfib B v).Nonempty := by rw [← card_pos]; omega
  have := hcd u v h1 h2
  simp only [Prod.fst_add, Prod.snd_add]
  constructor <;> omega

theorem card_ccomp_add_le {A B : Finset (G × H)}
    (hcd : ∀ u v, (cfib A u).Nonempty → (cfib B v).Nonempty →
      (cfib A u).card + (cfib B v).card ≤ (cfib (A + B) (u + v)).card + 1) :
    (ccomp A + ccomp B).card ≤ (A + B).card := by
  rw [← card_ccomp (A + B)]
  exact card_le_card (ccomp_add_sub hcd)

/-- Upper bound on a column of `ccomp A + ccomp B`. -/
theorem ccomp_add_col_le {A B : Finset (G × H)} (K : ℕ) (w : G)
    (hK : ∀ u v, u + v = w → (cfib A u).Nonempty → (cfib B v).Nonempty →
      (cfib A u).card + (cfib B v).card ≤ K) (k : ℤ) (hk : (w, k) ∈ ccomp A + ccomp B) :
    k + 2 ≤ K := by
  obtain ⟨⟨u, k1⟩, h1, ⟨v, k2⟩, h2, he⟩ := mem_add.1 hk
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at he
  rw [mem_ccomp] at h1 h2
  simp only at h1 h2
  have n1 : (cfib A u).Nonempty := by rw [← card_pos]; omega
  have n2 : (cfib B v).Nonempty := by rw [← card_pos]; omega
  have := hK u v he.1 n1 n2
  omega

/-- Lower bound on a column of `ccomp A + ccomp B`. -/
theorem ccomp_add_col_mem {A B : Finset (G × H)} (u v : G) (k : ℤ) (h0 : 0 ≤ k)
    (hk : k + 2 ≤ (cfib A u).card + (cfib B v).card) (hu : (cfib A u).Nonempty)
    (hv : (cfib B v).Nonempty) : (u + v, k) ∈ ccomp A + ccomp B := by
  have hu' := card_pos.2 hu
  have hv' := card_pos.2 hv
  refine mem_add.2 ⟨(u, min k ((cfib A u).card - 1)), ?_, (v, k - min k ((cfib A u).card - 1)), ?_, ?_⟩
  · rw [mem_ccomp]; simp only; constructor <;> omega
  · rw [mem_ccomp]; simp only; constructor <;> omega
  · simp

end BridgePlan.Finite
