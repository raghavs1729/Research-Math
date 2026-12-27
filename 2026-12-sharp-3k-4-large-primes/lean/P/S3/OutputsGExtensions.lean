import P.S3.OutputsGInj
import P.Circle.OverlapStatements

/-!
# Circle.OGrid — Grid/Extensions — BLUEPRINT B2.7, first part (quadraticsection.md l.42–53)

`extensions_rankOne` is the statement of `Circle.extensions_rankOne`: extensions of multipliers are
unique, products of extensions are symmetric on the whole grid (both lie in `V_{D_ij}`, which
restricts injectively to `Ω` because `D_ij` misses `−k₀`), and so at each run frequency the
evaluations `Y_l^f(s)` have rank at most one: `Y_l^f(s) = r_l(s) u_s(f)`.
-/

open Finset Pointwise Module

noncomputable section

namespace Circle.OGrid

variable (Q : ℕ) [NeZero Q]

/-- avoidance for every ordering of the three lists -/
theorem avoid_perm (X0 : Fin 3 → Finset (ZMod Q))
    (hav : ∀ u ∈ X0 0, ∀ v ∈ X0 1, ∀ w ∈ X0 2, u + v + w ≠ 0) :
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      ∀ u ∈ X0 i, ∀ v ∈ X0 j, ∀ w ∈ X0 k, u + v + w ≠ 0 := by
  have key : ∀ a ∈ X0 0, ∀ b ∈ X0 1, ∀ c ∈ X0 2, ∀ t : ZMod Q, t = a + b + c → t ≠ 0 :=
    fun a ha b hb c hc t ht => ht ▸ hav a ha b hb c hc
  intro i j k hij hjk hik u hu v hv w hw
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk hik
  · exact key _ hu _ hv _ hw _ (by abel)
  · exact key _ hu _ hw _ hv _ (by abel)
  · exact key _ hv _ hu _ hw _ (by abel)
  · exact key _ hw _ hu _ hv _ (by abel)
  · exact key _ hv _ hw _ hu _ (by abel)
  · exact key _ hw _ hv _ hu _ (by abel)

/-- a digit set shifted by `v` misses the negatives of a third avoiding set -/
theorem card_le_of_avoid (A B C : Finset (ZMod Q)) (hB : B.Nonempty)
    (h : ∀ u ∈ A, ∀ v ∈ B, ∀ w ∈ C, u + v + w ≠ 0) : A.card + C.card ≤ Q := by
  obtain ⟨v, hv⟩ := hB
  have hsub : A.image (· + v) ⊆ univ \ C.image (fun w => -w) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    simp only [mem_sdiff, mem_univ, true_and, mem_image, not_exists, not_and]
    intro w hw hwu
    exact h u hu v hv w hw (by rw [← hwu]; ring)
  have := card_le_card hsub
  rw [card_image_of_injective _ (add_left_injective v), card_sdiff, inter_univ,
    card_image_of_injective C (f := fun w : ZMod Q => -w) neg_injective, card_univ,
    ZMod.card] at this
  have hC : C.card ≤ Q := by
    have := card_le_univ C; rwa [ZMod.card] at this
  omega

theorem card_add_le_of_avoid (A B C : Finset (ZMod Q))
    (h : ∀ u ∈ A, ∀ v ∈ B, ∀ w ∈ C, u + v + w ≠ 0) : (A + B).card + C.card ≤ Q := by
  have hsub : A + B ⊆ univ \ C.image (fun w => -w) := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hx
    simp only [mem_sdiff, mem_univ, true_and, mem_image, not_exists, not_and]
    intro w hw hwu
    exact h u hu v hv w hw (by rw [← hwu]; ring)
  have := card_le_card hsub
  rw [card_sdiff, inter_univ,
    card_image_of_injective C (f := fun w : ZMod Q => -w) neg_injective, card_univ,
    ZMod.card] at this
  have hC : C.card ≤ Q := by
    have := card_le_univ C; rwa [ZMod.card] at this
  omega

theorem third (i j : Fin 3) (hij : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals first
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩

variable (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (x : Fin 3 → ZMod Q → ℂ)

/-- uniqueness of extensions -/
theorem isExt_unique (hR : ∀ l, R + (X0 l).card ≤ Q) {l : Fin 3} {f Y Y' : ZMod Q → ℂ}
    (hY : IsExt Q R X0 x l f Y) (hY' : IsExt Q R X0 x l f Y') : Y = Y' := by
  have := Vspace_inj_on_Omega Q R (X0 l) (by have := hR l; omega) (Y - Y')
    (sub_mem hY.1 hY'.1) (fun s hs => by simp [hY.2 s hs, hY'.2 s hs])
  exact sub_eq_zero.1 this

/-- multipliers have extensions -/
theorem exists_isExt {f : ZMod Q → ℂ} (hf : f ∈ multipliers Q R X0 x) (l : Fin 3) :
    ∃ Y, IsExt Q R X0 x l f Y := by
  obtain ⟨y, hy, hfy⟩ := hf.2 l
  exact ⟨y, hy, fun s hs => (hfy s hs).symm⟩

/-- the chosen extension (zero if none) -/
def extOf (l : Fin 3) (f : ZMod Q → ℂ) : ZMod Q → ℂ :=
  open Classical in if h : ∃ Y, IsExt Q R X0 x l f Y then h.choose else 0

theorem extOf_spec {f : ZMod Q → ℂ} (hf : f ∈ multipliers Q R X0 x) (l : Fin 3) :
    IsExt Q R X0 x l f (extOf Q R X0 x l f) := by
  have h := exists_isExt Q R X0 x hf l
  simp only [extOf, h, dite_true]
  exact h.choose_spec

/-- evaluation of the extension at `s`, as a linear functional on `P` -/
def evalExt (hR : ∀ l, R + (X0 l).card ≤ Q) (l : Fin 3) (s : ZMod Q) :
    multipliers Q R X0 x →ₗ[ℂ] ℂ where
  toFun f := extOf Q R X0 x l f.1 s
  map_add' f g := by
    have e := isExt_unique Q R X0 x hR (extOf_spec Q R X0 x (add_mem f.2 g.2) l)
      ⟨add_mem (extOf_spec Q R X0 x f.2 l).1 (extOf_spec Q R X0 x g.2 l).1, fun t ht => by
        simp [(extOf_spec Q R X0 x f.2 l).2 t ht, (extOf_spec Q R X0 x g.2 l).2 t ht, add_mul]⟩
    simp only [Submodule.coe_add, e, Pi.add_apply]
  map_smul' c f := by
    have e := isExt_unique Q R X0 x hR (extOf_spec Q R X0 x (Submodule.smul_mem _ c f.2) l)
      ⟨Submodule.smul_mem _ c (extOf_spec Q R X0 x f.2 l).1, fun t ht => by
        simp [(extOf_spec Q R X0 x f.2 l).2 t ht, mul_assoc]⟩
    simp only [Submodule.coe_smul, e, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- **B2.7** (statement of `Circle.extensions_rankOne`) -/
theorem extensions_rankOne (a : Fin 3 → ZMod Q → ℂ)
    (hav : ∀ u ∈ X0 0, ∀ v ∈ X0 1, ∀ w ∈ X0 2, u + v + w ≠ 0)
    (hbig : ∀ l, R < (X0 l).card) :
    let x := fun l => transformOf Q (a l)
    (∀ f ∈ multipliers Q R X0 x, ∀ g ∈ multipliers Q R X0 x, ∀ i j : Fin 3, ∀ Yfi Yfj Ygi Ygj,
        IsExt Q R X0 x i f Yfi → IsExt Q R X0 x j f Yfj →
        IsExt Q R X0 x i g Ygi → IsExt Q R X0 x j g Ygj → Yfi * Ygj = Yfj * Ygi) ∧
    ∀ s ∈ Srun Q R, ∃ (u : (ZMod Q → ℂ) →ₗ[ℂ] ℂ) (r : Fin 3 → ℂ),
      ∀ f ∈ multipliers Q R X0 x, ∀ l Y, IsExt Q R X0 x l f Y → Y s = r l * u f := by
  intro x
  have hperm := avoid_perm Q X0 hav
  have hR2 : ∀ l j k : Fin 3, l ≠ j → j ≠ k → l ≠ k → R + (X0 l).card ≤ Q := by
    intro l j k a b c
    have h1 := card_le_of_avoid Q (X0 l) (X0 j) (X0 k)
      (card_pos.1 (by have := hbig j; omega)) (hperm l j k a b c)
    have := hbig k
    omega
  have hR : ∀ l, R + (X0 l).card ≤ Q := by
    intro l
    fin_cases l
    · exact hR2 0 1 2 (by decide) (by decide) (by decide)
    · exact hR2 1 0 2 (by decide) (by decide) (by decide)
    · exact hR2 2 0 1 (by decide) (by decide) (by decide)
  -- symmetry of products of extensions
  have hsym : ∀ f ∈ multipliers Q R X0 x, ∀ g ∈ multipliers Q R X0 x, ∀ i j : Fin 3,
      ∀ Yfi Yfj Ygi Ygj, IsExt Q R X0 x i f Yfi → IsExt Q R X0 x j f Yfj →
        IsExt Q R X0 x i g Ygi → IsExt Q R X0 x j g Ygj → Yfi * Ygj = Yfj * Ygi := by
    intro f _ g _ i j Yfi Yfj Ygi Ygj h1 h2 h3 h4
    by_cases hij : i = j
    · subst hij
      rw [isExt_unique Q R X0 x hR h1 h2, isExt_unique Q R X0 x hR h3 h4, mul_comm]
    · obtain ⟨k, hik, hjk⟩ := third i j hij
      have hc := card_add_le_of_avoid Q (X0 i) (X0 j) (X0 k) (hperm i j k hij hjk hik)
      have hk := hbig k
      have m1 := Vspace_mul_mem Q _ _ _ _ h1.1 h4.1
      have m2 := Vspace_mul_mem Q _ _ _ _ h2.1 h3.1
      rw [add_comm] at m2
      have := Vspace_inj_on_Omega Q R (X0 i + X0 j) (by omega) (Yfi * Ygj - Yfj * Ygi)
        (sub_mem m1 m2) (fun s hs => by
          simp only [Pi.sub_apply, Pi.mul_apply, h1.2 s hs, h2.2 s hs, h3.2 s hs, h4.2 s hs]
          ring)
      exact sub_eq_zero.1 this
  refine ⟨hsym, fun s _ => ?_⟩
  set φ := fun l => evalExt Q R X0 x hR l s
  have hφ : ∀ f (hf : f ∈ multipliers Q R X0 x) l Y, IsExt Q R X0 x l f Y →
      Y s = φ l ⟨f, hf⟩ := by
    intro f hf l Y hY
    rw [isExt_unique Q R X0 x hR hY (extOf_spec Q R X0 x hf l)]
    rfl
  have hφsym : ∀ f g : multipliers Q R X0 x, ∀ i j, φ i f * φ j g = φ j f * φ i g := by
    intro f g i j
    have := hsym f.1 f.2 g.1 g.2 i j _ _ _ _ (extOf_spec Q R X0 x f.2 i)
      (extOf_spec Q R X0 x f.2 j) (extOf_spec Q R X0 x g.2 i) (extOf_spec Q R X0 x g.2 j)
    exact congrFun this s
  by_cases hall : ∀ l (f : multipliers Q R X0 x), φ l f = 0
  · refine ⟨0, 0, fun f hf l Y hY => ?_⟩
    rw [hφ f hf l Y hY, hall]; simp
  push_neg at hall
  obtain ⟨l₀, f₀, hf₀⟩ := hall
  obtain ⟨u, hu⟩ := LinearMap.exists_extend (φ l₀)
  refine ⟨u, fun l => φ l f₀ / φ l₀ f₀, fun f hf l Y hY => ?_⟩
  rw [hφ f hf l Y hY]
  have hu' : u f = φ l₀ ⟨f, hf⟩ := congrArg (fun ψ => ψ ⟨f, hf⟩) hu
  rw [hu']
  have := hφsym ⟨f, hf⟩ f₀ l l₀
  field_simp
  linear_combination this

end Circle.OGrid
