import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Lie.Subalgebra

/-!
# QA/Goursat — Q7, the two-list dichotomy at the level of Lie algebras (w3-mono.tex `lem:w3-goursat`,
`n = 2`; quarter/unitary.md l.239–286)

**Statement (Q7, two lists, Lie algebra form).** Let `L₁, L₂` be Lie algebras over a commutative ring whose
only ideals are `0` and the whole algebra (no non-abelian hypothesis is needed for two factors), and let
`H ⊆ L₁ × L₂` be a Lie subalgebra whose two projections are onto. Then `H = L₁ × L₂`, or `H` is the graph of a
Lie algebra isomorphism `L₁ ≃ L₂`.

In the use (`thm:w3-blocks`), `H = [𝔤, 𝔤]` projected to two lists, `L_i = 𝔰𝔲(m_i)`; the first case gives
`SU × SU` in the closure, the second the diagonal `SU` under `φ_{ij}` (then implemented by a unitary map, and
DC1 `tied_translate` shows the two lists are translates).
-/

namespace QA

variable {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]

/-- every ideal is `0` or everything -/
def SimpleIdeals (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] : Prop :=
  ∀ N : Submodule R L, (∀ y : L, ∀ x ∈ N, ⁅y, x⁆ ∈ N) → N = ⊥ ∨ N = ⊤

/-- **Q7 (Goursat, two factors)** -/
theorem lie_goursat (h₁ : SimpleIdeals R L₁) (h₂ : SimpleIdeals R L₂)
    (H : LieSubalgebra R (L₁ × L₂)) (hp₁ : ∀ x, ∃ y, (x, y) ∈ H) (hp₂ : ∀ y, ∃ x, (x, y) ∈ H) :
    (∀ x y, (x, y) ∈ H) ∨ ∃ e : L₁ ≃ₗ⁅R⁆ L₂, ∀ x y, (x, y) ∈ H ↔ y = e x := by
  -- the two kernels
  let N₂ : Submodule R L₂ := H.toSubmodule.comap (LinearMap.inr R L₁ L₂)
  let N₁ : Submodule R L₁ := H.toSubmodule.comap (LinearMap.inl R L₁ L₂)
  have mN₂ : ∀ y, y ∈ N₂ ↔ ((0 : L₁), y) ∈ H := fun y => Iff.rfl
  have mN₁ : ∀ x, x ∈ N₁ ↔ (x, (0 : L₂)) ∈ H := fun x => Iff.rfl
  have iN₂ : ∀ y' : L₂, ∀ y ∈ N₂, ⁅y', y⁆ ∈ N₂ := by
    intro y' y hy
    obtain ⟨x', hx'⟩ := hp₂ y'
    have := H.lie_mem hx' ((mN₂ y).mp hy)
    rw [LieAlgebra.Prod.bracket_apply] at this
    rw [mN₂]; simpa using this
  have iN₁ : ∀ x' : L₁, ∀ x ∈ N₁, ⁅x', x⁆ ∈ N₁ := by
    intro x' x hx
    obtain ⟨y', hy'⟩ := hp₁ x'
    have := H.lie_mem hy' ((mN₁ x).mp hx)
    rw [LieAlgebra.Prod.bracket_apply] at this
    rw [mN₁]; simpa using this
  rcases h₂ N₂ iN₂ with hN₂ | hN₂
  · rcases h₁ N₁ iN₁ with hN₁ | hN₁
    · right
      have uniq : ∀ {x y y'}, (x, y) ∈ H → (x, y') ∈ H → y = y' := by
        intro x y y' h h'
        have : ((0 : L₁), y - y') ∈ H := by simpa using H.sub_mem h h'
        have := (mN₂ _).mpr this
        rw [hN₂, Submodule.mem_bot, sub_eq_zero] at this
        exact this
      have uniq' : ∀ {x x' y}, (x, y) ∈ H → (x', y) ∈ H → x = x' := by
        intro x x' y h h'
        have : (x - x', (0 : L₂)) ∈ H := by simpa using H.sub_mem h h'
        have := (mN₁ _).mpr this
        rw [hN₁, Submodule.mem_bot, sub_eq_zero] at this
        exact this
      choose f hf using hp₁
      choose g hg using hp₂
      have hfadd : ∀ x x', f (x + x') = f x + f x' := fun x x' =>
        uniq (hf (x + x')) (by simpa using H.add_mem (hf x) (hf x'))
      have hfsmul : ∀ (c : R) x, f (c • x) = c • f x := fun c x =>
        uniq (hf (c • x)) (by simpa using H.smul_mem c (hf x))
      have hflie : ∀ x x', f ⁅x, x'⁆ = ⁅f x, f x'⁆ := fun x x' =>
        uniq (hf ⁅x, x'⁆) (by simpa using H.lie_mem (hf x) (hf x'))
      let e : L₁ ≃ₗ⁅R⁆ L₂ :=
        { toFun := f
          map_add' := hfadd
          map_smul' := hfsmul
          map_lie' := fun {x x'} => hflie x x'
          invFun := g
          left_inv := fun x => (uniq' (hf x) (hg (f x))).symm
          right_inv := fun y => uniq (hf (g y)) (hg y) }
      refine ⟨e, fun x y => ⟨fun h => uniq h (hf x), fun h => ?_⟩⟩
      rw [h]; exact hf x
    · left
      intro x y
      obtain ⟨x₀, hx₀⟩ := hp₂ y
      have : (x - x₀, (0 : L₂)) ∈ H := (mN₁ _).mp (by rw [hN₁]; trivial)
      simpa using H.add_mem this hx₀
  · left
    intro x y
    obtain ⟨y₀, hy₀⟩ := hp₁ x
    have : ((0 : L₁), y - y₀) ∈ H := (mN₂ _).mp (by rw [hN₂]; trivial)
    simpa using H.add_mem this hy₀

section three

variable {L₃ : Type*} [LieRing L₃] [LieAlgebra R L₃]

/-- **`lem:w3-goursat`, the step adding a third factor.** If the projections of `H ⊆ L₁ × L₂ × L₃` to
`L₁ × L₃` and to `L₂ × L₃` are onto, and `L₃` has only trivial ideals and is not abelian, then
`0 × 0 × L₃ ⊆ H`. (In the source's induction this is the case "`N = 𝔰_n`": the case `N = 0` would make `H` a
graph over the first two factors, and then the images of `L₁` and `L₂` in `L₃` commute.) -/
theorem lie_goursat_third (h₃ : SimpleIdeals R L₃) (hna : ∃ a b : L₃, ⁅a, b⁆ ≠ 0)
    (H : LieSubalgebra R (L₁ × (L₂ × L₃))) (h13 : ∀ x z, ∃ y, (x, (y, z)) ∈ H)
    (h23 : ∀ y z, ∃ x, (x, (y, z)) ∈ H) : ∀ z, ((0 : L₁), ((0 : L₂), z)) ∈ H := by
  let N : Submodule R L₃ :=
    H.toSubmodule.comap ((LinearMap.inr R L₁ (L₂ × L₃)).comp (LinearMap.inr R L₂ L₃))
  have mN : ∀ z, z ∈ N ↔ ((0 : L₁), ((0 : L₂), z)) ∈ H := fun z => Iff.rfl
  have iN : ∀ z' : L₃, ∀ z ∈ N, ⁅z', z⁆ ∈ N := by
    intro z' z hz
    obtain ⟨x, hx⟩ := h23 0 z'
    have := H.lie_mem hx ((mN z).mp hz)
    rw [mN]; simpa using this
  rcases h₃ N iN with hN | hN
  · exfalso
    obtain ⟨a, b, hab⟩ := hna
    obtain ⟨y, hy⟩ := h13 0 a
    obtain ⟨x, hx⟩ := h23 0 b
    have := H.lie_mem hy hx
    have hm : ⁅a, b⁆ ∈ N := (mN _).mpr (by simpa using this)
    rw [hN, Submodule.mem_bot] at hm
    exact hab hm
  · intro z; exact (mN z).mp (by rw [hN]; trivial)

/-- **three factors whose pairwise projections are onto**: then `H` is everything -/
theorem lie_goursat_three_top (h₃ : SimpleIdeals R L₃) (hna : ∃ a b : L₃, ⁅a, b⁆ ≠ 0)
    (H : LieSubalgebra R (L₁ × (L₂ × L₃))) (h12 : ∀ x y, ∃ z, (x, (y, z)) ∈ H)
    (h13 : ∀ x z, ∃ y, (x, (y, z)) ∈ H) (h23 : ∀ y z, ∃ x, (x, (y, z)) ∈ H) :
    ∀ x y z, (x, (y, z)) ∈ H := by
  intro x y z
  obtain ⟨z₀, hz₀⟩ := h12 x y
  have := lie_goursat_third h₃ hna H h13 h23 (z - z₀)
  simpa using H.add_mem hz₀ this

/-- the projection of `H ⊆ L₁ × L₂ × L₃` to `L₁ × L₂` -/
def proj12 (H : LieSubalgebra R (L₁ × (L₂ × L₃))) : LieSubalgebra R (L₁ × L₂) :=
  H.map ((LieHom.fst R L₁ (L₂ × L₃)).prod ((LieHom.fst R L₂ L₃).comp (LieHom.snd R L₁ (L₂ × L₃))))

/-- the projection of `H ⊆ L₁ × L₂ × L₃` to `L₁ × L₃` -/
def proj13 (H : LieSubalgebra R (L₁ × (L₂ × L₃))) : LieSubalgebra R (L₁ × L₃) :=
  H.map ((LieHom.fst R L₁ (L₂ × L₃)).prod ((LieHom.snd R L₂ L₃).comp (LieHom.snd R L₁ (L₂ × L₃))))

/-- the projection of `H ⊆ L₁ × L₂ × L₃` to `L₂ × L₃` -/
def proj23 (H : LieSubalgebra R (L₁ × (L₂ × L₃))) : LieSubalgebra R (L₂ × L₃) :=
  H.map (LieHom.snd R L₁ (L₂ × L₃))

theorem mem_proj12 (H : LieSubalgebra R (L₁ × (L₂ × L₃))) (x : L₁) (y : L₂) :
    (x, y) ∈ proj12 H ↔ ∃ z, (x, (y, z)) ∈ H := by
  simp only [proj12, LieSubalgebra.mem_map]
  constructor
  · rintro ⟨⟨a, b, c⟩, h, he⟩
    simp only [LieHom.prod_apply, LieHom.coe_comp, Function.comp_apply, LieHom.fst_apply,
      LieHom.snd_apply, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨c, h⟩
  · rintro ⟨z, h⟩; exact ⟨_, h, rfl⟩

theorem mem_proj13 (H : LieSubalgebra R (L₁ × (L₂ × L₃))) (x : L₁) (z : L₃) :
    (x, z) ∈ proj13 H ↔ ∃ y, (x, (y, z)) ∈ H := by
  simp only [proj13, LieSubalgebra.mem_map]
  constructor
  · rintro ⟨⟨a, b, c⟩, h, he⟩
    simp only [LieHom.prod_apply, LieHom.coe_comp, Function.comp_apply, LieHom.fst_apply,
      LieHom.snd_apply, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨b, h⟩
  · rintro ⟨y, h⟩; exact ⟨_, h, rfl⟩

theorem mem_proj23 (H : LieSubalgebra R (L₁ × (L₂ × L₃))) (y : L₂) (z : L₃) :
    (y, z) ∈ proj23 H ↔ ∃ x, (x, (y, z)) ∈ H := by
  simp only [proj23, LieSubalgebra.mem_map]
  constructor
  · rintro ⟨⟨a, b, c⟩, h, he⟩
    simp only [LieHom.snd_apply] at he
    rw [he] at h
    exact ⟨a, h⟩
  · rintro ⟨x, h⟩; exact ⟨_, h, rfl⟩

/-- **`lem:w3-goursat` for three factors**: the five block structures of three lists -/
theorem lie_goursat_three (h₁ : SimpleIdeals R L₁) (h₂ : SimpleIdeals R L₂) (h₃ : SimpleIdeals R L₃)
    (hna : ∃ a b : L₃, ⁅a, b⁆ ≠ 0) (H : LieSubalgebra R (L₁ × (L₂ × L₃)))
    (hp₁ : ∀ x, ∃ y z, (x, (y, z)) ∈ H) (hp₂ : ∀ y, ∃ x z, (x, (y, z)) ∈ H)
    (hp₃ : ∀ z, ∃ x y, (x, (y, z)) ∈ H) :
    (∀ x y z, (x, (y, z)) ∈ H) ∨
    (∃ e : L₁ ≃ₗ⁅R⁆ L₂, ∀ x y z, (x, (y, z)) ∈ H ↔ y = e x) ∨
    (∃ e : L₁ ≃ₗ⁅R⁆ L₃, ∀ x y z, (x, (y, z)) ∈ H ↔ z = e x) ∨
    (∃ e : L₂ ≃ₗ⁅R⁆ L₃, ∀ x y z, (x, (y, z)) ∈ H ↔ z = e y) ∨
    (∃ (e : L₁ ≃ₗ⁅R⁆ L₂) (e' : L₁ ≃ₗ⁅R⁆ L₃), ∀ x y z, (x, (y, z)) ∈ H ↔ y = e x ∧ z = e' x) := by
  have g12 := lie_goursat h₁ h₂ (proj12 H)
    (fun x => by obtain ⟨y, z, h⟩ := hp₁ x; exact ⟨y, (mem_proj12 H x y).mpr ⟨z, h⟩⟩)
    (fun y => by obtain ⟨x, z, h⟩ := hp₂ y; exact ⟨x, (mem_proj12 H x y).mpr ⟨z, h⟩⟩)
  have g13 := lie_goursat h₁ h₃ (proj13 H)
    (fun x => by obtain ⟨y, z, h⟩ := hp₁ x; exact ⟨z, (mem_proj13 H x z).mpr ⟨y, h⟩⟩)
    (fun z => by obtain ⟨x, y, h⟩ := hp₃ z; exact ⟨x, (mem_proj13 H x z).mpr ⟨y, h⟩⟩)
  have g23 := lie_goursat h₂ h₃ (proj23 H)
    (fun y => by obtain ⟨x, z, h⟩ := hp₂ y; exact ⟨z, (mem_proj23 H y z).mpr ⟨x, h⟩⟩)
    (fun z => by obtain ⟨x, y, h⟩ := hp₃ z; exact ⟨y, (mem_proj23 H y z).mpr ⟨x, h⟩⟩)
  simp only [mem_proj12, mem_proj13, mem_proj23] at g12 g13 g23
  rcases g12 with t12 | ⟨e, he⟩
  · rcases g13 with t13 | ⟨e', he'⟩
    · rcases g23 with t23 | ⟨e'', he''⟩
      · exact Or.inl (lie_goursat_three_top h₃ hna H t12 t13 t23)
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨e'', fun x y z => ⟨fun h => (he'' y z).mp ⟨x, h⟩,
          fun h => ?_⟩⟩)))
        obtain ⟨z', hz'⟩ := t12 x y
        have : z' = e'' y := (he'' y z').mp ⟨x, hz'⟩
        rw [h, ← this]; exact hz'
    · refine Or.inr (Or.inr (Or.inl ⟨e', fun x y z => ⟨fun h => (he' x z).mp ⟨y, h⟩, fun h => ?_⟩⟩))
      obtain ⟨z', hz'⟩ := t12 x y
      have : z' = e' x := (he' x z').mp ⟨y, hz'⟩
      rw [h, ← this]; exact hz'
  · rcases g13 with t13 | ⟨e', he'⟩
    · refine Or.inr (Or.inl ⟨e, fun x y z => ⟨fun h => (he x y).mp ⟨z, h⟩, fun h => ?_⟩⟩)
      obtain ⟨y', hy'⟩ := t13 x z
      have : y' = e x := (he x y').mp ⟨z, hy'⟩
      rw [h, ← this]; exact hy'
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e, e', fun x y z =>
        ⟨fun h => ⟨(he x y).mp ⟨z, h⟩, (he' x z).mp ⟨y, h⟩⟩, fun ⟨hy, hz⟩ => ?_⟩⟩)))
      obtain ⟨y', z', h'⟩ := hp₁ x
      have e1 : y' = e x := (he x y').mp ⟨z', h'⟩
      have e2 : z' = e' x := (he' x z').mp ⟨y', h'⟩
      rw [hy, hz, ← e1, ← e2]; exact h'

end three

end QA
