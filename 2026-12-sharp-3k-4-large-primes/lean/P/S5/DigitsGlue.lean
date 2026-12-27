import P.S5.DigitsDistinct
import P.S5.JacSpecial

/-!
# S5/DigitsGlue — distinct residues of the shortened digits of a list, from `WindowNear`

Supplies the hypothesis `hres` of `jac_injective_generic` from `WindowNear` for all
large `Q` (focalroots.md l.55–56), by `digits_distinct` on the arc list of `l`.
-/

open Finset

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

theorem injOn_digitSet_of_arcs (T : Trio m₁ m₂ m₃) (l : Fin 3) {m : ℕ} (X : ArcList m)
    (ι : Fin m → Idx m₁ m₂ m₃) (hιl : ∀ i, listOf (ι i) = l)
    (hι : ∀ a, listOf a = l → ∃ i, ι i = a) (hιinj : Function.Injective ι)
    (hb : ∀ i, T.startOf (ι i) = X.b i) (he : ∀ i, T.endOf (ι i) = X.e i) (c₀ : ℝ) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q)) (digitSet l lo hi) := by
  obtain ⟨Q₀, hQ₀⟩ := digits_distinct X c₀
  refine ⟨Q₀, fun Q hQ lo hi hW => ?_⟩
  rintro ⟨a, n⟩ hd ⟨a', n'⟩ hd' heq
  obtain ⟨hal, hn1, hn2⟩ := mem_digitSet.mp hd
  obtain ⟨hal', hn1', hn2'⟩ := mem_digitSet.mp hd'
  obtain ⟨i, rfl⟩ := hι a hal
  obtain ⟨j, rfl⟩ := hι a' hal'
  simp only at hn1 hn2 hn1' hn2' heq
  have hw : ∀ k, |((lo (ι k) : ℤ) : ℝ) - Q * X.b k| ≤ c₀ ∧ |((hi (ι k) : ℤ) : ℝ) - Q * X.e k| ≤ c₀ := by
    intro k
    obtain ⟨-, -, h1, h2⟩ := hW (ι k) (hιl k)
    rw [← hb k, ← he k]; exact ⟨h1, h2⟩
  have hlo : ∀ k, 0 ≤ lo (ι k) := fun k => (hW (ι k) (hιl k)).1
  have hmod : (n : ℤ) ≡ (n' : ℤ) [ZMOD Q] := by
    rw [← ZMod.intCast_eq_intCast_iff]; simpa using heq
  obtain ⟨hij, hnn⟩ := hQ₀ Q hQ (fun k => lo (ι k)) (fun k => hi (ι k)) hw i j n n'
    (by have := Int.toNat_le.mp hn1; exact this) (Int.lt_toNat.mp hn2)
    (Int.toNat_le.mp hn1') (Int.lt_toNat.mp hn2') hmod
  subst hij
  simp only [Prod.mk.injEq, true_and]
  exact_mod_cast hnn

/-- **distinct residues for every list of a trio**, for all large `Q` -/
theorem injOn_digitSet (T : Trio m₁ m₂ m₃) (l : Fin 3) (c₀ : ℝ) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q)) (digitSet l lo hi) := by
  fin_cases l
  · refine injOn_digitSet_of_arcs T 0 T.A (fun i => Sum.inl i) (fun _ => rfl) ?_
      (fun _ _ h => Sum.inl_injective h) (fun _ => rfl) (fun _ => rfl) c₀
    rintro (i | j | k) h
    · exact ⟨i, rfl⟩
    · simp [listOf] at h
    · simp [listOf] at h
  · refine injOn_digitSet_of_arcs T 1 T.B (fun j => Sum.inr (Sum.inl j)) (fun _ => rfl) ?_
      (fun _ _ h => Sum.inl_injective (Sum.inr_injective h)) (fun _ => rfl) (fun _ => rfl) c₀
    rintro (i | j | k) h
    · simp [listOf] at h
    · exact ⟨j, rfl⟩
    · simp [listOf] at h
  · refine injOn_digitSet_of_arcs T 2 T.C (fun k => Sum.inr (Sum.inr k)) (fun _ => rfl) ?_
      (fun _ _ h => Sum.inr_injective (Sum.inr_injective h)) (fun _ => rfl) (fun _ => rfl) c₀
    rintro (i | j | k) h
    · simp [listOf] at h
    · simp [listOf] at h
    · exact ⟨k, rfl⟩

end Circle.S5
