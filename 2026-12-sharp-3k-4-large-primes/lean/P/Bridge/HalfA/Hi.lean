import P.Bridge.HalfA.Dense

-- ===== HiBasics =====

/-!
# High coordinates: definitions and the pairwise slack (LIMITFORMS l.27–29)

`V_i = L_i − S_i`, `σ_hi(Y, Z)`, avoidance of `q'` with a shift from the third side, rotation, and
`σ_hi ≤ D + D + 2 + (−q−1)₊ − E` (moved here from `Step.lean` to keep the import depth small).
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- High coordinates of side `i`. -/
def V (c : LiftCfg p) (i : Fin 3) : Finset ℤ := (c.S i).image (fun x => c.L i - x)

/-- High reflection slack of the pair `(Y, Z)` in `[0, q']`. -/
def sigHi (c : LiftCfg p) (Y Z : Fin 3) : ℤ :=
  c.q' + 1 - ((c.V Y).filter (· ≤ c.q')).card - ((c.V Z).filter (· ≤ c.q')).card

theorem roles_of_distinct {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    (Y = X + 1 ∧ Z = X + 2) ∨ (Y = X + 2 ∧ Z = X + 1) := by
  fin_cases X <;> fin_cases Y <;> fin_cases Z <;> simp_all <;> decide

theorem mem_V {i : Fin 3} {v : ℤ} : v ∈ c.V i ↔ ∃ x ∈ c.S i, c.L i - x = v := by
  simp [V]

theorem V_range {i : Fin 3} {v : ℤ} (h : v ∈ c.V i) : 0 ≤ v ∧ v ≤ c.L i := by
  obtain ⟨x, hx, rfl⟩ := mem_V.1 h; have := c.sub i x hx; constructor <;> omega

theorem zero_mem_V (i : Fin 3) : (0 : ℤ) ∈ c.V i := mem_V.2 ⟨c.L i, c.L_mem i, by ring⟩

theorem avoid_pair' (i j k : Fin 3) (hjk : (j = i + 1 ∧ k = i + 2) ∨ (j = i + 2 ∧ k = i + 1))
    {x y z : ℤ} (hx : x ∈ c.S i) (hy : y ∈ c.S j) (hz : z ∈ c.S k) : x + y + z - c.q ≠ p := by
  intro h
  rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact c.avoid' i hx hy hz ⟨1, by omega⟩
  · exact c.avoid' i hx hz hy ⟨1, by omega⟩

theorem hi_avoid {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hq' : c.q' = c.L X + c.L Y + c.L Z - p - c.q) {u y z : ℤ} (hu : u ∈ c.V X) (hy : y ∈ c.V Y)
    (hz : z ∈ c.V Z) : y + u + z ≠ c.q' := by
  obtain ⟨x0, hx0, rfl⟩ := mem_V.1 hu
  obtain ⟨y0, hy0, rfl⟩ := mem_V.1 hy
  obtain ⟨z0, hz0, rfl⟩ := mem_V.1 hz
  intro h
  exact avoid_pair' X Y Z (roles_of_distinct hXY hXZ hYZ) hx0 hy0 hz0 (by omega)


theorem defic_sub_V {Y : Fin 3} {a b u : ℤ} (h : u ∈ c.defic Y a b) : u ∈ c.V Y ∧ a ≤ u ∧ u ≤ b := by
  simp only [defic, mem_filter] at h
  exact ⟨by simpa [V] using h.1, h.2⟩


section Rot

variable {p : ℕ} (c : LiftCfg p)

theorem rot_r : c.rot.r = c.r := by unfold r sz; simp only [rot, show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]; ring
theorem rot_P : c.rot.P = c.P := by unfold P; simp only [rot, show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]; ring
theorem rot_q' : c.rot.q' = c.q' := by unfold q'; rw [rot_P]; rfl
theorem rot_E (i : Fin 3) : c.rot.E i = c.E (i + 1) := by unfold E; rw [rot_r]; rfl
theorem rot_D (i : Fin 3) : c.rot.D i = c.D (i + 1) := by unfold D; rw [rot_P]; rfl
theorem rot_defic (i : Fin 3) (a b : ℤ) : c.rot.defic i a b = c.defic (i + 1) a b := rfl
theorem rot_V (i : Fin 3) : c.rot.V i = c.V (i + 1) := rfl
theorem rot_sigHi (i j : Fin 3) : c.rot.sigHi i j = c.sigHi (i + 1) (j + 1) := by
  unfold sigHi; rw [rot_q']; rfl

end Rot

theorem sigHi_symm (Y Z : Fin 3) : c.sigHi Y Z = c.sigHi Z Y := by unfold sigHi; ring

theorem V_filter_card (i : Fin 3) :
    ((c.V i).filter (· ≤ c.q')).card = ((c.S i).filter (c.L i - c.q' ≤ ·)).card := by
  have : (c.V i).filter (· ≤ c.q') = ((c.S i).filter (c.L i - c.q' ≤ ·)).image (fun x => c.L i - x) := by
    ext v; simp only [V, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, ⟨hx, by omega⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by omega⟩
  rw [this, card_image_of_injective _ (fun a b h => by simpa using h)]

theorem sigHi12 : c.sigHi 1 2 = c.sigma1 := by
  unfold sigHi sigma1; rw [V_filter_card, V_filter_card]

theorem sigma0_ge : min 0 (c.q + 1) ≤ c.sigma0 := by
  by_cases hq : 0 ≤ c.q
  · exact le_trans (min_le_left _ _) (c.sigma0_nonneg hq)
  · have h1 : (c.S 1).filter (· ≤ c.q) = ∅ := filter_eq_empty_iff.2 fun x hx h => by
      have := c.sub 1 x hx; omega
    have h2 : (c.S 2).filter (· ≤ c.q) = ∅ := filter_eq_empty_iff.2 fun x hx h => by
      have := c.sub 2 x hx; omega
    unfold sigma0; rw [h1, h2]; simp

/-- **High slack of the pair `(1, 2)`** from TIPS (1): `σ_hi(1,2) ≤ D_1 + D_2 + 2 + (−q − 1)₊ − E_0`. -/
theorem sigHi12_le (hD1 : 0 ≤ c.D 1) (hD2 : 0 ≤ c.D 2) :
    c.sigHi 1 2 ≤ c.D 1 + c.D 2 + 2 + max 0 (-c.q - 1) - c.E 0 := by
  have ht := c.tips_one hD1 hD2
  have h1 := holes_le (c.S 1) (c.q - c.D 1) c.q (by omega)
  have h2 := holes_le (c.S 2) (c.q - c.D 2) c.q (by omega)
  have hs := sigma0_ge (c := c)
  have e1 : (holes (c.S 1) (c.q - c.D 1) c.q : ℤ) = ((Icc (c.q - c.D 1) c.q).filter (· ∉ c.S 1)).card := rfl
  have e2 : (holes (c.S 2) (c.q - c.D 2) c.q : ℤ) = ((Icc (c.q - c.D 2) c.q).filter (· ∉ c.S 2)).card := rfl
  rw [sigHi12]
  have : max 0 (-c.q - 1) = - min 0 (c.q + 1) := by
    rcases le_total 0 (c.q + 1) with h | h
    · rw [min_eq_left h, max_eq_left (by omega)]; ring
    · rw [min_eq_right h, max_eq_right (by omega)]; ring
  omega

theorem sigHi_le_all (hD : ∀ i, 0 ≤ c.D i) (X : Fin 3) :
    c.sigHi (X + 1) (X + 2) ≤ c.D (X + 1) + c.D (X + 2) + 2 + max 0 (-c.q - 1) - c.E X := by
  fin_cases X
  · exact sigHi12_le (hD 1) (hD 2)
  · have := sigHi12_le (c := c.rot) (by rw [rot_D]; exact hD _) (by rw [rot_D]; exact hD _)
    rw [rot_sigHi, rot_D, rot_D, rot_E] at this
    exact this
  · have := sigHi12_le (c := c.rot.rot) (by rw [rot_D, rot_D]; exact hD _) (by rw [rot_D, rot_D]; exact hD _)
    rw [rot_sigHi, rot_sigHi, rot_D, rot_D, rot_D, rot_D, rot_E, rot_E] at this
    exact this


theorem defic_card_le (Y : Fin 3) (M : ℤ) : ((c.defic Y 0 M).card : ℤ) ≤ max 0 (M + 1) := by
  have : c.defic Y 0 M ⊆ Icc 0 M := fun v hv => by
    simp only [defic, mem_filter] at hv; exact mem_Icc.2 hv.2
  have h := card_le_card this
  rw [Int.card_Icc] at h
  have : ((c.defic Y 0 M).card : ℤ) ≤ ((M + 1 - 0).toNat : ℕ) := by exact_mod_cast h
  rcases le_total 0 (M + 1) with h0 | h0
  · rw [max_eq_right h0]; rw [sub_zero, Int.toNat_of_nonneg h0] at this; exact this
  · rw [max_eq_left h0]; rw [sub_zero, Int.toNat_of_nonpos h0] at this; simpa using this

theorem margin_le (i : Fin 3) : c.L i - c.q' = c.q - c.D i := by unfold q' D; ring

end LiftCfg

end BridgePlan.HalfA
