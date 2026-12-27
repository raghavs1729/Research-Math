import P.Bridge.Finite.SpRigid
import P.Bridge.Finite.UnitLoss

/-!
# Rigidity at a minimizing lift (w4.tex `lem:minheights`(b)), the tilted lift

Let `(F, G)` be an integer height on lifts `A, B` of `X, Y` and `s₁ = x₁ + y₁ ≢≠ s₂ = x₂ + y₂` a
congruent pair (`s₁ − s₂ = p k`) with `Δ = H(s₁) − H(s₂) ≢ 0 (mod p)`. With `g = gcd(Δ, k)`, the maps
`x ↦ (Δ x − p k F(x))/g` and `y ↦ (Δ y − p k G(y))/g` lift `λX`, `λY` (`λ = Δ/g`), their sumset is the
image of `T = A + B` under `s ↦ (Δ s − p k H(s))/g`, which identifies `s₁` with `s₂`; so the loss drops
by at least one, and by unit invariance (2.3a) some lift of `(X, Y)` has smaller loss
(`tilt_lift`). This replaces the primitive functional `ψ` of the source's lattice argument.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

theorem card_image_mul_add (X Y : Finset (ZMod p)) {u : ZMod p} (hu : u ≠ 0) :
    (X.image (u * ·) + Y.image (u * ·)).card = (X + Y).card := by
  have : X.image (u * ·) + Y.image (u * ·) = (X + Y).image (u * ·) := by
    ext z; simp only [mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by ring⟩
  rw [this, card_image_of_injective _ (mul_right_injective₀ hu)]

/-- **The tilted lift lowers the loss.** -/
theorem tilt_lift {X Y : Finset (ZMod p)} {A B : Finset ℤ} (hA : IsLift A X) (hB : IsLift B Y)
    (F G : ℤ → ℤ)
    (hFG : ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B, x + y = x' + y' → F x + G y = F x' + G y')
    {x1 y1 x2 y2 : ℤ} (hx1 : x1 ∈ A) (hy1 : y1 ∈ B) (hx2 : x2 ∈ A) (hy2 : y2 ∈ B)
    (hne : x1 + y1 ≠ x2 + y2) (hcong : ((x1 + y1 : ℤ) : ZMod p) = ((x2 + y2 : ℤ) : ZMod p))
    (hΔ : ¬ (p : ℤ) ∣ (F x1 + G y1 - (F x2 + G y2))) :
    ∃ U V : Finset ℤ, IsLift U X ∧ IsLift V Y ∧ loss U V X Y < loss A B X Y := by
  have hdvd : (p : ℤ) ∣ (x1 + y1) - (x2 + y2) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at hcong ⊢; rw [hcong, sub_self]
  set k := ((x1 + y1) - (x2 + y2)) / p with hk
  have hkp : (p : ℤ) * k = (x1 + y1) - (x2 + y2) := Int.mul_ediv_cancel' hdvd
  set Δ := F x1 + G y1 - (F x2 + G y2) with hΔdef
  have hΔ0 : Δ ≠ 0 := fun h0 => hΔ (by rw [h0]; exact dvd_zero _)
  set g : ℤ := (Int.gcd Δ k : ℤ) with hg
  have hgpos : 0 < g := by
    have : Int.gcd Δ k ≠ 0 := fun h0 => hΔ0 (Int.gcd_eq_zero_iff.1 h0).1
    omega
  have hgΔ : g ∣ Δ := Int.gcd_dvd_left Δ k
  have hgk : g ∣ k := Int.gcd_dvd_right Δ k
  set ΨA : ℤ → ℤ := fun x => (Δ * x - p * k * F x) / g with hΨA
  set ΨB : ℤ → ℤ := fun y => (Δ * y - p * k * G y) / g with hΨB
  have hdA : ∀ x, g ∣ Δ * x - p * k * F x := fun x =>
    dvd_sub (dvd_mul_of_dvd_left hgΔ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hgk _) _)
  have hdB : ∀ y, g ∣ Δ * y - p * k * G y := fun y =>
    dvd_sub (dvd_mul_of_dvd_left hgΔ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hgk _) _)
  set lam : ZMod p := ((Δ / g : ℤ) : ZMod p) with hlam
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [hlam, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact hΔ (by rw [← Int.ediv_mul_cancel hgΔ]; exact dvd_mul_of_dvd_left h0 _)
  have hg0 : (g : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact hΔ (dvd_trans h0 hgΔ)
  have castΨ : ∀ (x : ℤ) (Fx : ℤ), g ∣ Δ * x - p * k * Fx →
      (((Δ * x - p * k * Fx) / g : ℤ) : ZMod p) = lam * (x : ZMod p) := by
    intro x Fx hd
    have e1 : g * ((Δ * x - p * k * Fx) / g) = Δ * x - p * k * Fx := Int.mul_ediv_cancel' hd
    have e2 : g * (Δ / g) = Δ := Int.mul_ediv_cancel' hgΔ
    apply mul_left_cancel₀ hg0
    have c1 := congrArg (fun z : ℤ => (z : ZMod p)) e1
    have c2 := congrArg (fun z : ℤ => (z : ZMod p)) e2
    push_cast at c1 c2
    rw [hlam, c1]
    have hpz : (p : ZMod p) = 0 := ZMod.natCast_self p
    rw [hpz]
    linear_combination (-(x : ZMod p)) * c2
  set U0 := A.image ΨA
  set V0 := B.image ΨB
  have injA : Set.InjOn ΨA A := by
    intro x hx x' hx' e
    have := congrArg (fun z : ℤ => (z : ZMod p)) e
    simp only [hΨA] at this
    rw [castΨ x (F x) (hdA x), castΨ x' (F x') (hdA x')] at this
    exact isLift_inj hA hx hx' (mul_left_cancel₀ hlam0 this)
  have injB : Set.InjOn ΨB B := by
    intro y hy y' hy' e
    have := congrArg (fun z : ℤ => (z : ZMod p)) e
    simp only [hΨB] at this
    rw [castΨ y (G y) (hdB y), castΨ y' (G y') (hdB y')] at this
    exact isLift_inj hB hy hy' (mul_left_cancel₀ hlam0 this)
  have liftU : IsLift U0 (X.image (lam * ·)) := by
    refine ⟨?_, ?_⟩
    · rw [← hA.1, image_image, image_image]
      apply image_congr; intro x hx
      simp only [Function.comp, hΨA]
      exact castΨ x (F x) (hdA x)
    · rw [card_image_of_injOn injA, card_image_of_injective _ (mul_right_injective₀ hlam0), hA.2]
  have liftV : IsLift V0 (Y.image (lam * ·)) := by
    refine ⟨?_, ?_⟩
    · rw [← hB.1, image_image, image_image]
      apply image_congr; intro y hy
      simp only [Function.comp, hΨB]
      exact castΨ y (G y) (hdB y)
    · rw [card_image_of_injOn injB, card_image_of_injective _ (mul_right_injective₀ hlam0), hB.2]
  -- the sumset is the image of `T` with `s₁` and `s₂` identified
  have hdec : ∀ s ∈ A + B, ∃ xy : ℤ × ℤ, xy.1 ∈ A ∧ xy.2 ∈ B ∧ xy.1 + xy.2 = s := by
    intro s hs; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs; exact ⟨(x, y), hx, hy, rfl⟩
  classical
  set dec : ℤ → ℤ × ℤ := fun s => if hs : s ∈ A + B then (hdec s hs).choose else (0, 0)
  have hdec_spec : ∀ s ∈ A + B, (dec s).1 ∈ A ∧ (dec s).2 ∈ B ∧ (dec s).1 + (dec s).2 = s := by
    intro s hs; simp only [dec, dif_pos hs]; exact (hdec s hs).choose_spec
  set Ψ : ℤ → ℤ := fun s => ΨA (dec s).1 + ΨB (dec s).2
  have hsum : ∀ x ∈ A, ∀ y ∈ B, ΨA x + ΨB y = Ψ (x + y) := by
    intro x hx y hy
    obtain ⟨h1, h2, h3⟩ := hdec_spec (x + y) (add_mem_add hx hy)
    have hh := hFG x hx _ h1 y hy _ h2 h3.symm
    simp only [Ψ, hΨA, hΨB]
    have e1 := Int.mul_ediv_cancel' (hdA x)
    have e2 := Int.mul_ediv_cancel' (hdB y)
    have e3 := Int.mul_ediv_cancel' (hdA (dec (x + y)).1)
    have e4 := Int.mul_ediv_cancel' (hdB (dec (x + y)).2)
    apply mul_left_cancel₀ hgpos.ne'
    rw [mul_add, mul_add, e1, e2, e3, e4]
    have : (dec (x + y)).1 + (dec (x + y)).2 = x + y := h3
    linear_combination Δ * this.symm - p * k * hh
  have h12 : Ψ (x1 + y1) = Ψ (x2 + y2) := by
    rw [← hsum x1 hx1 y1 hy1, ← hsum x2 hx2 y2 hy2]
    simp only [hΨA, hΨB]
    apply mul_left_cancel₀ hgpos.ne'
    rw [mul_add, mul_add, Int.mul_ediv_cancel' (hdA x1), Int.mul_ediv_cancel' (hdB y1),
      Int.mul_ediv_cancel' (hdA x2), Int.mul_ediv_cancel' (hdB y2)]
    linear_combination (-Δ) * hkp
  have hsub : U0 + V0 ⊆ ((A + B).erase (x2 + y2)).image Ψ := by
    intro w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hw
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    rw [hsum x hx y hy]
    by_cases hs : x + y = x2 + y2
    · rw [hs, ← h12]
      exact mem_image_of_mem _ (mem_erase.2 ⟨hne, add_mem_add hx1 hy1⟩)
    · exact mem_image_of_mem _ (mem_erase.2 ⟨hs, add_mem_add hx hy⟩)
  have hcard := (card_le_card hsub).trans card_image_le
  rw [card_erase_of_mem (add_mem_add hx2 hy2)] at hcard
  have hpos : 1 ≤ (A + B).card := card_pos.2 ⟨_, add_mem_add hx1 hy1⟩
  have hloss0 : loss U0 V0 (X.image (lam * ·)) (Y.image (lam * ·)) < loss A B X Y := by
    unfold loss
    rw [card_image_mul_add X Y hlam0]
    push_cast [Nat.cast_sub hpos] at hcard ⊢
    omega
  obtain ⟨U'', V'', hU'', hV'', hle⟩ := loss_unit_invariant_proof (X.image (lam * ·))
    (Y.image (lam * ·)) lam⁻¹ (inv_ne_zero hlam0) U0 V0 liftU liftV
  have back : ∀ S : Finset (ZMod p), (S.image (lam * ·)).image (lam⁻¹ * ·) = S := by
    intro S; rw [image_image]
    conv_rhs => rw [← image_id (s := S)]
    congr 1; funext z; simp only [Function.comp, id]; field_simp
  rw [back X] at hU''
  rw [back Y] at hV''
  rw [back X, back Y] at hle
  exact ⟨U'', V'', hU'', hV'', lt_of_le_of_lt hle hloss0⟩

end BridgePlan.Finite
