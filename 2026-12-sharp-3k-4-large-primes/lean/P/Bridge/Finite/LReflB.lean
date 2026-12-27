import P.Bridge.Finite.LRefl
import P.Bridge.Finite.LCount

/-!
# The reflection on residues: `resid (c − T) n`, and invariance of `β`
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open E1P

theorem resid_rf_eq (c n : ℤ) (T : Finset ℤ) :
    resid (rf c T) n = (resid T n).image (fun r => (c - r) % n) := by
  ext z
  simp only [resid, rf, mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t % n, ⟨t, ht, rfl⟩, by rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod]⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨c - t, ⟨t, ht, rfl⟩, by rw [Int.sub_emod c (t % n), Int.emod_emod_of_dvd _ (dvd_refl _),
      ← Int.sub_emod]⟩

theorem emod_sub_inj {c n r r' : ℤ} (hn : 0 < n) (hr : 0 ≤ r ∧ r < n) (hr' : 0 ≤ r' ∧ r' < n)
    (e : (c - r) % n = (c - r') % n) : r = r' := by
  have : n ∣ (c - r') - (c - r) := Int.ModEq.dvd e
  rw [show c - r' - (c - r) = r - r' by ring] at this
  exact eq_of_dvd_of_bounds hr'.1 hr'.2 hr.1 hr.2 (by
    rw [show r - r' = -(r' - r) by ring, dvd_neg] at this; exact this) |>.symm

theorem betaR_rf (c n : ℤ) (hn : 0 < n) (T Λ : Finset ℤ) (hΛ : ∀ r ∈ Λ, 0 ≤ r ∧ r < n) :
    betaR (rf c T) n (Λ.image (fun r => (c - r) % n)) = betaR T n Λ := by
  have hmemΛ : ∀ t : ℤ, (c - t) % n ∈ Λ.image (fun r => (c - r) % n) ↔ t % n ∈ Λ := by
    intro t
    constructor
    · intro ht
      obtain ⟨r, hr, e⟩ := mem_image.1 ht
      have e2 : (c - r) % n = (c - t % n) % n := by
        rw [e, Int.sub_emod c (t % n), Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod]
      rwa [← emod_sub_inj hn (hΛ r hr) ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn⟩ e2]
    · intro ht
      exact mem_image.2 ⟨t % n, ht, by rw [Int.sub_emod c (t % n), Int.emod_emod_of_dvd _ (dvd_refl _),
        ← Int.sub_emod]⟩
  unfold betaR
  have h1 : ((rf c T).filter (fun t => t % n ∉ Λ.image (fun r => (c - r) % n))).card =
      (T.filter (fun t => t % n ∉ Λ)).card := by
    apply card_bij (fun t _ => c - t)
    · intro t ht
      obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
      refine mem_filter.2 ⟨mem_rf.1 ht1, fun hc => ht2 ?_⟩
      rw [show t = c - (c - t) by ring]; exact (hmemΛ (c - t)).2 hc
    · intro t _ t' _ e; linarith
    · intro t ht
      obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
      refine ⟨c - t, mem_filter.2 ⟨mem_rf.2 (by simpa using ht1), fun hc => ht2 ((hmemΛ t).1 hc)⟩, by ring⟩
  have h2 : (resid (rf c T) n \ Λ.image (fun r => (c - r) % n)).card = (resid T n \ Λ).card := by
    rw [resid_rf_eq]
    symm
    apply card_bij (fun r _ => (c - r) % n)
    · intro r hr
      obtain ⟨hr1, hr2⟩ := mem_sdiff.1 hr
      refine mem_sdiff.2 ⟨mem_image_of_mem _ hr1, fun hc => hr2 ?_⟩
      obtain ⟨r', hr', e⟩ := mem_image.1 hc
      rwa [← emod_sub_inj hn (hΛ r' hr') (resid_bd hn hr1) e]
    · intro r hr r' hr' e
      exact emod_sub_inj hn (resid_bd hn (mem_sdiff.1 hr).1) (resid_bd hn (mem_sdiff.1 hr').1) e
    · intro s hs
      obtain ⟨hs1, hs2⟩ := mem_sdiff.1 hs
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hs1
      exact ⟨r, mem_sdiff.2 ⟨hr, fun hc => hs2 (mem_image_of_mem _ hc)⟩, rfl⟩
  rw [h1, h2]

end BridgePlan.Finite
