import P.Bridge.Cited.G41APb

/-!
# Grynkiewicz's Theorem 4.1: `d`-components

`c_d(W) = |W + {0, d}| − |W|` (the number of aperiodic `d`-components):
* `mem_pair`, `cd_add_le` (`c_d(W + {0, d}) ≤ c_d(W)`), `cd_compl`, `cd_neg`, `cd_vadd`;
* `iso_of_gen`: a generating element `d` gives `φ : G ≃ ℤ/N` with `φ d = 1`;
* `ns_of_cd_one`: a generating set with `c_d(W) = 1` is quasi-periodic or a progression, so `NS W`;
* `per_of_cd_zero`: `c_d(W) = 0` makes `W` `d`-periodic.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem mem_pair {W : Finset G} {d z : G} : z ∈ W + {0, d} ↔ z ∈ W ∨ z - d ∈ W := by
  rw [mem_add]; constructor
  · rintro ⟨w, hw, u, hu, rfl⟩
    rcases mem_insert.1 hu with rfl | hu
    · left; simpa using hw
    · rw [mem_singleton.1 hu]; right; simpa using hw
  · rintro (h | h)
    · exact ⟨z, h, 0, mem_insert_self _ _, by simp⟩
    · exact ⟨z - d, h, d, by simp, by abel⟩

/-- `|W + {0, d}| = |W| + |(d + W) ∖ W|`. -/
theorem card_pd (W : Finset G) (d : G) : (W + {0, d}).card = W.card + ((d +ᵥ W) \ W).card := by
  have e : W + {0, d} = W ∪ ((d +ᵥ W) \ W) := by
    ext z; rw [mem_pair, mem_union, mem_sdiff, mem_vadd_finset]; constructor
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hz : z ∈ W
        · exact Or.inl hz
        · exact Or.inr ⟨⟨z - d, h, by rw [vadd_eq_add]; abel⟩, hz⟩
    · rintro (h | ⟨⟨w, hw, rfl⟩, -⟩)
      · exact Or.inl h
      · right; rw [vadd_eq_add]; simpa using hw
  rw [e, card_union_of_disjoint disjoint_sdiff]

/-- `c_d(W + {0, d}) ≤ c_d(W)`. -/
theorem cd_add_le (W : Finset G) (d : G) :
    (W + {0, d} + {0, d}).card + W.card ≤ 2 * (W + {0, d}).card := by
  have h1 := card_pd (W + {0, d}) d
  have h2 := card_pd W d
  have hsub : (d +ᵥ (W + {0, d})) \ (W + {0, d}) ⊆ d +ᵥ ((d +ᵥ W) \ W) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
    obtain ⟨u, hu, rfl⟩ := mem_vadd_finset.1 hz1
    refine mem_vadd_finset.2 ⟨u, mem_sdiff.2 ⟨?_, fun h => hz2 ?_⟩, rfl⟩
    · rcases mem_pair.1 hu with h | h
      · exact absurd (mem_pair.2 (Or.inr (by rw [vadd_eq_add]; simpa using h))) hz2
      · exact mem_vadd_finset.2 ⟨u - d, h, by rw [vadd_eq_add]; abel⟩
    · rw [vadd_eq_add]; exact mem_pair.2 (Or.inr (by simpa using h))
  have := card_le_card hsub
  rw [card_vadd_finset] at this
  omega

theorem compl_vadd (d : G) (W : Finset G) : (d +ᵥ W)ᶜ = d +ᵥ Wᶜ := by
  ext z; simp only [mem_compl, mem_vadd_finset, vadd_eq_add]; constructor
  · intro h; exact ⟨z - d, fun hw => h ⟨z - d, hw, by abel⟩, by abel⟩
  · rintro ⟨w, hw, rfl⟩ ⟨w', hw', e⟩; exact hw (add_left_cancel e ▸ hw')

/-- `c_d(Wᶜ) = c_d(W)`. -/
theorem cd_compl (W : Finset G) (d : G) :
    (Wᶜ + {0, d}).card + W.card = (W + {0, d}).card + Wᶜ.card := by
  rw [card_pd, card_pd]
  have e : (d +ᵥ Wᶜ) \ Wᶜ = W \ (d +ᵥ W) := by
    rw [← compl_vadd]; ext z; simp [mem_sdiff, mem_compl]; tauto
  rw [e]
  have h1 := card_sdiff_add_card_inter W (d +ᵥ W)
  have h2 := card_sdiff_add_card_inter (d +ᵥ W) W
  rw [inter_comm] at h2; rw [card_vadd_finset] at h2
  omega

theorem cd_neg (W : Finset G) (d : G) : (-W + {0, d}).card = (W + {0, d}).card := by
  have e : -W + {0, d} = -((-d) +ᵥ (W + {0, d})) := by
    ext z; rw [mem_pair, mem_neg', mem_neg', mem_neg', mem_vadd_finset]; constructor
    · rintro (h | h)
      · exact ⟨-z + d, mem_pair.2 (Or.inr (by simpa using h)), by rw [vadd_eq_add]; abel⟩
      · exact ⟨-z + d, mem_pair.2 (Or.inl (by rwa [show -z + d = -(z - d) by abel])),
          by rw [vadd_eq_add]; abel⟩
    · rintro ⟨u, hu, e⟩
      rw [vadd_eq_add] at e
      rcases mem_pair.1 hu with h | h
      · right; rwa [show -(z - d) = u by rw [show -(z - d) = -z + d by abel, ← e]; abel]
      · left; rwa [show -z = u - d by rw [← e]; abel]
  rw [e, card_neg', card_vadd_finset]

theorem cd_vadd (t : G) (W : Finset G) (d : G) : (t +ᵥ W) + {0, d} = t +ᵥ (W + {0, d}) := by
  ext z; rw [mem_pair]; simp only [mem_vadd_finset, vadd_eq_add]; constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, e⟩)
    · exact ⟨w, mem_pair.2 (Or.inl hw), rfl⟩
    · exact ⟨w + d, mem_pair.2 (Or.inr (by simpa using hw)), by rw [← add_assoc, e]; abel⟩
  · rintro ⟨u, hu, rfl⟩
    rcases mem_pair.1 hu with h | h
    · exact Or.inl ⟨u, h, rfl⟩
    · exact Or.inr ⟨u - d, h, by abel⟩

/-- A generating element gives an isomorphism with `ℤ/N` sending it to `1`. -/
theorem iso_of_gen {d : G} (hd : AddSubgroup.zmultiples d = ⊤) :
    ∃ (N : ℕ) (_ : NeZero N) (φ : G →+ ZMod N), Function.Bijective φ ∧ φ d = 1 := by
  set N := Fintype.card G
  have : NeZero N := ⟨Fintype.card_ne_zero⟩
  have hN : (zmultiplesHom G d) (N : ℤ) = 0 := by simp [N, card_nsmul_eq_zero]
  set ψ : ZMod N →+ G := ZMod.lift N ⟨zmultiplesHom G d, hN⟩
  have hψk : ∀ k : ℤ, ψ (k : ZMod N) = k • d := fun k => by
    rw [ZMod.lift_coe]; simp
  have hψ1 : ψ 1 = d := by
    have := hψk 1; rw [Int.cast_one, one_zsmul] at this; exact this
  have hsurj : Function.Surjective ψ := by
    intro g
    have : g ∈ AddSubgroup.zmultiples d := by rw [hd]; trivial
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 this
    exact ⟨(k : ZMod N), hψk k⟩
  have hbij : Function.Bijective ψ := by
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨hsurj, by rw [ZMod.card]⟩
  set e := AddEquiv.ofBijective ψ hbij
  refine ⟨N, inferInstance, e.symm.toAddMonoidHom, e.symm.bijective, ?_⟩
  change e.symm d = 1
  rw [AddEquiv.symm_apply_eq]; exact hψ1.symm

/-- `c_d(W) = 0` makes `W` `d`-periodic. -/
theorem per_of_cd_zero {W : Finset G} {d : G} (h : (W + {0, d}).card = W.card) : ∀ w ∈ W, w + d ∈ W := by
  rw [card_pd] at h
  have h0 : (d +ᵥ W) \ W = ∅ := card_eq_zero.1 (by omega)
  intro w hw
  by_contra hn
  have : w + d ∈ (d +ᵥ W) \ W := mem_sdiff.2 ⟨mem_vadd_finset.2 ⟨w, hw, by rw [vadd_eq_add, add_comm]⟩, hn⟩
  rw [h0] at this; exact notMem_empty _ this

/-- Iterating: if `w + d ∉ W` only at `e0`, every `w ∈ W` outside the `⟨d⟩`-coset of `e0` has its coset
in `W`. -/
theorem orbit_in {W : Finset G} {d e0 : G} (hend : ∀ w ∈ W, w + d ∉ W → w = e0) :
    ∀ w ∈ W, w - e0 ∉ AddSubgroup.zmultiples d → ∀ n : ℕ, w + n • d ∈ W := by
  intro w hw hwe n
  induction n with
  | zero => simpa
  | succ n ih =>
    by_contra hn
    have := hend _ ih (by rwa [add_assoc, ← succ_nsmul])
    apply hwe
    rw [← this, show w - (w + n • d) = (-(n : ℤ)) • d by rw [neg_smul, natCast_zsmul]; abel]
    exact AddSubgroup.zsmul_mem_zmultiples _ _

/-- A generating set with exactly one `d`-end is quasi-periodic or a progression. -/
theorem ns_of_cd_one {W : Finset G} {d : G} (hd : d ≠ 0) (hg : Gen W) (hW : W ≠ univ)
    (h : (W + {0, d}).card = W.card + 1) : NS W := by
  rw [card_pd] at h
  obtain ⟨z, hz⟩ := card_eq_one.1 (show ((d +ᵥ W) \ W).card = 1 by omega)
  have hzm : z ∈ (d +ᵥ W) \ W := by rw [hz]; exact mem_singleton_self _
  obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hzm
  obtain ⟨e0, he0, rfl⟩ := mem_vadd_finset.1 hz1
  rw [vadd_eq_add] at hz2
  have hend : ∀ w ∈ W, w + d ∉ W → w = e0 := by
    intro w hw hwn
    have : w + d ∈ (d +ᵥ W) \ W := mem_sdiff.2 ⟨mem_vadd_finset.2 ⟨w, hw, by rw [vadd_eq_add, add_comm]⟩, hwn⟩
    rw [hz, mem_singleton, vadd_eq_add, add_comm d e0] at this; exact add_right_cancel this
  set D := AddSubgroup.zmultiples d
  have hD : D ≠ ⊥ := by
    intro hb; apply hd
    have : d ∈ D := AddSubgroup.mem_zmultiples d
    rw [hb] at this; exact this
  have horb := orbit_in hend
  by_cases hex : ∃ w ∈ W, w - e0 ∉ D
  · obtain ⟨w, hw, hwe⟩ := hex
    refine ⟨e0, Or.inl ⟨D, hD, e0, fun x hx hxe h hh => ?_, w, mem_insert_of_mem hw, hwe⟩⟩
    rcases mem_insert.1 hx with rfl | hx
    · simp at hxe
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hh
    have hfin : ∃ n : ℕ, k • d = n • d := by
      refine ⟨(k % (addOrderOf d : ℤ)).toNat, ?_⟩
      have hpos : 0 < (addOrderOf d : ℤ) := by exact_mod_cast addOrderOf_pos d
      rw [← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'), mod_addOrderOf_zsmul]
    obtain ⟨n, hn⟩ := hfin
    exact mem_insert_of_mem (by rw [hn]; exact horb x hx hxe n)
  · push Not at hex
    have hDt : D = ⊤ := top_of_gen hg hex
    obtain ⟨N, i, φ, hφ, hφd⟩ := iso_of_gen hDt
    have hWn : (W.image φ).Nonempty := ⟨φ e0, mem_image_of_mem φ he0⟩
    have hWu : W.image φ ≠ univ := by
      intro hu; apply hW; apply eq_univ_of_forall; intro g
      have : φ g ∈ W.image φ := by rw [hu]; exact mem_univ _
      obtain ⟨w, hw, e⟩ := mem_image.1 this
      exact hφ.1 e ▸ hw
    obtain ⟨y, hy⟩ := eq_I_of_end hWn hWu (by
      intro u hu u' hu' h1 h2
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
      obtain ⟨w', hw', rfl⟩ := mem_image.1 hu'
      have k1 : w + d ∉ W := fun h => h1 (by rw [← hφd, ← map_add]; exact mem_image_of_mem φ h)
      have k2 : w' + d ∉ W := fun h => h2 (by rw [← hφd, ← map_add]; exact mem_image_of_mem φ h)
      rw [hend w hw k1, hend w' hw' k2])
    refine ⟨e0, Or.inr ⟨N, i, φ, y, hφ, ?_⟩⟩
    rw [insert_eq_of_mem he0, hy, card_image_of_injective _ hφ.1]

end BridgePlan.Cited.G41
