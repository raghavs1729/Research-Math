import P.S45.GspSat

/-!
# S45/GalCanon — the Galois-side hypotheses of `poleOrder_puiseux` / `ramification_ii_puiseux`

These live on the Pfaffian side of the `Matrix.gram` clash (the finding 3), so they are stated here with
the propositions of `S45/RamPuiseux.GStable` and `S45/PolePuiseux.Canonical` written out (the same terms).

* `gstable_of_positive` — `GStable ED Δ` for the positive active orbit (`act_Gsp`, the cover argument's
  `galClosed_of_positive`).
* `canonical_of` — `Canonical AF` from `Δ` closed under conjugation, `d_s ≠ 0` on `Δ`, and canonicity
  of `S` in the form of `mixed_mem_kzx` (`hcan`: conjugation carries `S_s` to `S_t` when it carries
  `ℓ_s` to `ℓ_t`); the dichotomy comes from `lam_inj`.
-/

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- `GStable ED Δ` for the positive active orbit -/
theorem gstable_of_positive {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActive MM S3 ED Δ) :
    ∀ σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂, ∀ g ∈ Gsp ED Δ, (fun a => σ (g a)) ∈ Gsp ED Δ :=
  fun σ _ hg => act_Gsp (galClosed_of_positive hΔ) σ hg

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **`Canonical AF`** from canonicity of `S` -/
theorem canonical_of (hcl : GalClosed ED Δ) (hd : ∀ s ∈ Δ, ED.d s ≠ 0)
    (AF : ∀ s : Δ, ActiveForm ED Δ Dx s)
    (hcan : ∀ (σ : Gal m₁ m₂ m₃) (s t : Δ), Conj ED σ s t →
      σ (Sval 𝕂 T (AF s).ρ (AF s).nv) = Sval 𝕂 T (AF t).ρ (AF t).nv) :
    ∀ σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂, ∃ τ : Δ → Δ, ∀ s : Δ,
      σ (Sval 𝕂 T (AF s).ρ (AF s).nv) = Sval 𝕂 T (AF (τ s)).ρ (AF (τ s)).nv ∧
      (σ (Sval 𝕂 T (AF s).ρ (AF s).nv) = Sval 𝕂 T (AF s).ρ (AF s).nv ∨
        ∃ g ∈ kerF 𝕂 T, ED.lam s g ≠ ED.lam (τ s) g) := by
  intro σ
  choose t ht hc using fun s : Δ => exists_conj_mem hcl hd σ s.2
  refine ⟨fun s => ⟨t s, ht s⟩, fun s => ⟨hcan σ s ⟨t s, ht s⟩ (hc s), ?_⟩⟩
  by_cases hts : t s = s
  · left
    have h1 := hcan σ s ⟨t s, ht s⟩ (hc s)
    have e : (⟨t s, ht s⟩ : Δ) = s := Subtype.ext hts
    rw [e] at h1; exact h1
  · right
    by_contra hall
    push_neg at hall
    exact hts (lam_inj fun v hv => (hall v hv)).symm

/-- **`M = ∏_{s : Δ} m_s` and `M·N(Y)²` lie in `ℂ(z,x)`** (the hypotheses `hMrat`, `hMN` of
`poleOrder_puiseux`), from canonicity of `S` (`mixed_mem_kzx`, `norm_mem_kzx`) -/
theorem mixed_rat_of (hDx : PdExt Dx) (hcl : GalClosed ED Δ) (hd : ∀ s ∈ Δ, ED.d s ≠ 0)
    (AF : ∀ s : Δ, ActiveForm ED Δ Dx s)
    (hcan : ∀ (σ : Gal m₁ m₂ m₃) (s t : Δ), Conj ED σ s t →
      σ (Sval 𝕂 T (AF s).ρ (AF s).nv) = Sval 𝕂 T (AF t).ρ (AF t).nv)
    (u w : Idx m₁ m₂ m₃) {Y : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} (hY : toBar Y ∈ kerF 𝕂 T) :
    (∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c =
      ∏ s : Δ, Dx u (Dx w (Sval 𝕂 T (AF s).ρ (AF s).nv) / Sval 𝕂 T (AF s).ρ (AF s).nv)) ∧
    (∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c =
      (∏ s : Δ, Dx u (Dx w (Sval 𝕂 T (AF s).ρ (AF s).nv) / Sval 𝕂 T (AF s).ρ (AF s).nv)) *
        (∏ s ∈ Δ, ED.lam s (toBar Y)) ^ 2) := by
  classical
  set S : Fin ED.n → 𝕂 := fun s => if h : s ∈ Δ then Sval 𝕂 T (AF ⟨s, h⟩).ρ (AF ⟨s, h⟩).nv else 1
  have hSΔ : ∀ s : Δ, S s = Sval 𝕂 T (AF s).ρ (AF s).nv := fun s => by simp only [S, dif_pos s.2]
  have hcan' : ∀ (σ : Gal m₁ m₂ m₃) s t, s ∈ Δ → Conj ED σ s t → σ (S s) = S t := by
    intro σ s t hs hst
    have htΔ : t ∈ Δ := hcl σ s t hs hst
    rw [hSΔ ⟨s, hs⟩, hSΔ ⟨t, htΔ⟩]
    exact hcan σ ⟨s, hs⟩ ⟨t, htΔ⟩ hst
  obtain ⟨c, hc⟩ := mixed_mem_kzx hDx hcl hd S hcan' u w
  have e : ∏ s ∈ Δ, Dx u (Dx w (S s) / S s) =
      ∏ s : Δ, Dx u (Dx w (Sval 𝕂 T (AF s).ρ (AF s).nv) / Sval 𝕂 T (AF s).ρ (AF s).nv) := by
    rw [← Finset.prod_coe_sort Δ]
    exact Finset.prod_congr rfl fun s _ => by rw [hSΔ s]
  rw [e] at hc
  obtain ⟨c', hc'⟩ := norm_mem_kzx hcl hd hY
  exact ⟨⟨c, hc⟩, ⟨c * c' ^ 2, by rw [map_mul, map_pow, hc, hc']⟩⟩

/-- **`H ⊆ G`** for a nonempty `Δ` (`ker_le_joint`): discharges the hypotheses `hYG` of
`ramification_*_puiseux`, `poleOrder_puiseux` for fields of a positive plane (`𝒰 ≤ H`) -/
theorem kerF_le_Gsp (hΔ : Δ.Nonempty) : kerF 𝕂 T ≤ Gsp ED Δ := by
  obtain ⟨s, hs⟩ := hΔ
  intro g hg
  exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs (ker_le_joint ED s hg))

end S45

end Circle
