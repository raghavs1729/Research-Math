import P.Claim4.SecondForms

/-!
# Comparison on `H` (secondsections.md l.53–66)

"On `H × H` these forms give precisely the analogous second-variation forms for `S|_E` ... We have
`M₀(E, K_x) = 0` and `M₁(H, K_x) = 0`. Thus for `h ∈ H` one can solve for `C₁ h` in `E` by just testing on `E`,
as `D = E + K_x` ... In particular `g ≥ b_E`."

* `second_eq_restrict`: if `D = E + K`, `M₀(E, K) = 0` and the two responses vanish on `K`, the pairing of
  responses computed in `D` equals the pairing of responses computed in `E` (testing only on `E`).
* `rankOn_le_of_le`: the rank of a reflexive form on a subspace is at most its rank on a larger one.
* `bE_le_g`: if every form of the `b_E` family is the restriction to `H` of a form of the `g` family, then
  `b_E ≤ g`; with `radical_le_of_rank_lt` this is the case split of l.62–66 and l.230–232.
-/

open Module CommutingOps

namespace Claim4

variable {K D : Type*} [Field K] [AddCommGroup D] [Module K D] [FiniteDimensional K D]

omit [FiniteDimensional K D] in
/-- a response computed by testing on `E` is a response on all of `D` -/
theorem response_of_test (M0 : D →ₗ[K] D →ₗ[K] K) {E Kx : Submodule K D} (hEK : E ⊔ Kx = ⊤)
    (h0 : ∀ e ∈ E, ∀ k ∈ Kx, M0 e k = 0) (φ : D →ₗ[K] K) (hφ : ∀ k ∈ Kx, φ k = 0) {w : D}
    (hw : w ∈ E) (hwt : ∀ e ∈ E, M0 w e = φ e) : M0 w = φ := by
  ext v
  obtain ⟨e, he, k, hk, rfl⟩ := Submodule.mem_sup.1 (hEK ▸ Submodule.mem_top : v ∈ E ⊔ Kx)
  rw [map_add, map_add, hwt e he, h0 w hw k hk, hφ k hk]

omit [FiniteDimensional K D] in
/-- **l.53–62**: the second form for `g`, restricted to `H`, is the second form of `S|_E` -/
theorem second_eq_restrict (M0 : D →ₗ[K] D →ₗ[K] K) (hM0 : ∀ u, M0 u u = 0) {E Kx : Submodule K D}
    (hEK : E ⊔ Kx = ⊤) (h0 : ∀ e ∈ E, ∀ k ∈ Kx, M0 e k = 0) (φ ψ : D →ₗ[K] K)
    (hφ : ∀ k ∈ Kx, φ k = 0) (hψ : ∀ k ∈ Kx, ψ k = 0) {w w' wE wE' : D}
    (hw : M0 w = φ) (hw' : M0 w' = ψ) (hwE : wE ∈ E) (hwE' : wE' ∈ E)
    (htE : ∀ e ∈ E, M0 wE e = φ e) (htE' : ∀ e ∈ E, M0 wE' e = ψ e) : M0 w w' = M0 wE wE' := by
  have e1 := response_of_test M0 hEK h0 φ hφ hwE htE
  have e2 := response_of_test M0 hEK h0 ψ hψ hwE' htE'
  rw [hw, ← e1, alt_swap' hM0 w' wE, hw', ← e2, alt_swap' hM0 wE wE', neg_neg]

/-- the restricted form `W → Dual W` -/
def restrictForm (B : LinearMap.BilinForm K D) (W : Submodule K D) : W →ₗ[K] Dual K W :=
  B.domRestrict₁₂ W W

theorem rankOn_eq_finrank_range (B : LinearMap.BilinForm K D) (hB : B.IsRefl) (W : Submodule K D) :
    rankOn B W = finrank K (LinearMap.range (restrictForm B W)) := by
  have hker : (LinearMap.ker (restrictForm B W)).map W.subtype = rad B W := by
    ext v; constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u.2, fun w hw => ?_⟩
      have := LinearMap.congr_fun hu ⟨w, hw⟩
      exact hB _ _ this
    · rintro ⟨hv, hv'⟩
      refine ⟨⟨v, hv⟩, ?_, rfl⟩
      ext w
      exact hB _ _ (hv' w w.2)
  have h1 := LinearMap.finrank_range_add_finrank_ker (restrictForm B W)
  have h2 : finrank K (rad B W) = finrank K (LinearMap.ker (restrictForm B W)) := by
    rw [← hker]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype W.injective_subtype _)).symm
  unfold rankOn
  omega

/-- rank on a subspace is at most rank on a larger subspace -/
theorem rankOn_le_of_le (B : LinearMap.BilinForm K D) (hB : B.IsRefl) {H H' : Submodule K D}
    (hle : H ≤ H') : rankOn B H ≤ rankOn B H' := by
  rw [rankOn_eq_finrank_range B hB, rankOn_eq_finrank_range B hB]
  let i : H →ₗ[K] H' := Submodule.inclusion hle
  have : restrictForm B H = (Dual.transpose (R := K) i) ∘ₗ restrictForm B H' ∘ₗ i := by
    ext u v; rfl
  rw [this, LinearMap.range_comp]
  calc _ ≤ finrank K (LinearMap.range (restrictForm B H' ∘ₗ i)) := by
        rw [LinearMap.range_comp]; exact Submodule.finrank_map_le _ _
    _ ≤ _ := by
        rw [LinearMap.range_comp]
        exact Submodule.finrank_mono (LinearMap.map_le_range)

/-- **`g ≥ b_E`** (l.64): every form of the `b_E` family is the restriction to `H` of one of the `g` family -/
theorem bE_le_g (FG : Set (LinearMap.BilinForm K D)) (hFG : ∀ B ∈ FG, B.IsRefl) {H H' : Submodule K D}
    (hle : H ≤ H') (g bE : ℕ) (hg : ∀ B ∈ FG, rankOn B H' ≤ g)
    (hbE : ∃ B ∈ FG, rankOn B H = bE) : bE ≤ g := by
  obtain ⟨B, hB, rfl⟩ := hbE
  exact (rankOn_le_of_le B (hFG B hB) hle).trans (hg B hB)

/-- **l.62–66, l.230–232**: either a radical vector of the maximal `g`-form lies outside `H` and then
`g = b_E`, or `g > b_E` and all its radical vectors lie in `H` -/
theorem g_eq_bE_or_rad_le (B : LinearMap.BilinForm K D) (hB : B.IsRefl) {H H' : Submodule K D}
    (hle : H ≤ H') (hdim : finrank K H' = finrank K H + 1) (bE : ℕ) (hbE : rankOn B H ≤ bE)
    (hgE : bE ≤ rankOn B H') : rankOn B H' = bE ∨ (bE < rankOn B H' ∧ rad B H' ≤ H) := by
  rcases eq_or_lt_of_le hgE with e | lt
  · exact Or.inl e.symm
  · exact Or.inr ⟨lt, radical_le_of_rank_lt B hB hle hdim (lt_of_le_of_lt hbE lt)⟩

end Claim4
