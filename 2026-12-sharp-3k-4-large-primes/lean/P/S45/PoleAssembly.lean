import P.S45.PolePoint
import P.S45.PoleInertia

/-!
# S45/PoleAssembly — B4.9 (i) `v(M · N²) ≤ 1` from the per-pole bounds

mixednorm.md l.113–117 ("This proves the two assertions for every pole. All other eigenvalues on `Y` have
nonnegative order by the Jacobian equation. Adding the valuation estimates gives (1)"). With
`pole_order_le_two` (each `m_s` has a pole of order at most two along `D`):

`poleOrder_i_of` — if every `ℓ_s(Y)` is regular (integrality of the eigenvalues of `J_Y`) and
`v(ℓ_s(Y)) ≤ expNeg 1` whenever `m_s` has a pole (B4.5 (i) when inertia moves `ℓ_s`,
`inertia_fixed_pole` when it fixes it), then `poleOrder` (i) holds for `Y`. The product
runs over the active set `Δ`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
  {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {v : Valuation (Kbar m₁ m₂ m₃) Γq}

/-- **B4.9 (i)** from the per-pole bounds -/
theorem poleOrder_i_of (hDx : PdExt Dx) (hD : Irreducible D) (hDx' : ∃ a, some a ∈ D.vars)
    (hv : IsPadicExt D v) (AF : ∀ s : Δ, ActiveForm ED Δ Dx s) (u w : Idx m₁ m₂ m₃)
    (hS : ∀ s : Δ, Sval 𝕂 T (AF s).ρ (AF s).nv ≠ 0) (Y : Idx m₁ m₂ m₃ → 𝕂)
    (hreg : ∀ s : Δ, v (ED.lam s Y) ≤ 1)
    (hpo : ∀ s : Δ, 1 < v (Dx u (Dx w (Sval 𝕂 T (AF s).ρ (AF s).nv) / Sval 𝕂 T (AF s).ρ (AF s).nv)) →
      v (ED.lam s Y) ≤ expNeg 1) :
    v ((∏ s : Δ, (let S := Sval 𝕂 T (AF s).ρ (AF s).nv
            Dx u (Dx w S / S))) * (∏ s ∈ Δ, ED.lam s Y) ^ 2) ≤ 1 := by
  rw [← Finset.prod_coe_sort Δ (fun s => ED.lam s Y)]
  refine IF.prod_le_one_of_poles v Finset.univ
    (fun s : Δ => Dx u (Dx w (Sval 𝕂 T (AF s).ρ (AF s).nv) / Sval 𝕂 T (AF s).ρ (AF s).nv))
    (fun s : Δ => ED.lam s Y) (polyBar D) fun s _ => ?_
  by_cases h : 1 < v (Dx u (Dx w (Sval 𝕂 T (AF s).ρ (AF s).nv) / Sval 𝕂 T (AF s).ρ (AF s).nv))
  · refine Or.inr ⟨pole_order_le_two Dx hDx hD hDx' v hv (hS s) u w, ?_⟩
    rw [v_polyBar_D hD hv]; exact hpo s h
  · exact Or.inl ⟨not_lt.1 h, hreg s⟩

end S45

end Circle
