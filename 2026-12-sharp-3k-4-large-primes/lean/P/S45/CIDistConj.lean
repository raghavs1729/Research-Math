import P.S45.DistChart

/-!
# S45/CIDistConj — the chart inputs (N), (L), (Sub) are transported by conjugation

`distConst_conj` (DistChart) transports (C). Here the same for (N) `DistNormal`, (L) `DistLog`, (Sub) `DistSub`:
for `σ` with `Conj ED σ s₀ s`, `DistNormal.conj N σ hσ : DistNormal ED s` (`ρ ↦ σ ρ`, `ν_i ↦ σ ∘ ν_i`, same `e`), and
`DistLog N Dx → DistLog (N.conj σ hσ) Dx`, `DistSub N Dx → DistSub (N.conj σ hσ) Dx` under `PdExt Dx` (`pd_galois`).
`chartInputs_conj`: the four inputs at one member of an orbit give them at every member.
-/

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {ED : EigenData T}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

local notation "𝕂" => Kbar m₁ m₂ m₃

theorem act_xF (σ : Gal m₁ m₂ m₃) : act σ (xF 𝕂 T) = xF 𝕂 T := by
  rw [xF_eq, act_toBar]

theorem act_sum {ι : Type*} (s : Finset ι) (σ : Gal m₁ m₂ m₃) (v : ι → Idx m₁ m₂ m₃ → 𝕂) :
    act σ (∑ j ∈ s, v j) = ∑ j ∈ s, act σ (v j) := by
  funext a; simp only [act, Finset.sum_apply, map_sum]

theorem single_map (σ : Gal m₁ m₂ m₃) (j : Fin 3) :
    (fun i => σ ((Pi.single j (1 : 𝕂) : Fin 3 → 𝕂) i)) = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- **(N) transported by conjugation** -/
def DistNormal.conj {s₀ s : Fin ED.n} (N : DistNormal ED s₀) (σ : Gal m₁ m₂ m₃) (hσ : Conj ED σ s₀ s) :
    DistNormal ED s where
  ρ := σ N.ρ
  ν := fun i => act σ (N.ν i)
  e := N.e
  e_list := N.e_list
  list := fun i a ha => by show σ _ = 0; rw [N.list i a ha, map_zero]
  normed := fun i => by show σ _ = 1; rw [N.normed, map_one]
  ρ_ne := (map_ne_zero σ).2 N.ρ_ne
  normal := fun a ha b hb p => by
    have h1 := N.normal _ (hσ.symm.joint ha) _ (hσ.symm.joint hb) (act σ.symm p)
    have h2 := congrArg σ h1
    rw [← simpleForm_act, ← tau_act, act_symm, act_symm, act_symm] at h2
    exact h2
  onto := fun j => by
    obtain ⟨h, hh, hν⟩ := N.onto j
    refine ⟨act σ h, hσ.joint hh, ?_⟩
    rw [nvec_act, hν, single_map]
  at_x := fun i => by
    rw [← act_xF σ, nvec_act]
    exact (map_ne_zero σ).2 (N.at_x i)

theorem dnu_act (hDx : PdExt Dx) (σ : Gal m₁ m₂ m₃) (ν : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) (a : Idx m₁ m₂ m₃) :
    (fun i b => Dx a (act σ (ν i) b)) = fun i => act σ (fun b => Dx a (ν i b)) := by
  funext i b; exact pd_galois hDx σ a _

/-- **(L) transported by conjugation** -/
theorem DistLog.conj (hDx : PdExt Dx) {s₀ s : Fin ED.n} {N : DistNormal ED s₀} (hL : DistLog N Dx)
    (σ : Gal m₁ m₂ m₃) (hσ : Conj ED σ s₀ s) : DistLog (N.conj σ hσ) Dx := by
  obtain ⟨hv, h1, h2, h3, h4⟩ := hL
  refine ⟨fun j => act σ (hv j), fun j => hσ.joint (h1 j), fun j => ?_, fun a i j hij => ?_, fun a i => ?_⟩
  · show nvec (fun i => act σ (N.ν i)) (act σ (hv j)) = _
    rw [nvec_act, h2, single_map]
  · show nvec (fun i b => Dx a (act σ (N.ν i) b)) (act σ (hv j)) i = 0
    rw [dnu_act hDx, nvec_act]; show σ _ = 0; rw [h3 a i j hij, map_zero]
  · show nvec (fun i b => Dx a (act σ (N.ν i) b))
      (xF 𝕂 T - ∑ j, nvec (fun i => act σ (N.ν i)) (xF 𝕂 T) j • act σ (hv j)) i = 0
    have hx : xF 𝕂 T - ∑ j, nvec (fun i => act σ (N.ν i)) (xF 𝕂 T) j • act σ (hv j) =
        act σ (xF 𝕂 T - ∑ j, nvec N.ν (xF 𝕂 T) j • hv j) := by
      rw [act_sub, act_xF, act_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [act_smul, ← act_xF σ, nvec_act, act_xF]
    rw [hx, dnu_act hDx, nvec_act]; show σ _ = 0; rw [h4 a i, map_zero]

/-- **(Sub) transported by conjugation** -/
theorem DistSub.conj (hDx : PdExt Dx) {s₀ s : Fin ED.n} {N : DistNormal ED s₀} (hS : DistSub N Dx)
    (σ : Gal m₁ m₂ m₃) (hσ : Conj ED σ s₀ s) : DistSub (N.conj σ hσ) Dx := by
  intro w hw i b
  have key : ∀ (i : Fin 3) (b : Idx m₁ m₂ m₃),
      ∑ a, Dx b ((N.conj σ hσ).ν i a) * w i a = σ (∑ a, Dx b (N.ν i a) * act σ.symm (w i) a) := by
    intro i b
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    show Dx b (σ (N.ν i a)) * w i a = _
    rw [pd_galois hDx, map_mul]
    show _ = σ (Dx b (N.ν i a)) * σ (σ.symm (w i a))
    rw [AlgEquiv.apply_symm_apply]
  have hw' : ∀ b, ∑ i, ∑ a, Dx b (N.ν i a) * act σ.symm (w i) a = 0 := by
    intro b
    have := hw b
    simp only [key] at this
    rw [← map_sum] at this
    exact (map_eq_zero_iff σ σ.injective).1 this
  rw [key, hS (fun i => act σ.symm (w i)) hw' i b, map_zero]

/-- **the four chart inputs at every member of an orbit** from those at one member -/
theorem chartInputs_conj (hDx : PdExt Dx) {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ) {s₀ s : Fin ED.n}
    (hs₀ : s₀ ∈ Δ) (hs : s ∈ Δ)
    (h : ∃ N : DistNormal ED s₀, DistConst ED Dx s₀ ∧ DistLog N Dx ∧ DistSub N Dx) :
    ∃ N : DistNormal ED s, DistConst ED Dx s ∧ DistLog N Dx ∧ DistSub N Dx := by
  obtain ⟨N, hC, hL, hS⟩ := h
  obtain ⟨σ, hσ⟩ := conj_of_orbit horb hs₀ hs
  exact ⟨N.conj σ hσ, distConst_conj hDx hC hσ, hL.conj hDx σ hσ, hS.conj hDx σ hσ⟩

end S45

end Circle
