import P.Bridge.Finite2.Runs3.Canon

/-!
# Existence of a canonical presentation table

For a periodic table function `G₀`, the presentation functions are the index shifts of the members of
`baseF b c G₀` (`G₀` and its reflection, and if `b = c` their transposes). The least sampled presentation
table is canonical (`exists_canonical`): every image of a presentation table under a symmetry is again
a presentation table.
-/

namespace BridgePlan.Finite2.SysB

variable {b c : ℕ}

/-- The base presentation functions. -/
def baseF (b c : ℕ) (G₀ : ℤ → ℤ → ℤ) : List (ℤ → ℤ → ℤ) :=
  if b = c then [G₀, reflF G₀, transF G₀, reflF (transF G₀)] else [G₀, reflF G₀]

/-- The sampled presentation tables. -/
def candidates (b c : ℕ) (G₀ : ℤ → ℤ → ℤ) : List Table :=
  (baseF b c G₀).flatMap fun H => (List.range b).flatMap fun s : ℕ =>
    (List.range c).map fun t : ℕ => tab b c (shiftF H (s : ℤ) (t : ℤ))

variable {G₀ : ℤ → ℤ → ℤ}

theorem baseF_per (hG : PerTab b c G₀) : ∀ H ∈ baseF b c G₀, PerTab b c H := by
  intro H hH
  unfold baseF at hH
  split_ifs at hH with hbc
  · subst hbc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl | rfl
    · exact hG
    · exact hG.reflF
    · exact hG.transF
    · exact hG.transF.reflF
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl
    · exact hG
    · exact hG.reflF

theorem baseF_reflF : ∀ H ∈ baseF b c G₀, reflF H ∈ baseF b c G₀ := by
  intro H hH
  unfold baseF at hH ⊢
  split_ifs at hH ⊢ with hbc <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hH ⊢ <;>
    rcases hH with rfl | rfl | rfl | rfl <;> simp [reflF_reflF]

theorem baseF_transF (hbc : b = c) : ∀ H ∈ baseF b c G₀, transF H ∈ baseF b c G₀ := by
  intro H hH
  unfold baseF at hH ⊢
  rw [if_pos hbc] at hH ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hH ⊢
  rcases hH with rfl | rfl | rfl | rfl <;> simp [reflF_transF, transF_transF]

/-- Shifts by any integers are candidates. -/
theorem tab_shift_mem (hb : 0 < b) (hc : 0 < c) (hG : PerTab b c G₀) {H : ℤ → ℤ → ℤ}
    (hH : H ∈ baseF b c G₀) (s t : ℤ) : tab b c (shiftF H s t) ∈ candidates b c G₀ := by
  obtain ⟨hs, es⟩ := decomp_mod hb s
  obtain ⟨ht, et⟩ := decomp_mod hc t
  have := shiftF_periodic (baseF_per hG H hH) ((s % b).toNat) ((t % c).toNat) (s / b) (t / c)
  rw [← es, ← et] at this
  rw [this]
  unfold candidates
  exact List.mem_flatMap.2 ⟨H, hH, List.mem_flatMap.2 ⟨_, List.mem_range.2 hs,
    List.mem_map.2 ⟨_, List.mem_range.2 ht, rfl⟩⟩⟩

/-- The images of a candidate are candidates. -/
theorem images_mem (hb : 0 < b) (hc : 0 < c) (hG : PerTab b c G₀) {H : ℤ → ℤ → ℤ}
    (hH : H ∈ baseF b c G₀) (s t : ℤ) :
    ∀ I ∈ images b c (tab b c (shiftF H s t)), I ∈ candidates b c G₀ := by
  have hP := baseF_per hG H hH
  have hPs := hP.shiftF s t
  intro I hI
  unfold images at hI
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hI
  obtain ⟨K, hK, s', hs', t', ht', rfl⟩ := hI
  -- the reflected case, for any periodic presentation function `F = shiftF H' σ τ`
  have refl_case : ∀ H' ∈ baseF b c G₀, ∀ σ τ : ℤ,
      shiftTab b c (reflTab (tab b c (shiftF H' σ τ))) s' t' ∈ candidates b c G₀ := by
    intro H' hH' σ τ
    rw [shiftTab_reflTab_tab hb hc ((baseF_per hG H' hH').shiftF σ τ), reflF_shiftF, shiftF_const,
      shiftF_shiftF]
    exact tab_shift_mem hb hc hG (baseF_reflF H' hH') _ _
  split_ifs at hK with hbc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl | rfl | rfl
    · rw [shiftTab_tab hb hc hPs, shiftF_shiftF]; exact tab_shift_mem hb hc hG hH _ _
    · exact refl_case H hH s t
    · have hbc' : b = c := by simpa using hbc
      subst hbc'
      rw [transTab_tab, transF_shiftF, shiftTab_tab hb hc (hP.transF.shiftF t s), shiftF_shiftF]
      exact tab_shift_mem hb hc hG (baseF_transF rfl H hH) _ _
    · have hbc' : b = c := by simpa using hbc
      subst hbc'
      rw [transTab_tab, transF_shiftF]
      exact refl_case _ (baseF_transF rfl H hH) t s
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl
    · rw [shiftTab_tab hb hc hPs, shiftF_shiftF]; exact tab_shift_mem hb hc hG hH _ _
    · exact refl_case H hH s t

/-- **A canonical presentation table exists.** -/
theorem exists_canonical (hb : 0 < b) (hc : 0 < c) (hG : PerTab b c G₀) :
    ∃ H ∈ baseF b c G₀, ∃ s < b, ∃ t < c, canonical b c (tab b c (shiftF H s t)) = true := by
  have hne : candidates b c G₀ ≠ [] := by
    intro h
    have := tab_shift_mem hb hc hG (H := G₀) (by unfold baseF; split_ifs <;> simp) 0 0
    rw [h] at this; simp at this
  obtain ⟨m, hm, hmin⟩ := exists_min _ hne
  have hm' := hm
  unfold candidates at hm'
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hm'
  obtain ⟨H, hH, s, hs, t, ht, rfl⟩ := hm'
  refine ⟨H, hH, s, hs, t, ht, ?_⟩
  unfold canonical
  rw [List.all_eq_true]
  intro I hI
  exact hmin I (images_mem hb hc hG hH s t I hI)

end BridgePlan.Finite2.SysB
