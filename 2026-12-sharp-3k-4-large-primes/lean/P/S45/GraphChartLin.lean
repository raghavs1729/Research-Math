import P.S45.ChartOneUniq

/-!
# S45/GraphChartLin — linear algebra for the graph point along chart curves (block A2b)

* `nu_prop_c1`: in the situation of `sval_unique_c1` (two listwise maps `μ, ν : V → F³`, `ν(K) = F³`,
  `ρ' (μh × μl)·μq = ρ (νh × νl)·νq` for `h, l ∈ K` and all `q`) the two maps are proportional componentwise on the
  whole space: `ρ ν_i = d_i μ_i` with `d_i ≠ 0`. (The first step of the proof of `sval_unique_c1`, exposed.)
* `le_of_normal`: a subspace `B ⊇ K` on which a function `τ` has the normal form `ρ' (μh × μl)·μq`, with `μ(K) = F³`,
  is contained in `K` as soon as `K` contains every `h` with `τ(h, y₀, ·) = 0` for one `y₀ ∈ B`.
  (w2-a6.tex l.990–1003: `K_y ∩ ker ν = H₀`; here in the form "the specialized joint space is `e^{sb} K_y`".)
-/

noncomputable section

namespace Circle

namespace S45

section Lin

variable {F : Type*} [Field F] {ι : Type*} (lst : ι → Fin 3)

/-- **the two normal maps are proportional componentwise** -/
theorem nu_prop_c1 (μ ν : (ι → F) →ₗ[F] (Fin 3 → F)) (K : Submodule F (ι → F)) {ρ ρ' : F} (hρ : ρ ≠ 0)
    (hμ : ∀ i q, (∀ a, lst a = i → q a = 0) → μ q i = 0)
    (hν : ∀ i q, (∀ a, lst a = i → q a = 0) → ν q i = 0)
    (honto : ∀ j, ∃ h ∈ K, ν h = Pi.single j 1)
    (hid : ∀ h ∈ K, ∀ l ∈ K, ∀ q, ρ' * trip (μ h) (μ l) (μ q) = ρ * trip (ν h) (ν l) (ν q)) :
    ∃ d : Fin 3 → F, (∀ i, d i ≠ 0) ∧ ∀ q i, ρ * ν q i = d i * μ q i := by
  choose h hK hνh using honto
  have key : ∀ (i j j' : Fin 3) q, ρ' * trip (μ (h j)) (μ (h j')) (Pi.single i (μ q i)) =
      ρ * trip (Pi.single j 1) (Pi.single j' 1) (Pi.single i (ν q i)) := by
    intro i j j' q
    have := hid _ (hK j) _ (hK j') (restr lst i q)
    rwa [restr_single lst μ hμ, restr_single lst ν hν, hνh, hνh] at this
  set M : Fin 3 → Fin 3 → F := fun i j => μ (h j) i with hM
  have r0 : ∀ q, ρ * ν q 0 = ρ' * (M 1 1 * M 2 2 - M 2 1 * M 1 2) * μ q 0 := by
    intro q; have := key 0 1 2 q; simp [trip] at this; linear_combination -this
  have r1 : ∀ q, ρ * ν q 1 = ρ' * (M 2 2 * M 0 0 - M 0 2 * M 2 0) * μ q 1 := by
    intro q; have := key 1 2 0 q; simp [trip] at this; linear_combination -this
  have r2 : ∀ q, ρ * ν q 2 = ρ' * (M 0 0 * M 1 1 - M 1 0 * M 0 1) * μ q 2 := by
    intro q; have := key 2 0 1 q; simp [trip] at this; linear_combination -this
  have ev : ∀ i, ν (h i) i = 1 := fun i => by rw [hνh]; simp
  have nz : ∀ {D m : F}, ρ * 1 = D * m → D ≠ 0 := fun {D m} hd h0 => by
    rw [h0, zero_mul, mul_one] at hd; exact hρ hd
  refine ⟨![ρ' * (M 1 1 * M 2 2 - M 2 1 * M 1 2), ρ' * (M 2 2 * M 0 0 - M 0 2 * M 2 0),
    ρ' * (M 0 0 * M 1 1 - M 1 0 * M 0 1)], ?_, ?_⟩
  · intro i
    fin_cases i
    · have := r0 (h 0); rw [ev] at this; exact nz this
    · have := r1 (h 1); rw [ev] at this; exact nz this
    · have := r2 (h 2); rw [ev] at this; exact nz this
  · intro q i
    fin_cases i
    · exact r0 q
    · exact r1 q
    · exact r2 q

end Lin

section Le

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- **a space with the normal form is contained in `K`** -/
theorem le_of_normal (B K : Submodule F V) (μ : V →ₗ[F] (Fin 3 → F)) (τ : V → V → V → F) (ρ' : F)
    (hpn : ∀ h ∈ B, ∀ l ∈ B, ∀ q, τ h l q = ρ' * trip (μ h) (μ l) (μ q))
    (hKB : K ≤ B) (honto : ∀ c : Fin 3 → F, ∃ k ∈ K, μ k = c)
    {y₀ : V} (hy₀ : y₀ ∈ B) (hker : ∀ h, (∀ q, τ h y₀ q = 0) → h ∈ K) : B ≤ K := by
  intro h hh
  obtain ⟨k, hk, hμk⟩ := honto (μ h)
  have h1 : h - k ∈ B := B.sub_mem hh (hKB hk)
  have h2 : h - k ∈ K := by
    refine hker _ fun q => ?_
    rw [hpn _ h1 _ hy₀ q, map_sub, hμk, sub_self]
    simp [trip]
  have := K.add_mem h2 hk
  rwa [sub_add_cancel] at this

end Le

end S45

end Circle
