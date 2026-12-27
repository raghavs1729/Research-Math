import P.S45.ChartOneDefs

/-!
# S45/ChartOneZ1 — nonvanishing of a polynomial near `z = 1` along curves with generic end point

`exists_z1_factor`: a nonzero `c ∈ ℂ[z, x]` is `(z − 1)^m c₂` with `c₂(1, ·) ≠ 0`.
`eventually_ne_of_z1`: hence there is a nonzero `c' ∈ ℂ[x]` such that along every curve `γ(s) → (1, x₀)`
(`s → 0⁺`) with `γ(s)_z ≠ 1` and `c'(x₀) ≠ 0`, eventually `c(γ(s)) ≠ 0`.
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- the substitution `z = 1` -/
def atZ1 (c : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o (1 : MvPolynomial (Idx m₁ m₂ m₃) ℂ) X) c

theorem eval_atZ1 (c : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    MvPolynomial.eval x (atZ1 c) = MvPolynomial.eval (fun o => Option.elim o 1 x) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [atZ1]
  | add p q hp hq => simp only [atZ1, map_add] at *; rw [hp, hq]
  | mul_X p n hp =>
    simp only [atZ1, map_mul] at *
    rw [hp]
    cases n <;> simp

/-- `c − c(1, x)` is divisible by `z − 1`. -/
theorem z1_dvd_sub_atZ1 (c : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    (X none - 1 : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ∣ c - rename some (atZ1 c) := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [atZ1]
  | add p q hp hq =>
    have : p + q - rename some (atZ1 (p + q)) =
        (p - rename some (atZ1 p)) + (q - rename some (atZ1 q)) := by
      simp only [atZ1, map_add]; ring
    rw [this]; exact dvd_add hp hq
  | mul_X p n hp =>
    cases n with
    | none =>
      have : p * X none - rename some (atZ1 (p * X none)) =
          (p - rename some (atZ1 p)) * X none + rename some (atZ1 p) * (X none - 1) := by
        simp only [atZ1, map_mul]; simp; ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_left _ _)
    | some i =>
      have : p * X (some i) - rename some (atZ1 (p * X (some i))) =
          (p - rename some (atZ1 p)) * X (some i) := by
        simp only [atZ1, map_mul]; simp; ring
      rw [this]; exact dvd_mul_of_dvd_left hp _

theorem z1_dvd_of_atZ1_eq_zero (c : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (h : atZ1 c = 0) :
    (X none - 1 : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ∣ c := by
  simpa [h] using z1_dvd_sub_atZ1 c

theorem not_isUnit_z1 : ¬ IsUnit (X none - 1 : MvPolynomial (ZX m₁ m₂ m₃) ℂ) := by
  intro hu
  have := hu.map (MvPolynomial.eval (fun _ : ZX m₁ m₂ m₃ => (1 : ℂ)))
  simp at this

theorem exists_z1_factor (c : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hc : c ≠ 0) :
    ∃ (m : ℕ) (c₂ : MvPolynomial (ZX m₁ m₂ m₃) ℂ), c = (X none - 1) ^ m * c₂ ∧ atZ1 c₂ ≠ 0 := by
  obtain ⟨n, a, hna, hca⟩ := WfDvdMonoid.max_power_factor' hc (not_isUnit_z1 (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))
  exact ⟨n, a, hca, fun h => hna (z1_dvd_of_atZ1_eq_zero a h)⟩

theorem eventually_ne_of_z1 (c : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hc : c ≠ 0) :
    ∃ c' : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c' ≠ 0 ∧
      ∀ (γ : ℝ → ZX m₁ m₂ m₃ → ℂ) (x₀ : Idx m₁ m₂ m₃ → ℂ),
        Tendsto γ (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 x₀) →
        (∀ᶠ s in 𝓝[>] (0 : ℝ), γ s none ≠ 1) → MvPolynomial.eval x₀ c' ≠ 0 →
        ∀ᶠ s in 𝓝[>] (0 : ℝ), MvPolynomial.eval (γ s) c ≠ 0 := by
  obtain ⟨m, c₂, hc₂, hne⟩ := exists_z1_factor c hc
  refine ⟨atZ1 c₂, hne, fun γ x₀ hγ hz hx₀ => ?_⟩
  have ht : Tendsto (fun s => MvPolynomial.eval (γ s) c₂) (𝓝[>] 0)
      (𝓝 (MvPolynomial.eval (fun o => Option.elim o 1 x₀) c₂)) :=
    ((MvPolynomial.continuous_eval c₂).tendsto _).comp hγ
  rw [eval_atZ1] at hx₀
  filter_upwards [ht.eventually_ne hx₀, hz] with s h1 h2
  rw [hc₂, map_mul, map_pow]
  refine mul_ne_zero (pow_ne_zero _ ?_) h1
  simpa [sub_eq_zero] using h2

end S45

end Circle
