import Mathlib

/-!
# QC/QSApprox — approximation of coefficients along a ring map between two "discrete valuation" situations

Abstract core of piece (1) of the bundle step (`w3-orbit.tex` l.200–203, l.271–272): `ρ : A → O` maps the parameter
`s` to the prime `π`, has dense image modulo `π` (`hdens`), and detects divisibility by `s` on the fixed ring of an
idempotent endomorphism `θ` with `ρ ∘ θ = ρ` (`hdiv`). Then an `O`-combination of the vectors `ρ(p i)` which is
divisible by `π ^ n` is, up to a factor prime to `π` and modulo `π`, the image of an `A`-combination divisible by
`s ^ n`.
-/

namespace QSums

theorem approx_aux {A O : Type*} [CommRing A] [CommRing O]
    (s : A) (π : O) (hπ : Prime π) (ρ : A →+* O) (hρs : ρ s = π)
    (hdens : ∀ b : O, ∃ f D : A, ¬ π ∣ ρ D ∧ π ∣ ρ D * b - ρ f) (b : O) (N : ℕ) :
    ∃ f D : A, ¬ π ∣ ρ D ∧ π ^ N ∣ ρ D * b - ρ f := by
  induction N with
  | zero => exact ⟨0, 1, by simpa using hπ.not_dvd_one, by simp⟩
  | succ N ih =>
    obtain ⟨f, D, hD, b₁, hb₁⟩ := ih
    obtain ⟨f₁, D₁, hD₁, b₂, hb₂⟩ := hdens b₁
    refine ⟨f * D₁ + s ^ N * f₁, D * D₁, ?_, b₂, ?_⟩
    · rw [map_mul]
      intro h
      rcases hπ.dvd_or_dvd h with h | h
      · exact hD h
      · exact hD₁ h
    · simp only [map_mul, map_add, map_pow, hρs]
      linear_combination ρ D₁ * hb₁ + π ^ N * hb₂

theorem div_aux {A O : Type*} [CommRing A] [IsDomain A] [CommRing O] [IsDomain O]
    (s : A) (hs : s ≠ 0) (π : O) (hπ : Prime π) (ρ : A →+* O) (hρs : ρ s = π)
    (θ : A →+* A) (hθs : θ s = s)
    (hdiv : ∀ g : A, θ g = g → π ∣ ρ g → s ∣ g) (m : ℕ) :
    ∀ g : A, θ g = g → π ^ m ∣ ρ g → ∃ N, g = s ^ m * N := by
  induction m with
  | zero => intro g _ _; exact ⟨g, by simp⟩
  | succ m ih =>
    intro g hg hdvd
    obtain ⟨g₁, rfl⟩ := hdiv g hg (dvd_trans (dvd_pow_self π (Nat.succ_ne_zero m)) hdvd)
    have hg₁ : θ g₁ = g₁ := by
      rw [map_mul, hθs] at hg
      exact mul_left_cancel₀ hs hg
    have h2 : π ^ m ∣ ρ g₁ := by
      rw [map_mul, hρs, pow_succ'] at hdvd
      exact (mul_dvd_mul_iff_left hπ.ne_zero).1 hdvd
    obtain ⟨N, rfl⟩ := ih g₁ hg₁ h2
    exact ⟨N, by ring⟩

theorem approx_core {A O : Type*} [CommRing A] [IsDomain A] [CommRing O] [IsDomain O]
    (s : A) (hs : s ≠ 0) (π : O) (hπ : Prime π) (ρ : A →+* O) (hρs : ρ s = π)
    (θ : A →+* A) (hθρ : ∀ g, ρ (θ g) = ρ g) (hθθ : ∀ g, θ (θ g) = θ g) (hθs : θ s = s)
    (hdens : ∀ b : O, ∃ f D : A, ¬ π ∣ ρ D ∧ π ∣ ρ D * b - ρ f)
    (hdiv : ∀ g : A, θ g = g → π ∣ ρ g → s ∣ g)
    {ι I : Type*} [Fintype I] (p : I → ι → A) (hp : ∀ i a, θ (p i a) = p i a)
    (c : I → O) (β : O) (hβ : ¬ π ∣ β) (n : ℕ) (y : ι → O)
    (hy : ∀ a, β * π ^ n * y a = ∑ i, c i * ρ (p i a)) :
    ∃ (f : I → A) (D : A) (N : ι → A) (z : ι → O), ¬ π ∣ ρ D ∧
      (∀ a, ∑ i, f i * p i a = s ^ n * N a) ∧ (∀ a, ρ D * β * y a = ρ (N a) + π * z a) := by
  classical
  choose f' D' hD' hfd using fun i => approx_aux s π hπ ρ hρs hdens (c i) (n + 1)
  set D₀ : A := ∏ i, D' i with hD₀
  set f'' : I → A := fun i => f' i * ∏ j ∈ Finset.univ.erase i, D' j with hf''
  have hD₀nd : ¬ π ∣ ρ D₀ := by
    rw [hD₀, map_prod, Prime.dvd_finsetProd_iff hπ]
    rintro ⟨i, -, hi⟩
    exact hD' i hi
  have hfd'' : ∀ i, π ^ (n + 1) ∣ ρ D₀ * c i - ρ (f'' i) := by
    intro i
    have h1 : ρ D₀ = ρ (D' i) * ρ (∏ j ∈ Finset.univ.erase i, D' j) := by
      rw [← map_mul, hD₀, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h2 : ρ D₀ * c i - ρ (f'' i)
        = ρ (∏ j ∈ Finset.univ.erase i, D' j) * (ρ (D' i) * c i - ρ (f' i)) := by
      rw [h1, hf'']
      simp only [map_mul]
      ring
    rw [h2]
    exact Dvd.dvd.mul_left (hfd i) _
  have hz : ∀ a, ∃ z : O, ρ D₀ * (β * π ^ n * y a)
      = ρ (∑ i, θ (f'' i) * p i a) + π ^ (n + 1) * z := by
    intro a
    have h : π ^ (n + 1) ∣ ρ D₀ * (β * π ^ n * y a) - ρ (∑ i, θ (f'' i) * p i a) := by
      have h3 : ρ D₀ * (β * π ^ n * y a) - ρ (∑ i, θ (f'' i) * p i a)
          = ∑ i, (ρ D₀ * c i - ρ (f'' i)) * ρ (p i a) := by
        rw [hy a, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hθρ]
        ring
      rw [h3]
      exact Finset.dvd_sum fun i _ => Dvd.dvd.mul_right (hfd'' i) _
    obtain ⟨z, hz⟩ := h
    exact ⟨z, by linear_combination hz⟩
  choose z hz using hz
  have hfix : ∀ a, θ (∑ i, θ (f'' i) * p i a) = ∑ i, θ (f'' i) * p i a := by
    intro a
    simp only [map_sum, map_mul, hθθ, hp]
  have hdv : ∀ a, π ^ n ∣ ρ (∑ i, θ (f'' i) * p i a) := by
    intro a
    exact ⟨ρ D₀ * β * y a - π * z a, by linear_combination -(hz a)⟩
  choose N hN using fun a => div_aux s hs π hπ ρ hρs θ hθs hdiv n _ (hfix a) (hdv a)
  refine ⟨fun i => θ (f'' i), θ D₀, N, z, by rwa [hθρ], hN, ?_⟩
  intro a
  rw [hθρ]
  have h := hz a
  rw [hN a, map_mul, map_pow, hρs] at h
  apply mul_left_cancel₀ (pow_ne_zero n hπ.ne_zero)
  linear_combination h

end QSums
