import P.QD.QD3Q29

/-!
# QD/QD3Transl — `QuarterTranslates` from its Galois half and its grid half

The translates step of `lem:w3-section` (c) (`w3-norm.tex` l.101–107) has two independent parts:

* **`QuarterTranslatesGalois`** (l.101–106): for a lift `ι` and `v ∈ 𝒰_T` with some member of `Δ` nonzero on `v`, every
  member is nonzero on some translate `σ^j v`, `j < |Δ|`, where `σ = σ_{ζ}` is `T ↦ ζT`, `x ↦ x` on `ℂ(T,x)`
  (componentwise). Source: `𝔑 = Gal(K̄/ℂ(T,x))` is normal in `Gal(K̄/ℂ(z,x))`, which is transitive on `Δ`; the
  `𝔑`-orbits on `Δ` are permuted transitively by a lift of `σ`; at most `|Δ|` of them.
* **`QuarterTranslatesForm`** (l.106–107, with `lem:w2-inputs` (c), `w2-a6.tex` l.700–703): for a section `Y₀` of the
  form and `j` below a fixed bound, `π_j(T) σ^j Y₀` is of form for some `π_j ≠ 0`, with constants
  depending on the bound, `ε`, `C` and the model (`σ(p) = M(T)^{-t}p`, `M` the companion matrix of `lem:w2-inputs` (c);
  checked numerically in the tree's convention).

Proved: `rotA`, `sigmaK` (`T ↦ ζT` on `ℂ[T,x]`, `ℂ(T,x)`), **`sigma_mem_quarterUQ`** (`𝒰_T` is stable under `σ`: its
generators `Y(T^Q, x)` are fixed as `ζ^Q = 1`), **`quarterTranslates_of`**.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD3

open QC QD QD2

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kf" => Kzx m₁ m₂ m₃

/-- `T ↦ ζT`, `x ↦ x` on `ℂ[T, x]` -/
def rotA (ζ : ℂ) : 𝒜 →ₐ[ℂ] 𝒜 :=
  aeval fun o => Option.elim o (MvPolynomial.C ζ * X none) (fun a => X (some a))

theorem rotA_rotA (ζ ξ : ℂ) (f : 𝒜) : rotA ζ (rotA ξ f) = rotA (ξ * ζ) f := by
  have : (rotA (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) ζ).comp (rotA ξ) = rotA (ξ * ζ) := by
    apply MvPolynomial.algHom_ext
    rintro (_ | a)
    · simp [rotA, map_mul, mul_assoc]
    · simp [rotA]
  exact congrArg (fun φ => φ f) this

theorem rotA_one (f : 𝒜) : rotA 1 f = f := by
  have : (rotA (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 1) = AlgHom.id ℂ 𝒜 := by
    apply MvPolynomial.algHom_ext
    rintro (_ | a) <;> simp [rotA]
  exact congrArg (fun φ => φ f) this

theorem rotA_injective {ζ : ℂ} (hζ : ζ ≠ 0) : Function.Injective (rotA (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) ζ) := by
  intro f g h
  have := congrArg (rotA ζ⁻¹) h
  rwa [rotA_rotA, rotA_rotA, mul_inv_cancel₀ hζ, rotA_one, rotA_one] at this

/-- `T ↦ ζT` on `ℂ(T, x)` -/
def sigmaK (ζ : ℂ) (hζ : ζ ≠ 0) : Kf →+* Kf :=
  IsFractionRing.lift (A := 𝒜) (g := (algebraMap 𝒜 Kf).comp (rotA ζ).toRingHom)
    ((IsFractionRing.injective 𝒜 Kf).comp (rotA_injective hζ))

theorem sigmaK_algebraMap {ζ : ℂ} (hζ : ζ ≠ 0) (f : 𝒜) :
    sigmaK ζ hζ (algebraMap 𝒜 Kf f) = algebraMap 𝒜 Kf (rotA ζ f) := by
  rw [sigmaK, IsFractionRing.lift_algebraMap]
  rfl

/-- substituted polynomials are fixed by `T ↦ ζT` when `ζ^Q = 1` -/
theorem rotA_substTQ {ζ : ℂ} {Q : ℕ} (hζ : ζ ^ Q = 1) (f : 𝒜) : rotA ζ (substTQ Q f) = substTQ Q f := by
  have : (rotA (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) ζ).comp (aeval fun o =>
      Option.elim o (MvPolynomial.X none ^ Q) (fun a => MvPolynomial.X (some a))) =
      aeval fun o => Option.elim o (MvPolynomial.X none ^ Q) (fun a => MvPolynomial.X (some a)) := by
    apply MvPolynomial.algHom_ext
    rintro (_ | a)
    · rw [AlgHom.comp_apply, aeval_X]
      simp only [Option.elim]
      rw [map_pow, rotA, aeval_X]
      simp only [Option.elim]
      rw [mul_pow, ← map_pow, hζ, map_one, one_mul]
    · simp [rotA]
  exact congrArg (fun φ => φ f) this

/-- **`𝒰_T` is stable under `T ↦ ζT`** for `ζ^Q = 1` -/
theorem sigma_mem_quarterUQ {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) {Q : ℕ} {ζ : ℂ}
    (hζ0 : ζ ≠ 0) (hζ : ζ ^ Q = 1) {v : Idx m₁ m₂ m₃ → Kf} (hv : v ∈ quarterUQ ED Δ Q) :
    (fun a => sigmaK ζ hζ0 (v a)) ∈ quarterUQ ED Δ Q := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨Y, hY, funext fun a => ?_⟩
    show sigmaK ζ hζ0 (algebraMap 𝒜 Kf (substTQ Q (Y a))) = _
    rw [sigmaK_algebraMap, rotA_substTQ hζ]
  | zero =>
    have : (fun a => sigmaK ζ hζ0 ((0 : Idx m₁ m₂ m₃ → Kf) a)) = 0 := by funext a; simp
    rw [this]; exact (quarterUQ ED Δ Q).zero_mem
  | add x y _ _ hx hy =>
    have : (fun a => sigmaK ζ hζ0 ((x + y) a)) = (fun a => sigmaK ζ hζ0 (x a)) + fun a => sigmaK ζ hζ0 (y a) := by
      funext a; simp
    rw [this]; exact add_mem hx hy
  | smul k x _ hx =>
    have : (fun a => sigmaK ζ hζ0 ((k • x) a)) = sigmaK ζ hζ0 k • fun a => sigmaK ζ hζ0 (x a) := by
      funext a; simp
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem zeta_pow_pow_Q (Q j : ℕ) [NeZero Q] : (zeta Q ^ j) ^ Q = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_zeta Q).pow_eq_one, one_pow]

/-- **named input: the Galois half of the translates** (`w3-norm.tex` l.101–106) -/
def QuarterTranslatesGalois : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∀ Q : ℕ, ∀ [NeZero Q], ∀ v : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃, v ∈ quarterUQ ED Δ Q →
      ∀ ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsSubstLift Q ι →
        (∃ s ∈ Δ, lamT ED ι s (toBar v) ≠ 0) →
        ∀ s ∈ Δ, ∃ j < Δ.card,
          lamT ED ι s (toBar fun a => sigmaK (zeta Q ^ j) (zeta_pow_ne_zero Q j) (v a)) ≠ 0

/-- **named input: the grid half of the translates** (`w3-norm.tex` l.106–107, `lem:w2-inputs` (c)) -/
def QuarterTranslatesForm : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (n₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∀ C : ℕ, ∃ C' : ℕ,
    ∀ Q : ℕ, ∀ [NeZero Q], (∀ l, ListGrid QM Q l) →
      let lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉
      let hi : ℕ → Idx m₁ m₂ m₃ → ℤ := fun C a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C
      ∀ c₀ : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ, (∀ a u, (c₀ a u).totalDegree ≤ C) →
        ∀ j < n₀, ∃ (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (π : Polynomial ℂ), π ≠ 0 ∧
          (∀ a u, (c a u).totalDegree ≤ C') ∧
          fieldXRange QM.T Q lo (hi C') c = Polynomial.aeval (Trio.varT : Kzx m₁ m₂ m₃) π •
            fun a => sigmaK (zeta Q ^ j) (zeta_pow_ne_zero Q j) (fieldXRange QM.T Q lo (hi C) c₀ a)

theorem aeval_varT_ne_zero {π : Polynomial ℂ} (hπ : π ≠ 0) : Polynomial.aeval (Trio.varT : Kf) π ≠ 0 := by
  rw [← algebraMap_aeval_X_none]
  exact (map_ne_zero_iff _ (IsFractionRing.injective 𝒜 Kf)).2 (aeval_X_none_ne_zero hπ)

/-- **`QuarterTranslates` from its two halves** -/
theorem quarterTranslates_of (hG : QuarterTranslatesGalois) (hF : QuarterTranslatesForm) : QuarterTranslates := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ ε hε C
  obtain ⟨C', HF⟩ := hF QM Δ.card ε hε C
  refine ⟨C', fun Q _ hgrid c₀ hc₀ hU hdet => ?_⟩
  have H := fun j : Fin Δ.card => HF Q hgrid c₀ hc₀ j j.2
  choose c π hπ hdeg heq using H
  refine ⟨Δ.card, c, fun j a u => hdeg j a u, fun j => ?_, fun ι hι s hs => ?_⟩
  · rw [heq j]
    exact Submodule.smul_mem _ _ (sigma_mem_quarterUQ ED Δ _ (zeta_pow_pow_Q Q j) hU)
  · obtain ⟨j, hj, hne⟩ := hG QM S3 ED Δ hΔ Q _ hU ι hι (hdet ι hι) s hs
    refine ⟨⟨j, hj⟩, ?_⟩
    rw [heq ⟨j, hj⟩]
    have : toBar (Polynomial.aeval (Trio.varT : Kzx m₁ m₂ m₃) (π ⟨j, hj⟩) •
        fun a => sigmaK (zeta Q ^ j) (zeta_pow_ne_zero Q j)
          (fieldXRange QM.T Q (fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉)
            (fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C) c₀ a)) =
        algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (Polynomial.aeval (Trio.varT : Kzx m₁ m₂ m₃) (π ⟨j, hj⟩)) •
          toBar fun a => sigmaK (zeta Q ^ j) (zeta_pow_ne_zero Q j)
            (fieldXRange QM.T Q (fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉)
              (fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C) c₀ a) := by
      funext a; simp [toBar]
    rw [this, lamT_smul]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).injective).2
      (aeval_varT_ne_zero (hπ ⟨j, hj⟩))) hne

end Circle.QD3
