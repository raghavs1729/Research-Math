import P.S5.PsiNonzero
import P.Pfaffian.Orders

/-!
# S5/PsiWinA — the polynomial form of `ω` and the weights of its Pfaffians

graphroots.md l.29–43. Clearing denominators: `z^{Kmax} τ_z` has entries `± z^{Kmax − K_{ijk}}` with
`Kmax ≥ every K`, so `z^{Kmax} ω = ω̃` with `ω̃` a matrix of polynomials in `(z, x)`. Every term
`x_u z^{Kmax − K_{uvw}}` of `ω̃_{vw}` has weight `Kmax − K + b_u ≥ Kmax − b_v − b_w` (`K ≤ Σ b`) and
`Kmax − K + e_u ≤ Kmax + 1 − e_v − e_w` (`Σ e ≤ K + 1`, avoidance), so by `pf_weight` every term of a
principal Pfaffian of `ω̃` on `J` (`|J| = 2r`) has `r·Kmax − Σ_J b ≤ j + β·b` and
`j + β·e ≤ r·Kmax + r − Σ_J e`.
-/

open Matrix Finset

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- `altExtend` over any commutative ring -/
def altExtendR {R : Type*} [CommRing R] (g : Fin m₁ → Fin m₂ → Fin m₃ → R) :
    Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R
  | Sum.inl i, Sum.inr (Sum.inl j), Sum.inr (Sum.inr k) => g i j k
  | Sum.inl i, Sum.inr (Sum.inr k), Sum.inr (Sum.inl j) => -g i j k
  | Sum.inr (Sum.inl j), Sum.inl i, Sum.inr (Sum.inr k) => -g i j k
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inr k), Sum.inl i => g i j k
  | Sum.inr (Sum.inr k), Sum.inl i, Sum.inr (Sum.inl j) => g i j k
  | Sum.inr (Sum.inr k), Sum.inr (Sum.inl j), Sum.inl i => -g i j k
  | _, _, _ => 0

theorem map_altExtendR {R F : Type*} [CommRing R] [Field F] (φ : R →+* F)
    (g : Fin m₁ → Fin m₂ → Fin m₃ → R) (u v w : Idx m₁ m₂ m₃) :
    φ (altExtendR g u v w) = altExtend (fun i j k => φ (g i j k)) u v w := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [altExtendR, altExtend]

theorem mul_altExtend {F : Type*} [Field F] (c : F) (g : Fin m₁ → Fin m₂ → Fin m₃ → F)
    (u v w : Idx m₁ m₂ m₃) :
    c * altExtend g u v w = altExtend (fun i j k => c * g i j k) u v w := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [altExtend]

/-- every entry of `altExtendR g` is `0` or `± g i j k` for a triple with the same endpoint sums -/
theorem altExtendR_cases {R : Type*} [CommRing R] (T : Trio m₁ m₂ m₃)
    (g : Fin m₁ → Fin m₂ → Fin m₃ → R) (u v w : Idx m₁ m₂ m₃) :
    altExtendR g u v w = 0 ∨ ∃ i j k, (altExtendR g u v w = g i j k ∨ altExtendR g u v w = -g i j k) ∧
      T.startOf u + T.startOf v + T.startOf w = T.A.b i + T.B.b j + T.C.b k ∧
      T.endOf u + T.endOf v + T.endOf w = T.A.e i + T.B.e j + T.C.e k := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    first
    | exact Or.inl rfl
    | exact Or.inr ⟨_, _, _, Or.inl rfl, by simp only [Trio.startOf] <;> ring,
        by simp only [Trio.endOf] <;> ring⟩
    | exact Or.inr ⟨_, _, _, Or.inr rfl, by simp only [Trio.startOf] <;> ring,
        by simp only [Trio.endOf] <;> ring⟩

/-! ### the polynomial `ω̃` -/

/-- a common bound for the carries -/
def kMax (T : Trio m₁ m₂ m₃) : ℤ := ∑ i, ∑ j, ∑ k, |T.K i j k|

theorem K_le_kMax (T : Trio m₁ m₂ m₃) (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : T.K i j k ≤ kMax T := by
  have h1 : |T.K i j k| ≤ ∑ k', |T.K i j k'| :=
    Finset.single_le_sum (f := fun k' => |T.K i j k'|) (fun _ _ => abs_nonneg _) (mem_univ k)
  have h2 : ∑ k', |T.K i j k'| ≤ ∑ j', ∑ k', |T.K i j' k'| :=
    Finset.single_le_sum (f := fun j' => ∑ k', |T.K i j' k'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j)
  have h3 : ∑ j', ∑ k', |T.K i j' k'| ≤ kMax T :=
    Finset.single_le_sum (f := fun i' => ∑ j', ∑ k', |T.K i' j' k'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
  exact (le_abs_self _).trans (h1.trans (h2.trans h3))

theorem kMax_nonneg (T : Trio m₁ m₂ m₃) : 0 ≤ kMax T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `S = ℂ[z, x]` -/
abbrev SZ (m₁ m₂ m₃ : ℕ) := MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- `z^{Kmax} τ_z` -/
def tauPoly (T : Trio m₁ m₂ m₃) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → SZ m₁ m₂ m₃ :=
  altExtendR fun i j k => MvPolynomial.X none ^ (kMax T - T.K i j k).toNat

/-- `ω̃ = z^{Kmax} ω` -/
def omegaPoly (T : Trio m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (SZ m₁ m₂ m₃) :=
  fun v w => ∑ u, MvPolynomial.X (some u) * tauPoly T u v w

theorem genPt_none_ne_zero : (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ≠ 0 := by
  intro h
  simp only [genPt] at h
  exact MvPolynomial.X_ne_zero _ ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h)

theorem omegaPoly_map (T : Trio m₁ m₂ m₃) :
    (omegaPoly T).map (algebraMap (SZ m₁ m₂ m₃) (Kzx m₁ m₂ m₃)) =
      ((genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ (kMax T).toNat) • omegaGen T := by
  ext v w
  rw [map_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [omegaPoly, omegaGen, contract, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hτ : algebraMap (SZ m₁ m₂ m₃) (Kzx m₁ m₂ m₃) (tauPoly T u v w) =
      (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ (kMax T).toNat * T.tauZ (genPt none) u v w := by
    rw [tauPoly, map_altExtendR, Trio.tauZ, mul_altExtend]
    congr 1
    funext i j k
    rw [map_pow]
    have hz := genPt_none_ne_zero (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
    have h0 : 0 ≤ kMax T - T.K i j k := sub_nonneg.mpr (K_le_kMax T i j k)
    change (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ (kMax T - T.K i j k).toNat =
      (genPt none : Kzx m₁ m₂ m₃) ^ (kMax T).toNat * (genPt none) ^ (-(T.K i j k))
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hz, Int.toNat_of_nonneg h0,
      Int.toNat_of_nonneg (kMax_nonneg T)]
    ring_nf
  rw [hτ]
  simp only [genPt]
  ring

/-! ### weights -/

/-- the filtration "every term has `ν ≥ a`" for an additive weight `ν` -/
def lowF (ν : (ZX m₁ m₂ m₃ →₀ ℕ) → ℝ) (h0 : ν 0 = 0) (hadd : ∀ c c', ν (c + c') = ν c + ν c') :
    WeightFilt (SZ m₁ m₂ m₃) where
  mem a p := ∀ c ∈ p.support, a ≤ ν c
  zero_mem _ c hc := by simp at hc
  one_mem c hc := by
    rw [MvPolynomial.support_one, Finset.mem_singleton] at hc
    rw [hc, h0]
  neg_mem h c hc := h c (by rwa [MvPolynomial.support_neg] at hc)
  add_mem h1 h2 c hc := by
    classical
    rcases Finset.mem_union.mp (MvPolynomial.support_add hc) with h | h
    · exact h1 c h
    · exact h2 c h
  mul_mem {a b x y} h1 h2 c hc := by
    classical
    obtain ⟨c1, hc1, c2, hc2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul x y hc)
    rw [hadd]
    exact add_le_add (h1 c1 hc1) (h2 c2 hc2)

/-- `ν_p(z^j x^β) = j + β·p` -/
def nuW (p : Idx m₁ m₂ m₃ → ℝ) (c : ZX m₁ m₂ m₃ →₀ ℕ) : ℝ := (c none : ℝ) + ∑ a, (c (some a) : ℝ) * p a

theorem nuW_zero (p : Idx m₁ m₂ m₃ → ℝ) : nuW p 0 = 0 := by simp [nuW]

theorem nuW_add (p : Idx m₁ m₂ m₃ → ℝ) (c c' : ZX m₁ m₂ m₃ →₀ ℕ) :
    nuW p (c + c') = nuW p c + nuW p c' := by
  simp only [nuW, Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]; ring

theorem negNuW_add (p : Idx m₁ m₂ m₃ → ℝ) (c c' : ZX m₁ m₂ m₃ →₀ ℕ) :
    -nuW p (c + c') = -nuW p c + -nuW p c' := by rw [nuW_add]; ring

end Circle.S5
