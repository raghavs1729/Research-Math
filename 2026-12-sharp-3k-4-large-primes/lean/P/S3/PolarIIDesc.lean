import P.S3.OrbitDescent

/-!
# S3/PolarIIDesc — every vector of a `σ`-stable twisted span is a `ℂ(T)`-combination of positive-plane vectors

Source: w2-a6.tex, Proposition `lem:w2-posfields`, "Descent" (the generic fibre of `𝓕` is `P(z) ⊗ ℂ(T)`).
For `w` in a `σ`-stable `K_T`-subspace `W` (`σ : T ↦ ζT`), the averages `f_i = Σ_{j<Q} σ^j(T^i w)` are `σ`-fixed,
lie in `W`, and `w = Q⁻¹ Σ_{i<Q} T^{-i} f_i` (`Σ_{i<Q} ζ^{ij} = Q [j = 0]`). Each `f_i` descends to `ℂ(z,x)`
(`fixed_mem_range`, OrbitDescent.lean); for `W = GammaSpan k` the descended vectors lie in `posPlane k`.
-/

open MvPolynomial Circle Finset
open Circle.Trio (KT varT varX)

noncomputable section

namespace S3.Orb

variable {m₁ m₂ m₃ : ℕ} (Q : ℕ) [NeZero Q]

local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

theorem geom_zeta (j : ℕ) (hj : j ∈ range Q) :
    ∑ i ∈ range Q, (zeta Q ^ j) ^ i = if j = 0 then (Q : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · have hj' : j < Q := mem_range.1 hj
    have hne : zeta Q ^ j ≠ 1 :=
      zeta_isPrimitiveRoot.pow_ne_one_of_pos_of_lt h hj'
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow, sub_self, zero_div]

/-- **the averaging identity** `w = Q⁻¹ Σ_i T^{-i} Σ_j σ^j (T^i w)` -/
theorem avg_expand (w : KT m₁ m₂ m₃) :
    w = ∑ i ∈ range Q, (Q : KT m₁ m₂ m₃)⁻¹ * varT ^ (-(i : ℤ)) *
      ∑ j ∈ range Q, σn Q j (varT ^ i * w) := by
  have hT := IK.varT_ne_zero (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  have hQ : (Q : KT m₁ m₂ m₃) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Q)
  have e1 : ∀ i j : ℕ, varT ^ (-(i : ℤ)) * σn Q j (varT ^ i * w) =
      algebraMap ℂ (KT m₁ m₂ m₃) ((zeta Q ^ j) ^ i) * σn Q j w := by
    intro i j
    rw [map_mul, map_pow, σn_varT, mul_pow, zpow_neg, zpow_natCast, map_pow, map_pow]
    field_simp
    rw [map_pow]; ring
  have key : ∑ i ∈ range Q, varT ^ (-(i : ℤ)) * ∑ j ∈ range Q, σn Q j (varT ^ i * w) = (Q : KT m₁ m₂ m₃) * w := by
    simp only [mul_sum, e1]
    rw [sum_comm]
    simp only [← sum_mul, ← map_sum]
    rw [sum_congr rfl fun j hj => by rw [geom_zeta Q j hj]]
    rw [sum_eq_single 0]
    · rw [if_pos rfl, σn_zero, map_natCast]
    · intro j _ hj; rw [if_neg hj, map_zero, zero_mul]
    · intro h; exact absurd (mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne Q))) h
  simp only [mul_assoc, ← mul_sum, key]
  field_simp

theorem avg_fixed (w : KT m₁ m₂ m₃) :
    σn Q 1 (∑ j ∈ range Q, σn Q j w) = ∑ j ∈ range Q, σn Q j w := by
  simp only [map_sum, σn_comp]
  rw [← sum_shift Q (fun j => σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j w) (by simp only [σn_Q, σn_zero])]
  exact sum_congr rfl fun j _ => by rw [add_comm]

/-- a `σ`-fixed vector of `W = GammaSpan k` is `psiQ` of a vector of `posPlane k` -/
theorem fixed_vec_posPlane (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (closed : Fin 3 → Bool)
    (L dF k : ℕ) {v : Idx m₁ m₂ m₃ → KT m₁ m₂ m₃} (hv : v ∈ T.GammaSpan Rsp Q closed L dF k)
    (hfix : ∀ a, σn Q 1 (v a) = v a) :
    ∃ F : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃, F ∈ T.posPlane Rsp Q closed L dF k ∧ ∀ a, IK.psiQ Q (F a) = v a := by
  classical
  choose ψ hψ using fun a => fixed_mem_range Q (hfix a)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors Rx) ψ
  choose Y hY using hb
  have hb0 : (b : Rx) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hbK : algebraMap Rx (Kzx m₁ m₂ m₃) (b : Rx) ≠ 0 := fun h =>
    hb0 ((IsFractionRing.injective Rx (Kzx m₁ m₂ m₃)) (h.trans (map_zero _).symm))
  have hpb : IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) (b : Rx)) ≠ 0 := (map_ne_zero _).2 hbK
  have hYv : ∀ a, algebraMap Rx (KT m₁ m₂ m₃) (substTQ Q (Y a)) =
      IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) (b : Rx)) * v a := by
    intro a
    rw [← IK.psiQ_algebraMap, hY a, Algebra.smul_def, map_mul, hψ]
  have hgen : (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) ∈ T.posPlane Rsp Q closed L dF k := by
    refine Submodule.subset_span ⟨Y, rfl, ?_⟩
    have : (fun a => algebraMap Rx (KT m₁ m₂ m₃) (substTQ Q (Y a))) =
        IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) (b : Rx)) • v := by
      funext a; rw [hYv a]; rfl
    rw [this]; exact Submodule.smul_mem _ _ hv
  refine ⟨ψ, ?_, hψ⟩
  have : ψ = (algebraMap Rx (Kzx m₁ m₂ m₃) (b : Rx))⁻¹ • (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) := by
    funext a
    rw [Pi.smul_apply, smul_eq_mul, hY a, Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ hbK, one_mul]
  rw [this]; exact Submodule.smul_mem _ _ hgen

/-- **descent expansion**: in a `σ`-stable `GammaSpan k`, every vector is `Q⁻¹ Σ_i T^{-i} psiQ(F_i)` with
`F_i ∈ posPlane k` -/
theorem descent_expand (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (closed : Fin 3 → Bool)
    (L dF k : ℕ)
    (hW : ∀ w ∈ T.GammaSpan Rsp Q closed L dF k, (fun a => σn Q 1 (w a)) ∈ T.GammaSpan Rsp Q closed L dF k)
    {w : Idx m₁ m₂ m₃ → KT m₁ m₂ m₃} (hw : w ∈ T.GammaSpan Rsp Q closed L dF k) :
    ∃ F : ℕ → Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃, (∀ i, F i ∈ T.posPlane Rsp Q closed L dF k) ∧
      ∀ a, w a = ∑ i ∈ range Q, (Q : KT m₁ m₂ m₃)⁻¹ * varT ^ (-(i : ℤ)) * IK.psiQ Q (F i a) := by
  classical
  set W := T.GammaSpan Rsp Q closed L dF k
  have hpow : ∀ j, ∀ w ∈ W, (fun a => σn Q j (w a)) ∈ W := by
    intro j
    induction j with
    | zero => intro w hw; simpa only [σn_zero] using hw
    | succ j ih =>
      intro w hw
      have := hW _ (ih w hw)
      simpa only [σn_comp, add_comm 1 j] using this
  set f : ℕ → Idx m₁ m₂ m₃ → KT m₁ m₂ m₃ := fun i a => ∑ j ∈ range Q, σn Q j (varT ^ i * w a)
  have hfW : ∀ i, f i ∈ W := by
    intro i
    have : f i = ∑ j ∈ range Q, (fun a => σn Q j (((varT : KT m₁ m₂ m₃) ^ i • w) a)) := by
      funext a; simp [f, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => hpow j _ (W.smul_mem _ hw)
  have hffix : ∀ i a, σn Q 1 (f i a) = f i a := fun i a => avg_fixed Q _
  choose F hF hFv using fun i => fixed_vec_posPlane Q T Rsp closed L dF k (hfW i) (hffix i)
  refine ⟨F, hF, fun a => ?_⟩
  simp only [hFv]
  exact avg_expand Q (w a)

end S3.Orb
