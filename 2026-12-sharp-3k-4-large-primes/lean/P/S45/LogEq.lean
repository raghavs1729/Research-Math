import P.S45.DualPotential
import P.S45.JointDecomp

/-!
# S45/LogEq — B4.4 (ii), (iii) (activelog.md l.10–26, 66–94)

* `log_second` — (ii) `M_i(v, g) = 0` for `g ∈ G`, from (i) and the submersion property of B4.6.
* `exists_eigenvector` — if `d_s ≠ 0`, some `z ∈ K_s`, `z ∉ H`, has `A_h z = ℓ_s(h) z` modulo `H`.
* `log_kernel` — (iii) `α_i(h) = ℓ_s(h)` for `h ∈ H`. With `σ = τ_z` on `K_s × K_s × D` and
  `c = n(h) − ℓ_s(h) n(x)`: `c × n(x) = 0` and `c × n(z) = 0` for the `z` above, while `n(x) × n(z) ≠ 0`.
* `logEquations_of` — the conclusion of `logEquations` from (i), `S ≠ 0`, `d_s ≠ 0`, `Submersive`.
-/

open Matrix Module CommutingOps

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)} {s : Fin ED.n}

theorem alpha_sum (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s) (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (i : Fin 3) (p : Idx m₁ m₂ m₃ → 𝕂) :
    ∑ a, alphaLog 𝕂 T AF.nv i a * p a = (logData hDx AF hS hlog).al i p := by
  rw [LogData.al, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [alphaLog, sum_filter_nv]
  show AF.nv i a / _ * p a = AF.nv i a * p a / _
  rw [div_mul_eq_mul_div]; rfl

/-- **B4.4 (ii)** -/
theorem log_second (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s) (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hsub : Submersive AF) (i : Fin 3) (v : Idx m₁ m₂ m₃ → 𝕂) (g : Idx m₁ m₂ m₃ → 𝕂)
    (hg : g ∈ Gsp ED Δ) :
    ∑ a, dDir Dx v (alphaLog 𝕂 T AF.nv i a) * g a +
      (∑ a, alphaLog 𝕂 T AF.nv i a * v a) * (∑ a, alphaLog 𝕂 T AF.nv i a * g a) = 0 := by
  classical
  let Q := logData hDx AF hS hlog
  have h0 : Q.nu i v (g - Q.al i g • Q.x) = 0 :=
    Q.of_fibre (indep_of hDx AF hS hlog hsub) g (fun i a => AF.const_nv g hg i a) i v
  rw [alpha_sum hDx AF hS hlog, alpha_sum hDx AF hS hlog]
  have hs := Q.s_ne' i
  have h1 : ∑ a, dDir Dx v (alphaLog 𝕂 T AF.nv i a) * g a =
      Q.nu i v g / Q.s i - (∑ a, Q.n i a * g a) * dv Dx v (Q.s i) / Q.s i ^ 2 := by
    rw [LogData.nu, Finset.sum_div, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : alphaLog 𝕂 T AF.nv i a = Q.n i a / Q.s i := by rw [alphaLog, sum_filter_nv]; rfl
    rw [h2]
    show dv Dx v (Q.n i a / Q.s i) * g a = _
    rw [LogData.dv_div v _ hs]; ring
  have h2 : ∑ a, Q.n i a * g a = Q.s i * Q.al i g := by rw [LogData.al, mul_div_cancel₀ _ hs]
  rw [Q.nu_sub, Q.nu_smul] at h0
  rw [h1, Q.dv_s, h2]
  change _ + Q.al i v * Q.al i g = 0
  have h3 : Q.nu i v g = Q.al i g * Q.nu i v Q.x := sub_eq_zero.1 h0
  rw [h3]
  field_simp
  ring

/-! ### Eigenvectors in `K_s` -/

/-- every `λ_s` with `d_s ≠ 0` is a joint weight, and `A_h` has an eigenvector in its joint space -/
theorem exists_eigenvector (hd : ED.d s ≠ 0) (h : Idx m₁ m₂ m₃ → 𝕂) (hh : h ∈ kerF 𝕂 T) :
    ∃ z ∈ jointSpace 𝕂 T (ED.lam s), z ∉ kerF 𝕂 T ∧
      T3 T 𝕂 h z = ED.lam s h • T3 T 𝕂 (xF 𝕂 T) z := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))
  have hT := T3_isAlt3 T 𝕂
  have hmax := T3_maximal T 𝕂
  have hA := op_commute hT hmax hC
  have hx0 : xF 𝕂 T ∈ LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) := by
    rw [LinearMap.mem_ker]; refine LinearMap.ext fun v => ?_; rw [hT.h12]; rfl
  obtain ⟨χ, heq⟩ := weight_of_factor hT hmax hC
    ((ED.lam s).domRestrict (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))) hx0 (ED.at_x s) (fun w hw => by
      rw [det_op ED hT hC]
      apply Finset.prod_eq_zero (Finset.mem_univ s)
      have hw' : ED.lam s w = 0 := hw
      rw [hw', zero_pow (by omega)])
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot χ.2
  -- a common eigenvector for `A_h` in the joint space
  let h' : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) := ⟨h, (mem_ker_T3 T 𝕂 h).2 hh⟩
  let M : End 𝕂 C := op hT hC h' - χ.1 h' • (1 : End 𝕂 C)
  have hM : ∀ w ∈ CommutingOps.jointSpace (op hT hC) χ.1,
      M w ∈ CommutingOps.jointSpace (op hT hC) χ.1 := fun w hw =>
    Submodule.sub_mem _ (mapsTo_jointSpace (op hT hC) hA χ.1 h' hw) (Submodule.smul_mem _ _ hw)
  have hMp : ∀ k, (M ^ k) u ∈ CommutingOps.jointSpace (op hT hC) χ.1 := fun k => by
    induction k with
    | zero => simpa using hu
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hM _ ih
  have hex : ∃ k, (M ^ k) u = 0 := ⟨_, pow_apply_jointSpace (op hT hC) hu h'⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hu0 ?_
    have := Nat.find_spec hex
    rw [h0] at this; simpa using this
  set w := (M ^ k) u
  have hw0 : w ≠ 0 := Nat.find_min hex (by omega)
  have hw1 : M w = 0 := by
    have := Nat.find_spec hex
    rwa [hk, pow_succ', mul_apply_eq_comp] at this
  refine ⟨w, joint_le ED hT hC χ.1 s heq w (hMp k), fun h0 => hw0 ?_, ?_⟩
  swap
  · have h1 : op hT hC h' w = χ.1 h' • w := by
      have : op hT hC h' w - χ.1 h' • w = 0 := hw1
      exact sub_eq_zero.1 this
    have h2 := op_spec' hT hmax hC h' w
    rw [h1, heq h', Submodule.coe_smul, map_smul] at h2
    exact h2.symm
  exact Subtype.ext ((Submodule.disjoint_def.1 hC.disjoint) _ ((mem_ker_T3 T 𝕂 _).2 h0) w.2)

/-! ### (iii) -/

/-- `n(z) = (n_i(z))_i` -/
def nvec (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) (z : Idx m₁ m₂ m₃ → 𝕂) : Fin 3 → 𝕂 := fun i =>
  ∑ v, nv i v * z v

theorem cross_comp (u w : Fin 3 → 𝕂) : (u ⨯₃ w) 0 = u 1 * w 2 - u 2 * w 1 ∧
    (u ⨯₃ w) 1 = u 2 * w 0 - u 0 * w 2 ∧ (u ⨯₃ w) 2 = u 0 * w 1 - u 1 * w 0 := ⟨rfl, rfl, rfl⟩

theorem simpleForm_eq (ρ : 𝕂) (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) (a b c : Idx m₁ m₂ m₃ → 𝕂) :
    simpleForm 𝕂 ρ nv a b c = ρ * ((nvec nv a ⨯₃ nvec nv b) ⬝ᵥ nvec nv c) := by
  have e0 : ∀ i, (of fun i j : Fin 3 => ∑ v, nv i v * ![a, b, c] j v) i 0 = nvec nv a i := fun _ => rfl
  have e1 : ∀ i, (of fun i j : Fin 3 => ∑ v, nv i v * ![a, b, c] j v) i 1 = nvec nv b i := fun _ => rfl
  have e2 : ∀ i, (of fun i j : Fin 3 => ∑ v, nv i v * ![a, b, c] j v) i 2 = nvec nv c i := fun _ => rfl
  rw [simpleForm, det_fin_three]
  simp only [e0, e1, e2, dotProduct, Fin.sum_univ_three]
  obtain ⟨x0, x1, x2⟩ := cross_comp (nvec nv a) (nvec nv b)
  rw [x0, x1, x2]
  ring

theorem nvec_sub (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) (z w : Idx m₁ m₂ m₃ → 𝕂) :
    nvec nv (z - w) = nvec nv z - nvec nv w := by
  funext i; simp [nvec, mul_sub, Finset.sum_sub_distrib]

theorem nvec_smul (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) (c : 𝕂) (z : Idx m₁ m₂ m₃ → 𝕂) :
    nvec nv (c • z) = c • nvec nv z := by
  funext i
  simp only [nvec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- a vector with zero cross product with two independent vectors is zero -/
theorem cross_zero {c a b : Fin 3 → 𝕂} (h1 : c ⨯₃ a = 0) (h2 : c ⨯₃ b = 0) (h3 : a ⨯₃ b ≠ 0) :
    c = 0 := by
  have e : ∀ i j, c i * (a ⨯₃ b) j = 0 := by
    have a0 : c 1 * a 2 - c 2 * a 1 = 0 := congrFun h1 0
    have a1 : c 2 * a 0 - c 0 * a 2 = 0 := congrFun h1 1
    have a2 : c 0 * a 1 - c 1 * a 0 = 0 := congrFun h1 2
    have b0 : c 1 * b 2 - c 2 * b 1 = 0 := congrFun h2 0
    have b1 : c 2 * b 0 - c 0 * b 2 = 0 := congrFun h2 1
    have b2 : c 0 * b 1 - c 1 * b 0 = 0 := congrFun h2 2
    obtain ⟨x0, x1, x2⟩ := cross_comp a b
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, x0, x1, x2]
    · linear_combination b 2 * a2 + b 1 * a1 + a 0 * b0
    · linear_combination -b 0 * a1 + a 0 * b1
    · linear_combination -b 0 * a2 + a 0 * b2
    · linear_combination -b 1 * a0 + a 1 * b0
    · linear_combination b 0 * a0 + b 2 * a2 + a 1 * b1
    · linear_combination -b 1 * a2 + a 1 * b2
    · linear_combination -b 2 * a0 + a 2 * b0
    · linear_combination -b 2 * a1 + a 2 * b1
    · linear_combination b 1 * a1 + b 0 * a0 + a 2 * b2
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h3
  funext i
  exact (mul_eq_zero.1 (e i j)).resolve_right hj

theorem nvec_single (AF : ActiveForm ED Δ Dx s) (j : Fin 3) :
    nvec AF.nv (Pi.single (AF.e j) 1) = Pi.single j 1 := by
  classical
  funext i
  rw [nvec, Finset.sum_eq_single (AF.e j) (fun b _ hb => by simp [hb]) (by simp)]
  by_cases hij : i = j
  · subst hij; simp [AF.normed]
  · rw [nv_off AF i _ (by rw [AF.e_list]; exact Ne.symm hij), Pi.single_eq_of_ne hij, zero_mul]

/-- **B4.4 (iii)** in terms of `n_i` -/
theorem nvec_kernel (AF : ActiveForm ED Δ Dx s) (hd : ED.d s ≠ 0) (h : Idx m₁ m₂ m₃ → 𝕂)
    (hh : h ∈ kerF 𝕂 T) : nvec AF.nv h = ED.lam s h • nvec AF.nv (xF 𝕂 T) := by
  classical
  have hT := T3_isAlt3 T 𝕂
  have hxk : xF 𝕂 T ∈ kerF 𝕂 T := (mem_ker_T3 T 𝕂 _).1 (by
    rw [LinearMap.mem_ker]; refine LinearMap.ext fun v => ?_; rw [hT.h12]; rfl)
  have hle := ker_le_joint ED s
  obtain ⟨z, hz, hz0, hze⟩ := exists_eigenvector hd h hh
  have hσ : ∀ a ∈ jointSpace 𝕂 T (ED.lam s), ∀ b ∈ jointSpace 𝕂 T (ED.lam s), ∀ p,
      AF.ρ * ((nvec AF.nv a ⨯₃ nvec AF.nv b) ⬝ᵥ nvec AF.nv p) = T3 T 𝕂 a b p := fun a ha b hb p => by
    rw [← simpleForm_eq, T3_eq_tauF]; exact AF.normalized a ha b hb p
  -- a vector orthogonal to all `n(p)` is zero
  have horth : ∀ w : Fin 3 → 𝕂, (∀ p, w ⬝ᵥ nvec AF.nv p = 0) → w = 0 := fun w hw => by
    funext j
    have := hw (Pi.single (AF.e j) 1)
    rw [nvec_single] at this
    simpa using this
  set c := nvec AF.nv h - ED.lam s h • nvec AF.nv (xF 𝕂 T)
  have h1 : c ⨯₃ nvec AF.nv z = 0 := horth _ fun p => by
    have e1 := hσ h (hle hh) z hz p
    have e2 := hσ _ (hle hxk) z hz p
    rw [hze, LinearMap.smul_apply, smul_eq_mul, ← e2] at e1
    apply (mul_eq_zero.1 (_ : AF.ρ * _ = 0)).resolve_left AF.ρ_ne
    simp only [c, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_dotProduct,
      smul_dotProduct, smul_eq_mul]
    linear_combination e1
  have h2 : c ⨯₃ nvec AF.nv (xF 𝕂 T) = 0 := horth _ fun p => by
    have e1 := hσ h (hle hh) _ (hle hxk) p
    have e2 : T3 T 𝕂 h (xF 𝕂 T) p = 0 := by
      rw [hT.swap12, LinearMap.mem_ker.1 ((mem_ker_T3 T 𝕂 h).2 hh)]; simp
    rw [e2] at e1
    simp only [c, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, cross_self, smul_zero,
      sub_zero]
    exact (mul_eq_zero.1 e1).resolve_left AF.ρ_ne
  have h3 : nvec AF.nv (xF 𝕂 T) ⨯₃ nvec AF.nv z ≠ 0 := fun h0 => hz0 ((mem_ker_T3 T 𝕂 z).1 (by
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun p => ?_
    rw [← hσ _ (hle hxk) z hz p, h0, zero_dotProduct, mul_zero]; rfl))
  exact sub_eq_zero.1 (cross_zero h2 h1 h3)

/-- **B4.4 (iii)** -/
theorem log_kernel (AF : ActiveForm ED Δ Dx s) (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0) (hd : ED.d s ≠ 0)
    (i : Fin 3) (h : Idx m₁ m₂ m₃ → 𝕂) (hh : h ∈ kerF 𝕂 T) :
    ∑ a, alphaLog 𝕂 T AF.nv i a * h a = ED.lam s h := by
  have h1 := congrFun (nvec_kernel AF hd h hh) i
  have hs : ∑ a, AF.nv i a * xBar a ≠ 0 := by
    rw [← sum_filter_nv]
    exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hS) i (Finset.mem_univ i)
  have h2 : ∑ a, AF.nv i a * h a = ED.lam s h * ∑ a, AF.nv i a * xBar a := h1
  have h3 : ∀ a, alphaLog 𝕂 T AF.nv i a * h a = AF.nv i a * h a / ∑ a, AF.nv i a * xBar a :=
    fun a => by rw [alphaLog, sum_filter_nv, div_mul_eq_mul_div]
  rw [Finset.sum_congr rfl fun a _ => h3 a, ← Finset.sum_div, h2, mul_div_cancel_right₀ _ hs]

/-- **B4.4**: the conclusion of `logEquations` from `S ≠ 0`, (i) and `Submersive` -/
theorem logEquations_of (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s) (hd : ED.d s ≠ 0)
    (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hsub : Submersive AF) :
    let S := Sval 𝕂 T AF.ρ AF.nv
    let α := alphaLog 𝕂 T AF.nv
    S ≠ 0 ∧ (∀ i a, listOf a = i → α i a * S = Dx a S) ∧
    (∀ i v, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx v (α i a) * g a + (∑ a, α i a * v a) * (∑ a, α i a * g a) = 0) ∧
    (∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, α i a * g a = ED.lam s g) :=
  ⟨hS, hlog, fun i v g hg => log_second hDx AF hS hlog hsub i v g hg,
    fun i g hg => log_kernel AF hS hd i g hg⟩

end S45

end Circle
