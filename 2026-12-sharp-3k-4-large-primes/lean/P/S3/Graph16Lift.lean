import P.S3.Graph16Sec
import P.S3.Graph16Main

/-!
# S3/Graph16Lift — integral elements of `ℂ(s,v,t)` are regular; the kernel of `ι ω` lies in `Wsp`

* `s_dvd_iff`: `s ∣ P ↔ red0 P = 0` in `ℂ[s,v,t]`; `s_factor`: `P = s^a P'` with `red0 P' ≠ 0`;
* `regRed_of_val`: `val (φ f) ≤ 1 → ∃ g, RegRed f g` (the valuation ring `V` meets `ℂ(s,v,t)` in the local ring
  at `s = 0`);
* `ker_sub_Wsp`: a vector of `ℂ(s,v,t)^D` killed by `ι ω` lies, through `φ`, in the `Ω`-span of `H`.
-/

open Matrix MvPolynomial Circle

noncomputable section

namespace S3.G16

open PV PI

variable {m₁ m₂ m₃ : ℕ}

theorem red0_eq_eval (P : Rst m₁ m₂ m₃) :
    red0 P = Polynomial.eval 0 (optionEquivLeft ℂ (Idx m₁ m₂ m₃ ⊕ Fin 3) P) := by
  have : (red0 : Rst m₁ m₂ m₃ →ₐ[ℂ] Rvt m₁ m₂ m₃) =
      ((Polynomial.aeval (0 : Rvt m₁ m₂ m₃)).restrictScalars ℂ).comp
        (optionEquivLeft ℂ (Idx m₁ m₂ m₃ ⊕ Fin 3)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro o; rcases o with _ | a
    · simp [red0, optionEquivLeft_X_none]
    · simp [red0, optionEquivLeft_X_some]
  rw [this]
  simp [Polynomial.coe_aeval_eq_eval]

theorem s_factor {P : Rst m₁ m₂ m₃} (hP : P ≠ 0) :
    ∃ (a : ℕ) (P' : Rst m₁ m₂ m₃), P = X none ^ a * P' ∧ red0 P' ≠ 0 := by
  set e := optionEquivLeft ℂ (Idx m₁ m₂ m₃ ⊕ Fin 3)
  have hp : e P ≠ 0 := by rw [Ne, AddEquivClass.map_eq_zero_iff]; exact hP
  obtain ⟨q, hq, hnd⟩ := (e P).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  generalize (e P).rootMultiplicity 0 = n at hq
  refine ⟨n, e.symm q, ?_, ?_⟩
  · apply e.injective
    rw [map_mul, map_pow, AlgEquiv.apply_symm_apply, optionEquivLeft_X_none]
    rw [hq]; simp
  · rw [red0_eq_eval, AlgEquiv.apply_symm_apply]
    intro h0
    apply hnd
    rw [map_zero, sub_zero, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    exact h0

/-- **integral elements of `ℂ(s,v,t)` are regular at `s = 0`** -/
theorem regRed_of_val {f : Kst m₁ m₂ m₃} (hf : val (φ f) ≤ 1) : ∃ g, RegRed f g := by
  classical
  obtain ⟨N, D, hD, rfl⟩ := IsFractionRing.div_surjective (A := Rst m₁ m₂ m₃) f
  have hD0 : D ≠ 0 := nonZeroDivisors.ne_zero hD
  by_cases hN : N = 0
  · rw [hN, map_zero, zero_div]; exact ⟨0, regRed_zero⟩
  obtain ⟨a, N', hN', hN'0⟩ := s_factor hN
  obtain ⟨b, D', hD', hD'0⟩ := s_factor hD0
  set A := algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃)
  have hAs : A (X none) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact X_ne_zero _
  have hAD' : A D' ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; rintro rfl; exact hD'0 (map_zero _)
  have hfe : A N / A D * A D' * A (X none) ^ b = A N' * A (X none) ^ a := by
    rw [hN', hD', map_mul, map_mul, map_pow, map_pow]
    field_simp
  have hba : b ≤ a := by
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc⟩ : ∃ c, b = a + (c + 1) := ⟨b - a - 1, by omega⟩
    have h1 : A N / A D * A D' * A (X none) ^ (c + 1) = A N' := by
      have hsa : A (X none) ^ a ≠ 0 := pow_ne_zero _ hAs
      apply mul_right_cancel₀ hsa
      rw [hc] at hfe
      linear_combination hfe
    have h2 := congrArg (fun y => val (φ y)) h1
    simp only [map_mul, map_pow] at h2
    rw [val_poly_unit hN'0, val_poly_unit hD'0, mul_one] at h2
    have h3 : val (φ (A (X none))) ^ (c + 1) < 1 := pow_lt_one₀ zero_le val_s_lt (by omega)
    have h4 : val (φ (A N / A D)) * val (φ (A (X none))) ^ (c + 1) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left zero_le hf) h3
    rw [h2] at h4
    exact lt_irrefl _ h4
  obtain ⟨c, hc⟩ : ∃ c, a = b + c := ⟨a - b, by omega⟩
  have hrD : algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃) (red0 D') ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hD'0
  refine ⟨algebraMap _ _ (red0 (X none ^ c * N')) / algebraMap _ _ (red0 D'), X none ^ c * N', D', hD'0,
    ?_, div_mul_cancel₀ _ hrD⟩
  have hsb : A (X none) ^ b ≠ 0 := pow_ne_zero _ hAs
  apply mul_right_cancel₀ hsb
  rw [hfe, hc, map_mul, map_pow, pow_add]; ring

/-- **kernels after a field extension**: the kernel of `A.map f` is spanned by `f`-images of the kernel of `A` -/
theorem ker_map_span {K L : Type*} [Field K] [Field L] (f : K →+* L) {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (y : n → L) (hy : A.map f *ᵥ y = 0) :
    y ∈ Submodule.span L ((fun u : n → K => fun i => f (u i)) '' (LinearMap.ker A.mulVecLin : Set (n → K))) := by
  classical
  set W := LinearMap.ker A.mulVecLin
  set b := Module.finBasis K W
  set k := Module.finrank K W
  set S := Submodule.span L (Set.range fun j : Fin k => fun i => f ((b j : n → K) i))
  have hSle : S ≤ Submodule.span L ((fun u : n → K => fun i => f (u i)) '' (W : Set (n → K))) :=
    Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, (b j).2, rfl⟩)
  apply hSle
  have hmap : ∀ v : n → K, A.map f *ᵥ (fun i => f (v i)) = fun i => f ((A *ᵥ v) i) := fun v => by
    funext i; simp [Matrix.mulVec, dotProduct, map_sum]
  have hSker : S ≤ LinearMap.ker (A.map f).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h0 : A *ᵥ (b j : n → K) = 0 := (b j).2
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, hmap, h0, Pi.zero_apply, map_zero]
    rfl
  set B : Matrix n (Fin k) K := fun i j => (b j : n → K) i
  have hSrank : Module.finrank L S = k := by
    have h1 : (B.map f).rank = Module.finrank L S := rfl
    rw [← h1, S45.rank_map_field]
    show Module.finrank K (Submodule.span K (Set.range fun j : Fin k => (b j : n → K))) = k
    have hli : LinearIndependent K (fun j : Fin k => (b j : n → K)) :=
      b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hKrank : Module.finrank L (LinearMap.ker (A.map f).mulVecLin) = k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (A.map f).mulVecLin
    have h2 : Module.finrank K (LinearMap.range A.mulVecLin) + Module.finrank K W = Module.finrank K (n → K) :=
      LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hr : (A.map f).rank = A.rank := S45.rank_map_field f A
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin] at hr
    rw [Module.finrank_fintype_fun_eq_card] at h1 h2
    change _ = Module.finrank K W
    omega
  have hEq : S = LinearMap.ker (A.map f).mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hSker (by rw [hSrank, hKrank])
  rw [hEq]; exact hy

/-- `φ` of a `Kst`-combination of `ι`-images of `H` lies in `Wsp` -/
theorem span_Wsp (T : Trio m₁ m₂ m₃) (y : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃)
    (hy : y ∈ Submodule.span (Kst m₁ m₂ m₃) ((fun u : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ => fun i => ι (u i)) ''
      (Hgen T : Set (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)))) :
    (fun a => φ (y a)) ∈ Wsp T := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact Submodule.subset_span ⟨u, hu, by funext a; show κz (u a) = φ (ι (u a)); rw [κz_apply]⟩
  | zero =>
    have : (fun a => φ ((0 : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) a)) = 0 := by funext a; simp
    rw [this]; exact (Wsp T).zero_mem
  | add x y _ _ hx hy =>
    have : (fun a => φ ((x + y) a)) = (fun a => φ (x a)) + fun a => φ (y a) := by
      funext a; simp
    rw [this]; exact (Wsp T).add_mem hx hy
  | smul c x _ hx =>
    have : (fun a => φ ((c • x) a)) = φ c • fun a => φ (x a) := by
      funext a; simp
    rw [this]; exact (Wsp T).smul_mem _ hx

theorem omega_map_ι (T : Trio m₁ m₂ m₃) :
    (omegaGen T).map ι = Matrix.of (contract (T.tauZ zsE) xsE) := by
  ext a b
  simp only [Matrix.map_apply, omegaGen, contract, map_sum, map_mul, tauZ_map, ι_genPt]
  rfl

/-- **the kernel of `ω(1+s, x)` over `ℂ(s,v,t)` lies in `Wsp`** -/
theorem ker_sub_Wsp (T : Trio m₁ m₂ m₃) (y : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃)
    (hy : Matrix.of (contract (T.tauZ zsE) xsE) *ᵥ y = 0) : (fun a => φ (y a)) ∈ Wsp T := by
  apply span_Wsp
  rw [← omega_map_ι] at hy
  exact ker_map_span ι (omegaGen T) y hy

/-- regularity from integrality and a congruence -/
theorem regRed_of_cong {f : Kst m₁ m₂ m₃} {g : Kvt m₁ m₂ m₃} (hf : val (φ f) ≤ 1)
    (hc : val (φ f - ψ g) < 1) : RegRed f g := by
  obtain ⟨g', hg'⟩ := regRed_of_val hf
  have h2 := (regRed_val hg').2
  have : g' = g := by
    by_contra hne
    have h3 : val (ψ (g' - g)) < 1 := by
      have : ψ (g' - g) = (φ f - ψ g) - (φ f - ψ g') := by rw [map_sub]; ring
      rw [this]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hc h2)
    rw [val_ψ_unit (sub_ne_zero.2 hne)] at h3
    exact lt_irrefl _ h3
  rwa [← this]

/-- **Schur vectors of congruent integral matrices** -/
theorem yK_cong {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι (Ω m₁ m₂ m₃))
    (hA : ∀ a b, val (A a b) ≤ 1) (hB : ∀ a b, val (B a b) ≤ 1) (hAB : ∀ a b, val (A a b - B a b) < 1)
    (J : Finset ι) (b : {a // a ∉ J}) (a : ι) :
    val (yK A J b a) ≤ 1 ∧ val (yK A J b a - yK B J b a) < 1 := by
  have eA : yK A J b a = (VS m₁ m₂ m₃).subtype (yK (toV A hA) J b a) := by
    rw [yK_map, toV_map]
  have eB : yK B J b a = (VS m₁ m₂ m₃).subtype (yK (toV B hB) J b a) := by
    rw [yK_map, toV_map]
  have hA' : val (yK A J b a) ≤ 1 := by
    rw [eA]; exact ((VS m₁ m₂ m₃).valuation_le_one_iff _).2 (yK (toV A hA) J b a).2
  have hB' : val (yK B J b a) ≤ 1 := by
    rw [eB]; exact ((VS m₁ m₂ m₃).valuation_le_one_iff _).2 (yK (toV B hB) J b a).2
  refine ⟨hA', (res_eq_iff (VS m₁ m₂ m₃) hA' hB').1 ?_⟩
  have h1 : res (VS m₁ m₂ m₃) hA' = IsLocalRing.residue (VS m₁ m₂ m₃) (yK (toV A hA) J b a) := by
    unfold res; congr 1; exact Subtype.ext eA
  have h2 : res (VS m₁ m₂ m₃) hB' = IsLocalRing.residue (VS m₁ m₂ m₃) (yK (toV B hB) J b a) := by
    unfold res; congr 1; exact Subtype.ext eB
  rw [h1, h2, yK_map, yK_map, residue_toV A B hA hB hAB]

theorem MbM_skew (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (a b : Idx m₁ m₂ m₃) :
    MbM T b a = -MbM T a b := by
  apply MvPolynomial.funext; intro pt
  have h1 := congrFun (congrFun (eval_Mbar T hn pt) b) a
  have h2 := congrFun (congrFun (eval_Mbar T hn pt) a) b
  simp only [Matrix.map_apply] at h1 h2
  rw [map_neg, h1, h2, Mmat_skew]

/-- **the rank of `M̄` over `ℂ(v,t)` is `2r`** -/
theorem rank_Mbar (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp) :
    ((MbM T).map algK).rank = twoR T := by
  classical
  obtain ⟨-, J, hJ, hdJ, -⟩ := pencil_poly T hn hUT Rsp hR
  apply le_antisymm
  · obtain ⟨J', hJ', hd'⟩ := exists_principal_det_ne_zero ((MbM T).map algK)
      (fun a b => by simp only [Matrix.map_apply]; rw [MbM_skew T hn a b, map_neg])
    rw [← hJ']
    apply card_le_twoR T
    intro h0; apply hd'
    have : blkA J' ((MbM T).map algK) =
        (algK (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).mapMatrix ((MbM T).submatrix (Subtype.val : J' → _) Subtype.val) :=
      rfl
    rw [this, ← RingHom.map_det, h0, map_zero]
  · have h1 : (((MbM T).map algK).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0 := by
      have : ((MbM T).map algK).submatrix (Subtype.val : J → _) Subtype.val =
          (algK (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).mapMatrix ((MbM T).submatrix (Subtype.val : J → _) Subtype.val) :=
        rfl
      rw [this, ← RingHom.map_det, Ne, IsFractionRing.to_map_eq_zero_iff]; exact hdJ
    have h2 := rank_submatrix_le ((MbM T).map algK) (Subtype.val : J → Idx m₁ m₂ m₃) (Subtype.val : J → Idx m₁ m₂ m₃)
    rw [rank_of_det_ne_zero h1, Fintype.card_coe] at h2
    omega

theorem svE_ne : (svE : Kst m₁ m₂ m₃) ≠ 0 := by
  rw [svE, Ne, IsFractionRing.to_map_eq_zero_iff]; exact X_ne_zero _

set_option maxHeartbeats 1000000 in
/-- **the polar section with `g = 1`**: a vector `Y'` over `ℂ(s,v,t)`, killed by `ω(1+s, x)`, regular at `s = 0`
with reduction `ȳ`, `π_l ȳ = r_l` -/
theorem polar_section (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp) :
    ∃ Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃, Good T Rsp Y' 1 := by
  classical
  obtain ⟨yb, hyb, hsum⟩ := reduced_kernel T hn hUT Rsp hR
  obtain ⟨-, J, hJ, hdJ, -⟩ := pencil_poly T hn hUT Rsp hR
  set A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kst m₁ m₂ m₃) := Matrix.of (contract (T.tauZ zsE) xsE) with hAdef
  set At := (svE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))⁻¹ • A with hAt
  set MK := (MbM T).map algK with hMK
  set dK := (MK.submatrix (Subtype.val : J → _) Subtype.val).det with hdKdef
  set dA := (At.submatrix (Subtype.val : J → _) Subtype.val).det with hdAdef
  set Aφ : Matrix _ _ (Ω m₁ m₂ m₃) := At.map φ with hAφdef
  set Bψ : Matrix _ _ (Ω m₁ m₂ m₃) := MK.map ψ with hBψdef
  have hAφ : ∀ a b, val (Aφ a b) ≤ 1 ∧ val (Aφ a b - Bψ a b) < 1 := fun a b => by
    have h := A_cong T Finset.univ ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩
    have e : Aφ a b = Aω T Finset.univ ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩ := by
      simp only [Aφ, At, A, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
        map_inv₀, Aω]
      rw [div_eq_inv_mul]; rfl
    rw [e]; exact h
  have hB : ∀ a b, val (Bψ a b) ≤ 1 := fun a b => val_ψ_le _
  have hdet := det_cong (Aφ.submatrix (Subtype.val : J → _) Subtype.val)
    (Bψ.submatrix (Subtype.val : J → _) Subtype.val) (fun a b => (hAφ _ _).1) (fun a b => hB _ _)
    (fun a b => (hAφ _ _).2)
  have edA : φ dA = (Aφ.submatrix (Subtype.val : J → _) Subtype.val).det := by
    rw [hdAdef, RingHom.map_det]; rfl
  have edK : ψ dK = (Bψ.submatrix (Subtype.val : J → _) Subtype.val).det := by
    rw [hdKdef, RingHom.map_det]; rfl
  have hdK0 : dK ≠ 0 := by
    have : dK = algK ((MbM T).submatrix (Subtype.val : J → _) Subtype.val).det := by
      rw [RingHom.map_det]; rfl
    rw [this, Ne, IsFractionRing.to_map_eq_zero_iff]; exact hdJ
  have hu : val (ψ dK) = 1 := val_ψ_unit hdK0
  have hdA0 : dA ≠ 0 := by
    intro h0
    have h1 := hdet.2
    rw [← edA, ← edK, h0, map_zero, zero_sub, Valuation.map_neg, hu] at h1
    exact lt_irrefl _ h1
  have hrA : At.rank = J.card := by
    rw [hJ, hAt, Matrix.rank_smul_of_mem_nonZeroDivisors A
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero svE_ne))]
    exact rank_chart T
  have hrK : MK.rank = J.card := by rw [hMK, rank_Mbar T hn hUT Rsp hR, hJ]
  set Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃ := dA⁻¹ • ∑ b : {a // a ∉ J}, emb (yb b) • yK At J b with hY'
  -- the congruence at each coordinate
  have hreg : ∀ a, RegRed (Y' a) (yb a) := by
    intro a
    set p := ∑ b : {a // a ∉ J}, ψ (yb b) * yK Aφ J b a
    set p' := ∑ b : {a // a ∉ J}, ψ (yb b) * yK Bψ J b a
    have hφY : φ (Y' a) = (φ dA)⁻¹ * p := by
      simp only [hY', Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_mul, map_inv₀, map_sum, p]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [yK_map]; rfl
    have hp' : p' = ψ dK * ψ (yb a) := by
      have h := congrFun (schur_span MK J hdK0 hrK yb hyb) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [← map_mul, ← h, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, yK_map]
    have hp : val (p - p') < 1 := by
      rw [← Finset.sum_sub_distrib]
      refine Valuation.map_sum_lt _ one_ne_zero fun b _ => ?_
      rw [← mul_sub, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (val_ψ_le _)) (yK_cong Aφ Bψ
        (fun a b => (hAφ a b).1) hB (fun a b => (hAφ a b).2) J b a).2
    have hδ : val (φ dA - ψ dK) < 1 := by rw [edA, edK]; exact hdet.2
    have hφdA : φ dA ≠ 0 := (map_ne_zero _).2 hdA0
    have hq := quot_cong (q := φ (Y' a)) hu hδ hp hp' (val_ψ_le _) (by rw [hφY, mul_inv_cancel_left₀ hφdA])
    have hq1 : val (φ (Y' a)) ≤ 1 := by
      have : φ (Y' a) = (φ (Y' a) - ψ (yb a)) + ψ (yb a) := by ring
      rw [this]
      exact le_trans (Valuation.map_add _ _ _) (max_le hq.le (val_ψ_le _))
    exact regRed_of_cong hq1 hq
  refine ⟨Y', ?_, fun a => ⟨yb a, hreg a⟩, fun l => ?_⟩
  · apply ker_sub_Wsp
    have hAt0 : At *ᵥ Y' = 0 := by
      rw [hY', mulVec_smul, mulVec_sum]
      simp only [mulVec_smul, schur_kernel At J hrA hdA0, smul_zero, Finset.sum_const_zero]
    have : A = (svE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) • At := by rw [hAt, smul_smul, mul_inv_cancel₀ svE_ne, one_smul]
    rw [← hAdef, this, Matrix.smul_mulVec, hAt0, smul_zero]
  · have h1 := regRed_sum (Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l)) Y' yb hreg
    rw [mul_one, ← hsum l, Circle.listSum_apply]
    exact h1

end S3.G16
