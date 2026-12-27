import P.S3.DegreeC5Frac

/-!
# S3/DegreeC5Main — step 5 in its local form `OrdLocal` (w2-a6 l.942–944) from the roots of the Jacobian

Proved here (compiles, standard axioms):
* `cMatρ_det_ne_zero`: for any choice `ρ a` of a digit of every arc, the block matrix
  `(ζ^{j ρ_a} / D'(ρ_a))` is nonsingular (Vandermonde; `GridDet.lean` has the first-digit case);
  `gS_det_coeff_zero`: `det g` does not vanish at `s = 0`;
* `intZero_of_roots`, `intInf_of_roots`: `IntZeroAt f` and `IntInfAt f (j k)` for `f` with `ι f = e_j(μ)`, `μ` roots
  of `χ(JacX sec)`, `sec` with the twist `u + k ≤ u'`;
* `ordLocal_of_roots : RootsLink MM S3 ED → OrdLocal MM S3 ED`, and
  `rootsLink_of_jac : JacDivides MM S3 ED → LinkPsi MM S3 ED → RootsLink MM S3 ED`.

`RootsLink` (at gap frames: `ι (fSec c sec) = e_j(μ_t, t ∈ orbit)` with `μ_t` roots of `χ(JacX sec)`) and `LinkPsi`
(an extension `ψ̄` of `ψ_Q` and `ι (fSec c sec) = e_j(Σ_a Y_a ψ̄(λ_t e_a))`) are block A's (not proved here).
-/

open Finset Circle S3 S3.PV Matrix
open Circle.Trio (KT varT varX)

noncomputable section

namespace S3.O15.C5

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "LP" => LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "AA" => Polynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "KTT" => Trio.KT m₁ m₂ m₃
local notation "𝐓" => LaurentPolynomial.T
local notation "𝐂" => LaurentPolynomial.C

/-! ## the Vandermonde matrix at a choice of digits -/

section cmat

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (ρ : Idx m₁ m₂ m₃ → ℤ) (hρ : ∀ a, ρ a ∈ T.digitsOfArc Q clO a)

/-- the matrix `(ζ^{j ρ_a} / D'(ρ_a))` -/
def cMatρ : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun a' a =>
  if listOf a' = listOf a then zeta Q ^ ((jIndex a' : ℤ) * ρ a) / T.Dprime Q clO (listOf a) (ρ a) else 0

include hρ in
theorem ρ_injOn (l : Fin 3) {a a' : Idx m₁ m₂ m₃} (ha : listOf a = l) (ha' : listOf a' = l)
    (h : zeta Q ^ ρ a = zeta Q ^ ρ a') : a = a' := by
  by_contra hne'
  have h1 := IK.mem_digitsOfList_of T Q clO (hρ a)
  have h2 := IK.mem_digitsOfList_of T Q clO (hρ a')
  rw [ha] at h1; rw [ha'] at h2
  have he := IK.zeta_injOn T Q clO l h1 h2 h
  have hd := IK.digits_disjoint T Q clO l (by simp [ha]) (by simp [ha']) hne'
  exact Finset.disjoint_left.1 hd (hρ a) (he ▸ hρ a')

include hρ in
theorem cMatρ_det_ne_zero : (cMatρ T Q ρ).det ≠ 0 := by
  classical
  set c := cMatρ T Q ρ
  have hblock : ∀ (n o : Type) [Fintype n] [Fintype o] [DecidableEq n] [DecidableEq o]
      (M : Matrix (n ⊕ o) (n ⊕ o) ℂ), M.toBlocks₂₁ = 0 → M.det = M.toBlocks₁₁.det * M.toBlocks₂₂.det := by
    intro n o _ _ _ _ M h
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, h]
    exact Matrix.det_fromBlocks_zero₂₁ _ _ _
  have hd : ∀ a, listOf a = listOf a → T.Dprime Q clO (listOf a) (ρ a) ≠ 0 :=
    fun a _ => IK.Dprime_ne_zero T Q clO _ (IK.mem_digitsOfList_of T Q clO (hρ a))
  have hzp : ∀ (j : ℕ) (B : ℤ), zeta Q ^ ((j : ℤ) * B) = (zeta Q ^ B) ^ j := fun j B => by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm]
  rw [hblock _ _ c (by ext i j; rcases i with i | i <;> simp [c, cMatρ, Matrix.toBlocks₂₁, listOf])]
  refine mul_ne_zero ?_ ?_
  · have : c.toBlocks₁₁ = Matrix.of fun i' i : Fin m₁ =>
        (zeta Q ^ ρ (Sum.inl i)) ^ (i' : ℕ) * (T.Dprime Q clO 0 (ρ (Sum.inl i)))⁻¹ := by
      ext i' i; simp [c, cMatρ, Matrix.toBlocks₁₁, listOf, jIndex, hzp, div_eq_mul_inv]
    rw [this]
    refine IK.det_vand_diag _ (fun i i' h => ?_) _ fun i => inv_ne_zero (hd (Sum.inl i) rfl)
    have := ρ_injOn T Q ρ hρ 0 rfl rfl h
    simpa using this
  · rw [hblock _ _ c.toBlocks₂₂ (by ext i j; simp [c, cMatρ, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, listOf])]
    refine mul_ne_zero ?_ ?_
    · have : c.toBlocks₂₂.toBlocks₁₁ = Matrix.of fun i' i : Fin m₂ =>
          (zeta Q ^ ρ (Sum.inr (Sum.inl i))) ^ (i' : ℕ) * (T.Dprime Q clO 1 (ρ (Sum.inr (Sum.inl i))))⁻¹ := by
        ext i' i; simp [c, cMatρ, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, listOf, jIndex, hzp, div_eq_mul_inv]
      rw [this]
      refine IK.det_vand_diag _ (fun i i' h => ?_) _ fun i => inv_ne_zero (hd (Sum.inr (Sum.inl i)) rfl)
      have := ρ_injOn T Q ρ hρ 1 rfl rfl h
      simpa using this
    · have : c.toBlocks₂₂.toBlocks₂₂ = Matrix.of fun i' i : Fin m₃ =>
          (zeta Q ^ ρ (Sum.inr (Sum.inr i))) ^ (i' : ℕ) * (T.Dprime Q clO 2 (ρ (Sum.inr (Sum.inr i))))⁻¹ := by
        ext i' i; simp [c, cMatρ, Matrix.toBlocks₂₂, listOf, jIndex, hzp, div_eq_mul_inv]
      rw [this]
      refine IK.det_vand_diag _ (fun i i' h => ?_) _ fun i => inv_ne_zero (hd (Sum.inr (Sum.inr i)) rfl)
      have := ρ_injOn T Q ρ hρ 2 rfl rfl h
      simpa using this

end cmat

section sides

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q]

theorem gS_eval_zero (S : Side T Q) :
    (gS S).map (Polynomial.evalRingHom 0) = (cMatρ T Q S.ρ).transpose.map MvPolynomial.C := by
  ext a b
  simp only [gS, cMatρ, Matrix.map_apply, Matrix.transpose_apply]
  split_ifs with h
  · rw [Polynomial.coe_evalRingHom, Polynomial.eval_finsetSum, Finset.sum_eq_single (S.ρ a)]
    · simp
    · intro u hu hne'
      have h1 := S.nonneg a u hu
      have h2 : S.ε * (u - S.ρ a) ≠ 0 := by
        intro h0
        have h3 := congrArg (S.ε * ·) h0
        simp only [← mul_assoc, S.hε, one_mul, mul_zero] at h3
        omega
      have : (S.ε * (u - S.ρ a)).toNat ≠ 0 := by omega
      simp [zero_pow this]
    · intro h'; exact absurd (S.mem a) h'
  · simp

/-- `det g` does not vanish at `s = 0` -/
theorem gS_det_coeff_zero (S : Side T Q) : (gS S).det.coeff 0 ≠ 0 := by
  have e : ((cMatρ T Q S.ρ).transpose.map MvPolynomial.C).det =
      (MvPolynomial.C (cMatρ T Q S.ρ).transpose.det : Rp) := (RingHom.map_det _ _).symm
  rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
    gS_eval_zero, e, Matrix.det_transpose]
  exact (map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).2 (cMatρ_det_ne_zero T Q S.ρ S.mem)

variable (T Q) (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)

/-- the side `T = 0` -/
def side0 : Side T Q where
  ε := 1
  hε := by norm_num
  ρ := IK.firstDigit T Q clO hne
  mem := IK.firstDigit_mem T Q clO hne
  nonneg := fun a u hu => by have := IK.firstDigit_le T Q clO hne hu; omega

/-- the side `T = ∞` -/
def sideInf : Side T Q where
  ε := -1
  hε := by norm_num
  ρ := fun a => (T.digitsOfArc Q clO a).max' (hne a)
  mem := fun a => Finset.max'_mem _ _
  nonneg := fun a u hu => by have := Finset.le_max' _ _ hu; omega

include hne in
/-- **regular at `T = 0`** -/
theorem intZero_of_roots (sec : Idx m₁ m₂ m₃ → ℤ → Rp)
    {Ω : Type*} [Field Ω] (ι : KTT →+* Ω) {τ : Type*} (σ : Finset τ) (μ : τ → Ω)
    (hroot : ∀ t ∈ σ, ((JacX T Q sec).charpoly.map ι).eval (μ t) = 0) (j : ℕ) (f : KTT)
    (hf : ι f = (σ.val.map μ).esymm j) : IntZeroAt T Q f := by
  obtain ⟨h, hh⟩ := side_core (side0 T Q hne) hne 0 sec
    (fun a u hu _ => by have := (side0 T Q hne).nonneg a u hu; simpa using this) ι σ μ hroot j f hf
  have hh' : θ T Q 1 h = f * ((varT : KTT) ^ (-(((0 : ℕ) : ℤ) * 1)) * θ T Q 1 (gS (side0 T Q hne)).det) ^ j := hh
  refine ⟨jS 1 ((gS (side0 T Q hne)).det ^ j), jS 1 h, ?_, fun e he => ?_, fun e he => ?_, ?_⟩
  · change f * θ T Q 1 ((gS (side0 T Q hne)).det ^ j) = θ T Q 1 h
    rw [hh', map_pow]; simp
  · have := jS_coeff_nonneg (ε := 1) (by norm_num) _ e he; omega
  · have := jS_coeff_nonneg (ε := 1) (by norm_num) _ e he; omega
  · rw [jS_coeff_zero (by norm_num), Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ (gS_det_coeff_zero _)

include hne in
/-- **order `≥ j k` at `T = ∞`** for a section with the twist `k` -/
theorem intInf_of_roots (k : ℕ) (sec : Idx m₁ m₂ m₃ → ℤ → Rp)
    (hsec : ∀ a u, sec a u ≠ 0 → ∃ u' ∈ T.digitsOfArc Q clO a, u + k ≤ u')
    {Ω : Type*} [Field Ω] (ι : KTT →+* Ω) {τ : Type*} (σ : Finset τ) (μ : τ → Ω)
    (hroot : ∀ t ∈ σ, ((JacX T Q sec).charpoly.map ι).eval (μ t) = 0) (j : ℕ) (f : KTT)
    (hf : ι f = (σ.val.map μ).esymm j) : IntInfAt T Q f (j * k) := by
  obtain ⟨h, hh⟩ := side_core (sideInf T Q hne) hne k sec
    (fun a u hu h0 => by
      obtain ⟨u', hu', hle⟩ := hsec a u h0
      have := Finset.le_max' _ _ hu'
      change (k : ℤ) ≤ -1 * (u - (T.digitsOfArc Q clO a).max' (hne a))
      omega) ι σ μ hroot j f hf
  have hh' : θ T Q (-1) h = f * ((varT : KTT) ^ (-((k : ℤ) * -1)) * θ T Q (-1) (gS (sideInf T Q hne)).det) ^ j := hh
  refine ⟨jS (-1) ((gS (sideInf T Q hne)).det ^ j), jS (-1) h, ?_, fun e he => ?_, fun e he => ?_, ?_⟩
  · rw [map_mul, IK.phi_T]
    change f * (θ T Q (-1) ((gS (sideInf T Q hne)).det ^ j) * (varT : KTT) ^ (((j * k : ℕ)) : ℤ)) = θ T Q (-1) h
    have e : (varT : KTT) ^ (((j * k : ℕ)) : ℤ) = ((varT : KTT) ^ (-((k : ℤ) * -1))) ^ j := by
      rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring
    rw [hh', e, map_pow]; ring
  · have := jS_coeff_nonneg (ε := -1) (by norm_num) _ e he; omega
  · have := jS_coeff_nonneg (ε := -1) (by norm_num) _ e he; omega
  · rw [jS_coeff_zero (by norm_num), Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ (gS_det_coeff_zero _)

end sides

/-! ## the frames -/

/-- the roots of the orbit polynomial at the field of a section: roots of `χ(JacX sec)` whose `j`-th elementary
symmetric function is `fSec c sec` (block A: step 2 and the transfer of `CoeffPoly`) -/
def RootsLinkAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (dF L Q : ℕ) [NeZero Q]
    (k : ℕ) : Prop :=
  ∀ s j, 1 ≤ j → j ≤ ED.n → ∀ c, CoeffPoly ED s j c → ∀ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k,
    ∃ μ : Fin ED.n → AlgebraicClosure KTT,
      (∀ t ∈ orbitFinset ED s,
        ((JacX MM.T Q sec).charpoly.map (algebraMap KTT (AlgebraicClosure KTT))).eval (μ t) = 0) ∧
      algebraMap KTT (AlgebraicClosure KTT) (fSec MM.T Q c sec) = ((orbitFinset ED s).val.map μ).esymm j

def RootsLink (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  GapFrame MM S3.Rsp (fun dF L Q _ k => RootsLinkAt MM S3 ED dF L Q k)

/-- the link of block A: an extension `ψ̄` of `ψ_Q` exists, and `fSec c sec` is the `j`-th elementary symmetric
function of the values `Σ_a Y_a ψ̄(λ_t e_a)`, `t` in the orbit -/
def LinkPsiAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (dF L Q : ℕ) [NeZero Q]
    (k : ℕ) : Prop :=
  ∃ ψb : Kb →+* AlgebraicClosure KTT,
    (∀ y : K, ψb (algebraMap K Kb y) = algebraMap KTT (AlgebraicClosure KTT) (IK.psiQ Q y)) ∧
    ∀ s j, 1 ≤ j → j ≤ ED.n → ∀ c, CoeffPoly ED s j c → ∀ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k,
      algebraMap KTT (AlgebraicClosure KTT) (fSec MM.T Q c sec) =
        ((orbitFinset ED s).val.map fun t => ∑ a, algebraMap KTT (AlgebraicClosure KTT)
          (MM.T.fieldX Q clO sec a) * ψb (ED.lam t (Pi.single a 1))).esymm j

def LinkPsi (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  GapFrame MM S3.Rsp (fun dF L Q _ k => LinkPsiAt MM S3 ED dF L Q k)

/-- step 2 and the link give the roots -/
theorem rootsLink_of_jac {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (h2 : JacDivides MM S3 ED) (hl : LinkPsi MM S3 ED) : RootsLink MM S3 ED := by
  intro dF L q₀ hq hL η hη
  obtain ⟨Q₁, hQ₁⟩ := h2 dF L q₀ hq hL η hη
  obtain ⟨Q₂, hQ₂⟩ := hl dF L q₀ hq hL η hη
  refine ⟨max Q₁ Q₂, fun Q _ hQ hA hI k hk hg hne s j hj1 hjn c hc sec hsec => ?_⟩
  obtain ⟨ψb, hψ, hlink⟩ := hQ₂ Q (le_trans (le_max_right _ _) hQ) hA hI k hk hg hne
  have hdvd := hQ₁ Q (le_trans (le_max_left _ _) hQ) hA hI k hk hg hne ψb hψ s sec hsec
  refine ⟨_, fun t ht => ?_, hlink s j hj1 hjn c hc sec hsec⟩
  obtain ⟨g, hg⟩ := dvd_trans (Finset.dvd_prod_of_mem _ ht) hdvd
  rw [hg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul]

/-- **step 5, local form** (w2-a6 l.942–944): regular at `T = 0`, order `≥ j k` at `T = ∞` -/
theorem ordLocal_of_roots {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (h : RootsLink MM S3 ED) : OrdLocal MM S3 ED := by
  intro dF L q₀ hq hL η hη
  obtain ⟨Q₁, hQ₁⟩ := h dF L q₀ hq hL η hη
  obtain ⟨Qb, hQb⟩ := Orb.exists_big MM.T
  refine ⟨max Q₁ Qb, fun Q _ hQ hA hI k hk hg hne s j hj1 hjn c hc sec hsec => ?_⟩
  have hdig : ∀ a, (MM.T.digitsOfArc Q clO a).Nonempty :=
    Orb.digits_nonempty MM.T Q clO hI (hQb Q (le_trans (le_max_right _ _) hQ))
  obtain ⟨μ, hroot, hf⟩ := hQ₁ Q (le_trans (le_max_left _ _) hQ) hA hI k hk hg hne s j hj1 hjn c hc sec hsec
  exact ⟨intZero_of_roots MM.T Q hdig sec _ _ μ hroot j _ hf,
    intInf_of_roots MM.T Q hdig k sec (fun a u h0 => (hsec.1 a u h0).2) _ _ μ hroot j _ hf⟩

/-- step 5 (`OrdBound`, `C = 0`) from step 2 and the link -/
theorem ordBound_of_jac {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (h2 : JacDivides MM S3 ED) (hl : LinkPsi MM S3 ED) : OrdBound MM S3 ED :=
  ordBound_of_local (ordLocal_of_roots (rootsLink_of_jac h2 hl))

end S3.O15.C5
