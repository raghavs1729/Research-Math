import P.S3.DegreeC6

/-!
# S3/DegreeC5 — step 5 of the degree argument (w2-a6 l.942–944): orders at `T = 0` and `T = ∞`

`OrdBound` (DegreeSteps.lean) is reduced here, with `C = 0`, to the local statement `OrdLocal`:
in the parameter frame, `f = c_j(Y_sec)` is
* integral at `T = 0`: `f · δ = H` with `δ, H ∈ ℂ[p][T]` and `δ(0) ≠ 0` (`IntZeroAt`);
* of order `≥ j k` at `T = ∞`: `f · δ · T^{jk} = H` with `δ, H ∈ ℂ[p][T⁻¹]` and `δ(∞) ≠ 0` (`IntInfAt`).

Proved here (compiles, standard axioms): `ordBound_of_local : OrdLocal MM S3 ED → OrdBound MM S3 ED`
(comparison of extreme exponents in `P · δ = Dg^E · H`, `phi` injective).

`OrdLocal` itself is the "monic argument over the local ring" of the source (l.942–944) and is NOT proved here; it
needs step 2 (`JacDivides`): conjugating the Jacobian `(∂Y/∂p) G^{-ᵀ}` by `diag(T^{B_a})`, resp. `diag(T^{E_a})`,
gives a matrix regular at `0`, resp. with all entries of order `≥ k` at `∞` (twist `u ≤ E_a − k`), and a monic
divisor of its characteristic polynomial has coefficients with the same bounds.
-/

open Finset Circle MvPolynomial LaurentPolynomial S3 S3.PV

noncomputable section

namespace S3.O15

variable {m₁ m₂ m₃ : ℕ}

local notation "LP" => LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "KTT" => Trio.KT m₁ m₂ m₃
local notation "𝐓" => LaurentPolynomial.T

/-- `f` is integral at `T = 0` in the parameter frame -/
def IntZeroAt (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (f : KTT) : Prop :=
  ∃ δ H : LP, f * phiQ T Q δ = phiQ T Q H ∧ (∀ e : ℤ, H.coeff e ≠ 0 → 0 ≤ e) ∧
    (∀ e : ℤ, δ.coeff e ≠ 0 → 0 ≤ e) ∧ δ.coeff 0 ≠ 0

/-- `f` has order at least `m` at `T = ∞` in the parameter frame -/
def IntInfAt (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (f : KTT) (m : ℕ) : Prop :=
  ∃ δ H : LP, f * phiQ T Q (δ * 𝐓 (m : ℤ)) = phiQ T Q H ∧ (∀ e : ℤ, H.coeff e ≠ 0 → e ≤ 0) ∧
    (∀ e : ℤ, δ.coeff e ≠ 0 → e ≤ 0) ∧ δ.coeff 0 ≠ 0

/-- the local form of step 5, at every gap frame -/
def OrdLocal (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  GapFrame MM S3.Rsp (fun dF L Q _ k =>
    ∀ s j, 1 ≤ j → j ≤ ED.n → ∀ c, CoeffPoly ED s j c → ∀ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k,
      IntZeroAt MM.T Q (fSec MM.T Q c sec) ∧ IntInfAt MM.T Q (fSec MM.T Q c sec) (j * k))

theorem coeff_T (m e : ℤ) : (𝐓 m : LP).coeff e = if m = e then 1 else 0 := by
  have h1 : (𝐓 m : LP) = AddMonoidAlgebra.single m 1 := rfl
  rw [h1, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

/-- lowest exponents: `f δ = H`, `f D = P` with `δ, H` polynomial in `T`, `δ(0) ≠ 0` -/
theorem low_of_intZero (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)
    {f : KTT} (hf : IntZeroAt T Q f) {D P : LP} (hEP : f * phiQ T Q D = phiQ T Q P) :
    ∀ e : ℤ, P.coeff e ≠ 0 → ∃ e₁, D.coeff e₁ ≠ 0 ∧ e₁ ≤ e := by
  classical
  obtain ⟨δ, H, h, hH, hδ, hδ0⟩ := hf
  have hinj := phi_injective T Q clO hne
  have e1 : P * δ = D * H := by
    apply hinj; rw [map_mul, map_mul, ← h, ← hEP]; ring
  intro e he
  have hs : P.coeff.support.Nonempty := ⟨e, Finsupp.mem_support_iff.2 he⟩
  set lP := P.coeff.support.min' hs
  have hlP : P.coeff lP ≠ 0 := Finsupp.mem_support_iff.1 (Finset.min'_mem _ hs)
  have hle : ∀ e', P.coeff e' ≠ 0 → lP ≤ e' := fun e' he' => Finset.min'_le _ _ (Finsupp.mem_support_iff.2 he')
  have h2 : (P * δ).coeff (lP + 0) ≠ 0 := by
    rw [coeff_mul_extreme P δ lP 0 fun a b ha hb hab => by
      have := hle a ha; have := hδ b hb; constructor <;> omega]
    exact mul_ne_zero hlP hδ0
  rw [e1] at h2
  obtain ⟨e₁, e₂, h₁, h₂, h12⟩ := coeff_mul_ne h2
  have := hH e₂ h₂
  have := hle e he
  exact ⟨e₁, h₁, by omega⟩

/-- highest exponents: `f δ T^m = H`, `f D = P` with `δ, H` polynomial in `T⁻¹`, `δ(∞) ≠ 0` -/
theorem high_of_intInf (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)
    {f : KTT} {m : ℕ} (hf : IntInfAt T Q f m) {D P : LP} (hEP : f * phiQ T Q D = phiQ T Q P) :
    ∀ e : ℤ, P.coeff e ≠ 0 → ∃ e₂, D.coeff e₂ ≠ 0 ∧ e + m ≤ e₂ := by
  classical
  obtain ⟨δ, H, h, hH, hδ, hδ0⟩ := hf
  have hinj := phi_injective T Q clO hne
  have e1 : P * (δ * 𝐓 (m : ℤ)) = D * H := by
    apply hinj; rw [map_mul, map_mul (IK.phi T Q clO) D H, ← h, ← hEP]; ring
  have hG : (δ * 𝐓 (m : ℤ)).coeff (0 + (m : ℤ)) ≠ 0 := by
    rw [coeff_mul_extreme δ (𝐓 (m : ℤ)) 0 m fun a b ha hb hab => by
      rw [coeff_T] at hb
      have hb' : (m : ℤ) = b := by by_contra hc; exact hb (if_neg hc)
      constructor <;> omega]
    rw [coeff_T, if_pos rfl, mul_one]; exact hδ0
  have hGle : ∀ b : ℤ, (δ * 𝐓 (m : ℤ)).coeff b ≠ 0 → b ≤ m := by
    intro b hb
    obtain ⟨b₁, b₂, hb₁, hb₂, hb12⟩ := coeff_mul_ne hb
    rw [coeff_T] at hb₂
    have hb' : (m : ℤ) = b₂ := by by_contra hc; exact hb₂ (if_neg hc)
    have := hδ b₁ hb₁
    omega
  intro e he
  have hs : P.coeff.support.Nonempty := ⟨e, Finsupp.mem_support_iff.2 he⟩
  set tP := P.coeff.support.max' hs
  have htP : P.coeff tP ≠ 0 := Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs)
  have hle : ∀ e', P.coeff e' ≠ 0 → e' ≤ tP := fun e' he' => Finset.le_max' _ _ (Finsupp.mem_support_iff.2 he')
  have h2 : (P * (δ * 𝐓 (m : ℤ))).coeff (tP + (m : ℤ)) ≠ 0 := by
    rw [coeff_mul_extreme P _ tP m fun a b ha hb hab => by
      have := hle a ha; have := hGle b hb; constructor <;> omega]
    rw [zero_add] at hG
    exact mul_ne_zero htP hG
  rw [e1] at h2
  obtain ⟨e₁, e₂, h₁, h₂, h12⟩ := coeff_mul_ne h2
  have := hH e₂ h₂
  have := hle e he
  exact ⟨e₁, h₁, by omega⟩

/-- **step 5 from its local form**, with `C = 0` -/
theorem ordBound_of_local {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (h : OrdLocal MM S3 ED) : OrdBound MM S3 ED := by
  intro dF L q₀ hq hL
  refine ⟨0, fun η hη => ?_⟩
  obtain ⟨Q₁, hQ₁⟩ := h dF L q₀ hq hL η hη
  obtain ⟨Qb, hQb⟩ := Orb.exists_big MM.T
  refine ⟨max Q₁ Qb, fun Q _ hQ hA hI k hk hg hne s j hj1 hjn c hc sec hsec E P hEP => ?_⟩
  have hdig : ∀ a, (MM.T.digitsOfArc Q clO a).Nonempty :=
    Orb.digits_nonempty MM.T Q clO hI (hQb Q (le_trans (le_max_right _ _) hQ))
  obtain ⟨h0, hinf⟩ := hQ₁ Q (le_trans (le_max_left _ _) hQ) hA hI k hk hg hne s j hj1 hjn c hc sec hsec
  refine ⟨low_of_intZero MM.T Q hdig h0 hEP, fun e he => ?_⟩
  obtain ⟨e₂, h₂, h₂'⟩ := high_of_intInf MM.T Q hdig hinf hEP e he
  refine ⟨e₂, h₂, ?_⟩
  push_cast at h₂' ⊢
  omega

end S3.O15
