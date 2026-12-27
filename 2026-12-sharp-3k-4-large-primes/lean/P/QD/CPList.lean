import P.QD.QD3Abs

/-!
# QD/CPList — absolute irreducibility of the cover factors from a parametrization of ONE list

Source: `w3-norm.tex` l.213–221 (`prop:w3-sep`, absolute irreducibility). The source's rational map parametrizes the
hypersurface `{F_i = 0}` in the variables `(w, x_i)` of one list only. `QD3.CoverFieldParam` asks for a map on the whole
ring `ℂ[w, x]` with kernel `(F_l)` (the other lists sent to new variables). Here the consumer is proved from the
list-level form directly:

* `irreducible_psi_of_listParam` — generic: `ρ` an endomorphism of `ℂ[w, y]` fixing `w` and commuting with
  `w ↦ T^n`; `φ : ℂ[w, y] → ℂ(w, t)` fixing `w` with `φ F = 0` and `F ∣ ρ G` whenever `φ (ρ G) = 0`; every
  factor of `F(T^n, y)` is `ρ`-fixed. Then `F(T^n, y)` is irreducible. (`F` irreducible is not needed.)
* `rhoL l` — `x_a ↦ x_a` on list `l`, `x_a ↦ 0` on the other lists; `rhoL_of_onlyList`.
* `ListParam l F` — the list-level parametrization: `φ : ℂ[w, x] → ℂ(w, t)`, `φ w = w`, `φ F = 0` ("`F` vanishes on the
  image") and `F ∣ G` for every `G` in `(w, x_l)` with `φ G = 0` ("the image is dense in `{F = 0}`").
* `irreducible_substTQ_of_listParam` — `F(T^n, x)` irreducible for every `n > 0`.
* `CoverFieldListParam` (named input), `coverFieldAbs_of_listParam : CoverFieldListParam → QD2.CoverFieldAbs`.
-/

open MvPolynomial

noncomputable section

namespace Circle.CP

open QD2 QD3

section Alg

variable {σ τ : Type*}

local notation "Aσ" => MvPolynomial (Option σ) ℂ
local notation "Aτ" => MvPolynomial (Option τ) ℂ
local notation "Eτ" => FractionRing (MvPolynomial (Option τ) ℂ)

/-- **absolute irreducibility from a parametrization relative to an idempotent `ρ`** -/
theorem irreducible_psi_of_listParam (ρ : Aσ →ₐ[ℂ] Aσ) (hρw : ρ (X none) = X none)
    (hρψ : ∀ (n : ℕ) (G : Aσ), ρ (psi n G) = psi n (ρ G))
    (F : Aσ) (hF0 : F ≠ 0) (φ : Aσ →ₐ[ℂ] Eτ)
    (hφT : φ (X none) = algebraMap Aτ Eτ (X none)) (hφF : φ F = 0)
    (hD : ∀ G : Aσ, φ (ρ G) = 0 → F ∣ ρ G)
    (n : ℕ) (hn : 0 < n) (hdiv : ∀ A B : Aσ, psi n F = A * B → ρ A = A ∧ ρ B = B) :
    Irreducible (psi n F) := by
  classical
  -- `φ_n`
  let φn : Aσ →+* Eτ := eval₂Hom (algebraMap ℂ Eτ)
    (fun o => Option.elim o (algebraMap Aτ Eτ (X none)) (fun a => psiF n hn (φ (X (some a)))))
  have hC : ∀ c : ℂ, psiF n hn (algebraMap ℂ Eτ c) = algebraMap ℂ Eτ c := by
    intro c
    rw [IsScalarTower.algebraMap_apply ℂ Aτ Eτ, psiF_algebraMap, MvPolynomial.algebraMap_eq, psi,
      aeval_C, MvPolynomial.algebraMap_eq]
  have hcomp : φn.comp (psi n).toRingHom = (psiF n hn).comp φ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show φn (psi n (C c)) = psiF n hn (φ (C c))
      rw [show (C c : Aσ) = algebraMap ℂ Aσ c from rfl, AlgHom.commutes, AlgHom.commutes, hC]
      exact eval₂_C _ _ _
    · rintro (_ | a)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φn, psi, aeval_X,
          Option.elim, coe_eval₂Hom, eval₂_pow, eval₂_X]
        rw [hφT, psiF_algebraMap, psi, aeval_X, Option.elim, map_pow]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φn, psi, aeval_X,
          Option.elim, coe_eval₂Hom, eval₂_X]
  have hφn : ∀ G, φn (psi n G) = psiF n hn (φ G) := fun G => congrArg (fun f => f G) hcomp
  have hpF0 : psi n F ≠ 0 := fun h => hF0 (psi_injective hn (h.trans (map_zero _).symm))
  have hφnF : φn (psi n F) = 0 := by rw [hφn, hφF, map_zero]
  -- the kernel of `φ_n` among the `ρ`-fixed polynomials
  have key : ∀ G : Aσ, ρ G = G → φn G = 0 → psi n F ∣ G := by
    intro G hGρ hG
    obtain ⟨g, hg⟩ := exists_psi_decomp hn G
    have hG' : G = ∑ k ∈ Finset.range n, (X none : Aσ) ^ k * psi n (ρ (g k)) := by
      conv_lhs => rw [← hGρ, hg]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, hρw, hρψ]
    have h1 : ∑ k ∈ Finset.range n, algebraMap Aτ Eτ (X none) ^ k * psiF n hn (φ (ρ (g k))) = 0 := by
      rw [← hG, hG', map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, hφn]
      simp only [φn, coe_eval₂Hom, eval₂_X, Option.elim]
    have h2 := sum_psiF_eq_zero hn _ h1
    rw [hG']
    refine Finset.dvd_sum fun k hk => Dvd.dvd.mul_left ?_ _
    exact map_dvd (psi n) (hD _ (h2 k (Finset.mem_range.1 hk)))
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · have := hu.map φn
    rw [hφnF] at this
    exact not_isUnit_zero this
  · obtain ⟨hA, hB⟩ := hdiv A B hAB
    have h0 : φn A * φn B = 0 := by rw [← map_mul, ← hAB, hφnF]
    rcases mul_eq_zero.1 h0 with h | h
    · obtain ⟨c, rfl⟩ := key A hA h
      refine Or.inr (isUnit_iff_exists_inv.2 ⟨c, ?_⟩)
      have e : psi n F * 1 = psi n F * (B * c) := by
        rw [mul_one]; conv_lhs => rw [hAB]
        ring
      exact (mul_left_cancel₀ hpF0 e).symm
    · obtain ⟨c, rfl⟩ := key B hB h
      refine Or.inl (isUnit_iff_exists_inv.2 ⟨c, ?_⟩)
      have e : psi n F * 1 = psi n F * (A * c) := by
        rw [mul_one]; conv_lhs => rw [hAB]
        ring
      exact (mul_left_cancel₀ hpF0 e).symm

end Alg

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- `x_a ↦ x_a` on list `l`, `x_a ↦ 0` on the other lists, `w ↦ w` -/
def rhoL (l : Fin 3) : 𝒜 →ₐ[ℂ] 𝒜 :=
  aeval fun o => Option.elim o (X none) fun a => if listOf a = l then X (some a) else 0

theorem rhoL_none (l : Fin 3) : rhoL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l (X none) = X none := by
  simp [rhoL]

theorem rhoL_some (l : Fin 3) (a : Idx m₁ m₂ m₃) :
    rhoL l (X (some a) : 𝒜) = if listOf a = l then X (some a) else 0 := by
  simp [rhoL]

theorem rhoL_rhoL (l : Fin 3) (G : 𝒜) : rhoL l (rhoL l G) = rhoL l G := by
  have : (rhoL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).comp (rhoL l) = rhoL l := by
    apply MvPolynomial.algHom_ext
    rintro (_ | a)
    · simp [rhoL_none]
    · rw [AlgHom.comp_apply, rhoL_some]
      split_ifs with h
      · rw [rhoL_some, if_pos h]
      · rw [map_zero]
  exact congrArg (fun f => f G) this

theorem rhoL_psi (l : Fin 3) (n : ℕ) (G : 𝒜) : rhoL l (psi n G) = psi n (rhoL l G) := by
  have : (rhoL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).comp (psi n) = (psi n).comp (rhoL l) := by
    apply MvPolynomial.algHom_ext
    rintro (_ | a)
    · simp [psi, rhoL_none]
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, rhoL_some]
      have h1 : psi n (X (some a) : 𝒜) = X (some a) := by simp [psi]
      rw [h1, rhoL_some]
      split_ifs with h
      · exact h1.symm
      · rw [map_zero]
  exact congrArg (fun f => f G) this

theorem rhoL_monomial_good (l : Fin 3) (c : ZX m₁ m₂ m₃ →₀ ℕ) (k : ℂ)
    (hc : ∀ a, c (some a) ≠ 0 → listOf a = l) : rhoL l (monomial c k : 𝒜) = monomial c k := by
  classical
  conv_rhs => rw [monomial_eq]
  rw [monomial_eq, map_mul]
  simp only [Finsupp.prod]
  rw [map_prod]
  congr 1
  · rw [show (C k : 𝒜) = algebraMap ℂ 𝒜 k from rfl, AlgHom.commutes]
  · refine Finset.prod_congr rfl fun o ho => ?_
    rw [map_pow]
    rcases o with _ | a
    · rw [rhoL_none]
    · rw [rhoL_some, if_pos (hc a (Finsupp.mem_support_iff.1 ho))]

theorem rhoL_monomial_bad (l : Fin 3) (c : ZX m₁ m₂ m₃ →₀ ℕ) (k : ℂ) (b : Idx m₁ m₂ m₃)
    (hb : c (some b) ≠ 0) (hbl : listOf b ≠ l) : rhoL l (monomial c k : 𝒜) = 0 := by
  classical
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  have : ∏ o ∈ c.support, rhoL l ((X o : 𝒜) ^ c o) = 0 :=
    Finset.prod_eq_zero (i := some b) (Finsupp.mem_support_iff.2 hb)
      (by rw [map_pow, rhoL_some, if_neg hbl, zero_pow hb])
  rw [this, mul_zero]

/-- a polynomial in `(w, x_l)` is fixed by `rhoL l` -/
theorem rhoL_of_onlyList {l : Fin 3} {G : 𝒜} (hG : OnlyList l G) : rhoL l G = G := by
  classical
  conv_lhs => rw [← G.support_sum_monomial_coeff]
  conv_rhs => rw [← G.support_sum_monomial_coeff]
  rw [map_sum]
  exact Finset.sum_congr rfl fun c hc => rhoL_monomial_good l c _ (hG c hc)

/-- the image of `rhoL l` consists of polynomials in `(w, x_l)` -/
theorem onlyList_rhoL (l : Fin 3) (G : 𝒜) : OnlyList l (rhoL l G) := by
  classical
  intro c hc a hca
  rw [← G.support_sum_monomial_coeff, map_sum] at hc
  obtain ⟨c₀, -, hc'⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hc)
  by_cases hgood : ∀ a, c₀ (some a) ≠ 0 → listOf a = l
  · rw [rhoL_monomial_good l c₀ _ hgood] at hc'
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hc')
    exact hgood a hca
  · push_neg at hgood
    obtain ⟨b, hb, hbl⟩ := hgood
    rw [rhoL_monomial_bad l c₀ _ b hb hbl] at hc'
    simp at hc'

/-- **the list-level parametrization** (`w3-norm.tex` l.213–217): a `ℂ`-algebra map `φ : ℂ[w, x] → ℂ(w, t)` fixing `w`,
with `φ F = 0` (`F` vanishes on the image) and `F ∣ G` for every `G` in `(w, x_l)` with `φ G = 0` (the image is dense
in `{F = 0}`). Only the values of `φ` on `w` and on the variables of list `l` matter. -/
def ListParam (l : Fin 3) (F : 𝒜) : Prop :=
  ∃ (τ : Type) (φ : 𝒜 →ₐ[ℂ] FractionRing (MvPolynomial (Option τ) ℂ)),
    φ (X none) = algebraMap (MvPolynomial (Option τ) ℂ) _ (X none) ∧ φ F = 0 ∧
    ∀ G : 𝒜, OnlyList l G → φ G = 0 → F ∣ G

/-- `F(T^n, x)` is a polynomial in `(T, x_l)` -/
theorem onlyList_psi {l : Fin 3} {F : 𝒜} (hF : OnlyList l F) {n : ℕ} (hn : 0 < n) : OnlyList l (psi n F) := by
  have h : S45.HF.HomS (S45.otherVars l) 0 (coverSubst n F) :=
    S45.homS_coverSubst hn (by simp [S45.otherVars]) ((S45.onlyList_iff_homS l F).1 hF)
  exact (S45.onlyList_iff_homS l _).2 h

/-- **absolute irreducibility from the list-level parametrization**: `F(T^n, x)` is irreducible for every `n > 0` -/
theorem irreducible_substTQ_of_listParam {l : Fin 3} {F : 𝒜} (hF0 : F ≠ 0) (hFl : OnlyList l F)
    (h : ListParam l F) (n : ℕ) (hn : 0 < n) : Irreducible (substTQ n F) := by
  obtain ⟨τ, φ, hφT, hφF, hD⟩ := h
  have hpF0 : psi n F ≠ 0 := fun h => hF0 (psi_injective hn (h.trans (map_zero _).symm))
  have hdiv : ∀ A B : 𝒜, psi n F = A * B → rhoL l A = A ∧ rhoL l B = B := by
    intro A B hAB
    have hh := (S45.onlyList_iff_homS l _).1 (onlyList_psi hFl hn)
    obtain ⟨δ, hδ, hA⟩ := S45.HF.homS_of_dvd hpF0 hh ⟨B, hAB⟩
    obtain ⟨δ', hδ', hB⟩ := S45.HF.homS_of_dvd hpF0 hh ⟨A, by rw [hAB, mul_comm]⟩
    obtain rfl := Nat.le_zero.1 hδ
    obtain rfl := Nat.le_zero.1 hδ'
    exact ⟨rhoL_of_onlyList ((S45.onlyList_iff_homS l _).2 hA),
      rhoL_of_onlyList ((S45.onlyList_iff_homS l _).2 hB)⟩
  have hD' : ∀ G : 𝒜, φ (rhoL l G) = 0 → F ∣ rhoL l G := fun G hG => hD _ (onlyList_rhoL l G) hG
  exact irreducible_psi_of_listParam (rhoL l) (rhoL_none l) (rhoL_psi l) F hF0 φ hφT hφF hD' n hn hdiv

/-- **named input (the geometric half of `prop:w3-sep`'s absolute irreducibility, list-level form)**: at every active
orbit some `QCoverData` whose `F_l` have a list-level rational parametrization (`ListParam`) -/
def CoverFieldListParam : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∃ q : QB.QCoverData QM.T S3.f, ∀ l : Fin 3, ListParam l (q.cd.F l)

/-- `QD3.CoverFieldParam` gives the list-level form (restrict the density clause to `(w, x_l)`) -/
theorem coverFieldListParam_of_param (h : CoverFieldParam) : CoverFieldListParam := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨q, hq⟩ := h QM S3 ED Δ hΔ
  refine ⟨q, fun l => ?_⟩
  obtain ⟨τ, φ, hφT, hker⟩ := hq l
  have hmem : ∀ G, φ G = 0 ↔ q.cd.F l ∣ G := fun G => by
    rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker]; rfl
  exact ⟨τ, φ, hφT, (hmem _).2 dvd_rfl, fun G _ hG => (hmem G).1 hG⟩

/-- **`CoverFieldAbs` from the list-level parametrization** -/
theorem coverFieldAbs_of_listParam (h : CoverFieldListParam) : CoverFieldAbs := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨q, hq⟩ := h QM S3 ED Δ hΔ
  exact ⟨q, fun l n hn =>
    irreducible_substTQ_of_listParam (q.cd.F_irr l).ne_zero (q.cd.F_list l) (hq l) n hn⟩

end Circle.CP
