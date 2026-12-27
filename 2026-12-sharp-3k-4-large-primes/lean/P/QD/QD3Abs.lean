import P.QD.QD2Abs

/-!
# QD/QD3Abs — absolute irreducibility of the cover polynomial from a rational parametrization

`QD2.CoverFieldAbs` (the corrected form of the absolute irreducibility of `prop:w3-sep`, `w3-norm.tex` l.202–203):
the field `cover` with `F_l(T^n, x)` irreducible for every `n > 0`. The source's proof (l.213–221) has two halves:

* geometric (l.213–217): `F_i(w,·)` vanishes on `L_i ∩ ker n_i` (proof of `prop:w2-sep` (a)), which has a basis rational
  in `(w,x)` (`lem:w2-dual`); a combination with indeterminate coefficients `θ` is a rational map with image dense in
  `{F_i = 0}`, i.e. `ℂ(w)[x_i]/(F_i)` embeds into the purely transcendental `ℂ(w)(x,θ)`;
* algebraic (l.217–221): such an embedding makes `F_i` irreducible over `\overline{ℂ(w)}`.

Here the algebraic half is **proved** in the form the consumers use (irreducibility after every `w = T^n`):
**`irreducible_psi_of_param`**: if `φ : ℂ[w, y] → ℂ(w, t)` (`t` any family of variables, `w ↦ w`) has kernel `(F)`,
then `F(T^n, y)` is irreducible for every `n > 0`. Proof: `φ_n(G) = Σ_k T^k ψ_n(φ(G_k))` for `G = Σ_{k<n} T^k G_k(T^n,·)`,
and `1, T, …, T^{n−1}` are independent over `ψ_n(ℂ(w,t)) = ℂ(T^n, t)` (`sum_psiK_eq_zero`), so `ker φ_n = (F(T^n,·))`,
a prime ideal (kernel to a field).

The geometric half is the named input **`CoverFieldParam`**; `coverFieldAbs_of_param : CoverFieldParam → CoverFieldAbs`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD3

open QD2

section Alg

variable {σ τ : Type*}

local notation "Aσ" => MvPolynomial (Option σ) ℂ
local notation "Aτ" => MvPolynomial (Option τ) ℂ
local notation "Eτ" => FractionRing (MvPolynomial (Option τ) ℂ)
local notation "Bτ" => MvPolynomial τ ℂ
local notation "Bσ" => MvPolynomial σ ℂ

/-- every polynomial in `X` is `Σ_{k<n} X^k g_k(X^n)` -/
theorem exists_expand_decomp {B : Type*} [CommRing B] {n : ℕ} (hn : 0 < n) (p : Polynomial B) :
    ∃ g : ℕ → Polynomial B, p = ∑ k ∈ Finset.range n, Polynomial.X ^ k * Polynomial.expand B n (g k) := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨g, hg⟩ := hp
    obtain ⟨g', hg'⟩ := hq
    refine ⟨g + g', ?_⟩
    rw [hg, hg', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.add_apply, map_add, mul_add]
  | monomial m b =>
    refine ⟨fun k => if k = m % n then Polynomial.monomial (m / n) b else 0, ?_⟩
    simp only [apply_ite, map_zero, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range n) (m % n), if_pos (Finset.mem_range.2 (Nat.mod_lt m hn)),
      Polynomial.expand_monomial, Polynomial.X_pow_mul_monomial]
    rw [Nat.div_add_mod' m n]

/-- `1, X, …, X^{n−1}` are independent over `B[X^n]` -/
theorem eq_zero_of_sum_expand {B : Type*} [CommRing B] {n : ℕ} (hn : 0 < n) (a : ℕ → Polynomial B)
    (h : ∑ k ∈ Finset.range n, Polynomial.X ^ k * Polynomial.expand B n (a k) = 0) :
    ∀ k < n, a k = 0 := by
  intro k hk
  ext j
  have := congrArg (fun p : Polynomial B => p.coeff (n * j + k)) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single k] at this
  · rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_expand hn, Nat.add_sub_cancel,
      if_pos (dvd_mul_right n j), Nat.mul_div_cancel_left j hn] at this
    simpa using this
  · intro k' hk' hne
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hle
    · rw [Polynomial.coeff_expand hn, if_neg]
      rintro ⟨c, hc⟩
      have hk'n := Finset.mem_range.1 hk'
      -- `n j + k − k' = n c` with `|k − k'| < n` forces `k = k'`
      have : (n * j + k - k' : ℤ) = n * c := by push_cast [Nat.cast_sub hle] at hc ⊢; omega
      have h1 : (k : ℤ) - k' = n * (c - j) := by rw [mul_sub]; linarith
      rcases lt_trichotomy (c - j : ℤ) 0 with h2 | h2 | h2
      · nlinarith
      · rw [h2, mul_zero] at h1; exact hne (by omega)
      · nlinarith
    · rfl
  · intro h'; exact absurd (Finset.mem_range.2 hk) h'

/-- the decomposition in `ℂ[w, y]`: `G = Σ_{k<n} T^k ψ_n(G_k)` -/
theorem exists_psi_decomp {n : ℕ} (hn : 0 < n) (G : Aσ) :
    ∃ g : ℕ → Aσ, G = ∑ k ∈ Finset.range n, (X none : Aσ) ^ k * psi n (g k) := by
  obtain ⟨g, hg⟩ := exists_expand_decomp hn (optionEquivLeft ℂ σ G)
  refine ⟨fun k => (optionEquivLeft ℂ σ).symm (g k), ?_⟩
  apply (optionEquivLeft ℂ σ).injective
  rw [hg, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, optionEquivLeft_X_none, psi_optionEquivLeft, AlgEquiv.apply_symm_apply]

theorem eq_zero_of_sum_psi {n : ℕ} (hn : 0 < n) (a : ℕ → Aτ)
    (h : ∑ k ∈ Finset.range n, (X none : Aτ) ^ k * psi n (a k) = 0) : ∀ k < n, a k = 0 := by
  intro k hk
  have h' := congrArg (optionEquivLeft ℂ τ) h
  rw [map_sum, map_zero] at h'
  simp only [map_mul, map_pow, optionEquivLeft_X_none, psi_optionEquivLeft] at h'
  have := eq_zero_of_sum_expand hn _ h' k hk
  simpa using this

/-- `w ↦ T^n` on `ℂ(w, t)` -/
def psiF (n : ℕ) (hn : 0 < n) : Eτ →+* Eτ :=
  IsFractionRing.lift (A := Aτ) (g := (algebraMap Aτ Eτ).comp (psi n).toRingHom)
    ((IsFractionRing.injective Aτ Eτ).comp (psi_injective hn))

theorem psiF_algebraMap {n : ℕ} (hn : 0 < n) (f : Aτ) :
    psiF n hn (algebraMap Aτ Eτ f) = algebraMap Aτ Eτ (psi n f) := by
  rw [psiF, IsFractionRing.lift_algebraMap]
  rfl

/-- **`1, T, …, T^{n−1}` are independent over `ψ_n(ℂ(w,t))`** -/
theorem sum_psiF_eq_zero {n : ℕ} (hn : 0 < n) (e : ℕ → Eτ)
    (h : ∑ k ∈ Finset.range n, algebraMap Aτ Eτ (X none) ^ k * psiF n hn (e k) = 0) : ∀ k < n, e k = 0 := by
  classical
  obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors Aτ)
    ((Finset.range n).image e)
  have hint' : ∀ k ∈ Finset.range n, ∃ a : Aτ, algebraMap Aτ Eτ a = algebraMap Aτ Eτ b * e k := by
    intro k hk
    obtain ⟨a, ha⟩ := hint (e k) (Finset.mem_image_of_mem e hk)
    exact ⟨a, by rw [ha, Algebra.smul_def]⟩
  choose a ha using hint'
  set a' : ℕ → Aτ := fun k => if hk : k ∈ Finset.range n then a k hk else 0
  have hsum : ∑ k ∈ Finset.range n, (X none : Aτ) ^ k * psi n (a' k) = 0 := by
    apply IsFractionRing.injective Aτ Eτ
    rw [map_sum, map_zero]
    have : ∀ k ∈ Finset.range n, algebraMap Aτ Eτ ((X none : Aτ) ^ k * psi n (a' k)) =
        algebraMap Aτ Eτ (psi n b) * (algebraMap Aτ Eτ (X none) ^ k * psiF n hn (e k)) := by
      intro k hk
      rw [map_mul, map_pow, ← psiF_algebraMap hn, ← psiF_algebraMap hn]
      simp only [a', dif_pos hk, ha k hk, map_mul]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, h, mul_zero]
  intro k hk
  have h0 := eq_zero_of_sum_psi hn a' hsum k hk
  have hk' := Finset.mem_range.2 hk
  have h1 : algebraMap Aτ Eτ b * e k = 0 := by
    rw [← ha k hk']
    simp only [a', dif_pos hk'] at h0
    rw [h0, map_zero]
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd ((IsFractionRing.injective Aτ Eτ) (h2.trans (map_zero _).symm))
      (nonZeroDivisors.ne_zero hb)
  · exact h2

/-- **absolute irreducibility from a rational parametrization** (`w3-norm.tex` l.217–221): if `φ : ℂ[w, y] → ℂ(w, t)`
fixes `w` and has kernel `(F)`, then `F(T^n, y)` is irreducible for every `n > 0` -/
theorem irreducible_psi_of_param (F : Aσ) (hF : Irreducible F) (φ : Aσ →ₐ[ℂ] Eτ)
    (hφT : φ (X none) = algebraMap Aτ Eτ (X none)) (hker : RingHom.ker (φ : Aσ →+* Eτ) = Ideal.span {F})
    (n : ℕ) (hn : 0 < n) : Irreducible (psi n F) := by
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
  have hF0 : F ≠ 0 := hF.ne_zero
  have hpF0 : psi n F ≠ 0 := fun h => hF0 (psi_injective hn (h.trans (map_zero _).symm))
  -- the kernel of `φ_n`
  have hkerN : RingHom.ker φn = Ideal.span {psi n F} := by
    ext G
    rw [RingHom.mem_ker, Ideal.mem_span_singleton']
    constructor
    · intro hG
      obtain ⟨g, rfl⟩ := exists_psi_decomp hn G
      have h1 : ∑ k ∈ Finset.range n, algebraMap Aτ Eτ (X none) ^ k * psiF n hn (φ (g k)) = 0 := by
        rw [← hG, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_pow, hφn]
        simp only [φn, coe_eval₂Hom, eval₂_X, Option.elim]
      have h2 := sum_psiF_eq_zero hn _ h1
      have h3 : ∀ k, ∃ h : Aσ, k < n → h * F = g k := by
        intro k
        by_cases hk : k < n
        · have : g k ∈ RingHom.ker (φ : Aσ →+* Eτ) := (RingHom.mem_ker).2 (h2 k hk)
          rw [hker, Ideal.mem_span_singleton'] at this
          obtain ⟨h, hh⟩ := this
          exact ⟨h, fun _ => hh⟩
        · exact ⟨0, fun h => absurd h hk⟩
      choose h hh using h3
      refine ⟨∑ k ∈ Finset.range n, (X none : Aσ) ^ k * psi n (h k), ?_⟩
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← hh k (Finset.mem_range.1 hk), map_mul]
      ring
    · rintro ⟨h, rfl⟩
      rw [map_mul, hφn, show φ F = 0 from (RingHom.mem_ker).1 (hker ▸ Ideal.mem_span_singleton_self F),
        map_zero, mul_zero]
  have hprime : (Ideal.span {psi n F}).IsPrime := hkerN ▸ RingHom.ker_isPrime φn
  exact ((Ideal.span_singleton_prime hpF0).1 hprime).irreducible

end Alg

variable {m₁ m₂ m₃ : ℕ}

/-- **named input (the geometric half of `prop:w3-sep`'s absolute irreducibility, `w3-norm.tex` l.213–217)**: at every
active quarter orbit there is cover data whose distinguished factors `F_l` have a rational parametrization over
`ℂ(w)`: a `ℂ`-algebra map `φ : ℂ[w, x] → ℂ(w, t)` (`t` a family of variables; the source's `t = (x, θ)`, the map
`x_l ↦ Σ θ_k b_k(w,x)` along a basis of `L_l ∩ ker n_l` rational in `(w,x)`, the coordinates of the other lists sent to
new variables) fixing `w`, with kernel `(F_l)` (the image is dense in `{F_l = 0}` and `F_l` is irreducible) -/
def CoverFieldParam : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∃ q : QB.QCoverData QM.T S3.f, ∀ l : Fin 3, ∃ (τ : Type)
      (φ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] FractionRing (MvPolynomial (Option τ) ℂ)),
      φ (X none) = algebraMap (MvPolynomial (Option τ) ℂ) _ (X none) ∧
      RingHom.ker (φ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* FractionRing (MvPolynomial (Option τ) ℂ)) =
        Ideal.span {q.cd.F l}

/-- **`CoverFieldAbs` from the rational parametrization** -/
theorem coverFieldAbs_of_param (h : CoverFieldParam) : CoverFieldAbs := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨q, hq⟩ := h QM S3 ED Δ hΔ
  refine ⟨q, fun l n hn => ?_⟩
  obtain ⟨τ, φ, hφT, hker⟩ := hq l
  exact irreducible_psi_of_param (q.cd.F l) (q.cd.F_irr l) φ hφT hker n hn

/-- the field `cover` from the rational parametrization (with absolute irreducibility of its factors) -/
theorem coverField_of_param (h : CoverFieldParam) : QD.CoverField :=
  coverField_of_abs (coverFieldAbs_of_param h)

end Circle.QD3
