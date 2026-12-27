import Mathlib

/-!
# QD/QD2Descent — common factors under the substitution `z = T^Q`

The step "Divisibility" of `lem:w3-norm` (`w3-norm.tex` l.123–129) uses: *the Plücker vector of `𝒰` stays primitive after
the substitution `z = T^Q`: a common factor over `ℂ(T)` would give, with its conjugates under `T ↦ qT`, a common factor
over `ℂ(z)`.* This file proves the polynomial form of that sentence.

* `descent` (over any domain `B` that is a `ℂ`-algebra and a UFD, in `B[T]`): a common divisor `m` of the
  `expand Q (P κ)` divides `T^j · expand Q G₂` for a common divisor `G₂` of the `P κ`. Proof: the gcd `G` of the
  `expand Q (P κ)` is semi-invariant under `T ↦ ζT` (`ζ` a primitive `Q`-th root of one), so its exponents are
  congruent mod `Q`; `G = T^j · expand Q G₂`; and `G₂ ∣ P κ` because a quotient of `T ↦ ζT`-invariant polynomials is
  invariant.
-/

open Polynomial

noncomputable section

namespace Circle.QD2

section Rot

variable {B : Type*} [CommRing B] [Algebra ℂ B]

/-- `T ↦ ζ T` -/
def rot (ζ : ℂ) : B[X] →+* B[X] := Polynomial.compRingHom (C (algebraMap ℂ B ζ) * X)

theorem coeff_rot (ζ : ℂ) (f : B[X]) (n : ℕ) :
    (rot ζ f).coeff n = f.coeff n * (algebraMap ℂ B ζ) ^ n := by
  simp [rot, Polynomial.comp_C_mul_X_coeff]

theorem rot_rot (ζ ξ : ℂ) (f : B[X]) : rot ζ (rot ξ f) = rot (ξ * ζ) f := by
  ext n
  simp only [coeff_rot, map_mul, mul_pow]
  ring

theorem rot_one (f : B[X]) : rot (1 : ℂ) f = f := by
  ext n; simp [coeff_rot]

theorem rot_expand {ζ : ℂ} {Q : ℕ} (hQ : 0 < Q) (hζ : ζ ^ Q = 1) (g : B[X]) :
    rot ζ (expand B Q g) = expand B Q g := by
  ext n
  rw [coeff_rot, coeff_expand hQ]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [pow_mul, ← map_pow, hζ, map_one, one_pow, mul_one]
  · rw [zero_mul]

end Rot

section Expand

variable {B : Type*} [CommRing B]

/-- a polynomial whose exponents are all multiples of `Q` is an expansion -/
theorem eq_expand_of_coeff {Q : ℕ} (hQ : 0 < Q) {f : B[X]} (hf : ∀ n, ¬ Q ∣ n → f.coeff n = 0) :
    f = expand B Q (contract Q f) := by
  ext n
  rw [coeff_expand hQ]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_contract (Nat.pos_iff_ne_zero.1 hQ), Nat.mul_div_cancel_left _ hQ, mul_comm]
  · exact hf n h

end Expand

section Descent

variable {B : Type*} [CommRing B] [IsDomain B] [Algebra ℂ B] [UniqueFactorizationMonoid B]

/-- a gcd of a finite family -/
theorem exists_gcd_family {α : Type*} [CommMonoidWithZero α] [UniqueFactorizationMonoid α]
    {ι : Type*} (s : Finset ι) (F : ι → α) :
    ∃ G : α, (∀ κ ∈ s, G ∣ F κ) ∧ ∀ d : α, (∀ κ ∈ s, d ∣ F κ) → d ∣ G := by
  classical
  let _ := UniqueFactorizationMonoid.toGCDMonoid α
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun d _ => dvd_zero d⟩
  | insert a s ha ih =>
    obtain ⟨G, hG, hG'⟩ := ih
    refine ⟨gcd (F a) G, fun κ hκ => ?_, fun d hd => ?_⟩
    · rcases Finset.mem_insert.1 hκ with rfl | hκ
      · exact gcd_dvd_left _ _
      · exact (gcd_dvd_right _ _).trans (hG κ hκ)
    · exact dvd_gcd (hd a (Finset.mem_insert_self _ _))
        (hG' d fun κ hκ => hd κ (Finset.mem_insert_of_mem hκ))

omit [UniqueFactorizationMonoid B] in
theorem algebraMap_pow_inj {ζ : ℂ} {Q : ℕ} (hQ : 0 < Q) (hζ : IsPrimitiveRoot ζ Q) {n n' : ℕ}
    (h : (algebraMap ℂ B ζ) ^ n = (algebraMap ℂ B ζ) ^ n') : n % Q = n' % Q := by
  rw [← map_pow, ← map_pow] at h
  have h' : ζ ^ n = ζ ^ n' := (algebraMap ℂ B).injective h
  have ho := hζ.eq_orderOf
  refine hζ.pow_inj (Nat.mod_lt _ hQ) (Nat.mod_lt _ hQ) ?_
  rw [ho, pow_mod_orderOf, pow_mod_orderOf]
  exact h'

omit [UniqueFactorizationMonoid B] in
/-- a polynomial fixed by `T ↦ ζT` (`ζ` primitive of order `Q`) has exponents in `Qℕ` -/
theorem coeff_eq_zero_of_rot_eq {ζ : ℂ} {Q : ℕ} (hQ : 0 < Q) (hζ : IsPrimitiveRoot ζ Q) {f : B[X]} (hf : rot ζ f = f)
    (n : ℕ) (hn : ¬ Q ∣ n) : f.coeff n = 0 := by
  have h := congrArg (fun g => g.coeff n) hf
  simp only [coeff_rot] at h
  by_contra h0
  have h1 : (algebraMap ℂ B ζ) ^ n = (algebraMap ℂ B ζ) ^ 0 := by
    rw [pow_zero]
    have : f.coeff n * ((algebraMap ℂ B ζ) ^ n - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd h2 h0
    · exact sub_eq_zero.1 h2
  have := algebraMap_pow_inj (B := B) hQ hζ h1
  rw [Nat.zero_mod] at this
  exact hn (Nat.dvd_of_mod_eq_zero this)

/-- **descent of common divisors along `z = T^Q`** -/
theorem descent {ι : Type*} [Fintype ι] (P : ι → B[X]) (hP : ∃ κ, P κ ≠ 0) {Q : ℕ} (hQ : 0 < Q)
    (m : B[X]) (hm : ∀ κ, m ∣ expand B Q (P κ)) :
    ∃ (G₂ : B[X]) (j : ℕ), (∀ κ, G₂ ∣ P κ) ∧ m ∣ X ^ j * expand B Q G₂ := by
  classical
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / Q)
  have hζ : IsPrimitiveRoot ζ Q := Complex.isPrimitiveRoot_exp Q (Nat.pos_iff_ne_zero.1 hQ)
  have hζQ : ζ ^ Q = 1 := hζ.pow_eq_one
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (Nat.pos_iff_ne_zero.1 hQ)
  set F : ι → B[X] := fun κ => expand B Q (P κ)
  obtain ⟨G, hG, hG'⟩ := exists_gcd_family Finset.univ F
  have hGd : ∀ κ, G ∣ F κ := fun κ => hG κ (Finset.mem_univ κ)
  have hGu : ∀ d, (∀ κ, d ∣ F κ) → d ∣ G := fun d hd => hG' d fun κ _ => hd κ
  obtain ⟨κ₀, hκ₀⟩ := hP
  have hF0 : F κ₀ ≠ 0 := by
    intro h; exact hκ₀ (Polynomial.expand_injective hQ (by rw [map_zero]; exact h))
  have hG0 : G ≠ 0 := by rintro rfl; exact hF0 (zero_dvd_iff.1 (hGd κ₀))
  have hrotF : ∀ ξ : ℂ, ξ ^ Q = 1 → ∀ κ, rot ξ (F κ) = F κ := fun ξ hξ κ => rot_expand hQ hξ _
  -- `rot ζ G` is associated to `G`
  have h1 : rot ζ G ∣ G := hGu _ fun κ => by
    rw [← hrotF ζ hζQ κ]; exact map_dvd (rot ζ) (hGd κ)
  have h2 : G ∣ rot ζ G := by
    have hζ' : ζ⁻¹ ^ Q = 1 := by rw [inv_pow, hζQ, inv_one]
    have : rot ζ⁻¹ G ∣ G := hGu _ fun κ => by
      rw [← hrotF ζ⁻¹ hζ' κ]; exact map_dvd (rot ζ⁻¹) (hGd κ)
    have := map_dvd (rot ζ) this
    rwa [rot_rot, inv_mul_cancel₀ hζ0, rot_one] at this
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd h2 h1
  -- `rot ζ G = G * u`, `u` a unit of `B[X]`, i.e. a constant
  obtain ⟨u₀, hu₀, hu₀'⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have hcoef : ∀ n, G.coeff n * (algebraMap ℂ B ζ) ^ n = G.coeff n * u₀ := by
    intro n
    have := congrArg (fun g => g.coeff n) hu
    simp only [coeff_rot] at this
    rw [← this, ← hu₀', Polynomial.coeff_mul_C]
  have hsupp : ∀ n n', G.coeff n ≠ 0 → G.coeff n' ≠ 0 → n % Q = n' % Q := by
    intro n n' hn hn'
    refine algebraMap_pow_inj (B := B) hQ hζ ?_
    have e1 := hcoef n
    have e2 := hcoef n'
    rw [mul_right_injective₀ hn |>.eq_iff] at e1
    rw [mul_right_injective₀ hn' |>.eq_iff] at e2
    rw [e1, e2]
  -- `G = T^j · G₁`, exponents of `G₁` in `Qℕ`
  set j := G.natTrailingDegree
  have hj : G.coeff j ≠ 0 := by
    rw [← Polynomial.trailingCoeff]; exact mt Polynomial.trailingCoeff_eq_zero.1 hG0
  have hXj : X ^ j ∣ G := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨G₁, hG₁⟩ := hXj
  have hG₁c : ∀ n, G₁.coeff n = G.coeff (n + j) := by
    intro n; rw [hG₁, Polynomial.coeff_X_pow_mul]
  have hG₁e : ∀ n, ¬ Q ∣ n → G₁.coeff n = 0 := by
    intro n hn
    rw [hG₁c]
    by_contra h0
    have h3 : n + j ≡ 0 + j [MOD Q] := by rw [zero_add]; exact hsupp _ _ h0 hj
    exact hn ((Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_right_cancel' j h3))
  set G₂ := contract Q G₁
  have hG₁₂ : G₁ = expand B Q G₂ := eq_expand_of_coeff hQ hG₁e
  have hG₂0 : G₂ ≠ 0 := by
    rintro h; apply hG0; rw [hG₁, hG₁₂, h, map_zero, mul_zero]
  have hexp0 : expand B Q G₂ ≠ 0 := fun h => hG₂0 (Polynomial.expand_injective hQ (by rw [map_zero]; exact h))
  refine ⟨G₂, j, fun κ => ?_, ?_⟩
  · -- `F κ = expand G₂ · q'` with `q'` invariant, hence an expansion
    obtain ⟨q, hq⟩ := hGd κ
    set q' := X ^ j * q
    have hFq : F κ = expand B Q G₂ * q' := by
      rw [hq, hG₁, hG₁₂]; simp only [q']; ring
    have hrq : rot ζ q' = q' := by
      have := hrotF ζ hζQ κ
      rw [hFq, map_mul, rot_expand hQ hζQ] at this
      exact mul_left_cancel₀ hexp0 this
    have hq'e : q' = expand B Q (contract Q q') :=
      eq_expand_of_coeff hQ (coeff_eq_zero_of_rot_eq hQ hζ hrq)
    refine ⟨contract Q q', Polynomial.expand_injective hQ ?_⟩
    rw [map_mul, ← hq'e]
    exact hFq
  · rw [← hG₁₂, ← hG₁]
    exact hGu m hm
end Descent

section UFD

/-- **divisibility against a family without common prime factor** (in a UFD): if `a ∣ c κ · e` for every `κ` and
every prime factor of `a` misses some `c κ`, then `a ∣ e` -/
theorem dvd_of_dvd_mul_family {α : Type*} [CommMonoidWithZero α] [UniqueFactorizationMonoid α]
    {ι : Type*} (c : ι → α) {a e : α} (ha : a ≠ 0)
    (hp : ∀ π : α, Prime π → π ∣ a → ∃ κ, ¬ π ∣ c κ) (h : ∀ κ, a ∣ c κ * e) : a ∣ e := by
  induction a using UniqueFactorizationMonoid.induction_on_prime generalizing e with
  | h₁ => exact absurd rfl ha
  | h₂ x hx => exact hx.dvd
  | h₃ a π ha0 hπ ih =>
    obtain ⟨κ₀, hκ₀⟩ := hp π hπ (dvd_mul_right π a)
    have hπe : π ∣ e := by
      rcases hπ.dvd_or_dvd ((dvd_mul_right π a).trans (h κ₀)) with h1 | h1
      · exact absurd h1 hκ₀
      · exact h1
    obtain ⟨e', rfl⟩ := hπe
    refine mul_dvd_mul_left π (ih ha0 (fun π' hπ' h' => hp π' hπ' (h'.trans (dvd_mul_left a π))) fun κ => ?_)
    have := h κ
    rw [mul_left_comm] at this
    exact (mul_dvd_mul_iff_left hπ.ne_zero).1 this

end UFD

section XFree

open MvPolynomial

variable {σ : Type*}

local notation "A" => MvPolynomial (Option σ) ℂ
local notation "B" => MvPolynomial σ ℂ

/-- `z ↦ T^Q` (as `substTQ`) -/
def psi (Q : ℕ) : A →ₐ[ℂ] A :=
  aeval fun o => Option.elim o (MvPolynomial.X none ^ Q) (fun a => MvPolynomial.X (some a))

/-- `f` involves no `x`-variable -/
def XFree (f : A) : Prop := ∀ a : σ, some a ∉ f.vars

theorem psi_optionEquivLeft (Q : ℕ) (f : A) :
    optionEquivLeft ℂ σ (psi Q f) = expand B Q (optionEquivLeft ℂ σ f) := by
  have : ((optionEquivLeft ℂ σ).toAlgHom.comp (psi Q)) =
      ((expand B Q).restrictScalars ℂ).comp (optionEquivLeft ℂ σ).toAlgHom := by
    apply MvPolynomial.algHom_ext
    rintro (_ | a)
    · simp [psi, optionEquivLeft_X_none]
    · simp [psi, optionEquivLeft_X_some]
  exact congrArg (fun φ => φ f) this

theorem xfree_of_dvd {d f : A} (hf : XFree f) (hf0 : f ≠ 0) (h : d ∣ f) : XFree d := by
  obtain ⟨q, rfl⟩ := h
  have hd0 : d ≠ 0 := by rintro rfl; exact hf0 (zero_mul q)
  have hq0 : q ≠ 0 := by rintro rfl; exact hf0 (mul_zero d)
  intro a ha
  apply hf a
  rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq hd0 hq0]
  rw [mem_vars_iff_degreeOf_ne_zero] at ha
  omega

theorem xfree_mul {f g : A} (hf : XFree f) (hg : XFree g) : XFree (f * g) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (vars_mul f g ha) with h | h
  · exact hf a h
  · exact hg a h

theorem xfree_X_none_pow (j : ℕ) : XFree (MvPolynomial.X none ^ j : A) := by
  intro a ha
  have := vars_pow (MvPolynomial.X none : A) j ha
  rw [vars_X] at this
  simp at this

theorem xfree_psi (Q : ℕ) {g : A} (hg : XFree g) : XFree (psi Q g) := by
  classical
  intro a ha
  have := vars_aeval _ g ha
  obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.1 this
  rcases i with _ | b
  · have := vars_pow (MvPolynomial.X none : A) Q hai
    rw [vars_X] at this
    simp at this
  · exact hg b hi

/-- the coefficients of an `x`-free polynomial (as a polynomial in `z` over `ℂ[x]`) are constants -/
theorem coeff_optionEquivLeft_of_xfree {f : A} (hf : XFree f) (n : ℕ) :
    (optionEquivLeft ℂ σ f).coeff n = MvPolynomial.C (((optionEquivLeft ℂ σ f).coeff n).coeff 0) := by
  classical
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · rw [hm]
  · by_contra hne
    have hmem : m ∈ ((optionEquivLeft ℂ σ f).coeff n).support := mem_support_iff.2 hne
    rw [mem_support_coeff_optionEquivLeft] at hmem
    obtain ⟨a, ha⟩ : ∃ a, m a ≠ 0 := by
      by_contra h; push Not at h; exact hm (Finsupp.ext fun a => (h a).symm ▸ rfl)
    apply hf a
    rw [mem_vars_iff_mem_support]
    exact ⟨_, hmem, by simpa using ha⟩

/-- **prime factors of `L(T^Q, x)` involve `x`** when `L` is Laurent-primitive -/
theorem isUnit_of_dvd_psi_of_xfree {Q : ℕ} (hQ : 0 < Q) {L π : A}
    (hL1 : ¬ MvPolynomial.X none ∣ L)
    (hL2 : ∀ c : ℂ, c ≠ 0 → ¬ (MvPolynomial.X none - MvPolynomial.C c ∣ L))
    (hπ : π ∣ psi Q L) (hx : XFree π) : IsUnit π := by
  classical
  set e := optionEquivLeft ℂ σ
  have hL0 : L ≠ 0 := by rintro rfl; exact hL1 (dvd_zero _)
  have hψ0 : psi Q L ≠ 0 := by
    intro h
    apply hL0
    apply e.injective
    rw [map_zero]
    apply Polynomial.expand_injective hQ
    rw [← psi_optionEquivLeft, h, map_zero, map_zero]
  have hπ0 : π ≠ 0 := by rintro rfl; exact hψ0 (zero_dvd_iff.1 hπ)
  -- `e π` is the image of a complex polynomial `p`
  set p : ℂ[X] := (e π).map (MvPolynomial.constantCoeff)
  have hp : e π = p.map (MvPolynomial.C) := by
    refine Polynomial.ext_iff.2 fun n => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_map, coeff_optionEquivLeft_of_xfree hx n]
    simp
  by_cases hdeg : p.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hdeg
    obtain ⟨c, hc⟩ := hdeg
    have hc0 : c ≠ 0 := by
      rintro rfl; apply hπ0; apply e.injective; rw [hp, ← hc]; simp
    have : IsUnit (e π) := by
      rw [hp, ← hc, Polynomial.map_C]
      exact Polynomial.isUnit_C.2 ((isUnit_iff_ne_zero.2 hc0).map MvPolynomial.C)
    exact (MulEquiv.isUnit_map e.toMulEquiv).1 this
  · exfalso
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree (fun h => hdeg (by rw [h, Polynomial.natDegree_zero]))]
      exact_mod_cast hdeg)
    have h1 : (Polynomial.X - Polynomial.C (MvPolynomial.C t) : B[X]) ∣ e (psi Q L) := by
      refine dvd_trans ?_ (map_dvd e hπ)
      rw [hp]
      have := Polynomial.map_dvd (MvPolynomial.C : ℂ →+* B) (Polynomial.dvd_iff_isRoot.2 ht)
      simpa using this
    have hroot : (e L).eval (MvPolynomial.C (t ^ Q)) = 0 := by
      have := h1
      rw [psi_optionEquivLeft, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.expand_eval] at this
      rwa [map_pow]
    have h2 : Polynomial.X - Polynomial.C (MvPolynomial.C (t ^ Q)) ∣ e L := Polynomial.dvd_iff_isRoot.2 hroot
    have key : e.symm (Polynomial.X - Polynomial.C (MvPolynomial.C (t ^ Q))) =
        MvPolynomial.X none - MvPolynomial.C (t ^ Q) := by
      simp [e, optionEquivLeft_symm_X, optionEquivLeft_symm_C_C]
    have h3 : MvPolynomial.X none - MvPolynomial.C (t ^ Q) ∣ L := by
      have := map_dvd e.symm h2
      rwa [AlgEquiv.symm_apply_apply, key] at this
    by_cases ht0 : t = 0
    · apply hL1
      rw [ht0, zero_pow (Nat.pos_iff_ne_zero.1 hQ), map_zero, sub_zero] at h3
      exact h3
    · exact hL2 _ (pow_ne_zero _ ht0) h3

theorem oEL_dvd_expand {Q : ℕ} {m f : A} (hm : m ∣ psi Q f) :
    optionEquivLeft ℂ σ m ∣ expand B Q (optionEquivLeft ℂ σ f) := by
  obtain ⟨c, hc⟩ := hm
  refine ⟨optionEquivLeft ℂ σ c, ?_⟩
  rw [← psi_optionEquivLeft, hc, map_mul]

theorem dvd_of_oEL_dvd {m f : B[X]} (hm : m ∣ f) :
    (optionEquivLeft ℂ σ).symm m ∣ (optionEquivLeft ℂ σ).symm f := by
  obtain ⟨c, hc⟩ := hm
  exact ⟨(optionEquivLeft ℂ σ).symm c, by rw [hc, map_mul]⟩

/-- **the descent in `ℂ[z,x]`**: if the common divisors of the `P κ` involve no `x`, the same holds for the
`P κ (T^Q, x)` -/
theorem xfree_of_dvd_psi_family {ι : Type*} [Fintype ι] {Q : ℕ} (hQ : 0 < Q) (P : ι → A)
    (hne : ∃ κ, P κ ≠ 0) (hP : ∀ d, (∀ κ, d ∣ P κ) → XFree d) (m : A) (hm : ∀ κ, m ∣ psi Q (P κ)) :
    XFree m := by
  obtain ⟨G₂, j, hG₂, hmG⟩ := descent (ι := ι) (fun κ => (optionEquivLeft ℂ σ (P κ) : (MvPolynomial σ ℂ)[X]))
    (by obtain ⟨κ, hκ⟩ := hne; exact ⟨κ, fun h => hκ ((optionEquivLeft ℂ σ).injective (by rw [h, map_zero]))⟩) hQ (optionEquivLeft ℂ σ m)
    (fun κ => oEL_dvd_expand (hm κ))
  have hG' : XFree ((optionEquivLeft ℂ σ).symm G₂) := hP _ fun κ => by
    have := dvd_of_oEL_dvd (hG₂ κ); rwa [AlgEquiv.symm_apply_apply] at this
  have hrel : (optionEquivLeft ℂ σ).symm (Polynomial.X ^ j * expand B Q G₂) = MvPolynomial.X none ^ j * psi Q ((optionEquivLeft ℂ σ).symm G₂) := by
    apply (optionEquivLeft ℂ σ).injective
    simp only [AlgEquiv.apply_symm_apply, map_mul, map_pow, optionEquivLeft_X_none, psi_optionEquivLeft]
  have hm' : m ∣ MvPolynomial.X none ^ j * psi Q ((optionEquivLeft ℂ σ).symm G₂) := by
    rw [← hrel]; have := dvd_of_oEL_dvd hmG; rwa [AlgEquiv.symm_apply_apply] at this
  by_cases h0 : (optionEquivLeft ℂ σ).symm G₂ = 0
  · -- then every `P κ = 0`
    exfalso
    obtain ⟨κ, hκ⟩ := hne
    have := hG₂ κ
    have hG0 : G₂ = 0 := by
      have := congrArg (optionEquivLeft ℂ σ) h0; rwa [AlgEquiv.apply_symm_apply, map_zero] at this
    rw [hG0, zero_dvd_iff] at this
    exact hκ ((optionEquivLeft ℂ σ).injective (by rw [this, map_zero]))
  · refine xfree_of_dvd (xfree_mul (xfree_X_none_pow j) (xfree_psi Q hG')) ?_ hm'
    refine mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) ?_
    intro h
    apply h0
    apply (optionEquivLeft ℂ σ).injective
    apply Polynomial.expand_injective hQ
    rw [← psi_optionEquivLeft, h, map_zero, map_zero]

end XFree

end Circle.QD2
