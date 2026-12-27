import P.S45.SepLocal
import P.S45.CoverGrid
import P.S45.GalCanon
import P.S45.NilRed
import P.S45.IntegralLam
import P.S45.PadicExist

/-!
# S45/SepB — `SepBQ` (`prop:w2-sep` (b)) from the source statements it rests on

Source: w2-a7.tex l.748–751 (statement of `prop:w2-sep` (b)), l.771–783 (proof). `SepBQ` (`S45/CoverGrid`) asks
for `𝒟 ≠ 0` containing every irreducible factor of `A'·B`, with `Λ = normDown d 𝒟` Laurent-primitive, its
irreducible factors tangent, and `Λ ∣ N(Y)` for every positive field `Y` at every large order.

`SepSource` collects what the proof of (b) uses, each with its place in the source:

* `AF`, `hS`, `hi`, `hii`, `hiii` — the distinguished active form `ℓ = λ_{s₀}`, `S_* = S_ℓ`, and the logarithmic
  equations (eq:w2-log) (B4.4 `logEquations`; proved from the chart inputs as
  `logEquations_of_chart`, `S45/DistLogEq`);
* `d`, `w`, `hw`, `e`, `τ`, `τw`, `τc` — `prop:w2-cover` (l.645–690): `z = w^d`, `d = |Δ|`, with the Galois
  action `w ↦ ζ^j w` matching `Δ` (l.635–640: "`𝕃` has the same stabilizer as `λ`, `[𝕃 : ℂ(z)] = |Δ| = d`");
* `Num`, `Den`, `rat`, `cop` — l.746–747: "the distinguished scalar `S_*` is rational in `(w, x)`" (in lowest terms);
* `pol` — `prop:w2-mixed` (l.590–594, 632–640): `λ(g) ∈ 𝕃[x]` for polynomial kernel fields, in the form
  `ℓ(Y) = P(w, x)`, `P ∈ ℂ[w,x]` (polynomial in `w`: `ℓ(Y)` is integral over `ℂ[z,x]`, `hint_of`, and `ℂ[w,x]`
  is integrally closed);
* `F`, `sepA` — `prop:w2-sep` (a) (l.753–755): `F_i(w, x_i − g_i/γ_i) = 0` for `g ∈ G`, `γ_i = α_i(g) ≠ 0`.

`sepBQ_of`: `SepBQ` for any `A'`, `B` whose irreducible factors divide `Num·Den`, involve `x` and do not divide
any `F_i` (the source's `𝒟` is the reduced product of the factors of `S_*` other than the `F_i`).
Proof: `𝒟` = squarefree radical of `A'B`; at every extension `v` of the `p`-adic order (`p ∣ Λ`) the center `D'`
of `v` on `ℂ[w,x]` (`S45/SepCenter`) is a factor of `𝒟` for some conjugate `v ∘ τ_j`, and `S45/SepLocal` gives
tangency and `D' ∣ ℓ(Y)`; the product over the conjugates gives `v(N(Y)) ≤ v(Λ)`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-! ### Squarefree radical -/

theorem exists_rad {f : Pwx m₁ m₂ m₃} (hf : f ≠ 0) :
    ∃ r : Pwx m₁ m₂ m₃, r ≠ 0 ∧ Squarefree r ∧ ∀ p, Irreducible p → (p ∣ r ↔ p ∣ f) := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hf
  | h₂ x hx =>
    refine ⟨1, one_ne_zero, squarefree_one, fun p hp => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact absurd (isUnit_of_dvd_one h) hp.not_isUnit
    · exact absurd (isUnit_of_dvd_unit h hx) hp.not_isUnit
  | h₃ a q ha hq ih =>
    obtain ⟨r, hr0, hrs, hr⟩ := ih (right_ne_zero_of_mul hf)
    by_cases hqr : q ∣ r
    · refine ⟨r, hr0, hrs, fun p hp => ⟨fun h => dvd_mul_of_dvd_right ((hr p hp).1 h) _, fun h => ?_⟩⟩
      rcases hp.prime.dvd_or_dvd h with h | h
      · exact (hp.associated_of_dvd hq.irreducible h).dvd.trans hqr
      · exact (hr p hp).2 h
    · refine ⟨r * q, mul_ne_zero hr0 hq.ne_zero, ?_, fun p hp => ?_⟩
      · rw [squarefree_mul_iff]
        refine ⟨fun x hxr hxq => ?_, hrs, hq.irreducible.squarefree⟩
        rcases hq.irreducible.dvd_iff.1 hxq with hx | hx
        · exact hx
        · exact absurd (hx.dvd.trans hxr) hqr
      · constructor
        · intro h
          rcases hp.prime.dvd_or_dvd h with h | h
          · exact dvd_mul_of_dvd_right ((hr p hp).1 h) _
          · exact h.mul_right _
        · intro h
          rcases hp.prime.dvd_or_dvd h with h | h
          · exact h.mul_left _
          · exact ((hr p hp).2 h).mul_right _

/-! ### `atVal` and primitivity of the norm -/

theorem atVal_rot (c ζ : ℂ) (f : Pwx m₁ m₂ m₃) : atVal c (rot ζ f) = atVal (ζ * c) f := by
  unfold rot
  rw [aeval_hom', alg_apply_eq_aeval (atVal (ζ * c)) f]
  refine congrArg (fun g => aeval g f) (funext fun o => ?_)
  rcases o with _ | a
  · simp [atVal, mul_comm]
  · simp

theorem dvd_iff_atVal (c : ℂ) (f : Pwx m₁ m₂ m₃) :
    (X none - C c : Pwx m₁ m₂ m₃) ∣ f ↔ atVal c f = 0 := by
  constructor
  · exact atVal_eq_zero_of_dvd
  · intro h
    have := sub_atVal_dvd c f
    rwa [h, map_zero, sub_zero] at this

theorem atVal_ne_of_factors {f : Pwx m₁ m₂ m₃} (hf : f ≠ 0)
    (hx : ∀ q, Irreducible q → q ∣ f → InvolvesX q) (c : ℂ) : atVal c f ≠ 0 := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hf
  | h₂ x hu => exact (hu.map (atVal c)).ne_zero
  | h₃ a q ha hq ih =>
    rw [map_mul]
    refine mul_ne_zero ?_ (ih (right_ne_zero_of_mul hf) fun r hr hra => hx r hr (dvd_mul_of_dvd_right hra _))
    have hqp := laurentPrimitive_of_irreducible hq.irreducible (hx q hq.irreducible (dvd_mul_right _ _))
    intro h0
    have hd := (dvd_iff_atVal c q).2 h0
    by_cases hc : c = 0
    · subst hc; exact hqp.1 (by simpa using hd)
    · exact hqp.2 c hc hd

/-- **`Λ = normDown d 𝒟` is Laurent-primitive** when the factors of `𝒟` involve `x` -/
theorem normDown_prim {d : ℕ} (hd : 0 < d) {𝒟 : Pwx m₁ m₂ m₃} (h0 : 𝒟 ≠ 0)
    (hx : ∀ q, Irreducible q → q ∣ 𝒟 → InvolvesX q) : LaurentPrimitive (normDown d 𝒟) := by
  have key : ∀ c : ℂ, ¬ (X none - C c : Pwx m₁ m₂ m₃) ∣ normDown d 𝒟 := by
    intro c hdvd
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hd
    have h1 : atVal c' (coverSubst d (normDown d 𝒟)) = 0 := by
      rw [atVal_coverSubst, hc']; exact (dvd_iff_atVal c _).1 hdvd
    rw [coverSubst_normDown hd, map_prod] at h1
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 h1
    rw [atVal_rot] at hj
    exact atVal_ne_of_factors h0 hx _ hj
  refine ⟨fun h => key 0 (by simpa using h), fun c _ => key c⟩

/-! ### Derivatives commute with the cover substitution -/

theorem pderiv_coverSubst (d : ℕ) (a : Idx m₁ m₂ m₃) (f : Pwx m₁ m₂ m₃) :
    pderiv (some a) (coverSubst d f) = coverSubst d (pderiv (some a) f) := by
  rw [← coverHom_apply, ← coverHom_apply]
  induction f using MvPolynomial.induction_on with
  | C c => simp [coverHom]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p o hp =>
    rw [map_mul, Derivation.leibniz, hp, (pderiv (some a)).leibniz]
    simp only [smul_eq_mul]
    rw [map_add, map_mul, map_mul]
    rcases o with _ | b
    · have h1 : coverHom d (X none : Pwx m₁ m₂ m₃) = X none ^ d := by simp [coverHom]
      rw [h1, Derivation.leibniz_pow, pderiv_X_of_ne (Option.some_ne_none a).symm]
      simp
    · have h1 : coverHom d (X (some b) : Pwx m₁ m₂ m₃) = X (some b) := by simp [coverHom]
      rw [h1, pderiv_X]
      simp only [Pi.single_apply]
      split_ifs <;> simp [coverHom]

/-! ### Conjugate valuations -/

theorem isPadicExt_comap {p : Pwx m₁ m₂ m₃} {v : Valuation 𝕂 Γq} (hv : IsPadicExt p v)
    (σ : Gal m₁ m₂ m₃) : IsPadicExt p (v.comap (σ : 𝕂 →+* 𝕂)) := by
  intro r n hr hpr
  rw [Valuation.comap_apply]
  have : (σ : 𝕂 →+* 𝕂) (polyBar (p ^ n * r)) = polyBar (p ^ n * r) := σ.commutes _
  rw [this]; exact hv r n hr hpr

/-! ### Divisibility from valuations -/

theorem pow_dvd_of_mul {r q : Pwx m₁ m₂ m₃} (hr : Prime r) (hrq : ¬ r ∣ q) :
    ∀ (n : ℕ) (P : Pwx m₁ m₂ m₃), r ^ n ∣ q * P → r ^ n ∣ P := by
  intro n
  induction n with
  | zero => intro P _; simp
  | succ n ih =>
    intro P h
    have h1 : r ∣ q * P := (dvd_pow_self r n.succ_ne_zero).trans h
    obtain ⟨P', rfl⟩ := (hr.dvd_or_dvd h1).resolve_left hrq
    rw [pow_succ']
    refine mul_dvd_mul_left r (ih P' ?_)
    rw [pow_succ', show q * (r * P') = r * (q * P') by ring] at h
    exact (mul_dvd_mul_iff_left hr.ne_zero).1 h

theorem dvd_of_pow_dvd {L P : Pwx m₁ m₂ m₃} (hL : L ≠ 0)
    (h : ∀ p, Irreducible p → ∀ n : ℕ, p ^ n ∣ L → p ^ n ∣ P) : L ∣ P := by
  induction L using UniqueFactorizationMonoid.induction_on_prime generalizing P with
  | h₁ => exact absurd rfl hL
  | h₂ x hu => exact hu.dvd
  | h₃ a q ha hq ih =>
    have hqP : q ∣ P := by simpa using h q hq.irreducible 1 (by simpa using dvd_mul_right q a)
    obtain ⟨P', rfl⟩ := hqP
    refine mul_dvd_mul_left q (ih (right_ne_zero_of_mul hL) fun r hr n hn => ?_)
    by_cases hrq : Associated r q
    · have h1 : r ^ (n + 1) ∣ q * P' := h r hr (n + 1) (by rw [pow_succ']; exact mul_dvd_mul hrq.dvd hn)
      obtain ⟨u, hu⟩ := hrq
      have h2 : r ^ n * r ∣ (↑u * P') * r := by
        rw [← pow_succ]; convert h1 using 1; rw [← hu]; ring
      exact Units.dvd_mul_left.1 ((mul_dvd_mul_iff_right hr.ne_zero).1 h2)
    · have h1 := h r hr n (dvd_mul_of_dvd_right hn q)
      refine pow_dvd_of_mul hr.prime (fun hdvd => hrq ?_) n P' h1
      rcases hq.irreducible.dvd_iff.1 hdvd with hu | hu
      · exact absurd hu hr.not_isUnit
      · exact hu.symm

theorem pow_dvd_of_v_le {p : Pwx m₁ m₂ m₃} (hp : Irreducible p) {v : Valuation 𝕂 Γq}
    (hv : IsPadicExt p v) {P : Pwx m₁ m₂ m₃} {n : ℕ} (h : v (polyBar P) ≤ expNeg n) : p ^ n ∣ P := by
  by_cases hP : P = 0
  · rw [hP]; exact dvd_zero _
  obtain ⟨k, R, hR, rfl⟩ := WfDvdMonoid.max_power_factor hP hp
  have hR0 : R ≠ 0 := by rintro rfl; simp at hP
  rw [hv R k hR0 hR, expNeg, expNeg, WithZero.coe_le_coe, Multiplicative.ofAdd_le, neg_le_neg_iff] at h
  exact (pow_dvd_pow p (by exact_mod_cast h)).mul_right _

theorem v_le_expNeg_of_pow_dvd {p : Pwx m₁ m₂ m₃} (hp : Irreducible p) {v : Valuation 𝕂 Γq}
    (hv : IsPadicExt p v) {L : Pwx m₁ m₂ m₃} {n : ℕ} (h : p ^ n ∣ L) : v (polyBar L) ≤ expNeg n := by
  obtain ⟨M, rfl⟩ := h
  rw [polyBar_mul', map_mul, polyBar_pow', map_pow, v_polyBar_D hp hv]
  have hM := v_polyBar_le_one hp hv M
  calc expNeg 1 ^ n * v (polyBar M) ≤ expNeg 1 ^ n := mul_le_of_le_one_right' hM
    _ = expNeg n := by
      rw [expNeg, expNeg, ← WithZero.coe_pow, ← ofAdd_nsmul]; congr 2; simp

/-- **`L ∣ P` from `v(P) ≤ v(L)` at every extension of every prime factor of `L`** -/
theorem dvd_of_val {L P : Pwx m₁ m₂ m₃} (hL : LaurentPrimitive L) (hL0 : L ≠ 0)
    (h : ∀ p, Irreducible p → p ∣ L → ∀ v : Valuation 𝕂 Γq, IsPadicExt p v →
      v (polyBar P) ≤ v (polyBar L)) : L ∣ P := by
  refine dvd_of_pow_dvd hL0 fun p hp n hn => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have hpL : p ∣ L := (dvd_pow_self p hn0.ne').trans hn
  obtain ⟨v, hv⟩ := exists_padicExt_D hp (involvesX_of_dvd_prim hp hL hpL)
  exact pow_dvd_of_v_le hp hv ((h p hp hpL v hv).trans (v_le_expNeg_of_pow_dvd hp hv hn))

/-! ### The source data -/

/-- **the source statements used by the proof of `prop:w2-sep` (b)** (see the module doc) -/
structure SepSource (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂) where
  /-- the distinguished active eigenform `ℓ = λ_{s₀}` and its active form (B4.3) -/
  s₀ : Fin ED.n
  hs₀ : s₀ ∈ Δ
  AF : ActiveForm ED Δ Dx s₀
  /-- (eq:w2-log): B4.4 for `AF` -/
  hS : Sval 𝕂 MM.T AF.ρ AF.nv ≠ 0
  hi : ∀ i a, listOf a = i →
    alphaLog 𝕂 MM.T AF.nv i a * Sval 𝕂 MM.T AF.ρ AF.nv = Dx a (Sval 𝕂 MM.T AF.ρ AF.nv)
  hii : ∀ i v, ∀ g ∈ Gsp ED Δ,
    ∑ a, dDir Dx v (alphaLog 𝕂 MM.T AF.nv i a) * g a +
      (∑ a, alphaLog 𝕂 MM.T AF.nv i a * v a) * (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a) = 0
  hiii : ∀ i, ∀ g ∈ kerF 𝕂 MM.T, ∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a = ED.lam s₀ g
  /-- `prop:w2-cover`: `z = w^d`, the Galois action `w ↦ ζ^j w` matching `Δ` -/
  d : ℕ
  hd : 0 < d
  w : 𝕂
  hw : w ^ d = polyBar (X none)
  e : Fin d ≃ Δ
  τ : Fin d → Gal m₁ m₂ m₃
  τw : ∀ j, τ j w = algebraMap ℂ 𝕂 (zetaPow d j) * w
  τc : ∀ j, Conj ED (τ j) s₀ (e j)
  /-- `S_*` is rational in `(w, x)`, in lowest terms -/
  Num : Pwx m₁ m₂ m₃
  Den : Pwx m₁ m₂ m₃
  Den_ne : Den ≠ 0
  rat : Sval 𝕂 MM.T AF.ρ AF.nv * evw w Den = evw w Num
  cop : ∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den
  /-- `prop:w2-mixed`: `ℓ(Y)` is a polynomial in `(w, x)` for positive fields `Y` -/
  pol : ∀ 𝒰, PosPlaneAt MM S3 ED Δ 𝒰 → ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
    (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 →
    ∃ P : Pwx m₁ m₂ m₃, ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = evw w P
  /-- `prop:w2-sep` (a): `F_i(w, x_i − g_i/γ_i) = 0` -/
  F : Fin 3 → Pwx m₁ m₂ m₃
  sepA : ∀ i, ∀ g ∈ Gsp ED Δ, ∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a ≠ 0 →
    aeval (subPt w i g (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a)) (F i) = 0

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-! ### The norms -/

theorem polyBar_normDown (src : SepSource MM S3 ED Δ Dx) (𝒟 : Pwx m₁ m₂ m₃) :
    polyBar (normDown src.d 𝒟) = ∏ j : Fin src.d, src.τ j (evw src.w 𝒟) := by
  rw [← evw_coverSubst src.hw, coverSubst_normDown src.hd, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [evw_rot, gal_evw, src.τw]

theorem norm_eq_prod (src : SepSource MM S3 ED Δ Dx) {Y : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃}
    (hY : toBar Y ∈ kerF 𝕂 MM.T) :
    ∏ s ∈ Δ, ED.lam s (toBar Y) = ∏ j : Fin src.d, src.τ j (ED.lam src.s₀ (toBar Y)) := by
  rw [← Finset.prod_coe_sort Δ, ← src.e.prod_comp]
  exact Finset.prod_congr rfl fun j _ => (conj_toBar (src.τc j) hY).symm

/-! ### The main argument -/

/-- the facts about a positive field used below -/
theorem posField_facts (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx)
    {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (h𝒰 : PosPlaneAt MM S3 ED Δ 𝒰)
    {Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hY : (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰) :
    let Yb := toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)
    Yb ∈ Gsp ED Δ ∧ Yb ∈ kerF 𝕂 MM.T ∧ (∀ {p : Pwx m₁ m₂ m₃}, Irreducible p →
      ∀ v : Valuation 𝕂 Γq, IsPadicExt p v → (∀ a c, v (Dx c (Yb a)) ≤ 1) ∧
      ∀ c : Idx m₁ m₂ m₃ → 𝕂, (∀ a, v (c a) ≤ 1) →
        (∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (∑ a, c a * g a) < 1) →
        ∃ N : ℕ, ∀ b, v (((Matrix.of fun b a => Dx b (Yb a)) ^ N).mulVec c b) < 1) := by
  intro Yb
  obtain ⟨dF, L, q₀, Q, k, η, _, -, -, -, -, h⟩ := h𝒰
  obtain ⟨-, -, -, hle, hact⟩ := h
  have hYH := hle hY
  have hker : Yb ∈ kerF 𝕂 MM.T := toBar_mem_kerF hYH
  have hne : Δ.Nonempty := by
    obtain ⟨-, -, -, -, -, -, -, horb, -, -⟩ := hΔ
    obtain ⟨s, hs⟩ := horb.1
    exact ⟨s, hs⟩
  refine ⟨kerF_le_Gsp hne hker, hker, fun {p} hp v hv => ⟨fun a c => ?_, ?_⟩⟩
  · show v (Dx c (polyBar (Y a))) ≤ 1
    rw [polyBar_pderiv Dx hDx]; exact v_polyBar_le_one hp hv _
  · exact hnil_of (gstable_of_positive hΔ) hDx hp Y
      (hJN_of ED hDx hne hYH fun t ht => lam_eq_zero_of_active ED hact hY t ht) v hv

/-- **`prop:w2-sep` (b)**: `SepBQ` from the source statements (`SepSource`) -/
theorem sepBQ_of (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx) (src : SepSource MM S3 ED Δ Dx)
    (A' B : Pwx m₁ m₂ m₃) (hAB : A' * B ≠ 0)
    (hfac : ∀ p, Irreducible p → p ∣ A' * B →
      p ∣ src.Num * src.Den ∧ InvolvesX p ∧ ∀ i, ¬ p ∣ src.F i) :
    Nonempty (SepBQ MM S3 ED Δ src.d A' B) := by
  classical
  obtain ⟨𝒟, h𝒟0, h𝒟s, h𝒟⟩ := exists_rad hAB
  have hx𝒟 : ∀ q, Irreducible q → q ∣ 𝒟 → InvolvesX q := fun q hq hqd =>
    (hfac q hq ((h𝒟 q hq).1 hqd)).2.1
  have hprim := normDown_prim src.hd h𝒟0 hx𝒟
  set L := normDown src.d 𝒟
  have hL0 : L ≠ 0 := (isNormOf_normDown src.hd 𝒟).ne_zero src.hd h𝒟0
  have hcl := galClosed_of_positive hΔ
  -- the local argument at the center of an extension `v` of the `p`-adic order
  have local_at : ∀ {p : Pwx m₁ m₂ m₃}, Irreducible p → ∀ v : Valuation 𝕂 Γq, IsPadicExt p v →
      ∀ D' : Pwx m₁ m₂ m₃, Irreducible D' → (∀ f, v (evw src.w f) < 1 ↔ D' ∣ f) → D' ∣ 𝒟 →
      (∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListW src.w D' i g) < 1) ∧
      ∀ 𝒰, PosPlaneAt MM S3 ED Δ 𝒰 → ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 → ∀ P : Pwx m₁ m₂ m₃,
        ED.lam src.s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = evw src.w P → D' ∣ P := by
    intro p hp v hv D' hD' hcen hD'𝒟
    obtain ⟨hND, hxD, hFD⟩ := hfac D' hD' ((h𝒟 D' hD').1 hD'𝒟)
    have hC : ∀ c : ℂ, v (algebraMap ℂ 𝕂 c) ≤ 1 := fun c => by
      rw [← polyBar_C']; exact v_polyBar_le_one hp hv _
    have hle := v_evw_le_one hp hv src.hd src.hw
    have key := sep_local hDx src.AF src.hS src.hi src.hii src.hiii src.hd src.hw src.Den_ne src.rat
      src.F src.sepA hC hle hD' hcen hxD hND (fun h => src.cop D' hD' h.1 h.2) hFD
    refine ⟨key.1, fun 𝒰 h𝒰 Y hY P hP => ?_⟩
    obtain ⟨hYG, hYk, hYv⟩ := posField_facts hΔ hDx h𝒰 hY
    exact key.2 _ hYG hYk (hYv hp v hv).1 P hP ((hYv hp v hv).2)
  -- squarefree: `v(𝒟) = v(D')`
  have hsq : ∀ D' : Pwx m₁ m₂ m₃, Irreducible D' → D' ∣ 𝒟 → ∃ R, 𝒟 = D' * R ∧ ¬ D' ∣ R := by
    intro D' hD' ⟨R, hR⟩
    refine ⟨R, hR, fun ⟨R', hR'⟩ => hD'.not_isUnit (h𝒟s D' ⟨R', by rw [hR, hR', mul_assoc]⟩)⟩
  -- **the key inequality**: `v(ℓ(Y)) ≤ v(𝒟(w,x))` at every extension
  have keyv : ∀ {p : Pwx m₁ m₂ m₃}, Irreducible p → ∀ v : Valuation 𝕂 Γq, IsPadicExt p v →
      ∀ 𝒰, PosPlaneAt MM S3 ED Δ 𝒰 → ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 → ∀ P : Pwx m₁ m₂ m₃,
        ED.lam src.s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = evw src.w P →
        v (evw src.w P) ≤ v (evw src.w 𝒟) := by
    intro p hp v hv 𝒰 h𝒰 Y hY P hP
    obtain ⟨D', hD', -, hcen⟩ := exists_center hp hv src.hd src.hw
    have hle := v_evw_le_one hp hv src.hd src.hw
    by_cases hD'𝒟 : D' ∣ 𝒟
    · have hDP := (local_at hp v hv D' hD' hcen hD'𝒟).2 𝒰 h𝒰 Y hY P hP
      obtain ⟨R, hR, hDR⟩ := hsq D' hD' hD'𝒟
      have hR1 : v (evw src.w R) = 1 :=
        le_antisymm (hle R) (not_lt.1 fun h => hDR ((hcen R).1 h))
      obtain ⟨P', rfl⟩ := hDP
      rw [hR, map_mul, map_mul, map_mul, map_mul, hR1, mul_one]
      exact mul_le_of_le_one_right' (hle P')
    · have h1 : v (evw src.w 𝒟) = 1 :=
        le_antisymm (hle 𝒟) (not_lt.1 fun h => hD'𝒟 ((hcen 𝒟).1 h))
      rw [h1]; exact hle P
  refine ⟨⟨𝒟, h𝒟0, fun p hp h => (h𝒟 p hp).2 h, hprim, ?_, ⟨0, fun Q _ _ => ?_⟩⟩⟩
  · -- **tangency** of the factors of `Λ`
    intro p hp hpL
    obtain ⟨v₀, hv₀⟩ := exists_padicExt_D hp (involvesX_of_dvd_prim hp hprim hpL)
    have hlt : v₀ (polyBar L) < 1 :=
      lt_of_le_of_lt (v_le_expNeg_of_pow_dvd hp hv₀ (n := 1) (by simpa using hpL)) expNeg_one_lt_one
    rw [polyBar_normDown, map_prod] at hlt
    obtain ⟨j, hj⟩ : ∃ j, v₀ (src.τ j (evw src.w 𝒟)) < 1 := by
      by_contra hne
      push_neg at hne
      have : ∏ j : Fin src.d, v₀ (src.τ j (evw src.w 𝒟)) = 1 := Finset.prod_eq_one fun j _ =>
        le_antisymm (by
          have := v_evw_le_one hp (isPadicExt_comap hv₀ (src.τ j)) src.hd src.hw 𝒟
          rwa [Valuation.comap_apply] at this) (hne j)
      rw [this] at hlt; exact lt_irrefl _ hlt
    set v₁ := v₀.comap (src.τ j : 𝕂 →+* 𝕂)
    have hv₁ : IsPadicExt p v₁ := isPadicExt_comap hv₀ (src.τ j)
    obtain ⟨D', hD', hD'p, hcen⟩ := exists_center hp hv₁ src.hd src.hw
    have hD'𝒟 : D' ∣ 𝒟 := (hcen 𝒟).1 (by rw [Valuation.comap_apply]; exact hj)
    have hloc := (local_at hp v₁ hv₁ D' hD' hcen hD'𝒟).1
    obtain ⟨R, hR⟩ := hD'p
    have hle := v_evw_le_one hp hv₁ src.hd src.hw
    refine fun v hv i => kills_transfer hcl hp hv₁ hv i fun g hg hgr => ?_
    -- `d_i p(g) = R(w,x) d_iD'(g) + D'(w,x) d_iR(g)`
    have e : dListApply p i g = evw src.w R * dListW src.w D' i g +
        evw src.w D' * dListW src.w R i g := by
      simp only [dListApply, dListW, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← evw_coverSubst src.hw, ← pderiv_coverSubst, hR, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [mul_comm]; exact IF.mul_lt_one_of_lt_le v₁ (hloc i g hg hgr) (hle R)
    · refine IF.mul_lt_one_of_lt_le v₁ ((hcen D').2 dvd_rfl) ?_
      exact Valuation.map_sum_le _ fun a _ => IF.mul_le_one_v v₁ (hle _) (hgr a)
  · -- **divisibility** `Λ ∣ N(Y)` at every order
    intro 𝒰 h𝒰 Y hY P hPN
    rw [pow_one]
    have h𝒰' := h𝒰.posPlaneAt
    obtain ⟨-, hYk, -⟩ := posField_facts hΔ hDx h𝒰' hY
    obtain ⟨PY, hPY⟩ := src.pol 𝒰 h𝒰' Y hY
    refine dvd_of_val hprim hL0 fun p hp hpL v hv => ?_
    rw [hPN, norm_eq_prod src hYk, polyBar_normDown, map_prod, map_prod]
    refine Finset.prod_le_prod' fun j _ => ?_
    have hvj := isPadicExt_comap hv (src.τ j)
    have := keyv hp _ hvj 𝒰 h𝒰' Y hY PY hPY
    rw [Valuation.comap_apply, Valuation.comap_apply, ← hPY] at this
    exact this

end Sep

end S45

end Circle
