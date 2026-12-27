import P.S45.SepCenter

/-!
# S45/SepLocal — `prop:w2-sep` (b) at one valuation: `D₀` tangent and `D₀ ∣ ℓ(Y)`

Source: w2-a7.tex l.771–781 (proof of `prop:w2-sep` (b)): "Let `D₀` be a factor of `𝒟`, `q = ord_{D₀} S_*`. For
a regular section `g` of `G` with `d_iD₀(g) ≢ 0`, the order `−2` part of (eq:w2-log) gives `q d_iD₀ ≡ dD₀`,
which requires `q = 1` and `D₀` depending on list `i` only; then `γ_i` has a simple pole, `g_i/γ_i ≡ 0`, and (a)
reduced modulo `D₀` gives `D₀ ∣ F_i`, a contradiction. So `D₀` is tangent. With `g = Y`, `ℓ(Y)` is a polynomial
over `ℂ(w)` and (eq:w2-log)`·D₀` gives `J_Yᵀ d_iD₀ ≡ ℓ(Y) d_iD₀`; by nilpotence on the annihilator of the
reduced `G`, `D₀ ∣ ℓ(Y)`."

Here the valuation `v` of `K̄` has center `D'` on `ℂ[w,x]` (`v(f(w,x)) < 1 ↔ D' ∣ f`, `S45/SepCenter`), and
`S_* = Num(w,x)/Den(w,x)` with `D' ∣ Num·Den` and `D'` not dividing both (`q ≠ 0`).

* `IF.tangent_on_list` — the order `−2` part at an index `b` **on** the list: `v((q² − q) ∂_bD · d_iD(g)) < 1`
  (the case `D₀` on one list; `IF.tangent_lt_one` is the index off the list).
* `v_sub_aeval_lt` — a polynomial at two points that agree modulo the maximal ideal (the reduction of (a)).
* `logder_pow_mul` — `D · ∂(D^n U)/(D^n U) = n ∂D + D ∂U/U`.
* `sep_local` — the two conclusions at `v`: `v(d_iD'(g)) < 1` for regular `g ∈ G`, and `D' ∣ P` when
  `ℓ(Y) = P(w,x)`, `Y` a polynomial kernel field, under the nilpotence hypothesis (as in `IF`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace IF

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
variable {R : Type*} [CommRing R] [Algebra R K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (Dx : ι → Derivation R K K) (L : Finset ι) (α : ι → K) (D q : K) (dD r : ι → K)

/-- **the order `−2` part at an index `b` on the list**: `v((q² − q) ∂_bD · d_iD(g)) < 1` -/
theorem tangent_on_list (hα0 : ∀ b ∉ L, α b = 0) (hD : v D < 1) (hq : v q ≤ 1)
    (hq' : ∀ b, Dx b q = 0) (hDx : ∀ b, Dx b D = dD b) (hdD : ∀ a, v (dD a) ≤ 1)
    (hdD' : ∀ a c, v (Dx c (dD a)) ≤ 1) (hr : ∀ a, v (r a) ≤ 1)
    (hr' : ∀ a c, v (Dx c (r a)) ≤ 1) (hα : ∀ a ∈ L, D * α a = q * dD a + D * r a)
    (g : ι → K) (hg : ∀ a, v (g a) ≤ 1)
    (b : ι) (hb : b ∈ L) (hE : ∑ a, Dx b (α a) * g a + α b * ∑ a, α a * g a = 0) :
    v ((q * q - q) * dD b * ∑ a ∈ L, dD a * g a) < 1 := by
  have hsub : ∀ f : ι → K, ∑ a, α a * f a = ∑ a ∈ L, α a * f a := fun f =>
    (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hα0 a ha, zero_mul]).symm
  have hsub' : ∑ a, Dx b (α a) * g a = ∑ a ∈ L, Dx b (α a) * g a :=
    (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hα0 a ha, map_zero, zero_mul]).symm
  rw [hsub', hsub] at hE
  set X := ∑ a ∈ L, dD a * g a
  set B1 := ∑ a ∈ L, (q * Dx b (dD a) + D * Dx b (r a)) * g a
  set Rg := ∑ a ∈ L, r a * g a
  have h1 : D ^ 2 * ∑ a ∈ L, Dx b (α a) * g a = -(q * dD b * X) + D * B1 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← mul_assoc, D_sq_mul_der (Dx b) (hq' b) (hDx b) (hα a ha)]
    ring
  have h2 : D * ∑ a ∈ L, α a * g a = q * X + D * Rg := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    linear_combination g a * hα a ha
  have h3 := hα b hb
  have heq : (q * q - q) * dD b * X =
      -(D * (B1 + q * dD b * Rg + r b * (q * X + D * Rg))) := by
    have : D ^ 2 * (∑ a ∈ L, Dx b (α a) * g a + α b * ∑ a ∈ L, α a * g a) = 0 := by rw [hE, mul_zero]
    have e : D ^ 2 * (∑ a ∈ L, Dx b (α a) * g a + α b * ∑ a ∈ L, α a * g a) =
        D ^ 2 * ∑ a ∈ L, Dx b (α a) * g a + (D * α b) * (D * ∑ a ∈ L, α a * g a) := by ring
    rw [e, h1, h2, h3] at this
    linear_combination this
  rw [heq, Valuation.map_neg]
  refine mul_D_lt_one v hD ?_
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · exact Valuation.map_sum_le _ fun a _ => mul_le_one_v v (Valuation.map_add_le _
      (mul_le_one_v v hq (hdD' a b)) (mul_le_one_v v hD.le (hr' a b))) (hg a)
  · exact mul_le_one_v v (mul_le_one_v v hq (hdD b))
      (Valuation.map_sum_le _ fun a _ => mul_le_one_v v (hr a) (hg a))
  · refine mul_le_one_v v (hr b) (Valuation.map_add_le _ (mul_le_one_v v hq
      (Valuation.map_sum_le _ fun a _ => mul_le_one_v v (hdD a) (hg a))) (mul_le_one_v v hD.le
      (Valuation.map_sum_le _ fun a _ => mul_le_one_v v (hr a) (hg a))))

end IF

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-! ### Polynomials at nearby points -/

section Aeval

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Algebra ℂ K]
  (v : Valuation K Γ₀) {σ : Type*}

theorem v_aeval_le_one (hC : ∀ c : ℂ, v (algebraMap ℂ K c) ≤ 1) {P : σ → K} (hP : ∀ o, v (P o) ≤ 1)
    (F : MvPolynomial σ ℂ) : v (aeval P F) ≤ 1 := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact hC c
  | add f g hf hg => rw [map_add]; exact Valuation.map_add_le _ hf hg
  | mul_X f o hf => rw [map_mul, map_mul, aeval_X]; exact _root_.mul_le_one hf (hP o)

/-- **a polynomial at two points congruent modulo the maximal ideal** -/
theorem v_sub_aeval_lt (hC : ∀ c : ℂ, v (algebraMap ℂ K c) ≤ 1) {P P' : σ → K}
    (hP : ∀ o, v (P o) ≤ 1) (hP' : ∀ o, v (P' o) ≤ 1) (hPP : ∀ o, v (P o - P' o) < 1)
    (F : MvPolynomial σ ℂ) : v (aeval P F - aeval P' F) < 1 := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]; exact Valuation.map_add_lt _ hf hg
  | mul_X f o hf =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    have e : aeval P f * P o - aeval P' f * P' o =
        (aeval P f - aeval P' f) * P o + aeval P' f * (P o - P' o) := by ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ ?_
    · exact IF.mul_lt_one_of_lt_le v hf (hP o)
    · rw [mul_comm]; exact IF.mul_lt_one_of_lt_le v (hPP o) (v_aeval_le_one v hC hP' f)

end Aeval

/-! ### Logarithmic derivatives -/

theorem logder_pow_mul {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra R K]
    (d : Derivation R K K) {D U : K} (hD : D ≠ 0) (hU : U ≠ 0) (n : ℕ) :
    D * (d (D ^ n * U) / (D ^ n * U)) = (n : K) * d D + D * (d U / U) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  have hDn : D ^ n ≠ 0 := pow_ne_zero _ hD
  rcases n with _ | n
  · simp
  · rw [show n + 1 - 1 = n from rfl]
    field_simp
    ring

/-! ### The local argument -/

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)} {s : Fin ED.n}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- the substitution `x_i ↦ x_i − g_i/γ` on list `i` (source: `F_i(w, x_i − g_i/γ_i) = 0`) -/
def subPt (w : 𝕂) (i : Fin 3) (g : Idx m₁ m₂ m₃ → 𝕂) (γ : 𝕂) : ZX m₁ m₂ m₃ → 𝕂 :=
  fun o => Option.elim o w fun a => if listOf a = i then polyBar (X (some a)) - g a / γ
    else polyBar (X (some a))

/-- `d_iD'(g) = Σ_{a ∈ i} (∂_aD')(w,x) g_a` -/
def dListW (w : 𝕂) (D' : Pwx m₁ m₂ m₃) (i : Fin 3) (g : Idx m₁ m₂ m₃ → 𝕂) : 𝕂 :=
  ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i), evw w (pderiv (some a) D') * g a

theorem evw_eq_aeval (w : 𝕂) (f : Pwx m₁ m₂ m₃) :
    evw w f = aeval (fun o => Option.elim o w fun a => polyBar (X (some a))) f := rfl

/-- **`prop:w2-sep` (b) at one valuation** (see the module doc) -/
theorem sep_local (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s)
    (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hi : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hii : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF.nv i a * g a) = 0)
    (hiii : ∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T AF.nv i a * g a = ED.lam s g)
    {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none))
    {Num Den : Pwx m₁ m₂ m₃} (hDen : Den ≠ 0)
    (hrat : Sval 𝕂 T AF.ρ AF.nv * evw w Den = evw w Num)
    (F : Fin 3 → Pwx m₁ m₂ m₃)
    (hsepA : ∀ i, ∀ g ∈ Gsp ED Δ, ∑ a, alphaLog 𝕂 T AF.nv i a * g a ≠ 0 →
      aeval (subPt w i g (∑ a, alphaLog 𝕂 T AF.nv i a * g a)) (F i) = 0)
    {v : Valuation 𝕂 Γq} (hC : ∀ c : ℂ, v (algebraMap ℂ 𝕂 c) ≤ 1)
    (hle : ∀ f, v (evw w f) ≤ 1)
    {D' : Pwx m₁ m₂ m₃} (hD' : Irreducible D') (hcen : ∀ f, v (evw w f) < 1 ↔ D' ∣ f)
    (hDx' : ∃ a, some a ∈ D'.vars) (hND : D' ∣ Num * Den) (hcop : ¬ (D' ∣ Num ∧ D' ∣ Den))
    (hDF : ∀ i, ¬ D' ∣ F i) :
    (∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListW w D' i g) < 1) ∧
    ∀ Y ∈ Gsp ED Δ, Y ∈ kerF 𝕂 T → (∀ a c, v (Dx c (Y a)) ≤ 1) →
      ∀ P : Pwx m₁ m₂ m₃, ED.lam s Y = evw w P →
      (∀ c : Idx m₁ m₂ m₃ → 𝕂, (∀ a, v (c a) ≤ 1) →
        (∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (∑ a, c a * g a) < 1) →
        ∃ N : ℕ, ∀ b, v (((Matrix.of fun b a => Dx b (Y a)) ^ N).mulVec c b) < 1) →
      D' ∣ P := by
  classical
  set S := Sval 𝕂 T AF.ρ AF.nv
  set α := alphaLog 𝕂 T AF.nv
  set D := evw w D'
  set dD : Idx m₁ m₂ m₃ → 𝕂 := fun a => evw w (pderiv (some a) D')
  have hunit : ∀ f, ¬ D' ∣ f → v (evw w f) = 1 := fun f hf =>
    le_antisymm (hle f) (not_lt.1 fun h => hf ((hcen f).1 h))
  have hDv : v D < 1 := (hcen D').2 dvd_rfl
  -- factor `Num`, `Den` at `D'`
  obtain ⟨b, M', hM', hDenM⟩ := WfDvdMonoid.max_power_factor hDen hD'
  have hM'0 : M' ≠ 0 := by rintro rfl; simp at hDenM; exact hDen hDenM
  have hNum : Num ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hrat
    rcases hrat with h | h
    · exact hS h
    · rw [hDenM, map_mul, map_pow] at h
      rcases mul_eq_zero.1 h with h | h
      · rcases Nat.eq_zero_or_pos b with hb | hb
        · rw [hb, pow_zero] at h; exact one_ne_zero h
        · have hD0 : D = 0 := pow_eq_zero_iff (Nat.pos_iff_ne_zero.1 hb) |>.1 h
          exact hcop ⟨dvd_zero _, by rw [hDenM]; exact (dvd_pow_self _ hb.ne').mul_right _⟩
      · have := hunit M' hM'; rw [h, map_zero] at this; exact zero_ne_one this
  obtain ⟨a₀, N', hN', hNumN⟩ := WfDvdMonoid.max_power_factor hNum hD'
  have hN'0 : N' ≠ 0 := by rintro rfl; simp at hNumN; exact hNum hNumN
  have hU1 : v (evw w N') = 1 := hunit N' hN'
  have hV1 : v (evw w M') = 1 := hunit M' hM'
  have hU0 : evw w N' ≠ 0 := fun h => by rw [h, map_zero] at hU1; exact zero_ne_one hU1
  have hV0 : evw w M' ≠ 0 := fun h => by rw [h, map_zero] at hV1; exact zero_ne_one hV1
  -- exactly one of the exponents is positive
  have hdvdN : D' ∣ Num ↔ 0 < a₀ := by
    constructor
    · intro h; by_contra h0; push_neg at h0
      rw [Nat.le_zero.1 h0, pow_zero, one_mul] at hNumN; exact hN' (hNumN ▸ h)
    · intro h; rw [hNumN]; exact (dvd_pow_self _ h.ne').mul_right _
  have hdvdD : D' ∣ Den ↔ 0 < b := by
    constructor
    · intro h; by_contra h0; push_neg at h0
      rw [Nat.le_zero.1 h0, pow_zero, one_mul] at hDenM; exact hM' (hDenM ▸ h)
    · intro h; rw [hDenM]; exact (dvd_pow_self _ h.ne').mul_right _
  have hab : (0 < a₀ ∧ b = 0) ∨ (a₀ = 0 ∧ 0 < b) := by
    rcases hD'.prime.dvd_or_dvd hND with h | h
    · have ha := hdvdN.1 h
      exact Or.inl ⟨ha, Nat.eq_zero_of_not_pos fun hb => hcop ⟨h, hdvdD.2 hb⟩⟩
    · have hb := hdvdD.1 h
      exact Or.inr ⟨Nat.eq_zero_of_not_pos fun ha => hcop ⟨hdvdN.2 ha, h⟩, hb⟩
  have hD0 : D ≠ 0 := by
    intro h0
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have := hrat
      rw [hNumN, hDenM, hb, pow_zero, one_mul, map_mul, map_pow, show evw w D' = 0 from h0,
        zero_pow ha.ne', zero_mul] at this
      exact mul_ne_zero hS hV0 this
    · have := hrat
      rw [hNumN, hDenM, ha, pow_zero, one_mul, map_mul, map_pow, show evw w D' = 0 from h0,
        zero_pow hb.ne', zero_mul, mul_zero] at this
      exact hU0 this.symm
  -- the expansion `D α_a = q ∂_aD + D r_a`
  set q : ℤ := (a₀ : ℤ) - b
  have hq0 : q ≠ 0 := by
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [q] <;> omega
  set r : Idx m₁ m₂ m₃ → 𝕂 := fun a =>
    Dx a (evw w N') / evw w N' - Dx a (evw w M') / evw w M'
  have hDxe : ∀ a f, Dx a (evw w f) = evw w (pderiv (some a) f) := fun a f => Dx_evw hDx hd hw a f
  have hexp : ∀ i a, listOf a = i → D * α i a = (q : 𝕂) * dD a + D * r a := by
    intro i a ha
    have hαa : α i a = Dx a S / S := by
      rw [← hi i a ha, mul_div_assoc, div_self hS, mul_one]
    have hSE : S = evw w Num / evw w Den := by
      rw [← hrat, mul_div_assoc, div_self, mul_one]
      rw [hDenM, map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ hD0) hV0
    have hNe : evw w Num = D ^ a₀ * evw w N' := by rw [hNumN, map_mul, map_pow]
    have hDe : evw w Den = D ^ b * evw w M' := by rw [hDenM, map_mul, map_pow]
    have hNe0 : evw w Num ≠ 0 := by rw [hNe]; exact mul_ne_zero (pow_ne_zero _ hD0) hU0
    have hDe0 : evw w Den ≠ 0 := by rw [hDe]; exact mul_ne_zero (pow_ne_zero _ hD0) hV0
    -- `∂S/S = ∂Num/Num − ∂Den/Den`
    have hlog : Dx a S / S = Dx a (evw w Num) / evw w Num - Dx a (evw w Den) / evw w Den := by
      rw [hSE, Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    have h1 := logder_pow_mul (Dx a) hD0 hU0 a₀
    have h2 := logder_pow_mul (Dx a) hD0 hV0 b
    rw [← hNe] at h1; rw [← hDe] at h2
    rw [hαa, hlog, mul_sub, h1, h2, hDxe a D']
    simp only [q, dD, r]
    push_cast
    ring
  -- regularity of the remainder
  have hr : ∀ a, v (r a) ≤ 1 := by
    intro a
    simp only [r]
    rw [hDxe, hDxe]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_div₀, hU1, div_one]; exact hle _
    · rw [map_div₀, hV1, div_one]; exact hle _
  have hreg_quot : ∀ (f : Pwx m₁ m₂ m₃), v (evw w f) = 1 → ∀ a c,
      v (Dx c (evw w (pderiv (some a) f) / evw w f)) ≤ 1 := by
    intro f hf a c
    have hf0 : evw w f ≠ 0 := fun h => by rw [h, map_zero] at hf; exact zero_ne_one hf
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    rw [hDxe, hDxe, map_mul, map_pow, map_inv₀, hf, inv_one, one_pow, one_mul]
    exact Valuation.map_sub_le _ (IF.mul_le_one_v v (hle _) (hle _)) (IF.mul_le_one_v v (hle _) (hle _))
  have hr' : ∀ a c, v (Dx c (r a)) ≤ 1 := by
    intro a c
    simp only [r]
    rw [hDxe a N', hDxe a M', map_sub]
    exact Valuation.map_sub_le _ (hreg_quot N' hU1 a c) (hreg_quot M' hV1 a c)
  have hq' : ∀ b, Dx b (q : 𝕂) = 0 := fun b => Derivation.map_intCast _ q
  have hDxD : ∀ b, Dx b D = dD b := fun b => hDxe b D'
  have hdD : ∀ a, v (dD a) ≤ 1 := fun a => hle _
  have hdD' : ∀ a c, v (Dx c (dD a)) ≤ 1 := fun a c => by
    show v (Dx c (evw w _)) ≤ 1
    rw [hDxe]; exact hle _
  have hint : ∀ n : ℤ, n ≠ 0 → v (n : 𝕂) = 1 := by
    intro n hn
    have e : (n : 𝕂) = evw w (C (n : ℂ)) := by rw [evw_C, polyBar_C']; simp
    rw [e]
    refine hunit _ fun h => hD'.not_isUnit (isUnit_of_dvd_unit h ?_)
    exact (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hn)).map C
  have hqv : v (q : 𝕂) = 1 := hint q hq0
  have hdDunit : ∀ b, pderiv (some b) D' ≠ 0 → v (dD b) = 1 := fun b hb =>
    hunit _ (PD.not_dvd_pderiv hb)
  have hE : ∀ i, ∀ g ∈ (Gsp ED Δ : Set (Idx m₁ m₂ m₃ → 𝕂)), ∀ b,
      ∑ a, Dx b (α i a) * g a + α i b * ∑ a, α i a * g a = 0 := by
    intro i g hg b
    have := hii i (Pi.single b 1) g hg
    simpa only [dDir_single, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using this
  have hα0 : ∀ i b, b ∉ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i) → α i b = 0 :=
    fun i b hb => alphaLog_off AF fun h => hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hexpL : ∀ i, ∀ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      D * α i a = (q : 𝕂) * dD a + D * r a := fun i a ha => hexp i a (Finset.mem_filter.1 ha).2
  -- some `b₀` with `∂_{b₀} D' ≠ 0`
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, pderiv (some b₀) D' ≠ 0 := by
    obtain ⟨a, ha⟩ := hDx'; exact ⟨a, PD.pderiv_ne_zero_of_mem_vars ha⟩
  -- **tangency**
  have part1 : ∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListW w D' i g) < 1 := by
    intro i g hg hgr
    set L := Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i)
    have hX : dListW w D' i g = ∑ a ∈ L, dD a * g a := rfl
    rw [hX]
    by_cases hoff : ∃ b, listOf b ≠ i ∧ pderiv (some b) D' ≠ 0
    · -- `D'` involves a list other than `i`
      obtain ⟨b, hbi, hb⟩ := hoff
      have := IF.tangent_lt_one v Dx L (α i) D (q : 𝕂) dD r (hα0 i) hDv hqv.le hq' hDxD hdD' hr'
        (hexpL i) g hgr b (fun h => hbi (Finset.mem_filter.1 h).2) (hE i g hg b)
      have e : (q : 𝕂) * dD b * ∑ a ∈ L, dD a * g a = (∑ a ∈ L, dD a * g a) * ((q : 𝕂) * dD b) := by
        ring
      rw [e] at this
      refine IF.lt_one_of_mul_unit v this ?_
      rw [map_mul, hqv, hdDunit b hb, one_mul]
    · push_neg at hoff
      have hb₀i : listOf b₀ = i := by by_contra h; exact hb₀ (hoff b₀ h)
      have hb₀L : b₀ ∈ L := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb₀i⟩
      by_cases hq1 : q = 1
      · -- `q = 1`, `D'` on list `i` only: the reduction of (a)
        by_contra hlt
        have hX1 : v (∑ a ∈ L, dD a * g a) = 1 :=
          le_antisymm (Valuation.map_sum_le _ fun a _ => IF.mul_le_one_v v (hdD a) (hgr a))
            (not_lt.1 hlt)
        set γ := ∑ a, α i a * g a
        have hDγ : D * γ = ∑ a ∈ L, dD a * g a + D * ∑ a ∈ L, r a * g a := by
          have hsub : γ = ∑ a ∈ L, α i a * g a :=
            (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hα0 i a ha, zero_mul]).symm
          rw [hsub]
          simp only [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          have := hexpL i a ha
          rw [hq1, Int.cast_one, one_mul] at this
          linear_combination g a * this
        have hDγv : v (D * γ) = 1 := by
          rw [hDγ, Valuation.map_add_eq_of_lt_left, hX1]
          rw [hX1]
          exact IF.mul_D_lt_one v hDv (Valuation.map_sum_le _ fun a _ => IF.mul_le_one_v v (hr a) (hgr a))
        have hγ0 : γ ≠ 0 := by rintro h; rw [h, mul_zero, map_zero] at hDγv; exact zero_ne_one hDγv
        have hγv : v γ⁻¹ = v D := by
          have : v D * v γ = 1 := by rw [← map_mul, hDγv]
          rw [map_inv₀]; exact inv_eq_of_mul_eq_one_left this
        have hzero := hsepA i g hg hγ0
        -- `F_i(w, x) ≡ F_i(w, x − g/γ) = 0`
        have hP0 : ∀ o, v ((fun o : ZX m₁ m₂ m₃ => Option.elim o w fun a => polyBar (X (some a))) o) ≤ 1 := by
          intro o; rcases o with _ | a
          · simpa using hle (X none)
          · simpa using hle (X (some a))
        have hgγ : ∀ a, v (g a / γ) < 1 := fun a => by
          rw [div_eq_mul_inv, map_mul, hγv]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (hgr a)) hDv
        have hP1 : ∀ o, v (subPt w i g γ o) ≤ 1 := by
          intro o; rcases o with _ | a
          · simpa [subPt] using hle (X none)
          · simp only [subPt, Option.elim]
            split_ifs
            · exact Valuation.map_sub_le _ (by simpa using hle (X (some a))) (hgγ a).le
            · simpa using hle (X (some a))
        have hPP : ∀ o, v ((fun o : ZX m₁ m₂ m₃ => Option.elim o w fun a => polyBar (X (some a))) o -
            subPt w i g γ o) < 1 := by
          intro o; rcases o with _ | a
          · simp [subPt]
          · simp only [subPt, Option.elim]
            split_ifs
            · rw [sub_sub_cancel]; exact hgγ a
            · simp
        have hlt' := v_sub_aeval_lt v hC hP0 hP1 hPP (F i)
        rw [hzero, sub_zero, ← evw_eq_aeval] at hlt'
        exact hDF i ((hcen (F i)).1 hlt')
      · -- `q ≠ 0, 1`: the order `−2` part on the list
        have := IF.tangent_on_list v Dx L (α i) D (q : 𝕂) dD r (hα0 i) hDv hqv.le hq' hDxD hdD hdD'
          hr hr' (hexpL i) g hgr b₀ hb₀L (hE i g hg b₀)
        have e : ((q : 𝕂) * q - q) * dD b₀ * ∑ a ∈ L, dD a * g a =
            (∑ a ∈ L, dD a * g a) * (((q : 𝕂) * q - q) * dD b₀) := by ring
        rw [e] at this
        refine IF.lt_one_of_mul_unit v this ?_
        have hqq : ((q : 𝕂) * q - q) = ((q * q - q : ℤ) : 𝕂) := by push_cast; ring
        rw [hqq, map_mul, hint _ (by
          intro h
          have : q * (q - 1) = 0 := by linarith [h]
          rcases mul_eq_zero.1 this with h | h
          · exact hq0 h
          · exact hq1 (by linarith)), hdDunit b₀ hb₀, one_mul]
  refine ⟨part1, fun Y hY hYH hY' P hP hnil => ?_⟩
  -- **divisibility**: nilpotence on `c = d_iD'`, `i` the list of `b₀`
  set i := listOf b₀
  set L := Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i)
  set γ := ED.lam s Y
  have hγeq : ∑ a, α i a * Y a = γ := hiii i Y hYH
  have hγ : v γ ≤ 1 := by rw [hP]; exact hle P
  have hγ' : ∀ c, v (Dx c γ) ≤ 1 := fun c => by rw [hP, hDxe]; exact hle _
  let c : Idx m₁ m₂ m₃ → 𝕂 := fun a => if listOf a = i then dD a else 0
  have hc : ∀ a, v (c a) ≤ 1 := fun a => by
    simp only [c]; split_ifs
    · exact hdD a
    · simp
  have hcG : ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (∑ a, c a * g a) < 1 := fun g hg hgr => by
    have : ∑ a, c a * g a = dListW w D' i g := by
      simp only [c, dListW, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      rfl
    rw [this]; exact part1 i g hg hgr
  obtain ⟨N, hN⟩ := hnil c hc hcG
  set M := Matrix.of fun b a => Dx b (Y a)
  have hMc : ∀ b, v (M.mulVec c b - γ * c b) < 1 := fun b => by
    have h := IF.eigen_congr v Dx L (α i) D (q : 𝕂) dD r (hα0 i) hDv hr (hexpL i) Y hY'
      (by rw [hγeq]; exact hγ) (by rw [hγeq]; exact hγ') b (hE i Y hY b)
    rw [hγeq] at h
    have e : ∑ a ∈ L, Dx b (Y a) * dD a - (if b ∈ L then γ * dD b else 0) =
        M.mulVec c b - γ * c b := by
      simp only [M, c, L, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_ite, mul_zero,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mem_filter, Finset.mem_univ,
        true_and]
    rw [e, mul_comm] at h
    exact IF.lt_one_of_mul_unit v h hqv
  have hlt := IF.lt_one_of_nil v M (fun b a => hY' a b) c γ hγ hMc N hN b₀
    (by simp [c, i, hdDunit b₀ hb₀])
  rw [hP] at hlt
  exact (hcen P).1 hlt

end Sep

end S45

end Circle
