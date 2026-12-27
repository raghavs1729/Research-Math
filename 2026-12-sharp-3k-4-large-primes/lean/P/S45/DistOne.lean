import P.S45.DistLogEq
import P.Circle.ValStatements

/-!
# S45/DistOne — B4.11h, the vanishing at `z = 1` (`hone` of `mixed_zero_final`)

Source: w2-a7.tex, `prop:w2-mixed`, paragraph "Vanishing at one": "On the distinguished chart
`S_ℓ(1,x) = ∏_i u_i(x_i)` (the conormals reduce to the sums and `ρ → 1`), so `m_ℓ` vanishes at `z = 1`, while
every other `m_λ` is regular there. So `M(1,x) = 0` and `A(1,x) = 0`."

`hone` (`S45/MixedAssembly.lean`, `mixed_zero_final`): `B M = A` with `B ≠ 0` forces `A(1, x) = 0`,
for `M = ∏_{s : Δ} ∂_u ∂_w log S_s` and any family of active forms.

**Input at `z = 1`** (`DistOne`): an extension `v` of the `(z − 1)`-adic order of `ℂ[z,x]` to `K̄` such that
* (logreg) `x`-logarithmic derivatives are regular: `v(∂_a f / f) ≤ 1` for `f ≠ 0` (the source's "in Puiseux
  series in `z − z₀` over the algebraic closure of `ℂ(x)`, `x`-logarithmic derivatives of an algebraic function
  are regular"; library: Newton–Puiseux over an algebraically closed field of characteristic zero, e.g.
  Walker, *Algebraic curves*, IV.3, with `∂/∂x_a` acting on the coefficients);
* (at_one) on the distinguished sheet, `S_{s₀}/U ≡ 1` with `U = ∏_i u_i(x_i)` (the chart at `t = 0`: outline
  B3.5 `normalMaps`, `ρ(0, v) = 1`, and `ν(0, ·) = u`).

Proved here: `hone_of_chart`, in the exact form consumed by `mixed_zero_final` (with `mixedMΔ` unfolded:
that definition sits on the Puiseux side of the import chain).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {ED : EigenData T}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- `U = ∏_i u_i(x_i)` -/
def uProd (m₁ m₂ m₃ : ℕ) : Kbar m₁ m₂ m₃ :=
  ∏ i : Fin 3, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i), xBar a

/-- **input at `z = 1`** for the distinguished eigenform -/
structure DistOne {s₀ : Fin ED.n} (N : DistNormal ED s₀)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) where
  v : Valuation (Kbar m₁ m₂ m₃) Γq
  padic : IsPadicExt (X none - 1) v
  logreg : ∀ a (f : Kbar m₁ m₂ m₃), f ≠ 0 → v (Dx a f / f) ≤ 1
  at_one : v (Sval (Kbar m₁ m₂ m₃) T N.ρ N.ν / uProd m₁ m₂ m₃ - 1) < 1

section Val

variable (v : Valuation (Kbar m₁ m₂ m₃) Γq)
  (hlr : ∀ a (f : Kbar m₁ m₂ m₃), f ≠ 0 → v (Dx a f / f) ≤ 1)
include hlr

theorem reg_of_reg (a : Idx m₁ m₂ m₃) {f : 𝕂} (hf : v f ≤ 1) : v (Dx a f) ≤ 1 := by
  by_cases h0 : f = 0
  · rw [h0, map_zero, map_zero]; exact zero_le
  · have : Dx a f = f * (Dx a f / f) := by field_simp
    rw [this, map_mul]
    exact mul_le_one hf (hlr a f h0)

theorem small_of_small (a : Idx m₁ m₂ m₃) {f : 𝕂} (hf : v f < 1) : v (Dx a f) < 1 := by
  by_cases h0 : f = 0
  · rw [h0, map_zero, map_zero]; exact zero_lt_one
  · have : Dx a f = f * (Dx a f / f) := by field_simp
    rw [this, map_mul]
    exact mul_lt_one_of_lt_of_le hf (hlr a f h0)

/-- `m = ∂_u ∂_w log S` is regular -/
theorem mixed_reg (u w : Idx m₁ m₂ m₃) (S : 𝕂) : v (Dx u (Dx w S / S)) ≤ 1 := by
  refine reg_of_reg v hlr u ?_
  by_cases h0 : S = 0
  · rw [h0, div_zero, map_zero]; exact zero_le
  · exact hlr w S h0

end Val

/-- `v(r) ≤ 1` for every polynomial -/
theorem le_one_polyBar {v : Valuation 𝕂 Γq} (hv : IsPadicExt (X none - 1) v)
    (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : v (polyBar r) ≤ 1 := by
  by_cases h0 : r = 0
  · rw [h0, polyBar, map_zero, map_zero, map_zero]; exact zero_le
  have hnu : ¬IsUnit (X none - 1 : MvPolynomial (ZX m₁ m₂ m₃) ℂ) := fun hu => by
    have := hu.map (MvPolynomial.eval (fun _ => (1 : ℂ)))
    simp at this
  obtain ⟨n, r', hr', rfl⟩ := WfDvdMonoid.max_power_factor' h0 hnu
  have hr0 : r' ≠ 0 := by rintro rfl; exact hr' (dvd_zero _)
  rw [hv r' n hr0 hr', expNeg]
  apply WithZero.coe_le_one.2
  rw [← ofAdd_zero, Multiplicative.ofAdd_le]
  simp

theorem atOne_eq_zero {v : Valuation 𝕂 Γq} (hv : IsPadicExt (X none - 1) v)
    {A : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hA : v (polyBar A) < 1) : atOne A = 0 := by
  by_cases h0 : A = 0
  · rw [h0, atOne, map_zero]
  by_cases hd : (X none - 1 : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ∣ A
  · obtain ⟨A', rfl⟩ := hd
    simp [atOne]
  · have := hv A 0 h0 hd
    simp only [pow_zero, one_mul, expNeg, Nat.cast_zero, neg_zero, ofAdd_zero, WithZero.coe_one] at this
    rw [this] at hA
    exact absurd hA (lt_irrefl 1)

variable {Δ : Finset (Fin ED.n)} {s₀ : Fin ED.n}

theorem uProd_ne (hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) : uProd m₁ m₂ m₃ ≠ 0 := by
  have hne : ∀ i : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = i := by
    intro i
    fin_cases i
    · exact ⟨Sum.inl ⟨0, hpos.1⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨0, hpos.2.1⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨0, hpos.2.2⟩), rfl⟩
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  obtain ⟨a₀, ha₀⟩ := hne i
  -- the list sum is the image of a nonzero polynomial
  have h : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i), xBar a =
      polyBar (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i), X (some a)) := by
    simp [polyBar, xBar, genPt, map_sum]
  rw [h]
  intro h0
  have hinj : Function.Injective (fun r : MvPolynomial (ZX m₁ m₂ m₃) ℂ => polyBar r) := by
    intro r r' hrr
    exact IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
      ((algebraMap (Kzx m₁ m₂ m₃) 𝕂).injective hrr)
  have h1 := hinj (h0.trans (by simp [polyBar] : (0 : 𝕂) = polyBar 0))
  have h2 := congrArg (MvPolynomial.eval (fun _ : ZX m₁ m₂ m₃ => (1 : ℂ))) h1
  simp only [map_sum, MvPolynomial.eval_X, Finset.sum_const, nsmul_eq_mul, mul_one, map_zero] at h2
  have hc : (Finset.univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = i).card ≠ 0 :=
    Finset.card_ne_zero.2 ⟨a₀, by simp [ha₀]⟩
  exact hc (by exact_mod_cast h2)

/-- `∂_u ∂_w log U = 0` for `u`, `w` on different lists -/
theorem mixed_uProd (hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (hDx : PdExt Dx) {u w : Idx m₁ m₂ m₃}
    (huw : listOf u ≠ listOf w) :
    Dx u (Dx w (uProd m₁ m₂ m₃) / uProd m₁ m₂ m₃) = 0 := by
  set σ : Fin 3 → 𝕂 := fun i => ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i), xBar a
  have hσ : ∀ (b : Idx m₁ m₂ m₃) i, Dx b (σ i) = if listOf b = i then 1 else 0 := fun b i => by
    simp [σ, map_sum, pd_x hDx, Finset.sum_ite_eq, Finset.mem_filter]
  have hU : uProd m₁ m₂ m₃ = σ 0 * σ 1 * σ 2 := by rw [uProd, Fin.prod_univ_three]
  have hne := uProd_ne hpos
  rw [hU] at hne ⊢
  have h0 : σ 0 ≠ 0 := fun h => hne (by rw [h]; ring)
  have h1 : σ 1 ≠ 0 := fun h => hne (by rw [h]; ring)
  have h2 : σ 2 ≠ 0 := fun h => hne (by rw [h]; ring)
  -- `∂_w log U = 1/σ_{list w}`
  have hlog : Dx w (σ 0 * σ 1 * σ 2) / (σ 0 * σ 1 * σ 2) =
      (if listOf w = 0 then 1 else 0) / σ 0 + (if listOf w = 1 then 1 else 0) / σ 1 +
        (if listOf w = 2 then 1 else 0) / σ 2 := by
    rw [Derivation.leibniz, Derivation.leibniz, hσ, hσ, hσ]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hlog]
  simp only [map_add, Derivation.leibniz_div, hσ]
  have key : ∀ i : Fin 3, listOf w = i → listOf u ≠ i := fun i hi => by rw [← hi]; exact huw
  rcases (show listOf w = 0 ∨ listOf w = 1 ∨ listOf w = 2 by omega) with h | h | h
  · simp [h, key 0 h]
  · simp [h, key 1 h]
  · simp [h, key 2 h]

/-- the distinguished factor `m_{s₀}` vanishes at `z = 1` -/
theorem mixed_small (hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (hDx : PdExt Dx) (N : DistNormal ED s₀)
    (O : DistOne N Dx) {u w : Idx m₁ m₂ m₃} (huw : listOf u ≠ listOf w) :
    O.v (Dx u (Dx w (Sval 𝕂 T N.ρ N.ν) / Sval 𝕂 T N.ρ N.ν)) < 1 := by
  set S := Sval 𝕂 T N.ρ N.ν
  set U := uProd m₁ m₂ m₃
  have hU : U ≠ 0 := uProd_ne hpos
  have hS : S ≠ 0 := N.sval_ne
  set e := S / U - 1 with he
  have hf : S / U = 1 + e := by rw [he]; ring
  have hf0 : 1 + e ≠ 0 := by rw [← hf]; exact div_ne_zero hS hU
  have hSU : S = U * (1 + e) := by rw [← hf]; field_simp
  have hve : O.v e < 1 := O.at_one
  -- `∂_w log S = ∂_w log U + ∂_w e / (1 + e)`
  have hsplit : Dx w S / S = Dx w U / U + Dx w e / (1 + e) := by
    rw [hSU, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hsplit, map_add, mixed_uProd hpos hDx huw, zero_add]
  refine small_of_small O.v O.logreg u ?_
  rw [map_div₀, Valuation.map_one_add_of_lt _ hve, div_one]
  exact small_of_small O.v O.logreg w hve

/-- `hone` from `v(M) < 1` -/
theorem hone_of_small {v : Valuation 𝕂 Γq} (hv : IsPadicExt (X none - 1) v) {M : 𝕂} (hM : v M < 1) :
    ∀ A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ, B ≠ 0 → polyBar B * M = polyBar A → atOne A = 0 := by
  intro A B _ hBA
  refine atOne_eq_zero hv ?_
  rw [← hBA, map_mul]
  calc v (polyBar B) * v M ≤ 1 * v M := mul_le_mul_left (le_one_polyBar hv B) _
    _ = v M := one_mul _
    _ < 1 := hM

/-- a product with one factor in the maximal ideal and the others regular -/
theorem prod_small {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Valuation 𝕂 Γq} (f : ι → 𝕂) (i₀ : ι)
    (h0 : v (f i₀) < 1) (h : ∀ i, v (f i) ≤ 1) : v (∏ i, f i) < 1 := by
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  exact mul_lt_one_of_lt_of_le h0 (Finset.prod_le_one' fun i _ => h i)

/-- the `S` of any active form of `s₀` is the chart's -/
theorem sval_chart (MM : MatchedMinimum m₁ m₂ m₃) (ED : EigenData MM.T) {Δ : Finset (Fin ED.n)}
    (horb : ED.IsOrbit ↑Δ) (hDx : PdExt Dx) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (N : DistNormal ED s₀)
    (hC : DistConst ED Dx s₀) (AF : ActiveForm ED Δ Dx s₀) :
    Sval 𝕂 MM.T AF.ρ AF.nv = Sval 𝕂 MM.T N.ρ N.ν := by
  have hJ := jointDecomp_proof MM ED
  have hU : ConormalUnique' ED s₀ := N.conormalUnique hJ
  have hnd : ∃ h ∈ jointSpace 𝕂 MM.T (ED.lam s₀), ∃ l ∈ jointSpace 𝕂 MM.T (ED.lam s₀), ∃ p,
      tauF 𝕂 MM.T h l p ≠ 0 := by
    obtain ⟨h0, -, hν0⟩ := N.onto 0
    obtain ⟨h1, hh1, hν1⟩ := N.onto 1
    obtain ⟨h2, hh2, hν2⟩ := N.onto 2
    refine ⟨h1, hh1, h2, hh2, h0, ?_⟩
    rw [← T3_eq_tauF, N.sf hh1 hh2, hν0, hν1, hν2, (single_cross_dot _).2.1]
    simpa using N.ρ_ne
  let AF₀ : ActiveForm ED Δ Dx s₀ := N.toAF hDx hJ horb hs₀ hC
  obtain ⟨c, hc, hρ⟩ := forms_relate hU hnd AF₀ AF
  have e := sval_eq_of_relate AF₀ AF c hc hρ
  exact e

/-- **B4.11h (`hone`) from the chart inputs and the input at `z = 1`**, for every family of active forms, in
the form of `mixed_zero_final` (`mixedMΔ` unfolded) -/
theorem hone_of_chart (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (N : DistNormal ED s₀) (hC : DistConst ED Dx s₀)
    (O : DistOne N Dx)
    (AF : ∀ s : Δ, ActiveForm ED Δ Dx s.1) (u w' : Idx m₁ m₂ m₃) (huw : listOf u ≠ listOf w') :
    ∀ A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ, B ≠ 0 →
      polyBar B * (∏ s : Δ, Dx u (Dx w' (Sval 𝕂 MM.T (AF s).ρ (AF s).nv) /
        Sval 𝕂 MM.T (AF s).ρ (AF s).nv)) = polyBar A → atOne A = 0 := by
  have horb : ED.IsOrbit ↑Δ := hΔ.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ := ⟨MM.minimal.1, MM.minimal.2.1, MM.minimal.2.2.1⟩
  classical
  refine hone_of_small O.padic (prod_small _ ⟨s₀, hs₀⟩ ?_ fun s => mixed_reg O.v O.logreg u w' _)
  show O.v (Dx u (Dx w' (Sval 𝕂 MM.T (AF ⟨s₀, hs₀⟩).ρ (AF ⟨s₀, hs₀⟩).nv) /
    Sval 𝕂 MM.T (AF ⟨s₀, hs₀⟩).ρ (AF ⟨s₀, hs₀⟩).nv)) < 1
  rw [sval_chart MM ED horb hDx hs₀ N hC (AF ⟨s₀, hs₀⟩)]
  exact mixed_small hpos hDx N O huw

end S45

end Circle
