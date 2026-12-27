import P.QC.QC2Dim
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.PowerBasis

/-!
# QC/QC2False — the Statement finding on the field `orbit`, proved

The assembler's field `orbit` (`QuarterHyps.lean`) and Q26
`quarter_orbit` claim `∃ Δ, IsQuarterActive QM S3 ED Δ` for EVERY `ED : EigenData QM.T`. `EigenData` does not see
forms with `d = 0` (`sum_d`, `factor`). Padding any `ED` with one form `λ_new`, `d = 0`, nonzero on every nonzero
vector of `ℂ(z,x)^D` and different from every old form on `H`, gives an `EigenData` for which no `Δ` works:
`new ∈ Δ` contradicts `d = 1` on `Δ`, `new ∉ Δ` forces `quarterU = ⊥`.

`λ_new(Y) = Σ_a θ^{e(a)} Y_a / Σ_a θ^{e(a)} x_a` with `θ = c·z^{1/p}`, `p > D` prime (`X^p − z` is irreducible over
`ℂ(z,x)`: `z` is not a `p`-th power by the `z`-degree), and `c ∈ ℂ^×` avoiding finitely many values.

`orbit_field_false`: the field `orbit` (in the assembler's form) and one quarter model with section 3 data and
eigen-data give `False`. (`p_H ≥ 2` is `quarterDimH`.)
-/

open MvPolynomial Circle

noncomputable section

namespace Circle.QC2

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kz" => Kzx m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-! ## an element of large degree -/

theorem z_not_pow {p : ℕ} (hp : 2 ≤ p) (b : Kz) : b ^ p ≠ (genPt (none : ZX m₁ m₂ m₃) : Kz) := by
  intro hb
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := SZ) b
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hga : algebraMap SZ Kz g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective SZ Kz)).2 hg0
  have h1 : algebraMap SZ Kz (f ^ p) = algebraMap SZ Kz (X none * g ^ p) := by
    rw [div_pow] at hb
    rw [map_pow, map_mul, map_pow, ← genPt, ← hb]
    field_simp
  have h2 := IsFractionRing.injective SZ Kz h1
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at h2
    exact mul_ne_zero (MvPolynomial.X_ne_zero _) (pow_ne_zero _ hg0) h2.symm
  have h3 := congrArg (MvPolynomial.degreeOf (none : ZX m₁ m₂ m₃)) h2
  rw [MvPolynomial.degreeOf_pow_eq _ _ _ hf0, MvPolynomial.degreeOf_mul_eq (MvPolynomial.X_ne_zero _)
    (pow_ne_zero _ hg0), MvPolynomial.degreeOf_pow_eq _ _ _ hg0, MvPolynomial.degreeOf_X, if_pos rfl] at h3
  have := congrArg (· % p) h3
  simp only [Nat.mul_mod_right, Nat.add_mul_mod_self_left] at this
  rw [Nat.one_mod_eq_one.2 (by omega)] at this
  exact zero_ne_one this

/-- an element `θ` of `K̄` whose first `D` powers are `K`-independent -/
theorem exists_theta (D : ℕ) : ∃ θ : 𝕂, θ ≠ 0 ∧ LinearIndependent Kz (fun i : Fin D => θ ^ (i : ℕ)) := by
  obtain ⟨p, hpD, hp⟩ := Nat.exists_infinite_primes (D + 2)
  set a : Kz := genPt (none : ZX m₁ m₂ m₃)
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C a) :=
    X_pow_sub_C_irreducible_of_prime hp (fun b => z_not_pow hp.two_le b)
  have hdeg : (Polynomial.X ^ p - Polynomial.C a).natDegree = p := Polynomial.natDegree_X_pow_sub_C _
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_aeval_eq_zero 𝕂 (Polynomial.X ^ p - Polynomial.C a)
    (by rw [Polynomial.degree_X_pow_sub_C hp.pos]; exact_mod_cast hp.ne_zero)
  have hmin : minpoly Kz θ = Polynomial.X ^ p - Polynomial.C a :=
    (minpoly.eq_of_irreducible_of_monic hirr hθ (Polynomial.monic_X_pow_sub_C a hp.ne_zero)).symm
  have hli := linearIndependent_pow (K := Kz) θ
  rw [hmin, hdeg] at hli
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ne_eq] at hθ
    rw [zero_pow hp.ne_zero, zero_sub, neg_eq_zero, map_eq_zero_iff _ (algebraMap Kz 𝕂).injective] at hθ
    exact (map_ne_zero_iff _ (IsFractionRing.injective SZ Kz)).2 (MvPolynomial.X_ne_zero _) hθ
  refine ⟨θ, hθ0, ?_⟩
  exact hli.comp (Fin.castLE (by omega)) (Fin.castLE_injective _)

/-- scaling by `c ∈ ℂ^×` keeps the powers independent -/
theorem theta_scale {D : ℕ} {θ : 𝕂} (hli : LinearIndependent Kz (fun i : Fin D => θ ^ (i : ℕ))) {c : ℂ}
    (hc : c ≠ 0) : LinearIndependent Kz (fun i : Fin D => (algebraMap ℂ 𝕂 c * θ) ^ (i : ℕ)) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg i
  have hci : ∀ i : Fin D, (algebraMap Kz 𝕂 (algebraMap ℂ Kz c)) ^ (i : ℕ) ≠ 0 := fun i =>
    pow_ne_zero _ ((map_ne_zero _).2 ((map_ne_zero _).2 hc))
  have := hli (fun i => g i * (algebraMap ℂ Kz c) ^ (i : ℕ)) (by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, mul_pow,
      ← IsScalarTower.algebraMap_apply ℂ Kz 𝕂]
    ring) i
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h (pow_ne_zero _ ((map_ne_zero _).2 hc))

/-! ## the padding form -/

variable (e : Idx m₁ m₂ m₃ ≃ Fin (Fintype.card (Idx m₁ m₂ m₃)))

/-- `μ(Y) = Σ_a Y_a ϑ^{e(a)}` -/
def muF (ϑ : 𝕂) : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂 where
  toFun Y := ∑ a, Y a * ϑ ^ ((e a : ℕ))
  map_add' Y Y' := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c Y := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem muF_ne_zero {ϑ : 𝕂}
    (hli : LinearIndependent Kz (fun i : Fin (Fintype.card (Idx m₁ m₂ m₃)) => ϑ ^ (i : ℕ)))
    {h : Idx m₁ m₂ m₃ → Kz} (hh : h ≠ 0) : muF e ϑ (toBar h) ≠ 0 := by
  intro h0
  apply hh
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun i => h (e.symm i)) (by
    rw [← h0]
    simp only [muF, LinearMap.coe_mk, AddHom.coe_mk, toBar, Algebra.smul_def]
    exact Fintype.sum_equiv e.symm _ _ (fun i => by simp))
  funext a
  have := this (e a)
  simpa using this

theorem genX_ne_zero (a : Idx m₁ m₂ m₃) : (QC.genX a : Kz) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective SZ Kz)).2 (MvPolynomial.X_ne_zero _)

theorem genX_ne_zero_vec (QM : QuarterModel m₁ m₂ m₃) : (QC.genX : Idx m₁ m₂ m₃ → Kz) ≠ 0 := by
  obtain ⟨a, -⟩ := exists_arc_QM QM 0
  exact fun h => genX_ne_zero a (congrFun h a)

/-- a vector of `H` off the line `K·x` (`p_H ≥ 2`) -/
theorem exists_h0 (QM : QuarterModel m₁ m₂ m₃) :
    ∃ h₀ ∈ Hgen QM.T, h₀ ∉ Submodule.span Kz {(QC.genX : Idx m₁ m₂ m₃ → Kz)} := by
  by_contra hcon
  push Not at hcon
  have h3 := Submodule.finrank_mono (show Hgen QM.T ≤ Submodule.span Kz {(QC.genX : Idx m₁ m₂ m₃ → Kz)} from
    fun h hh => hcon h hh)
  have h4 : Module.finrank Kz (Submodule.span Kz {(QC.genX : Idx m₁ m₂ m₃ → Kz)}) ≤ 1 := by
    have := finrank_span_le_card (R := Kz) ({(QC.genX : Idx m₁ m₂ m₃ → Kz)} : Set (Idx m₁ m₂ m₃ → Kz))
    simpa using this
  have := quarterDimH QM
  omega

/-- the values of `c` at which the padding form meets the value `m` at `h₀` are finitely many -/
theorem bad_finite (QM : QuarterModel m₁ m₂ m₃) {θ : 𝕂} (hθ0 : θ ≠ 0) {h₀ : Idx m₁ m₂ m₃ → Kz}
    (hh₀ : h₀ ∉ Submodule.span Kz {(QC.genX : Idx m₁ m₂ m₃ → Kz)}) (m : 𝕂) :
    {c : ℂ | muF e (algebraMap ℂ 𝕂 c * θ) (toBar h₀) =
      m * muF e (algebraMap ℂ 𝕂 c * θ) (toBar QC.genX)}.Finite := by
  classical
  -- a coordinate where `h₀ ≠ m x`
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, toBar h₀ a₁ ≠ m * toBar QC.genX a₁ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a₀, -⟩ := exists_arc_QM QM 0
    have hm : m = algebraMap Kz 𝕂 (h₀ a₀ / QC.genX a₀) := by
      rw [map_div₀, show algebraMap Kz 𝕂 (h₀ a₀) = toBar h₀ a₀ from rfl, hcon a₀]
      rw [show algebraMap Kz 𝕂 (QC.genX a₀) = toBar QC.genX a₀ from rfl]
      have hx : toBar QC.genX a₀ ≠ 0 := (map_ne_zero _).2 (genX_ne_zero a₀)
      rw [mul_div_assoc, div_self hx, mul_one]
    apply hh₀
    refine Submodule.mem_span_singleton.2 ⟨h₀ a₀ / QC.genX a₀, funext fun a => ?_⟩
    apply (algebraMap Kz 𝕂).injective
    have := hcon a
    rw [hm] at this
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact this.symm
  -- the polynomial in `c`
  set P : Polynomial 𝕂 := ∑ a, Polynomial.C (θ ^ ((e a : ℕ)) * (toBar h₀ a - m * toBar QC.genX a)) *
    Polynomial.X ^ ((e a : ℕ)) with hP
  have hcoef : P.coeff (e a₁) = θ ^ ((e a₁ : ℕ)) * (toBar h₀ a₁ - m * toBar QC.genX a₁) := by
    rw [hP, Polynomial.finsetSum_coeff, Finset.sum_eq_single a₁]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro a _ ha
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      intro h; exact ha (e.injective (Fin.ext h).symm)
    · intro h; exact absurd (Finset.mem_univ a₁) h
  have hP0 : P ≠ 0 := by
    intro h0
    have := hcoef
    rw [h0, Polynomial.coeff_zero] at this
    exact mul_ne_zero (pow_ne_zero _ hθ0) (sub_ne_zero.2 ha₁) this.symm
  have hev : ∀ c : ℂ, P.eval (algebraMap ℂ 𝕂 c) = muF e (algebraMap ℂ 𝕂 c * θ) (toBar h₀) -
      m * muF e (algebraMap ℂ 𝕂 c * θ) (toBar QC.genX) := by
    intro c
    simp only [hP, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, muF, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow]; ring
  refine ((P.roots.toFinset.finite_toSet).preimage
    ((algebraMap ℂ 𝕂).injective.injOn)).subset fun c hc => ?_
  simp only [Set.mem_setOf_eq] at hc
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, hev, hc, sub_self]

/-- **the padded eigen-data** -/
def padED {T : Trio m₁ m₂ m₃} (ED : EigenData T) (ln : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂)
    (hat : ln (toBar (fun v => genPt (some v))) = 1)
    (hdist : ∀ s, ∃ h ∈ Hgen T, ln (toBar h) ≠ ED.lam s (toBar h)) : EigenData T where
  n := ED.n + 1
  lam := Fin.lastCases ln ED.lam
  d := Fin.lastCases 0 ED.d
  distinct := by
    intro s s' hss'
    induction s using Fin.lastCases with
    | last =>
      induction s' using Fin.lastCases with
      | last => exact absurd rfl hss'
      | cast j =>
        obtain ⟨h, hh, hne⟩ := hdist j
        exact ⟨h, hh, by simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using hne⟩
    | cast i =>
      induction s' using Fin.lastCases with
      | last =>
        obtain ⟨h, hh, hne⟩ := hdist i
        exact ⟨h, hh, by simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using hne.symm⟩
      | cast j =>
        have hij : i ≠ j := fun h => hss' (by rw [h])
        obtain ⟨h, hh, hne⟩ := ED.distinct i j hij
        exact ⟨h, hh, by simpa only [Fin.lastCases_castSucc] using hne⟩
  at_x := by
    intro s
    induction s using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using hat
    | cast i => simpa only [Fin.lastCases_castSucc] using ED.at_x i
  sum_d := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero]
    exact ED.sum_d
  factor := by
    intro J hJ h hh
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, pow_zero, mul_one]
    exact ED.factor J hJ h hh

/-- **the Statement finding, proved**: the assembler's field `orbit` fails at one quarter model with section 3
data and eigen-data -/
theorem orbit_field_false
    (hfield : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T),
      ∃ Δ : Finset (Fin ED.n), IsQuarterActive QM S3 ED Δ)
    (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T) : False := by
  classical
  set e := Fintype.equivFin (Idx m₁ m₂ m₃)
  obtain ⟨θ, hθ0, hli⟩ := exists_theta (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (Fintype.card (Idx m₁ m₂ m₃))
  obtain ⟨h₀, hh₀H, hh₀⟩ := exists_h0 QM
  -- choose `c`
  have hfin : ((⋃ s : Fin ED.n, {c : ℂ | muF e (algebraMap ℂ 𝕂 c * θ) (toBar h₀) =
      ED.lam s (toBar h₀) * muF e (algebraMap ℂ 𝕂 c * θ) (toBar QC.genX)}) ∪ {0}).Finite :=
    (Set.finite_iUnion fun s => bad_finite e QM hθ0 hh₀ _).union (Set.finite_singleton 0)
  obtain ⟨c, -, hc⟩ := Set.infinite_univ.exists_notMem_finset hfin.toFinset
  rw [Set.Finite.mem_toFinset] at hc
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_singleton_iff, not_or, not_exists] at hc
  obtain ⟨hcs, hc0⟩ := hc
  set ϑ := algebraMap ℂ 𝕂 c * θ
  have hli' := theta_scale hli hc0
  have hx0 : muF e ϑ (toBar QC.genX) ≠ 0 := muF_ne_zero e hli' (genX_ne_zero_vec QM)
  set ln := (muF e ϑ (toBar QC.genX))⁻¹ • muF e ϑ with hln
  have hat : ln (toBar (fun v => genPt (some v))) = 1 := by
    rw [hln, LinearMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hx0
  have hdist : ∀ s, ∃ h ∈ Hgen QM.T, ln (toBar h) ≠ ED.lam s (toBar h) := by
    intro s
    refine ⟨h₀, hh₀H, fun heq => hcs s ?_⟩
    rw [hln, LinearMap.smul_apply, smul_eq_mul] at heq
    field_simp at heq
    linear_combination heq
  -- no `Δ` works for the padded data
  obtain ⟨Δ, horb, hd, hne, -, -⟩ := hfield QM SD (padED ED ln hat hdist)
  by_cases hl : (Fin.last ED.n : Fin (ED.n + 1)) ∈ Δ
  · have := hd _ hl
    simp only [padED, Fin.lastCases_last] at this
    exact zero_ne_one this
  · apply hne
    rw [eq_bot_iff, quarterU, Submodule.span_le]
    rintro h ⟨-, hh⟩
    have h1 := hh _ hl
    simp only [padED, Fin.lastCases_last] at h1
    rw [hln, LinearMap.smul_apply, smul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (inv_ne_zero hx0)
    · by_contra hh0
      exact muF_ne_zero e hli' (fun h3 => hh0 (by rw [h3]; exact Submodule.zero_mem _)) h2

end Circle.QC2
