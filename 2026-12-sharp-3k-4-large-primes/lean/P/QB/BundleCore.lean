import Mathlib
import P.Fuchs.GenRank

/-!
# QB/BundleCore — sections of a subbundle of `⊕ 𝒪(e_i)` on `ℙ¹` with a Plücker section (elementary)

An elementary proof (saturation and column reduction of a polynomial kernel basis; Wolovich/Forney) of the
special case of Grothendieck's splitting theorem used in Q38:

**`core_sections`.** Let `𝒦 ⊆ ℂ[X]^ι` be a saturated `ℂ[X]`-submodule (`(X − a) z ∈ 𝒦 ⇒ z ∈ 𝒦`) containing `p`
vectors whose `p × p` minors are not all zero, and `π` a family indexed by the `p`-subsets with
`deg π_I ≤ Σ_{i ∈ I} e_i`, not all zero, proportional to the minors of every `p` vectors of `𝒦`. Then the vectors of
`𝒦` with `deg z_i ≤ e_i` form a space of dimension `≥ p`.

Proof: (1) saturate: while all minors vanish at some `a`, replace a column by `(Σ c_j b_j)/(X − a)` with
`Σ c_j b_j(a) = 0` (the minors drop a factor `X − a`); then the minors generate the unit ideal, so `π = λ·minors`
with `λ` a polynomial and `deg minor_I ≤ deg π_I ≤ Σ_I e_i`. (2) column-reduce `X^{E − e_i} b_{ij}` (minors unchanged)
until the leading columns are independent; then `deg minor_{I₀} = Σ_j cdeg_j − Σ_{I₀}(E − e_i)` for some `I₀`, so
`Σ_j cdeg_j ≤ pE`. (3) the vectors `X^k b_j`, `k ≤ E − cdeg_j`, lie in the window and are independent: at least
`Σ_j (E + 1 − cdeg_j) ≥ p` of them.
-/

open Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle.QB.Bundle

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- the `p × p` minor on the rows `r a` of `p` columns -/
def minorR (B : Fin p → ι → ℂ[X]) (r : Fin p → ι) : ℂ[X] :=
  (Matrix.of fun a b : Fin p => B b (r a)).det

/-- the window `deg z_i ≤ e_i` inside `𝒦` -/
def winSp (e : ι → ℕ) (𝒦 : Submodule ℂ[X] (ι → ℂ[X])) : Submodule ℂ (ι → ℂ[X]) :=
  𝒦.restrictScalars ℂ ⊓ Submodule.pi Set.univ fun i => degreeLE ℂ (e i)

lemma mem_winSp {e : ι → ℕ} {𝒦 : Submodule ℂ[X] (ι → ℂ[X])} {z : ι → ℂ[X]} :
    z ∈ winSp e 𝒦 ↔ z ∈ 𝒦 ∧ ∀ i, (z i).natDegree ≤ e i := by
  simp only [winSp, Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_pi, Set.mem_univ,
    true_implies, mem_degreeLE]
  exact and_congr_right fun _ => forall_congr' fun i => natDegree_le_iff_degree_le.symm

instance (e : ι → ℕ) (𝒦 : Submodule ℂ[X] (ι → ℂ[X])) : FiniteDimensional ℂ (winSp e 𝒦) := by
  classical
  set E := Finset.univ.sup e
  let φ : (ι → Fin (E + 1) → ℂ) →ₗ[ℂ] (ι → ℂ[X]) :=
    { toFun := fun c i => ∑ k : Fin (E + 1), C (c i k) * X ^ (k : ℕ)
      map_add' := fun c c' => by funext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by funext i; simp [Finset.mul_sum, mul_assoc, smul_eq_C_mul] }
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range φ) fun z hz => ?_
  rw [mem_winSp] at hz
  refine ⟨fun i k => (z i).coeff k, funext fun i => ?_⟩
  have hle : (z i).natDegree < E + 1 :=
    Nat.lt_succ_of_le ((hz.2 i).trans (Finset.le_sup (f := e) (Finset.mem_univ i)))
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
  conv_rhs => rw [(z i).as_sum_range' (E + 1) hle]
  rw [← Fin.sum_univ_eq_sum_range (fun k => monomial k ((z i).coeff k))]
  exact Finset.sum_congr rfl fun k _ => C_mul_X_pow_eq_monomial

/-- a nonzero minor makes the columns independent over `ℂ[X]` -/
lemma linearIndependent_of_minor (B : Fin p → ι → ℂ[X]) {r : Fin p → ι} (h : minorR B r ≠ 0) :
    LinearIndependent ℂ[X] B := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hv : (Matrix.of fun a b : Fin p => B b (r a)).mulVec g = 0 := by
    funext a
    have := congrFun hg (r a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero h hv)

/-- **counting step**: independent vectors of `𝒦` with slack `m_k` in the window give `Σ (m_k + 1)`
dimensions -/
lemma le_finrank_winSp {κ : Type*} [Fintype κ] (e : ι → ℕ) (𝒦 : Submodule ℂ[X] (ι → ℂ[X]))
    (b : κ → ι → ℂ[X]) (hb : ∀ k, b k ∈ 𝒦) (hind : LinearIndependent ℂ[X] b) (m : κ → ℕ)
    (hm : ∀ k i, b k i ≠ 0 → (b k i).natDegree + m k ≤ e i) :
    ∑ k, (m k + 1) ≤ finrank ℂ (winSp e 𝒦) := by
  classical
  -- the map `(a_k) ↦ Σ a_k b_k` on `Π_k (polynomials of degree < m_k + 1)`
  let D := fun k => degreeLT ℂ (m k + 1)
  let φ : ((k : κ) → D k) →ₗ[ℂ] (ι → ℂ[X]) :=
    { toFun := fun a => ∑ k, (a k : ℂ[X]) • b k
      map_add' := fun a a' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.smul_sum, smul_assoc] }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have := Fintype.linearIndependent_iff.1 hind (fun k => (a k : ℂ[X])) ha
    funext k
    exact Subtype.ext (this k)
  have hrange : ∀ a, φ a ∈ winSp e 𝒦 := by
    intro a
    rw [mem_winSp]
    refine ⟨Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hb k), fun i => ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    have h1 := (a k).2
    rw [mem_degreeLT] at h1
    have h2 : (a k : ℂ[X]).natDegree ≤ m k := by
      by_cases h0 : (a k : ℂ[X]) = 0
      · rw [h0]; simp
      · rw [degree_eq_natDegree h0] at h1; exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h1)
    by_cases hb0 : b k i = 0
    · rw [hb0, mul_zero, natDegree_zero]; exact Nat.zero_le _
    exact (natDegree_mul_le).trans (by have := hm k i hb0; omega)
  let ψ : ((k : κ) → D k) →ₗ[ℂ] winSp e 𝒦 := LinearMap.codRestrict _ φ hrange
  have hψ : Function.Injective ψ := fun a a' h => hφ (congrArg Subtype.val h)
  have hfin := LinearMap.finrank_le_finrank_of_injective hψ
  have hdim : finrank ℂ ((k : κ) → D k) = ∑ k, (m k + 1) := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun k _ => by
      rw [LinearEquiv.finrank_eq (degreeLTEquiv ℂ (m k + 1)), Module.finrank_fin_fun]
  rw [hdim] at hfin
  exact hfin

lemma coeff_prod_degs {κ : Type*} (s : Finset κ) (f : κ → ℂ[X]) (d : κ → ℕ)
    (h : ∀ k ∈ s, (f k).natDegree ≤ d k) :
    (∏ k ∈ s, f k).coeff (∑ k ∈ s, d k) = ∏ k ∈ s, (f k).coeff (d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      coeff_mul_add_eq_of_natDegree_le (h a (Finset.mem_insert_self _ _))
        ((natDegree_prod_le s f).trans (Finset.sum_le_sum fun k hk => h k (Finset.mem_insert_of_mem hk))),
      ih fun k hk => h k (Finset.mem_insert_of_mem hk)]

lemma natDegree_prod_degs {κ : Type*} (s : Finset κ) (f : κ → ℂ[X]) (d : κ → ℕ)
    (h : ∀ k ∈ s, (f k).natDegree ≤ d k) : (∏ k ∈ s, f k).natDegree ≤ ∑ k ∈ s, d k :=
  (natDegree_prod_le s f).trans (Finset.sum_le_sum h)

/-- the determinant of a polynomial matrix whose column `b` has degrees `≤ d b`: degree `≤ Σ d`, top
coefficient the determinant of the coefficients of `X^{d b}` -/
lemma det_degs (M : Matrix (Fin p) (Fin p) ℂ[X]) (d : Fin p → ℕ) (h : ∀ a b, (M a b).natDegree ≤ d b) :
    M.det.natDegree ≤ ∑ b, d b ∧
      M.det.coeff (∑ b, d b) = (Matrix.of fun a b => (M a b).coeff (d b)).det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_intCast, zero_add]
    exact natDegree_prod_degs _ _ _ fun b _ => h _ _
  · rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, coeff_intCast_mul, Units.smul_def, zsmul_eq_mul,
      coeff_prod_degs _ _ _ fun b _ => h _ _]
    simp

/-- replacing column `j₀` by `Σ_j u_j b_j` multiplies every minor by `u_{j₀}` -/
lemma minorR_update (B : Fin p → ι → ℂ[X]) (j₀ : Fin p) (u : Fin p → ℂ[X]) (r : Fin p → ι) :
    minorR (Function.update B j₀ fun i => ∑ j, u j * B j i) r = u j₀ * minorR B r := by
  rw [minorR, minorR, ← smul_eq_mul, ← Matrix.det_updateCol_sum]
  congr 1
  ext a b
  by_cases hb : b = j₀
  · subst hb; simp [Matrix.updateCol_apply]
  · simp [Matrix.updateCol_apply, hb, Function.update_of_ne hb]

/-- a minor of the values at `a` is the value of the minor -/
lemma eval_minorR (B : Fin p → ι → ℂ[X]) (r : Fin p → ι) (a : ℂ) :
    (minorR B r).eval a = (Matrix.of fun a' b : Fin p => (B b (r a')).eval a).det := by
  rw [minorR, ← coe_evalRingHom, RingHom.map_det]
  rfl

/-- `p` independent columns have a nonzero `p × p` minor -/
lemma exists_minor_ne_zero (cols : Fin p → ι → ℂ) (h : LinearIndependent ℂ cols) :
    ∃ r : Fin p → ι, (Matrix.of fun a b : Fin p => cols b (r a)).det ≠ 0 := by
  classical
  set M : Matrix ι (Fin p) ℂ := Matrix.of fun i b => cols b i
  have hM : M.rank = p := by
    rw [← Matrix.finrank_span_range_col]
    have : M.col = cols := rfl
    rw [this, finrank_span_eq_card h, Fintype.card_fin]
  obtain ⟨r, c, hrc⟩ := Fuchs.exists_det_submatrix_ne_zero M p hM.ge
  have hc : Function.Injective c := by
    intro b b' hbb'
    by_contra hne
    exact hrc (Matrix.det_zero_of_column_eq hne fun k => by simp [hbb'])
  set σ := Equiv.ofBijective c ⟨hc, Finite.injective_iff_surjective.1 hc⟩
  refine ⟨r, fun h0 => hrc ?_⟩
  have : M.submatrix r c = (Matrix.of fun a b : Fin p => cols b (r a)).submatrix id σ := by
    ext a b; rfl
  rw [this, Matrix.det_permute', h0, mul_zero]

/-- **saturation**: columns of `𝒦` whose minors have no common root -/
lemma exists_saturated (𝒦 : Submodule ℂ[X] (ι → ℂ[X]))
    (hsat : ∀ (a : ℂ) (z : ι → ℂ[X]), (fun i => (X - C a) * z i) ∈ 𝒦 → z ∈ 𝒦) (r₁ : Fin p → ι) :
    ∀ (n : ℕ) (B : Fin p → ι → ℂ[X]), (∀ j, B j ∈ 𝒦) → minorR B r₁ ≠ 0 →
      (minorR B r₁).natDegree = n →
      ∃ S : Fin p → ι → ℂ[X], (∀ j, S j ∈ 𝒦) ∧ minorR S r₁ ≠ 0 ∧
        ∀ a : ℂ, ∃ r, (minorR S r).eval a ≠ 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB h1 hn
  by_cases hall : ∀ a : ℂ, ∃ r, (minorR B r).eval a ≠ 0
  · exact ⟨B, hB, h1, hall⟩
  push Not at hall
  obtain ⟨a, ha⟩ := hall
  -- the values at `a` are dependent
  have hdep : ¬ LinearIndependent ℂ (fun j i => (B j i).eval a) := by
    intro hli
    obtain ⟨r, hr⟩ := exists_minor_ne_zero _ hli
    exact hr (by rw [← eval_minorR]; exact ha r)
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hc, j₀, hj₀⟩ := hdep
  set w : ι → ℂ[X] := fun i => ∑ j, C (c j) * B j i with hw
  have hwa : ∀ i, (w i).IsRoot a := by
    intro i
    have := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [w, IsRoot, eval_finsetSum, eval_mul, eval_C]
    rw [← this]
  set w' : ι → ℂ[X] := fun i => w i /ₘ (X - C a)
  have hww : (fun i => (X - C a) * w' i) = w :=
    funext fun i => mul_divByMonic_eq_iff_isRoot.2 (hwa i)
  have hw𝒦 : w ∈ 𝒦 := by
    have : w = ∑ j, C (c j) • B j := by
      funext i; simp [w, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem 𝒦 _ (hB j)
  have hw'𝒦 : w' ∈ 𝒦 := hsat a w' (hww ▸ hw𝒦)
  set S₁ := Function.update B j₀ w'
  have hS₁ : ∀ j, S₁ j ∈ 𝒦 := by
    intro j
    by_cases hj : j = j₀
    · subst hj; simp [S₁, hw'𝒦]
    · simp [S₁, Function.update_of_ne hj, hB j]
  have hrel : ∀ r, (X - C a) * minorR S₁ r = C (c j₀) * minorR B r := by
    intro r
    have e1 := minorR_update B j₀ (fun j => C (c j)) r
    have e2 := minorR_update S₁ j₀ (Pi.single j₀ (X - C a) : Fin p → ℂ[X]) r
    have hupd : Function.update S₁ j₀ (fun i => ∑ j, (Pi.single j₀ (X - C a) : Fin p → ℂ[X]) j * S₁ j i) =
        Function.update B j₀ (fun i => ∑ j, C (c j) * B j i) := by
      rw [show (fun i => ∑ j, (Pi.single j₀ (X - C a) : Fin p → ℂ[X]) j * S₁ j i) = fun i => (X - C a) * w' i by
        funext i
        rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [S₁]]
      rw [hww]
      simp [S₁, hw]
    rw [hupd, e1, Pi.single_eq_same] at e2
    exact e2.symm
  have hne : minorR S₁ r₁ ≠ 0 := by
    intro h0
    have := hrel r₁
    rw [h0, mul_zero] at this
    exact mul_ne_zero (C_ne_zero.2 hj₀) h1 this.symm
  have hdeg : (minorR S₁ r₁).natDegree < n := by
    have := congrArg natDegree (hrel r₁)
    rw [natDegree_mul (X_sub_C_ne_zero a) hne, natDegree_X_sub_C, natDegree_C_mul hj₀, hn] at this
    omega
  exact ih _ hdeg S₁ hS₁ hne rfl

/-- the columns scaled to a common weight: `X^{E − e_i} b_{ij}` -/
def hatB (e : ι → ℕ) (E : ℕ) (B : Fin p → ι → ℂ[X]) (j : Fin p) (i : ι) : ℂ[X] :=
  X ^ (E - e i) * B j i

/-- column degree of the scaled columns -/
def cdeg (e : ι → ℕ) (E : ℕ) (B : Fin p → ι → ℂ[X]) (j : Fin p) : ℕ :=
  Finset.univ.sup fun i => (hatB e E B j i).natDegree

/-- leading coefficient columns -/
def leadCol (e : ι → ℕ) (E : ℕ) (B : Fin p → ι → ℂ[X]) (j : Fin p) : ι → ℂ :=
  fun i => (hatB e E B j i).coeff (cdeg e E B j)

lemma natDegree_hatB_le (e : ι → ℕ) (E : ℕ) (B : Fin p → ι → ℂ[X]) (j : Fin p) (i : ι) :
    (hatB e E B j i).natDegree ≤ cdeg e E B j :=
  Finset.le_sup (f := fun i => (hatB e E B j i).natDegree) (Finset.mem_univ i)

lemma minorR_zero_col (B : Fin p → ι → ℂ[X]) {j₀ : Fin p} (h : B j₀ = 0) (r : Fin p → ι) :
    minorR B r = 0 := by
  rw [minorR]
  exact Matrix.det_eq_zero_of_column_eq_zero j₀ fun a => by simp [h]

/-- **column reduction**: same minors, independent leading columns -/
lemma exists_reduced (e : ι → ℕ) (E : ℕ) (𝒦 : Submodule ℂ[X] (ι → ℂ[X])) :
    ∀ (n : ℕ) (B : Fin p → ι → ℂ[X]), (∀ j, B j ∈ 𝒦) → (∃ r, minorR B r ≠ 0) →
      ∑ j, cdeg e E B j = n →
      ∃ R : Fin p → ι → ℂ[X], (∀ j, R j ∈ 𝒦) ∧ (∀ r, minorR R r = minorR B r) ∧
        LinearIndependent ℂ (leadCol e E R) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB hind hn
  by_cases hli : LinearIndependent ℂ (leadCol e E B)
  · exact ⟨B, hB, fun _ => rfl, hli⟩
  rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨c, hc, j₁, hj₁⟩ := hli
  have hs : (Finset.univ.filter fun j => c j ≠ 0).Nonempty := ⟨j₁, by simp [hj₁]⟩
  obtain ⟨j₀, hj₀s, hmax⟩ := Finset.exists_max_image _ (cdeg e E B) hs
  have hj₀ : c j₀ ≠ 0 := (Finset.mem_filter.1 hj₀s).2
  set d := cdeg e E B
  set u : Fin p → ℂ[X] := fun j => C (c j / c j₀) * X ^ (d j₀ - d j)
  set B' := Function.update B j₀ fun i => ∑ j, u j * B j i with hB'
  have hminor : ∀ r, minorR B' r = minorR B r := by
    intro r
    rw [hB', minorR_update]
    simp [u, div_self hj₀]
  have hB'𝒦 : ∀ j, B' j ∈ 𝒦 := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [hB', Function.update_self]
      have : (fun i => ∑ j, u j * B j i) = ∑ j, u j • B j := by
        funext i; simp [Finset.sum_apply]
      rw [this]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem 𝒦 _ (hB j)
    · simp [hB', Function.update_of_ne hj, hB j]
  -- the new column `j₀`
  have hhat : ∀ i, hatB e E B' j₀ i = ∑ j, C (c j / c j₀) * (X ^ (d j₀ - d j) * hatB e E B j i) := by
    intro i
    simp only [hatB, hB', Function.update_self, u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hterm : ∀ i j, (C (c j / c j₀) * (X ^ (d j₀ - d j) * hatB e E B j i)).natDegree ≤ d j₀ := by
    intro i j
    by_cases hcj : c j = 0
    · simp [hcj]
    · have hle : d j ≤ d j₀ := hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hcj⟩)
      refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
      have : (hatB e E B j i).natDegree ≤ d j := natDegree_hatB_le e E B j i
      rw [natDegree_X_pow]; omega
  have hdeg : ∀ i, (hatB e E B' j₀ i).natDegree ≤ d j₀ := fun i => by
    rw [hhat]; exact natDegree_sum_le_of_forall_le _ _ fun j _ => hterm i j
  have htop : ∀ i, (hatB e E B' j₀ i).coeff (d j₀) = 0 := by
    intro i
    rw [hhat, finsetSum_coeff]
    have h1 : ∀ j, (C (c j / c j₀) * (X ^ (d j₀ - d j) * hatB e E B j i)).coeff (d j₀) =
        (c j / c j₀) * leadCol e E B j i := by
      intro j
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hle : d j ≤ d j₀ := hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hcj⟩)
        rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), show d j₀ - (d j₀ - d j) = d j by omega]
        rfl
    simp only [h1]
    have := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    calc ∑ j, c j / c j₀ * leadCol e E B j i = (∑ j, c j * leadCol e E B j i) / c j₀ := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [this, zero_div]
  -- the column degree drops
  obtain ⟨r₀, hr₀⟩ := hind
  have hd0 : 1 ≤ d j₀ := by
    by_contra h0
    have h00 : d j₀ = 0 := by omega
    have hz : B' j₀ = 0 := by
      funext i
      have h2 : hatB e E B' j₀ i = 0 := by
        have := hdeg i; rw [h00] at this
        rw [eq_C_of_natDegree_le_zero this, ← h00, htop i, map_zero]
      simpa [hatB, pow_ne_zero] using h2
    exact hr₀ (by rw [← hminor r₀]; exact minorR_zero_col B' hz r₀)
  have hcd : cdeg e E B' j₀ < d j₀ := by
    have : cdeg e E B' j₀ ≤ d j₀ - 1 := Finset.sup_le fun i _ => by
      have h1 := hdeg i
      have h2 := htop i
      by_contra hlt
      have : (hatB e E B' j₀ i).natDegree = d j₀ := by omega
      rw [← this, coeff_natDegree, leadingCoeff_eq_zero] at h2
      rw [h2] at this; simp at this; omega
    omega
  have hother : ∀ j, j ≠ j₀ → cdeg e E B' j = d j := by
    intro j hj
    simp [cdeg, hatB, hB', Function.update_of_ne hj, d]
  have hsum : ∑ j, cdeg e E B' j < n := by
    rw [← hn, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have : ∑ j ∈ Finset.univ.erase j₀, cdeg e E B' j = ∑ j ∈ Finset.univ.erase j₀, d j :=
      Finset.sum_congr rfl fun j hj => hother j (Finset.ne_of_mem_erase hj)
    rw [this]; omega
  obtain ⟨R, hR, hRm, hRli⟩ := ih _ hsum B' hB'𝒦 ⟨r₀, by rw [hminor]; exact hr₀⟩ rfl
  exact ⟨R, hR, fun r => (hRm r).trans (hminor r), hRli⟩

/-- polynomials without common root generate the unit ideal -/
lemma exists_comb_eq_one {κ : Type*} [Fintype κ] (f : κ → ℂ[X]) (h : ∀ a : ℂ, ∃ k, (f k).eval a ≠ 0) :
    ∃ u : κ → ℂ[X], ∑ k, u k * f k = 1 := by
  classical
  set I : Ideal ℂ[X] := Ideal.span (Set.range f)
  set g := Submodule.IsPrincipal.generator I
  have hI : I = Ideal.span {g} := (Ideal.span_singleton_generator I).symm
  have hdvd : ∀ k, g ∣ f k := fun k => by
    have : f k ∈ I := Ideal.subset_span ⟨k, rfl⟩
    rw [hI, Ideal.mem_span_singleton] at this
    exact this
  have hg : IsUnit g := by
    by_contra hu
    by_cases hg0 : g = 0
    · obtain ⟨k, hk⟩ := h 0
      have := hdvd k
      rw [hg0, zero_dvd_iff] at this
      exact hk (by rw [this, eval_zero])
    · have hdeg : g.degree ≠ 0 := fun h0 => hu (isUnit_iff_degree_eq_zero.2 h0)
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root g hdeg
      obtain ⟨k, hk⟩ := h a
      obtain ⟨q, hq⟩ := hdvd k
      exact hk (by rw [hq, eval_mul, ha.eq_zero, zero_mul])
  have h1 : (1 : ℂ[X]) ∈ I := by rw [hI, Ideal.span_singleton_eq_top.2 hg]; trivial
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ[X]).1 h1
  exact ⟨u, by simpa [smul_eq_mul] using hu⟩

/-- **sections of a subbundle with a Plücker section** (the special case of Grothendieck's splitting theorem
used in Q38) -/
theorem core_sections (e : ι → ℕ) (𝒦 : Submodule ℂ[X] (ι → ℂ[X]))
    (hsat : ∀ (a : ℂ) (z : ι → ℂ[X]), (fun i => (X - C a) * z i) ∈ 𝒦 → z ∈ 𝒦)
    (π : (Fin p → ι) → ℂ[X]) (hπdeg : ∀ r, (π r).natDegree ≤ ∑ a, e (r a)) (hπ : ∃ r, π r ≠ 0)
    (hpl : ∀ B : Fin p → ι → ℂ[X], (∀ j, B j ∈ 𝒦) → ∀ r r', minorR B r * π r' = minorR B r' * π r)
    (B₀ : Fin p → ι → ℂ[X]) (hB₀ : ∀ j, B₀ j ∈ 𝒦) (r₁ : Fin p → ι) (h1 : minorR B₀ r₁ ≠ 0) :
    p ≤ finrank ℂ (winSp e 𝒦) := by
  classical
  -- (1) saturation
  obtain ⟨S, hS, hS1, hSroot⟩ := exists_saturated 𝒦 hsat r₁ _ B₀ hB₀ h1 rfl
  obtain ⟨u, hu⟩ := exists_comb_eq_one (fun r => minorR S r) hSroot
  set lam := ∑ s, u s * π s
  have hπS : ∀ r, π r = minorR S r * lam := by
    intro r
    calc π r = (∑ s, u s * minorR S s) * π r := by rw [hu, one_mul]
      _ = ∑ s, u s * (minorR S s * π r) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s, u s * (minorR S r * π s) := Finset.sum_congr rfl fun s _ => by rw [hpl S hS s r]
      _ = minorR S r * lam := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  have hlam : lam ≠ 0 := by
    obtain ⟨r, hr⟩ := hπ
    intro h0; exact hr (by rw [hπS r, h0, mul_zero])
  -- (2) column reduction
  set E := Finset.univ.sup e
  have hE : ∀ i, e i ≤ E := fun i => Finset.le_sup (f := e) (Finset.mem_univ i)
  obtain ⟨R, hR, hRm, hRli⟩ := exists_reduced e E 𝒦 _ S hS ⟨r₁, hS1⟩ rfl
  obtain ⟨r₀, hr₀⟩ := exists_minor_ne_zero _ hRli
  set M : Matrix (Fin p) (Fin p) ℂ[X] := Matrix.of fun a b => hatB e E R b (r₀ a)
  have hMdet : M.det = X ^ (∑ a, (E - e (r₀ a))) * minorR R r₀ := by
    have h := Matrix.det_mul_column (fun a => (X : ℂ[X]) ^ (E - e (r₀ a)))
      (Matrix.of fun a b => R b (r₀ a))
    simp only [Matrix.of_apply] at h
    rw [Finset.prod_pow_eq_pow_sum] at h
    exact h
  obtain ⟨hdle, hdco⟩ := det_degs M (cdeg e E R) fun a b => natDegree_hatB_le e E R b (r₀ a)
  have hco : M.det.coeff (∑ b, cdeg e E R b) ≠ 0 := by rw [hdco]; exact hr₀
  have hMdeg : M.det.natDegree = ∑ b, cdeg e E R b := le_antisymm hdle (le_natDegree_of_ne_zero hco)
  have hm0 : minorR R r₀ ≠ 0 := by
    intro h0; apply hco; rw [hMdet, h0, mul_zero, coeff_zero]
  have hdegm : (minorR R r₀).natDegree ≤ ∑ a, e (r₀ a) := by
    have h2 := hπS r₀
    rw [← hRm r₀] at h2
    have h3 : (minorR R r₀).natDegree ≤ (π r₀).natDegree := by
      rw [h2, natDegree_mul hm0 hlam]; omega
    exact h3.trans (hπdeg r₀)
  have hsum : ∑ b, cdeg e E R b ≤ p * E := by
    have hX : M.det.natDegree = ∑ a, (E - e (r₀ a)) + (minorR R r₀).natDegree := by
      rw [hMdet, natDegree_mul (pow_ne_zero _ X_ne_zero) hm0, natDegree_X_pow]
    have : ∑ a, (E - e (r₀ a)) + ∑ a, e (r₀ a) = p * E := by
      rw [← Finset.sum_add_distrib]
      rw [show (∑ a : Fin p, (E - e (r₀ a) + e (r₀ a))) = ∑ a : Fin p, E from
        Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (hE _)]
      simp
    omega
  -- (3) counting
  set F := Finset.univ.filter fun j => cdeg e E R j ≤ E
  have hRind : LinearIndependent ℂ[X] R := linearIndependent_of_minor R (by rw [hRm]; exact hS1)
  have hcount := le_finrank_winSp e 𝒦 (fun k : F => R k) (fun k => hR k)
    (hRind.comp _ Subtype.val_injective) (fun k => E - cdeg e E R k) (by
      intro k i h0
      have hk : cdeg e E R k ≤ E := (Finset.mem_filter.1 k.2).2
      have h1 := natDegree_hatB_le e E R k i
      rw [hatB, natDegree_mul (pow_ne_zero _ X_ne_zero) h0, natDegree_X_pow] at h1
      have := hE i; omega)
  have hsplit : ∑ k : F, (E - cdeg e E R k + 1) = ∑ j, ((E + 1) - cdeg e E R j) := by
    rw [Finset.sum_coe_sort F (fun j => E - cdeg e E R j + 1), Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by split_ifs with h <;> omega
  have hge : p ≤ ∑ j, ((E + 1) - cdeg e E R j) := by
    have h3 : ∑ j : Fin p, (E + 1) ≤ ∑ j, ((E + 1) - cdeg e E R j) + ∑ j, cdeg e E R j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
    nlinarith
  omega

end Circle.QB.Bundle
