import P.Claim4.ColBasis
import P.Claim4.PluckerDual
import P.Bases.Exists
import P.Bases.Shifts

/-!
# The degree count of Prop. bg, abstractly (paper w1-second.tex, proof of Prop. bg, lower bound)

Setting (no grid): `L` an `n × n` matrix over `F(T)` of rank `q` whose left and right kernels agree (the matrix
`𝓛_*` of Lemma leadminor, kernels `𝒦(T)`), and a polynomial array `𝒫` equal to the array of its order-`q` minors.
If a polynomial `g` divides every entry of `𝒫` (in the source `g = ∏ (T − ξ)^{ord_ξ}` from (O1), (O2)) and the
diagonal entries obey the degree bound `deg 𝒫_{I,I} ≤ qQ − 2 ∑_{v ∈ I} W_v` (entry degrees), then the space `𝒴` of
polynomial vectors `Y` with `Yᵀ L = 0` and `deg Y_v ≤ W_v` has

  `2 dim 𝒴 ≥ deg g + 2 ∑_v W_v − q Q`                                   (`degree_count`).

Proof as in the source: `L = U C Uᵀ` with `U` a saturated polynomial basis of the column space (ColBasis.lean),
`𝒫_{I,J} = m · det U_I · det U_J` with `m = det C` a **polynomial** (the minors of `U` generate the unit ideal),
divisible by `g`; a reduced polynomial basis `Y` of the left kernel (P/Bases), with shifts `c_j`; Plücker duality
(PluckerDual.lean) gives `deg det U_{I'} = deg det Y_I` for complementary positions (both minor families coprime);
for the position `I` of a nonzero leading minor, `deg det Y_I ≥ ∑_I W + ∑ c`; and `dim 𝒴 ≥ −∑ c` (shifted vectors,
P/Bases/Shifts.lean).
-/

open Polynomial Matrix Module

noncomputable section

namespace Claim4

variable {F : Type*} [Field F]

local notation "Rt" => FractionRing F[X]

local notation "φ" => algebraMap F[X] (FractionRing F[X])

/-- **`𝒴`**: bounded polynomial vectors in the left kernel of `L` -/
def secY {n : ℕ} (L : Matrix (Fin n) (Fin n) Rt) (W : Fin n → ℕ) : Submodule F (Fin n → F[X]) where
  carrier := {Y | (∀ v, (Y v).natDegree ≤ W v) ∧ (fun v => φ (Y v)) ᵥ* L = 0}
  zero_mem' := ⟨fun v => by simp, by
    have : (fun v => φ ((0 : Fin n → F[X]) v)) = 0 := by funext v; simp
    rw [this, Matrix.zero_vecMul]⟩
  add_mem' := by
    rintro Y Y' ⟨hd, hk⟩ ⟨hd', hk'⟩
    refine ⟨fun v => (natDegree_add_le _ _).trans (max_le (hd v) (hd' v)), ?_⟩
    have : (fun v => φ ((Y + Y') v)) = (fun v => φ (Y v)) + fun v => φ (Y' v) := by
      funext v; simp
    rw [this, Matrix.add_vecMul, hk, hk', add_zero]
  smul_mem' := by
    rintro c Y ⟨hd, hk⟩
    refine ⟨fun v => (natDegree_smul_le _ _).trans (hd v), ?_⟩
    have : (fun v => φ ((c • Y) v)) = algebraMap F Rt c • fun v => φ (Y v) := by
      funext v
      simp [Algebra.smul_def, IsScalarTower.algebraMap_apply F F[X] Rt]
    rw [this, Matrix.smul_vecMul, hk, smul_zero]

instance secY_finite {n : ℕ} (L : Matrix (Fin n) (Fin n) Rt) (W : Fin n → ℕ) : Module.Finite F (secY L W) := by
  classical
  set B := Finset.univ.sup W
  let f : secY L W →ₗ[F] (Fin n × Fin (B + 1) → F) :=
    { toFun := fun Y p => (Y.1 p.1).coeff p.2
      map_add' := fun Y Y' => by funext p; simp
      map_smul' := fun c Y => by funext p; simp }
  refine Module.Finite.of_injective f fun Y Y' h => ?_
  apply Subtype.ext
  funext v
  ext k
  by_cases hk : k ≤ B
  · exact congrFun h (v, ⟨k, Nat.lt_succ_of_le hk⟩)
  · have hv : W v ≤ B := Finset.le_sup (f := W) (Finset.mem_univ v)
    rw [coeff_eq_zero_of_natDegree_lt (by have := Y.2.1 v; omega),
      coeff_eq_zero_of_natDegree_lt (by have := Y'.2.1 v; omega)]

/-- coprime polynomials (no common nonunit divisor) combine to `1` -/
theorem exists_sum_eq_one {ι : Type*} [Fintype ι] (f : ι → F[X]) (h : ∀ p, (∀ i, p ∣ f i) → IsUnit p) :
    ∃ a : ι → F[X], ∑ i, a i * f i = 1 := by
  obtain ⟨g, hg⟩ := (Submodule.IsPrincipal.principal (Ideal.span (Set.range f)))
  have hdvd : ∀ i, g ∣ f i := fun i => by
    have : f i ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨i, rfl⟩
    rw [hg] at this
    exact Ideal.mem_span_singleton.1 this
  have htop : Ideal.span (Set.range f) = ⊤ := by
    rw [hg]; exact Ideal.span_singleton_eq_top.2 (h g hdvd)
  have h1 : (1 : F[X]) ∈ Ideal.span (Set.range f) := by rw [htop]; trivial
  exact (Ideal.mem_span_range_iff_exists_fun).1 h1

/-- an injective position map extends to an equivalence, on the right -/
theorem exists_equiv_inr {n q κ : ℕ} (hn : q + κ = n) (K : Fin κ → Fin n) (hK : Function.Injective K) :
    ∃ e : Fin q ⊕ Fin κ ≃ Fin n, ∀ j, e (Sum.inr j) = K j := by
  classical
  have hc : Fintype.card {v // v ∉ Set.range K} = q := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective hK, Fintype.card_fin]
    omega
  let e₁ : Fin q ≃ {v // v ∉ Set.range K} := (Fintype.equivOfCardEq (by rw [hc, Fintype.card_fin]))
  let e₂ : Fin κ ≃ Set.range K := Equiv.ofInjective K hK
  refine ⟨(Equiv.sumCongr e₁ e₂).trans ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ Set.range K))),
    fun j => ?_⟩
  simp [e₂, Equiv.sumCompl]

/-- an injective position map extends to an equivalence, on the left -/
theorem exists_equiv_inl {n q κ : ℕ} (hn : q + κ = n) (I : Fin q → Fin n) (hI : Function.Injective I) :
    ∃ e : Fin q ⊕ Fin κ ≃ Fin n, ∀ j, e (Sum.inl j) = I j := by
  obtain ⟨e, he⟩ := exists_equiv_inr (by omega : κ + q = n) I hI
  exact ⟨(Equiv.sumComm _ _).trans e, fun j => he j⟩

theorem det_eq_zero_of_not_injective {R : Type*} [CommRing R] {n k : ℕ} (Y : Matrix (Fin n) (Fin k) R)
    (K : Fin k → Fin n) (hK : ¬ Function.Injective K) : (Y.submatrix K id).det = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, K a = K b ∧ a ≠ b := by
    by_contra h; push_neg at h; exact hK fun a b e => h a b e
  exact Matrix.det_zero_of_row_eq hne (by funext j; simp [hab])

theorem linIndep_mul_unit {n k : ℕ} (Y : Matrix (Fin n) (Fin k) F[X]) (V : Matrix (Fin k) (Fin k) F[X])
    (hY : LinearIndependent F[X] Y.col) (hV : IsUnit V.det) : LinearIndependent F[X] (Y * V).col := by
  rw [Fintype.linearIndependent_iff] at hY ⊢
  intro r hr
  have hcol : ∀ (A : Matrix (Fin n) (Fin k) F[X]) (s : Fin k → F[X]), ∑ i, s i • A.col i = A *ᵥ s := by
    intro A s; funext v; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col_apply, mul_comm]
  rw [hcol, ← Matrix.mulVec_mulVec] at hr
  have h1 := hY (V *ᵥ r) (by rw [hcol]; exact hr)
  have h2 : V *ᵥ r = 0 := funext h1
  have := congrArg (fun z => V⁻¹ *ᵥ z) h2
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hV, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact fun i => congrFun this i

theorem natDegree_intCast_mul (s : ℤˣ) (p : F[X]) : (((s : ℤ) : F[X]) * p).natDegree = p.natDegree := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

/-- **the degree count** -/
theorem degree_count {n q : ℕ} (L : Matrix (Fin n) (Fin n) Rt) (hrank : L.rank = q)
    (hker : ∀ y, y ᵥ* L = 0 ↔ L *ᵥ y = 0)
    (P : (Fin q → Fin n) → (Fin q → Fin n) → F[X]) (hP : ∀ I J, φ (P I J) = (L.submatrix I J).det)
    (g : F[X]) (hg : ∀ I J, g ∣ P I J) (W : Fin n → ℕ) (Qd : ℕ)
    (hdeg : ∀ I, P I I ≠ 0 → (P I I).natDegree + 2 * ∑ j, W (I j) ≤ q * Qd) :
    (g.natDegree : ℤ) + 2 * ∑ v, (W v : ℤ) - q * Qd ≤ 2 * finrank F (secY L W) := by
  classical
  have hinj := IsFractionRing.injective F[X] Rt
  obtain ⟨U, C, hindU, hC, hLC, hcopU, hkerU⟩ := exists_colBasis L q hrank hker
  -- the polynomial `m = det C`
  set p : (Fin q → Fin n) → F[X] := fun I => (U.submatrix I id).det
  have hpφ : ∀ I, ((U.map φ).submatrix I id).det = φ (p I) := fun I => by
    simp only [p, RingHom.map_det]; rfl
  obtain ⟨a, ha⟩ := exists_sum_eq_one p hcopU
  set m : F[X] := ∑ I, ∑ J, a I * a J * P I J
  have hPm : ∀ I J, φ (P I J) = φ (p I) * C.det * φ (p J) := fun I J => by
    rw [hP, hLC, minor_eq, hpφ, hpφ]
  have hm : φ m = C.det := by
    have h0 : ∑ I, ∑ J, a I * a J * (p I * p J) = 1 := by
      calc ∑ I, ∑ J, a I * a J * (p I * p J) = (∑ I, a I * p I) * (∑ J, a J * p J) := by
            rw [Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
        _ = 1 := by rw [ha, one_mul]
    have h1 : φ (∑ I, ∑ J, a I * a J * (p I * p J)) = 1 := by rw [h0, map_one]
    simp only [m, map_sum, map_mul, hPm]
    simp only [map_sum, map_mul] at h1
    calc ∑ I, ∑ J, φ (a I) * φ (a J) * (φ (p I) * C.det * φ (p J))
        = C.det * ∑ I, ∑ J, φ (a I) * φ (a J) * (φ (p I) * φ (p J)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => by ring
      _ = C.det := by rw [h1, mul_one]
  have hm0 : m ≠ 0 := fun h => hC (by rw [← hm, h, map_zero])
  have hPpoly : ∀ I J, P I J = p I * m * p J := fun I J => hinj (by rw [hPm, map_mul, map_mul, hm])
  have hgm : g ∣ m := Finset.dvd_sum fun I _ => Finset.dvd_sum fun J _ => dvd_mul_of_dvd_right (hg I J) _
  -- the left kernel: a saturated basis of `ker Uᵀ`
  obtain ⟨κ, Yb, hindYb, hUY, hsatY, hspY, hindYb'⟩ := exists_satBasis Uᵀ
  have hn : q + κ = n := by
    have h := card_add_rank ((Uᵀ).map φ) (Yb.map φ) (by rw [← Matrix.map_mul, hUY,
      Matrix.map_zero _ (map_zero φ)]) hspY hindYb'
    have hr : ((Uᵀ).map φ).rank = q := by
      rw [Matrix.transpose_map, Matrix.rank_transpose, ← Matrix.finrank_span_range_col,
        finrank_span_eq_card hindU, Fintype.card_fin]
    omega
  have hkerpoly : ∀ y : Fin n → F[X], (fun v => φ (y v)) ᵥ* L = 0 ↔ Uᵀ *ᵥ y = 0 := by
    intro y
    rw [hkerU, ← Matrix.transpose_map, map_mulVec_poly]
    constructor
    · intro h; funext i; exact hinj ((congrFun h i).trans (map_zero φ).symm)
    · intro h; funext i; rw [h]; simp
  -- reduce it
  obtain ⟨V, c, hV, hred⟩ := PolyBasis.exists_reduced Yb (fun v => (W v : ℤ)) hindYb
  set Y := Yb * V
  have hindY : LinearIndependent F[X] Y.col := linIndep_mul_unit Yb V hindYb hV
  have hUY' : Uᵀ * Y = 0 := by simp only [Y, ← Matrix.mul_assoc, hUY, Matrix.zero_mul]
  have hsatY' : ∀ y, Uᵀ *ᵥ y = 0 → ∃ b, y = Y *ᵥ b := by
    intro y hy
    obtain ⟨b, rfl⟩ := hsatY y hy
    refine ⟨V⁻¹ *ᵥ b, ?_⟩
    simp only [Y, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV, Matrix.mul_one]
  have hcopY : ∀ r : F[X], (∀ K : Fin κ → Fin n, r ∣ (Y.submatrix K id).det) → IsUnit r :=
    fun r hr => PolyBasis.minors_coprime_of_saturated Uᵀ Y hindY hUY' hsatY' r hr
  set y : (Fin κ → Fin n) → F[X] := fun K => (Y.submatrix K id).det
  -- the good position
  obtain ⟨K, hKinj, hK⟩ := PolyBasis.exists_minor_lead_ne_zero hred
  obtain ⟨e, he⟩ := exists_equiv_inr hn K hKinj
  have heK : e ∘ Sum.inr = K := funext he
  -- duality with a nonzero minor of `U`
  obtain ⟨I₀, hI₀inj, hI₀⟩ := PolyBasis.exists_det_submatrix_ne_zero (U.map φ) hindU
  obtain ⟨e₁, he₁⟩ := exists_equiv_inl (κ := κ) hn I₀ hI₀inj
  have he₁I : e₁ ∘ Sum.inl = I₀ := funext he₁
  have hYU : (Y.map φ)ᵀ * U.map φ = 0 := by
    have : (Y.map φ)ᵀ * U.map φ = ((Uᵀ * Y)ᵀ).map φ := by
      clear_value Y
      ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, map_sum, mul_comm]
    rw [this, hUY', Matrix.transpose_zero, Matrix.map_zero _ (map_zero φ)]
  have hyφ : ∀ K' : Fin κ → Fin n, ((Y.map φ).submatrix K' id).det = φ (y K') := fun K' => by
    simp only [y, RingHom.map_det]; rfl
  set p₀ := p I₀
  set y₁ := y (e₁ ∘ Sum.inr)
  have hp₀ : p₀ ≠ 0 := fun h => hI₀ (by rw [hpφ, show p I₀ = p₀ from rfl, h, map_zero])
  have hdual : ∀ e' : Fin q ⊕ Fin κ ≃ Fin n,
      ((Equiv.Perm.sign (e'.trans e₁.symm) : ℤ) : F[X]) * p (e' ∘ Sum.inl) * y₁ = p₀ * y (e' ∘ Sum.inr) := by
    intro e'
    have h := plucker_dual (U.map φ) (Y.map φ) hYU e₁ (by rw [he₁I]; exact isUnit_iff_ne_zero.2 hI₀) e'
    rw [hpφ, hpφ, hyφ, hyφ, he₁I] at h
    apply hinj
    simpa only [map_mul, map_intCast] using h
  -- `p₀` and `y₁` have the same degree
  have hsq : ∀ s : ℤˣ, ((s : ℤ) : F[X]) * ((s : ℤ) : F[X]) = 1 := fun s => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hyK : y K ≠ 0 := by
    intro h0
    have := PolyBasis.det_icoeff_top hred.1 K
    rw [show (Y.submatrix K id).det = y K from rfl, h0] at this
    apply hK; rw [← this]; simp [PolyBasis.icoeff]
  have hy₁ : y₁ ≠ 0 := by
    intro h0; have := hdual e; rw [h0, mul_zero, heK] at this
    exact mul_ne_zero hp₀ hyK this.symm
  have hd1 : y₁ ∣ p₀ := by
    obtain ⟨b, hb⟩ := exists_sum_eq_one y hcopY
    have : ∀ K', y₁ ∣ p₀ * y K' := by
      intro K'
      by_cases hK' : Function.Injective K'
      · obtain ⟨e', he'⟩ := exists_equiv_inr hn K' hK'
        rw [show K' = e' ∘ Sum.inr from (funext he').symm, ← hdual e']
        exact dvd_mul_left _ _
      · rw [show y K' = 0 from det_eq_zero_of_not_injective Y K' hK', mul_zero]; exact dvd_zero _
    have h2 : p₀ = ∑ K', b K' * (p₀ * y K') := by
      calc p₀ = p₀ * ∑ K', b K' * y K' := by rw [hb, mul_one]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K' _ => by ring
    rw [h2]; exact Finset.dvd_sum fun K' _ => dvd_mul_of_dvd_right (this K') _
  have hd2 : p₀ ∣ y₁ := by
    obtain ⟨b, hb⟩ := exists_sum_eq_one p hcopU
    have : ∀ I', p₀ ∣ y₁ * p I' := by
      intro I'
      by_cases hI' : Function.Injective I'
      · obtain ⟨e', he'⟩ := exists_equiv_inl (κ := κ) hn I' hI'
        have h3 := hdual e'
        rw [show e' ∘ Sum.inl = I' from funext he'] at h3
        refine ⟨((Equiv.Perm.sign (e'.trans e₁.symm) : ℤ) : F[X]) * y (e' ∘ Sum.inr), ?_⟩
        calc y₁ * p I' = ((Equiv.Perm.sign (e'.trans e₁.symm) : ℤ) : F[X]) *
              (((Equiv.Perm.sign (e'.trans e₁.symm) : ℤ) : F[X]) * p I' * y₁) := by
                rw [← mul_assoc, ← mul_assoc, hsq, one_mul, mul_comm]
          _ = _ := by rw [h3]; ring
      · rw [show p I' = 0 from det_eq_zero_of_not_injective U I' hI', mul_zero]; exact dvd_zero _
    have h2 : y₁ = ∑ I', b I' * (y₁ * p I') := by
      calc y₁ = y₁ * ∑ I', b I' * p I' := by rw [hb, mul_one]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I' _ => by ring
    rw [h2]; exact Finset.dvd_sum fun I' _ => dvd_mul_of_dvd_right (this I') _
  have hdeg01 : p₀.natDegree = y₁.natDegree :=
    le_antisymm (natDegree_le_of_dvd hd2 hy₁) (natDegree_le_of_dvd hd1 hp₀)
  -- the complementary position `I'`
  set I' := e ∘ Sum.inl
  have hpI' : p I' ≠ 0 := by
    intro h0; have := hdual e; rw [h0, mul_zero, zero_mul, heK] at this
    exact mul_ne_zero hp₀ hyK this.symm
  have hdegI' : (p I').natDegree = (y K).natDegree := by
    have h3 := congrArg natDegree (hdual e)
    rw [heK, mul_assoc, natDegree_intCast_mul, natDegree_mul hpI' hy₁, natDegree_mul hp₀ hyK, hdeg01] at h3
    omega
  -- the degree of the good minor of `Y`
  have hlow : ∑ j, (W (K j) : ℤ) + ∑ j, c j ≤ (y K).natDegree := by
    have htop := PolyBasis.det_icoeff_top hred.1 K
    rw [show (Y.submatrix K id).det = y K from rfl] at htop
    have hne : PolyBasis.icoeff (y K) (∑ j, (W (K j) : ℤ) + ∑ j, c j) ≠ 0 := by rw [htop]; exact hK
    unfold PolyBasis.icoeff at hne
    split_ifs at hne with h0
    · have := le_natDegree_of_ne_zero hne
      omega
    · exact absurd rfl hne
  -- the entry degree bound at `I'`
  have hPI : P I' I' ≠ 0 := by rw [hPpoly]; exact mul_ne_zero (mul_ne_zero hpI' hm0) hpI'
  have hb := hdeg I' hPI
  rw [hPpoly, natDegree_mul (mul_ne_zero hpI' hm0) hpI', natDegree_mul hpI' hm0] at hb
  have hgdeg : g.natDegree ≤ m.natDegree := natDegree_le_of_dvd hgm hm0
  have hsum : ∑ v, (W v : ℤ) = ∑ j, (W (I' j) : ℤ) + ∑ j, (W (K j) : ℤ) := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [I', Function.comp, he]
  -- the count of shifted vectors
  have hcount : -∑ j, c j ≤ (finrank F (secY L W) : ℤ) := by
    have hmem : ∀ s, PolyBasis.shiftVec Y c s ∈ secY L W := by
      intro s
      refine ⟨fun v => ?_, ?_⟩
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro N hN
        exact PolyBasis.shiftVec_deg hred.1 s v N (by exact_mod_cast hN)
      · rw [hkerpoly]
        have : PolyBasis.shiftVec Y c s = (X : F[X]) ^ (s.2 : ℕ) • Y.col s.1 := by
          funext v; simp [PolyBasis.shiftVec, Matrix.col_apply]
        rw [this, Matrix.mulVec_smul]
        have h0 : Uᵀ *ᵥ Y.col s.1 = 0 := by
          funext i; have := congrFun (congrFun hUY' i) s.1
          simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col_apply] using this
        rw [h0, smul_zero]
    have hli : LinearIndependent F (fun s => (⟨PolyBasis.shiftVec Y c s, hmem s⟩ : secY L W)) :=
      LinearIndependent.of_comp (secY L W).subtype (PolyBasis.shifts_linearIndependent c hindY)
    have h1 := hli.fintype_card_le_finrank
    rw [PolyBasis.card_shiftIdx] at h1
    have h2 : -∑ j, c j ≤ ∑ j, ((1 - c j).toNat : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => by omega
    have h3 : (∑ j, ((1 - c j).toNat : ℤ)) ≤ (finrank F (secY L W) : ℤ) := by exact_mod_cast h1
    linarith
  have hb' : (m.natDegree : ℤ) + 2 * (p I').natDegree + 2 * ∑ j, (W (I' j) : ℤ) ≤ q * Qd := by
    have : ((∑ j, W (I' j) : ℕ) : ℤ) = ∑ j, (W (I' j) : ℤ) := by push_cast; rfl
    have hb2 : ((p I').natDegree + m.natDegree + (p I').natDegree + 2 * ∑ j, W (I' j) : ℕ) ≤ (q * Qd : ℕ) := hb
    push_cast at hb2
    linarith
  have hgdeg' : (g.natDegree : ℤ) ≤ m.natDegree := by exact_mod_cast hgdeg
  rw [hdegI'] at hb'
  linarith

end Claim4
