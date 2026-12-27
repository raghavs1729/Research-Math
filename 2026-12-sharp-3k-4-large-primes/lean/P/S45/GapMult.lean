import P.S45.GraphGen
import P.S45.SepA
import P.S45.Separate
import P.QD.CPPoint
import P.QD.CPTransfer
import P.S45.CoverSource
import P.S45.SepFactorT

/-!
# S45/GapMult — multiplicity one of `F_i` in the numerator of `S_*` (the skeleton's `gap_mult`)

Source: w2-a7.tex `prop:w2-sep` (a), proof l.767–770 ("On the chart `S_* = ρ b₁b₂b₃` with `ρ` a unit, and `{b_i = 0}`
lies in `{F_i = 0}` … so `F_i` occurs exactly once"), read along the leaf space `L_i` of `lem:w2-dual`
(the route). All algebra in `K̄`:

* `leaf_stable`: `L = potKer AF i` is stable under the derivations `d_g`, `g ∈ L`; `const_of_leaf`: `d_g` kills `ρ`
  and every `n_j` (B4.6, `dualPotential_of`).
* `exists_leaf_basis`: a basis of `L` with entries constant along `L` (`exists_basis_const`).
* `line_identity` (ODE in `K̄[s]`, `ode_zero`): for a constant direction `g` of the leaf,
  `Num(w, x + g) = ρ (N_i + n_i(g)) ∏_{j≠i} N_j · Den(w, x + g)`; `leaf_identity` (polynomial in the basis
  coordinates vanishing on `ℂ^r`, `MvPolynomial.funext_set`): the same at every point `y` of the leaf, with list `i`
  replaced by `y`. At the graph point (`n_i(y₀) = 0`) this gives `Num(w, y₀, x_{≠i}) = 0`.
* `onlyList_of_mix`: every irreducible factor of `Num·Den` lies on one list, from `∂_u∂_v log S = 0`
  (`prop:w2-mixed`, the skeleton's `gap_mix`), by the algebra of B4.16 (`hir`).
* `dvd_of_graphPt`: genericity of the graph point (`CP.point_injective`, `CP.dvd_of_point`).
* `sepF_mult_one`: `F_i ∣ Num` and `F_i² ∤ Num` (the second along the line `y₀ + t x_i`: `s² ∣ s·c·Den_s`
  forces `Den(w, y₀, x) = 0`, against coprimality).
* **`gapMult_trio`** (any trio; circle corollary `gapMult_of`): the skeleton's `gap_mult`. Hypotheses: `LeafData` (`PdExt`, `S ≠ 0`, the log equation (i),
  `Submersive`), `0 < |Δ|`, `w^{|Δ|} = z`, `gap_mix`, `gap_B6`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)} {s : Fin ED.n}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-! ### The leaf space -/

section Leaf

/-- the hypotheses of B4.6 (`dualPotential_of`) -/
structure LeafData (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃))
    (AF : ActiveForm ED Δ Dx s) : Prop where
  hDx : PdExt Dx
  hS : Sval (Kbar m₁ m₂ m₃) T AF.ρ AF.nv ≠ 0
  hlog : ∀ i a, listOf a = i →
    alphaLog (Kbar m₁ m₂ m₃) T AF.nv i a * Sval (Kbar m₁ m₂ m₃) T AF.ρ AF.nv =
      Dx a (Sval (Kbar m₁ m₂ m₃) T AF.ρ AF.nv)
  hsub : Submersive AF

variable {AF : ActiveForm ED Δ Dx s}

/-- `N_i = n_i(x)` -/
def nX (AF : ActiveForm ED Δ Dx s) (i : Fin 3) : 𝕂 := ∑ a, AF.nv i a * xBar a

/-- `n_i(p)` -/
def nP (AF : ActiveForm ED Δ Dx s) (i : Fin 3) (p : Idx m₁ m₂ m₃ → 𝕂) : 𝕂 := ∑ a, AF.nv i a * p a

theorem nX_ne (H : LeafData Dx AF) (i : Fin 3) : nX AF i ≠ 0 := by
  intro h0
  apply H.hS
  simp only [Sval]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
  rw [sum_filter_nv]; exact h0

theorem alpha_eq (AF : ActiveForm ED Δ Dx s) (i : Fin 3) (p : Idx m₁ m₂ m₃ → 𝕂) :
    ∑ a, alphaLog 𝕂 T AF.nv i a * p a = nP AF i p / nX AF i := by
  rw [nP, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [alphaLog, sum_filter_nv, div_mul_eq_mul_div]
  rfl

theorem listPart_eq_iff (i : Fin 3) (p : Idx m₁ m₂ m₃ → 𝕂) :
    p = listPart i p ↔ ∀ a, listOf a ≠ i → p a = 0 := by
  constructor
  · intro h a ha; rw [h]; simp [listPart, ha]
  · intro h; funext a; by_cases ha : listOf a = i
    · simp [listPart, ha]
    · simp [listPart, ha, h a ha]

/-- `potKer AF i` is a subspace -/
theorem exists_leaf_submodule (H : LeafData Dx AF) (i : Fin 3) :
    ∃ L : Submodule 𝕂 (Idx m₁ m₂ m₃ → 𝕂), (L : Set (Idx m₁ m₂ m₃ → 𝕂)) = potKer AF i := by
  obtain ⟨-, -, h3⟩ := dualPotential_of H.hDx AF H.hS H.hlog H.hsub
  obtain ⟨L, hL, -⟩ := h3 i
  exact ⟨L, hL⟩

theorem zero_mem_leaf (H : LeafData Dx AF) (i : Fin 3) : (0 : Idx m₁ m₂ m₃ → 𝕂) ∈ potKer AF i := by
  obtain ⟨L, hL⟩ := exists_leaf_submodule H i
  rw [← hL]; exact L.zero_mem

/-- **`d_g` kills `ρ` and every `n_j` for `g ∈ L_i`** -/
theorem const_of_leaf (H : LeafData Dx AF) {i : Fin 3} {g : Idx m₁ m₂ m₃ → 𝕂} (hg : g ∈ potKer AF i) :
    dDir Dx g AF.ρ = 0 ∧ ∀ j a, dDir Dx g (AF.nv j a) = 0 := by
  obtain ⟨-, h2, -⟩ := dualPotential_of H.hDx AF H.hS H.hlog H.hsub
  refine (h2 g).2 fun j => ?_
  have hgl : ∀ a, listOf a ≠ i → g a = 0 := (listPart_eq_iff i g).1 hg.1
  by_cases hji : j = i
  · subst hji
    have : listPart j g = g := hg.1.symm
    rw [this]; exact hg
  · have : listPart j g = 0 := by
      funext a
      simp only [listPart, Pi.zero_apply]
      split_ifs with ha
      · exact hgl a (ha ▸ hji)
      · rfl
    rw [this]; exact zero_mem_leaf H j

theorem dirDer_xBar (hDx : PdExt Dx) (g : Idx m₁ m₂ m₃ → 𝕂) (a : Idx m₁ m₂ m₃) :
    dirDer Dx g (xBar a) = g a := by
  classical
  rw [dirDer_apply, dDir]
  simp only [pd_x hDx a, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ a]; simp

/-- `[d_g, ∂_b] = −Σ_c ∂_b(g_c) ∂_c` -/
theorem dirDer_Dx (hDx : PdExt Dx) (g : Idx m₁ m₂ m₃ → 𝕂) (b : Idx m₁ m₂ m₃) (f : 𝕂) :
    dirDer Dx g (Dx b f) = Dx b (dirDer Dx g f) - ∑ c, Dx b (g c) * Dx c f := by
  rw [dirDer_apply, dirDer_apply, dDir, dDir, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pd_comm hDx c b]
  ring

/-- **`L_i` is stable under `d_d`, `d ∈ L_i`** -/
theorem leaf_stable (H : LeafData Dx AF) {i : Fin 3} {d p : Idx m₁ m₂ m₃ → 𝕂} (hd : d ∈ potKer AF i) (hp : p ∈ potKer AF i) :
    (fun a => dirDer Dx d (p a)) ∈ potKer AF i := by
  classical
  obtain ⟨hcρ, hcn⟩ := const_of_leaf H hd
  set D := dirDer Dx d
  have hDn : ∀ j a, D (AF.nv j a) = 0 := fun j a => by rw [dirDer_apply]; exact hcn j a
  have hdl : ∀ a, listOf a ≠ i → d a = 0 := (listPart_eq_iff i d).1 hd.1
  have hpl : ∀ a, listOf a ≠ i → p a = 0 := (listPart_eq_iff i p).1 hp.1
  set p' : Idx m₁ m₂ m₃ → 𝕂 := fun a => D (p a)
  set N := nX AF i
  have hN := nX_ne H i
  have hDx := H.hDx
  set xi : Idx m₁ m₂ m₃ → 𝕂 := listPart i (fun a => xBar a)
  set al : (Idx m₁ m₂ m₃ → 𝕂) → 𝕂 := fun q => nP AF i q / N
  have hal : ∀ q, ∑ a, alphaLog 𝕂 T AF.nv i a * q a = al q := fun q => alpha_eq AF i q
  -- the defining equations, in the form `Σ_a M_{ba} q_a = 0`
  have hmem : ∀ q, q ∈ potKer AF i ↔ q = listPart i q ∧
      ∀ b, ∑ a, Dx b (AF.nv i a) * (q a - al q * xi a) = 0 := by
    intro q
    unfold potKer
    simp only [Set.mem_setOf_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hal q]
    rfl
  have hp2 := ((hmem p).1 hp).2
  have hd2 := ((hmem d).1 hd).2
  refine (hmem p').2 ⟨(listPart_eq_iff i p').2 fun a ha => by
    simp only [p']; rw [hpl a ha, map_zero], fun b => ?_⟩
  -- derivatives of the pieces
  have hDxi : ∀ a, D (xi a) = d a := fun a => by
    simp only [xi, listPart]
    split_ifs with ha
    · exact dirDer_xBar hDx d a
    · rw [map_zero, hdl a ha]
  have hDnP : ∀ q : Idx m₁ m₂ m₃ → 𝕂, D (nP AF i q) = nP AF i (fun a => D (q a)) := fun q => by
    simp only [nP, map_sum, Derivation.leibniz, smul_eq_mul, hDn, mul_zero, add_zero]
  have hDN : D N = nP AF i d := by
    have hDX : ∀ a, D (xBar a) = d a := dirDer_xBar hDx d
    simp only [N, nX, nP, map_sum, Derivation.leibniz, smul_eq_mul, hDn, mul_zero, add_zero, hDX]
    try (exact Finset.sum_congr rfl fun a _ => by ring)
  have hDal : D (al p) = al p' - al p * al d := by
    simp only [al]
    rw [Derivation.leibniz_div, hDnP, hDN, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  -- `d_d M_{ba} = −Σ_c ∂_b(d_c) M_{ca}`
  have hDM : ∀ c a, D (Dx c (AF.nv i a)) = -∑ e, Dx c (d e) * Dx e (AF.nv i a) := fun c a => by
    rw [dirDer_Dx hDx d c, hDn, map_zero, zero_sub]
  -- differentiate `Σ_a M_{ba} q_a = 0`
  have key : ∀ a, D (Dx b (AF.nv i a) * (p a - al p * xi a)) =
      (-∑ e, Dx b (d e) * Dx e (AF.nv i a)) * (p a - al p * xi a) +
        Dx b (AF.nv i a) * (p' a - (D (al p) * xi a + al p * d a)) := fun a => by
    rw [Derivation.leibniz, hDM, map_sub, Derivation.leibniz, hDxi]
    simp only [smul_eq_mul, p']
    ring
  have h1 : ∑ a, D (Dx b (AF.nv i a) * (p a - al p * xi a)) = 0 := by
    rw [← map_sum, hp2 b, map_zero]
  rw [Finset.sum_congr rfl fun a _ => key a, Finset.sum_add_distrib] at h1
  have h2 : ∑ a, (-∑ e, Dx b (d e) * Dx e (AF.nv i a)) * (p a - al p * xi a) = 0 := by
    have : ∑ a, (-∑ e, Dx b (d e) * Dx e (AF.nv i a)) * (p a - al p * xi a) =
        -∑ e, Dx b (d e) * ∑ a, Dx e (AF.nv i a) * (p a - al p * xi a) := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, neg_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by ring
    rw [this]
    simp [hp2]
  rw [h2, zero_add] at h1
  have h3 : ∑ a, Dx b (AF.nv i a) * d a = al d * ∑ a, Dx b (AF.nv i a) * xi a := by
    have := hd2 b
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    rw [sub_eq_zero] at this
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have e1 : ∑ a, Dx b (AF.nv i a) * (p' a - (D (al p) * xi a + al p * d a)) =
      ∑ a, Dx b (AF.nv i a) * p' a - D (al p) * ∑ a, Dx b (AF.nv i a) * xi a -
        al p * ∑ a, Dx b (AF.nv i a) * d a := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have e2 : ∑ a, Dx b (AF.nv i a) * (p' a - al p' * xi a) =
      ∑ a, Dx b (AF.nv i a) * p' a - al p' * ∑ a, Dx b (AF.nv i a) * xi a := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [e1, h3, hDal] at h1
  rw [e2]
  linear_combination h1

/-- **a basis of `L_i` with entries constant along `L_i`** -/
theorem exists_leaf_basis (H : LeafData Dx AF) (i : Fin 3) :
    ∃ (r : ℕ) (b : Fin r → Idx m₁ m₂ m₃ → 𝕂), (∀ k, b k ∈ potKer AF i) ∧
      (∀ k a, ∀ v ∈ potKer AF i, dirDer Dx v (b k a) = 0) ∧
      ∀ p ∈ potKer AF i, ∃ c : Fin r → 𝕂, p = ∑ k, c k • b k := by
  classical
  obtain ⟨L, hL⟩ := exists_leaf_submodule H i
  let 𝒟 : Set (Derivation ℂ 𝕂 𝕂) := {δ | ∃ v ∈ potKer AF i, δ = dirDer Dx v}
  obtain ⟨r, b, hbN, -, hspan⟩ := GraphGenAlg.exists_basis_const (R := ℂ) (constField Dx (potKer AF i)) 𝒟
    (fun a ha => (mem_constField).2 fun v hv => ha _ ⟨v, hv, rfl⟩) L
    (fun δ hδ u hu => by
      obtain ⟨v, hv, rfl⟩ := hδ
      rw [← SetLike.mem_coe, hL] at hu ⊢
      exact leaf_stable H hv hu)
  have hbL : ∀ k, b k ∈ L := fun k => hspan ▸ Submodule.subset_span ⟨k, rfl⟩
  refine ⟨r, b, fun k => by rw [← hL]; exact hbL k, fun k a v hv => (mem_constField.1 (hbN k a)) v hv,
    fun p hp => ?_⟩
  rw [← hL, SetLike.mem_coe, ← hspan] at hp
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕂).1 hp
  exact ⟨c, hc.symm⟩

end Leaf

/-! ### The identity along a constant direction of the leaf (an ODE in `K̄[s]`) -/

section Ode

/-- a derivation of `K̄` applied to the coefficients -/
def coeffDer (D : Derivation ℂ 𝕂 𝕂) (f : Polynomial 𝕂) : Polynomial 𝕂 :=
  ∑ n ∈ Finset.range (f.natDegree + 1), Polynomial.monomial n (D (f.coeff n))

theorem coeff_coeffDer (D : Derivation ℂ 𝕂 𝕂) (f : Polynomial 𝕂) (n : ℕ) :
    (coeffDer D f).coeff n = D (f.coeff n) := by
  classical
  rw [coeffDer, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq (Finset.range (f.natDegree + 1)) n]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

theorem coeffDer_add (D : Derivation ℂ 𝕂 𝕂) (f g : Polynomial 𝕂) :
    coeffDer D (f + g) = coeffDer D f + coeffDer D g := by
  ext n; simp only [coeff_coeffDer, Polynomial.coeff_add, map_add]

theorem coeffDer_sub (D : Derivation ℂ 𝕂 𝕂) (f g : Polynomial 𝕂) :
    coeffDer D (f - g) = coeffDer D f - coeffDer D g := by
  ext n; simp only [coeff_coeffDer, Polynomial.coeff_sub, map_sub]

theorem coeffDer_mul (D : Derivation ℂ 𝕂 𝕂) (f g : Polynomial 𝕂) :
    coeffDer D (f * g) = coeffDer D f * g + f * coeffDer D g := by
  ext n
  rw [coeff_coeffDer, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, coeff_coeffDer, coeff_coeffDer]
  ring

theorem coeffDer_C (D : Derivation ℂ 𝕂 𝕂) (c : 𝕂) : coeffDer D (Polynomial.C c) = Polynomial.C (D c) := by
  ext n; rw [coeff_coeffDer, Polynomial.coeff_C, Polynomial.coeff_C]; split_ifs <;> simp

theorem coeffDer_X (D : Derivation ℂ 𝕂 𝕂) : coeffDer D (Polynomial.X : Polynomial 𝕂) = 0 := by
  ext n; rw [coeff_coeffDer, Polynomial.coeff_X]; split_ifs <;> simp

/-- **the ODE lemma**: `Q' = D(Q)` and `Q(0) = 0` give `Q = 0` -/
theorem ode_zero (D : Derivation ℂ 𝕂 𝕂) {Q : Polynomial 𝕂}
    (h : Polynomial.derivative Q = coeffDer D Q) (h0 : Q.coeff 0 = 0) : Q = 0 := by
  ext n
  rw [Polynomial.coeff_zero]
  induction n with
  | zero => exact h0
  | succ n ih =>
    have := congrArg (fun f : Polynomial 𝕂 => f.coeff n) h
    simp only [Polynomial.coeff_derivative, coeff_coeffDer, ih, map_zero] at this
    have hn : ((n : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact (mul_eq_zero.1 this).resolve_right hn

/-- `D` and `d/ds` agree on `P(pt)` when they agree on the coordinates -/
theorem derivative_aeval (D : Derivation ℂ 𝕂 𝕂) {σ : Type*} (pt : σ → Polynomial 𝕂)
    (hpt : ∀ o, Polynomial.derivative (pt o) = coeffDer D (pt o)) (P : MvPolynomial σ ℂ) :
    Polynomial.derivative (aeval pt P) = coeffDer D (aeval pt P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, Polynomial.algebraMap_apply, Polynomial.derivative_C, coeffDer_C,
      Derivation.map_algebraMap, Polynomial.C_0]
  | add p q hp hq => rw [map_add, Polynomial.derivative_add, hp, hq, coeffDer_add]
  | mul_X p o hp =>
    rw [map_mul, aeval_X, Polynomial.derivative_mul, hp, hpt o, coeffDer_mul]

theorem eval_aeval' {σ : Type*} (pt : σ → Polynomial 𝕂) (c : 𝕂) (P : MvPolynomial σ ℂ) :
    (aeval pt P).eval c = aeval (fun o => (pt o).eval c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p o hp => rw [map_mul, Polynomial.eval_mul, hp, map_mul, aeval_X, aeval_X]

end Ode

/-- the point `(w, x + t g)` -/
def linePt (w : 𝕂) (g : Idx m₁ m₂ m₃ → 𝕂) (t : 𝕂) : ZX m₁ m₂ m₃ → 𝕂 :=
  fun o => Option.elim o w fun a => xBar a + t * g a

/-- `∏_{j ≠ i} N_j` -/
def nRest (AF : ActiveForm ED Δ Dx s) (i : Fin 3) : 𝕂 := ∏ j ∈ Finset.univ.erase i, nX AF j

theorem sval_split (AF : ActiveForm ED Δ Dx s) (i : Fin 3) :
    Sval 𝕂 T AF.ρ AF.nv = AF.ρ * nX AF i * nRest AF i := by
  simp only [Sval, sum_filter_nv]
  rw [mul_assoc, nRest, Finset.mul_prod_erase _ (fun j => nX AF j) (Finset.mem_univ i)]
  rfl

theorem evw_eq_linePt (w : 𝕂) (g : Idx m₁ m₂ m₃ → 𝕂) (f : Pwx m₁ m₂ m₃) :
    evw w f = aeval (linePt w g 0) f := by
  have e : (fun o : ZX m₁ m₂ m₃ => Option.elim o w fun a => polyBar (X (some a))) = linePt w g 0 := by
    funext o
    rcases o with _ | a
    · rfl
    · simp only [linePt, Option.elim, zero_mul, add_zero]; rfl
  rw [evw, e]

theorem nP_off (AF : ActiveForm ED Δ Dx s) {i j : Fin 3} (hij : j ≠ i) {g : Idx m₁ m₂ m₃ → 𝕂}
    (hg : ∀ a, listOf a ≠ i → g a = 0) : nP AF j g = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : listOf a = i
  · rw [nv_off AF j a (by rw [ha]; exact hij.symm), zero_mul]
  · rw [hg a ha, mul_zero]

/-- **the identity along a constant direction `g` of the leaf**:
`Num(w, x + g) = ρ (N_i + n_i(g)) ∏_{j≠i} N_j · Den(w, x + g)` -/
theorem line_identity {AF : ActiveForm ED Δ Dx s} (H : LeafData Dx AF) {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none))
    {Num Den : Pwx m₁ m₂ m₃} (hrat : Sval 𝕂 T AF.ρ AF.nv * evw w Den = evw w Num)
    {i : Fin 3} {g : Idx m₁ m₂ m₃ → 𝕂} (hg : g ∈ potKer AF i) (hgc : ∀ a, dirDer Dx g (g a) = 0) :
    aeval (linePt w g 1) Num =
      AF.ρ * (nX AF i + nP AF i g) * nRest AF i * aeval (linePt w g 1) Den := by
  classical
  set D := dirDer Dx g
  have hDx := H.hDx
  obtain ⟨hcρ, hcn⟩ := const_of_leaf H hg
  have hDρ : D AF.ρ = 0 := by rw [dirDer_apply]; exact hcρ
  have hDn : ∀ j a, D (AF.nv j a) = 0 := fun j a => by rw [dirDer_apply]; exact hcn j a
  have hgl : ∀ a, listOf a ≠ i → g a = 0 := (listPart_eq_iff i g).1 hg.1
  have hDX : ∀ a, D (xBar a) = g a := dirDer_xBar hDx g
  have hDw : D w = 0 := by
    rw [dirDer_apply, dDir]; exact Finset.sum_eq_zero fun b _ => by rw [Dx_w hDx hd hw b, mul_zero]
  have hDnX : ∀ j, D (nX AF j) = nP AF j g := fun j => by
    simp only [nX, nP, map_sum, Derivation.leibniz, smul_eq_mul, hDn, hDX, mul_zero, add_zero]
    try (exact Finset.sum_congr rfl fun a _ => by ring)
  have hDnP : D (nP AF i g) = 0 := by
    simp only [nP, map_sum, Derivation.leibniz, smul_eq_mul, hDn, hgc, mul_zero, add_zero,
      Finset.sum_const_zero]
  have hDB : D (nRest AF i) = 0 := by
    rw [nRest]
    refine Finset.prod_induction _ (fun x => D x = 0) (fun x y hx hy => by
      rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]) D.map_one_eq_zero fun j hj => ?_
    rw [hDnX, nP_off AF (Finset.ne_of_mem_erase hj) hgl]
  let pt : ZX m₁ m₂ m₃ → Polynomial 𝕂 := fun o => Option.elim o (Polynomial.C w)
    fun a => Polynomial.C (xBar a) + Polynomial.X * Polynomial.C (g a)
  have hpt : ∀ o, Polynomial.derivative (pt o) = coeffDer D (pt o) := by
    intro o
    rcases o with _ | a
    · simp only [pt, Option.elim, Polynomial.derivative_C, coeffDer_C, hDw, Polynomial.C_0]
    · simp only [pt, Option.elim, Polynomial.derivative_add, Polynomial.derivative_C,
        Polynomial.derivative_mul, Polynomial.derivative_X, coeffDer_add, coeffDer_mul, coeffDer_C,
        coeffDer_X, hDX, hgc, Polynomial.C_0]
      ring
  let R : Polynomial 𝕂 := Polynomial.C (AF.ρ * nRest AF i) *
    (Polynomial.C (nX AF i) + Polynomial.X * Polynomial.C (nP AF i g))
  have hDρB : D (AF.ρ * nRest AF i) = 0 := by
    rw [Derivation.leibniz, hDρ, hDB, smul_zero, smul_zero, add_zero]
  have hR : Polynomial.derivative R = coeffDer D R := by
    simp only [R]
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_add,
      Polynomial.derivative_C, zero_add, Polynomial.derivative_mul, Polynomial.derivative_X,
      Polynomial.derivative_C, mul_zero, add_zero, one_mul, coeffDer_mul, coeffDer_C, hDρB,
      Polynomial.C_0, zero_mul, zero_add, coeffDer_add, coeffDer_C, coeffDer_mul, coeffDer_X,
      coeffDer_C, hDnX, hDnP, Polynomial.C_0, mul_zero, zero_mul, add_zero, add_zero]
  let Q := aeval pt Num - R * aeval pt Den
  have hQ : Polynomial.derivative Q = coeffDer D Q := by
    simp only [Q, Polynomial.derivative_sub, Polynomial.derivative_mul, coeffDer_sub, coeffDer_mul, hR,
      derivative_aeval D pt hpt]
  have hev : ∀ c : 𝕂, (fun o => (pt o).eval c) = linePt w g c := fun c => by
    funext o; rcases o with _ | a
    · simp only [pt, linePt, Option.elim, Polynomial.eval_C]
    · simp only [pt, linePt, Option.elim, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X]
  have hQ0 : Q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [Q, R, Polynomial.eval_sub, Polynomial.eval_mul, eval_aeval', hev, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, zero_mul, add_zero]
    rw [← evw_eq_linePt, ← evw_eq_linePt, ← hrat, sval_split AF i]
    ring
  have h1 := congrArg (Polynomial.eval 1) (ode_zero D hQ hQ0)
  simp only [Q, R, Polynomial.eval_sub, Polynomial.eval_mul, eval_aeval', hev, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_X, one_mul, Polynomial.eval_zero, sub_eq_zero] at h1
  rw [h1]
  ring

/-! ### The identity on the whole leaf, and at the graph point -/

theorem evalM_aeval {σ ι : Type*} (pt : σ → MvPolynomial ι 𝕂) (c : ι → 𝕂) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval c (aeval pt P) = aeval (fun o => MvPolynomial.eval c (pt o)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p o hp => rw [map_mul, map_mul, hp, map_mul, aeval_X, aeval_X]

theorem xi_mem_leaf {AF : ActiveForm ED Δ Dx s} (H : LeafData Dx AF) (i : Fin 3) :
    listPart i (fun a => xBar a) ∈ potKer AF i := by
  have hN := nX_ne H i
  have h1 : ∑ a, alphaLog 𝕂 T AF.nv i a * listPart i (fun a => xBar a) a = 1 := by
    rw [alpha_eq AF i]
    have : nP AF i (listPart i fun a => xBar a) = nX AF i := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : listOf a = i
      · simp [listPart, ha]
      · simp [listPart, ha, nv_off AF i a ha]
    rw [this, div_self hN]
  refine ⟨?_, fun b => ?_⟩
  · funext a; simp only [listPart]; split_ifs <;> rfl
  · simp only [h1, one_smul, sub_self, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

theorem nP_add (AF : ActiveForm ED Δ Dx s) (i : Fin 3) (p q : Idx m₁ m₂ m₃ → 𝕂) :
    nP AF i (p + q) = nP AF i p + nP AF i q := by
  simp only [nP, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem nP_sum (AF : ActiveForm ED Δ Dx s) (i : Fin 3) {r : ℕ} (c : Fin r → 𝕂)
    (b : Fin r → Idx m₁ m₂ m₃ → 𝕂) : nP AF i (∑ k, c k • b k) = ∑ k, c k * nP AF i (b k) := by
  simp only [nP, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

/-- **the identity at a point of the leaf**: for `y ∈ L_i`,
`Num(w, y, x_{≠i}) = ρ n_i(y) ∏_{j≠i} N_j · Den(w, y, x_{≠i})` -/
theorem leaf_identity {AF : ActiveForm ED Δ Dx s} (H : LeafData Dx AF) {w : 𝕂} {d : ℕ} (hd : 0 < d)
    (hw : w ^ d = polyBar (X none)) {Num Den : Pwx m₁ m₂ m₃}
    (hrat : Sval 𝕂 T AF.ρ AF.nv * evw w Den = evw w Num) {i : Fin 3} {y : Idx m₁ m₂ m₃ → 𝕂}
    (hy : y ∈ potKer AF i) :
    aeval (ptY w i y) Num = AF.ρ * nP AF i y * nRest AF i * aeval (ptY w i y) Den := by
  classical
  obtain ⟨r, b, hbL, hbc, hspan⟩ := exists_leaf_basis H i
  obtain ⟨L, hL⟩ := exists_leaf_submodule H i
  have hmemL : ∀ p, p ∈ potKer AF i ↔ p ∈ L := fun p => by rw [← hL]; rfl
  have hbl : ∀ k a, listOf a ≠ i → b k a = 0 := fun k => (listPart_eq_iff i (b k)).1 (hbL k).1
  have hyl : ∀ a, listOf a ≠ i → y a = 0 := (listPart_eq_iff i y).1 hy.1
  set xi : Idx m₁ m₂ m₃ → 𝕂 := listPart i (fun a => xBar a)
  have hxi := xi_mem_leaf H i
  obtain ⟨c, hc⟩ := hspan (y - xi) ((hmemL _).2 (L.sub_mem ((hmemL _).1 hy) ((hmemL _).1 hxi)))
  -- the polynomial in `t`
  let ptT : ZX m₁ m₂ m₃ → MvPolynomial (Fin r) 𝕂 := fun o => Option.elim o (MvPolynomial.C w)
    fun a => MvPolynomial.C (xBar a) + ∑ k, MvPolynomial.X k * MvPolynomial.C (b k a)
  let P : MvPolynomial (Fin r) 𝕂 := aeval ptT Num - MvPolynomial.C (AF.ρ * nRest AF i) *
    (MvPolynomial.C (nX AF i) + ∑ k, MvPolynomial.X k * MvPolynomial.C (nP AF i (b k))) * aeval ptT Den
  have hevP : ∀ t : Fin r → 𝕂, MvPolynomial.eval t P =
      aeval (fun o => Option.elim o w fun a => xBar a + ∑ k, t k * b k a) Num -
        AF.ρ * nRest AF i * (nX AF i + ∑ k, t k * nP AF i (b k)) *
        aeval (fun o => Option.elim o w fun a => xBar a + ∑ k, t k * b k a) Den := by
    intro t
    have e : (fun o => MvPolynomial.eval t (ptT o)) =
        (fun o : ZX m₁ m₂ m₃ => Option.elim o w fun a => xBar a + ∑ k, t k * b k a) := by
      funext o; rcases o with _ | a
      · simp [ptT]
      · simp [ptT]
    simp only [P, map_sub, map_mul, evalM_aeval, e, MvPolynomial.eval_C, map_add, map_sum,
      MvPolynomial.eval_X]
  -- `P` vanishes on `ℂ^r`
  have hP0 : P = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range (algebraMap ℂ 𝕂))
      (fun _ => Set.infinite_range_of_injective (algebraMap ℂ 𝕂).injective) fun t ht => ?_
    choose lam hlam using fun k => ht k (Set.mem_univ k)
    set g : Idx m₁ m₂ m₃ → 𝕂 := ∑ k, t k • b k
    have hg : g ∈ potKer AF i := (hmemL g).2 (L.sum_mem fun k _ => L.smul_mem _ ((hmemL _).1 (hbL k)))
    have hgc : ∀ a, dirDer Dx g (g a) = 0 := fun a => by
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Derivation.leibniz,
        smul_eq_mul, hbc _ a g hg, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← hlam k]
      simp
    have hline := line_identity H hd hw hrat hg hgc
    rw [map_zero, hevP]
    have e1 : (fun o : ZX m₁ m₂ m₃ => Option.elim o w fun a => xBar a + ∑ k, t k * b k a) = linePt w g 1 := by
      funext o; rcases o with _ | a
      · rfl
      · simp [linePt, g, Finset.sum_apply]
    rw [e1, hline, nP_sum]
    ring
  -- evaluate at the coordinates of `y − x_i`
  have h1 := congrArg (MvPolynomial.eval c) hP0
  rw [hevP, map_zero, sub_eq_zero] at h1
  have e2 : (fun o : ZX m₁ m₂ m₃ => Option.elim o w fun a => xBar a + ∑ k, c k * b k a) = ptY w i y := by
    funext o; rcases o with _ | a
    · rfl
    · have hca : ∑ k, c k * b k a = y a - xi a := by
        have := congrFun hc a
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        exact this.symm
      simp only [Option.elim, ptY, hca, xi, listPart]
      split_ifs with ha
      · ring
      · rw [hyl a ha]; simp; rfl
  have e3 : nX AF i + ∑ k, c k * nP AF i (b k) = nP AF i y := by
    rw [← nP_sum, ← hc]
    have : nP AF i xi = nX AF i := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : listOf a = i
      · simp [xi, listPart, ha]
      · simp [xi, listPart, ha, nv_off AF i a ha]
    rw [← this, ← nP_add, add_sub_cancel]
  rw [e2, e3] at h1
  rw [h1]
  ring

/-! ### Every factor of `Num·Den` lies on one list (from `prop:w2-mixed`, the skeleton's `gap_mix`) -/

theorem hir_pow_succ {σ : Type*} (u v : σ) (p : MvPolynomial σ ℂ) (n : ℕ) :
    hir u v (p ^ (n + 1)) = ((n : MvPolynomial σ ℂ) + 1) * p ^ (2 * n) * hir u v p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hir_mul, ih]
    push_cast
    ring

theorem hir_aux {R : Type*} [CommRing R] (A B G P F H N : R) (k : ℕ)
    (h : (F ^ 2 * (N * P ^ (2 * k) * A) + (P ^ (k + 1)) ^ 2 * H) * G ^ 2 = B * (P ^ (k + 1) * F) ^ 2) :
    P ^ (2 * k) * (N * F ^ 2 * G ^ 2 * A) = P ^ (2 * k) * (P ^ 2 * (B * F ^ 2 - H * G ^ 2)) := by
  linear_combination h

/-- `hir f · g² = hir g · f²`, `p ∣ f`, `p ∤ g` force `p ∣ hir p` -/
theorem dvd_hir_of_eq {u v : ZX m₁ m₂ m₃} {f g p : Pwx m₁ m₂ m₃} (hp : Prime p) (hf0 : f ≠ 0)
    (h : hir u v f * g ^ 2 = hir u v g * f ^ 2) (hpf : p ∣ f) (hpg : ¬ p ∣ g) : p ∣ hir u v p := by
  classical
  obtain ⟨n, f', hf', hff⟩ := WfDvdMonoid.max_power_factor hf0 hp.irreducible
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, pow_zero, one_mul] at hff; exact absurd (hff ▸ hpf) hf'
    · exact h0
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [hff, hir_mul, hir_pow_succ] at h
  have hp0 : p ≠ 0 := hp.ne_zero
  have e : p ^ (2 * k) * (((k : Pwx m₁ m₂ m₃) + 1) * f' ^ 2 * g ^ 2 * hir u v p) =
      p ^ (2 * k) * (p ^ 2 * (hir u v g * f' ^ 2 - hir u v f' * g ^ 2)) := by
    exact hir_aux _ _ _ _ _ _ _ k h
  have e' := mul_left_cancel₀ (pow_ne_zero _ hp0) e
  have hdvd : p ∣ ((k : Pwx m₁ m₂ m₃) + 1) * f' ^ 2 * g ^ 2 * hir u v p := by
    rw [e']; exact dvd_mul_of_dvd_left (dvd_pow_self p two_ne_zero) _
  have hk : ¬ p ∣ ((k : Pwx m₁ m₂ m₃) + 1) := by
    intro hd
    have hu : IsUnit ((k : Pwx m₁ m₂ m₃) + 1) := by
      have : ((k : Pwx m₁ m₂ m₃) + 1) = C ((k : ℂ) + 1) := by simp
      rw [this]
      exact (isUnit_iff_ne_zero.2 (by exact_mod_cast Nat.succ_ne_zero k)).map C
    exact hp.not_unit (isUnit_of_dvd_unit hd hu)
  rcases hp.dvd_or_dvd hdvd with h1 | h1
  · rcases hp.dvd_or_dvd h1 with h2 | h2
    · rcases hp.dvd_or_dvd h2 with h3 | h3
      · exact absurd h3 hk
      · exact absurd (hp.dvd_of_dvd_pow h3) hf'
    · exact absurd (hp.dvd_of_dvd_pow h2) hpg
  · exact h1

/-- `∂_u(∂_v F / F) = hir(f)(w,x) / F²` -/
theorem Dx_logder_evw (hDx : PdExt Dx) {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none))
    (u v : Idx m₁ m₂ m₃) {f : Pwx m₁ m₂ m₃} (hf : evw w f ≠ 0) :
    Dx u (Dx v (evw w f) / evw w f) = evw w (hir (some u) (some v) f) / evw w f ^ 2 := by
  rw [Derivation.leibniz_div, Dx_evw hDx hd hw, Dx_evw hDx hd hw, Dx_evw hDx hd hw, hir]
  simp only [smul_eq_mul, map_sub, map_mul]
  field_simp

/-- **the polynomial form of `∂_u∂_v log S = 0`** -/
theorem hir_eq_of_mix (hDx : PdExt Dx) {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none))
    {S : 𝕂} (hS : S ≠ 0) {Num Den : Pwx m₁ m₂ m₃} (hDen : Den ≠ 0) (hrat : S * evw w Den = evw w Num)
    {u v : Idx m₁ m₂ m₃} (hmix : Dx u (Dx v S / S) = 0) :
    hir (some u) (some v) Num * Den ^ 2 = hir (some u) (some v) Den * Num ^ 2 := by
  have hD0 : evw w Den ≠ 0 := fun h => hDen (CP.evw_injective hd hw (by rw [h, map_zero]))
  have hN0 : evw w Num ≠ 0 := by rw [← hrat]; exact mul_ne_zero hS hD0
  have hSe : S = evw w Num / evw w Den := by rw [← hrat, mul_div_assoc, div_self hD0, mul_one]
  have hlog : Dx v S / S = Dx v (evw w Num) / evw w Num - Dx v (evw w Den) / evw w Den := by
    rw [hSe, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [hlog, map_sub, Dx_logder_evw hDx hd hw u v hN0, Dx_logder_evw hDx hd hw u v hD0, sub_eq_zero,
    div_eq_div_iff (pow_ne_zero _ hN0) (pow_ne_zero _ hD0)] at hmix
  apply CP.evw_injective hd hw
  simp only [map_mul, map_pow]
  exact hmix

/-- **every irreducible factor of `Num·Den` lies on one list** -/
theorem onlyList_of_mix (hDx : PdExt Dx) {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none))
    {S : 𝕂} (hS : S ≠ 0) {Num Den : Pwx m₁ m₂ m₃} (hDen : Den ≠ 0) (hrat : S * evw w Den = evw w Num)
    (hmix : ∀ u v : Idx m₁ m₂ m₃, listOf u ≠ listOf v → Dx u (Dx v S / S) = 0)
    (hcop : ∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den)
    {p : Pwx m₁ m₂ m₃} (hp : Irreducible p) (hpd : p ∣ Num * Den) : ∃ l, OnlyList l p := by
  classical
  have hD0 : evw w Den ≠ 0 := fun h => hDen (CP.evw_injective hd hw (by rw [h, map_zero]))
  have hNum : Num ≠ 0 := by
    rintro rfl
    rw [map_zero] at hrat
    exact mul_ne_zero hS hD0 hrat
  have hpr := hp.prime
  -- `p ∣ hir_{uv} p` for every pair on different lists
  have key : ∀ u v : Idx m₁ m₂ m₃, listOf u ≠ listOf v → p ∣ hir (some u) (some v) p := by
    intro u v huv
    have h := hir_eq_of_mix hDx hd hw hS hDen hrat (hmix u v huv)
    rcases hpr.dvd_or_dvd hpd with h1 | h1
    · exact dvd_hir_of_eq hpr hNum h h1 (hcop p hp h1)
    · exact dvd_hir_of_eq hpr hDen h.symm h1 fun h2 => hcop p hp h2 h1
  by_cases hx : ∃ u : Idx m₁ m₂ m₃, ∃ c ∈ p.support, c (some u) ≠ 0
  · obtain ⟨u, hu⟩ := hx
    refine ⟨listOf u, fun c hc v hv => ?_⟩
    by_contra hne
    have h := key u v (Ne.symm hne)
    have h' : p ∣ pderiv (some u) p * pderiv (some v) p := by
      rw [hir] at h
      exact (dvd_sub_right (dvd_mul_right _ _)).1 h
    rcases hpr.dvd_or_dvd h' with h2 | h2
    · exact not_dvd_pderiv hu h2
    · exact not_dvd_pderiv ⟨c, hc, hv⟩ h2
  · push Not at hx
    exact ⟨0, fun c hc a ha => absurd (hx a c hc) ha⟩

/-! ### Divisibility at the graph point and multiplicity one -/

theorem exists_irred_vanish {g : Pwx m₁ m₂ m₃} (hg : g ≠ 0) {v : ZX m₁ m₂ m₃ → 𝕂}
    (h0 : aeval v g = 0) : ∃ p, Irreducible p ∧ p ∣ g ∧ aeval v p = 0 := by
  classical
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hg
  have hprod : aeval v (UniqueFactorizationMonoid.factors g).prod * aeval v (u : Pwx m₁ m₂ m₃) = 0 := by
    rw [← map_mul, hu, h0]
  have hu0 : aeval v (u : Pwx m₁ m₂ m₃) ≠ 0 := (u.isUnit.map (aeval v)).ne_zero
  have hp0 : aeval v (UniqueFactorizationMonoid.factors g).prod = 0 :=
    (mul_eq_zero.1 hprod).resolve_right hu0
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hp0
  obtain ⟨p, hp, hpv⟩ := hp0
  exact ⟨p, UniqueFactorizationMonoid.irreducible_of_factor p hp,
    UniqueFactorizationMonoid.dvd_of_mem_factors hp, hpv⟩

/-- a polynomial in `w` and list `l ≠ i` does not see the point `y` of list `i` -/
theorem aeval_ptY_off {l i : Fin 3} (hli : l ≠ i) {q : Pwx m₁ m₂ m₃} (hq : OnlyList l q) (w : 𝕂)
    (y : Idx m₁ m₂ m₃ → 𝕂) : aeval (ptY w i y) q = evw w q := by
  rw [evw, MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun c hc => ?_
  congr 1
  refine Finset.prod_congr rfl fun o ho => ?_
  rcases o with _ | a
  · rfl
  · have ha : listOf a = l := hq c hc a (Finsupp.mem_support_iff.1 ho)
    simp only [ptY, Option.elim]
    rw [if_neg (by rw [ha]; exact hli)]

theorem onlyList_of_assoc' {l : Fin 3} {q r : Pwx m₁ m₂ m₃} (hqr : Associated r q) (hr : OnlyList l r) :
    OnlyList l q := by
  obtain ⟨u, rfl⟩ := hqr
  obtain ⟨c, -, hc⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 u.isUnit
  intro t ht a ha
  refine hr t ?_ a ha
  rw [hc, MvPolynomial.mem_support_iff, mul_comm, MvPolynomial.coeff_C_mul] at ht
  exact MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul ht)

section Final

variable {S3 : S3Data T} {ED' : EigenData T} {Δ' : Finset (Fin ED'.n)} {s' : Fin ED'.n}

/-- the graph point lies in `L_i ∩ ker n_i` -/
theorem graphPt_mem_leafT {AF : ActiveForm ED' Δ' Dx s'} (H : LeafData Dx AF) {i : Fin 3}
    {y : Idx m₁ m₂ m₃ → 𝕂} (hy : CP.QGraphPointAt AF i y) : y ∈ potKer AF i ∧ nP AF i y = 0 := by
  obtain ⟨hl, hn, hc, -⟩ := hy
  have hal : ∑ a, alphaLog 𝕂 T AF.nv i a * y a = 0 := by
    rw [alpha_eq AF i]; show (∑ a, AF.nv i a * y a) / _ = 0; rw [hn, zero_div]
  refine ⟨⟨hl, fun b => ?_⟩, hn⟩
  simp only [hal, zero_smul, sub_zero]
  have h1 : Dx b (∑ a, AF.nv i a * y a) = 0 := by rw [hn, map_zero]
  rw [map_sum] at h1
  have h2 : ∀ a, Dx b (AF.nv i a * y a) = AF.nv i a * Dx b (y a) + Dx b (AF.nv i a) * y a := by
    intro a
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_add_distrib, hc b, zero_add] at h1
  exact h1

/-- **genericity of the graph point** (B5b `point_injective` + `dvd_of_point`, circle form) -/
theorem dvd_of_graphPt {AF : ActiveForm ED' Δ' Dx s'} (H : LeafData Dx AF) {w : 𝕂}
    (hΔ0 : 0 < Δ'.card) (hw : w ^ Δ'.card = polyBar (X none)) {i : Fin 3} {y : Idx m₁ m₂ m₃ → 𝕂}
    (hy : CP.QGraphPointAt AF i y) {F : Pwx m₁ m₂ m₃} (hF : TP.IsSepFactor S3 AF w Δ'.card i F)
    {G : Pwx m₁ m₂ m₃} (hG0 : G ≠ 0) (hsl : ∀ q, Irreducible q → q ∣ G → ∃ l, OnlyList l q)
    (hv : aeval (ptY w i y) G = 0) : F ∣ G := by
  obtain ⟨hmem, hn⟩ := graphPt_mem_leafT H hy
  have hf0 : S3.f i ≠ 0 := (S3.hf i).2.1.ne_zero
  have hFl : OnlyList i F := onlyList_of_dvd_cover hΔ0 hf0 (S3.hf i).1.1 hF.2.1
  obtain ⟨q, hq, hqG, hqv⟩ := exists_irred_vanish hG0 hv
  obtain ⟨l, hql⟩ := hsl q hq hqG
  have hqi : OnlyList i q := by
    by_cases hli : l = i
    · exact hli ▸ hql
    · exfalso
      rw [aeval_ptY_off hli hql] at hqv
      exact hq.ne_zero (CP.evw_injective hΔ0 hw (by rw [hqv, map_zero]))
  have hFq : F ∣ q := CP.dvd_of_point i (AF.e i) (AF.e_list i) hF.1 hFl hqi (ptY w i y) w
    (fun a => y a.1) rfl (fun a => if_pos a.2.1) (CP.point_injective H.hDx AF i hΔ0 hw hy)
    (hF.2.2 y hmem hn) hqv
  exact hFq.trans hqG

/-- **multiplicity one**: `F_i ∣ Num`, `F_i² ∤ Num` (prop:w2-sep (a), the leaf form) -/
theorem sepF_mult_one {AF : ActiveForm ED' Δ' Dx s'} (H : LeafData Dx AF) {w : 𝕂}
    (hΔ0 : 0 < Δ'.card) (hw : w ^ Δ'.card = polyBar (X none))
    (hmix : ∀ u v : Idx m₁ m₂ m₃, listOf u ≠ listOf v →
      Dx u (Dx v (Sval 𝕂 T AF.ρ AF.nv) / Sval 𝕂 T AF.ρ AF.nv) = 0)
    {i : Fin 3} {y : Idx m₁ m₂ m₃ → 𝕂} (hy : CP.QGraphPointAt AF i y) {F : Pwx m₁ m₂ m₃}
    (hF : TP.IsSepFactor S3 AF w Δ'.card i F) {Num Den : Pwx m₁ m₂ m₃} (hDen : Den ≠ 0)
    (hrat : Sval 𝕂 T AF.ρ AF.nv * evw w Den = evw w Num)
    (hcop : ∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) :
    F ∣ Num ∧ ¬ F ^ 2 ∣ Num := by
  classical
  have hS := H.hS
  obtain ⟨hmem, hn⟩ := graphPt_mem_leafT H hy
  have hD0 : evw w Den ≠ 0 := fun h => hDen (CP.evw_injective hΔ0 hw (by rw [h, map_zero]))
  have hNum : Num ≠ 0 := by
    rintro rfl
    rw [map_zero] at hrat
    exact mul_ne_zero hS hD0 hrat
  have hslN : ∀ q, Irreducible q → q ∣ Num → ∃ l, OnlyList l q := fun q hq hqN =>
    onlyList_of_mix H.hDx hΔ0 hw hS hDen hrat hmix hcop hq (dvd_mul_of_dvd_left hqN _)
  have hslD : ∀ q, Irreducible q → q ∣ Den → ∃ l, OnlyList l q := fun q hq hqD =>
    onlyList_of_mix H.hDx hΔ0 hw hS hDen hrat hmix hcop hq (dvd_mul_of_dvd_right hqD _)
  -- `Num(w, y, x_{≠i}) = 0`
  have hv : aeval (ptY w i y) Num = 0 := by
    rw [leaf_identity H hΔ0 hw hrat hmem, hn, mul_zero, zero_mul, zero_mul]
  have hFN : F ∣ Num := dvd_of_graphPt H hΔ0 hw hy hF hNum hslN hv
  refine ⟨hFN, fun hF2 => ?_⟩
  -- along the line `y + t x_i` of the leaf
  have : Infinite 𝕂 := Infinite.of_injective (Nat.cast : ℕ → 𝕂) Nat.cast_injective
  obtain ⟨L, hL⟩ := exists_leaf_submodule H i
  have hxi := xi_mem_leaf H i
  set xi : Idx m₁ m₂ m₃ → 𝕂 := listPart i (fun a => xBar a)
  have hyl : ∀ a, listOf a ≠ i → y a = 0 := (listPart_eq_iff i y).1 hmem.1
  let ptS : ZX m₁ m₂ m₃ → Polynomial 𝕂 := fun o => Option.elim o (Polynomial.C w) fun a =>
    if listOf a = i then Polynomial.C (y a) + Polynomial.X * Polynomial.C (xBar a)
    else Polynomial.C (polyBar (X (some a)))
  have hevS : ∀ t : 𝕂, (fun o => (ptS o).eval t) = ptY w i (y + t • xi) := fun t => by
    funext o; rcases o with _ | a
    · simp [ptS, ptY]
    · by_cases ha : listOf a = i
      · simp only [ptS, ptY, Option.elim, ha, if_true, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, xi, listPart]
      · simp only [ptS, ptY, Option.elim, ha, if_false, Polynomial.eval_C]
  have hnxi : nP AF i xi = nX AF i := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : listOf a = i
    · simp [xi, listPart, ha]
    · simp [xi, listPart, ha, nv_off AF i a ha]
  let Φ : Polynomial 𝕂 := aeval ptS Num - Polynomial.C (AF.ρ * nRest AF i * nX AF i) * Polynomial.X *
    aeval ptS Den
  have hΦ : Φ = 0 := by
    refine Polynomial.funext fun t => ?_
    have hmt : y + t • xi ∈ potKer AF i := by
      rw [← hL] at hmem hxi ⊢; exact L.add_mem hmem (L.smul_mem t hxi)
    have h := leaf_identity H hΔ0 hw hrat hmt
    simp only [Φ, Polynomial.eval_sub, Polynomial.eval_mul, eval_aeval', hevS, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [h, nP_add, hn]
    simp only [nP, Pi.smul_apply, smul_eq_mul] at hnxi ⊢
    rw [show ∑ a, AF.nv i a * (t * xi a) = t * ∑ a, AF.nv i a * xi a by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring, hnxi]
    ring
  have hFs : Polynomial.X ∣ aeval ptS F := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, eval_aeval', hevS, zero_smul, add_zero]
    exact hF.2.2 y hmem hn
  have hX2 : Polynomial.X ^ 2 ∣ aeval ptS Num := by
    obtain ⟨R, hR⟩ := hF2
    rw [hR, map_mul, map_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hFs 2) _
  have hNs : aeval ptS Num = Polynomial.X * (Polynomial.C (AF.ρ * nRest AF i * nX AF i) * aeval ptS Den) := by
    have := sub_eq_zero.1 hΦ
    rw [this]; ring
  rw [hNs, pow_two] at hX2
  have hX1 : Polynomial.X ∣ Polynomial.C (AF.ρ * nRest AF i * nX AF i) * aeval ptS Den :=
    (mul_dvd_mul_iff_left Polynomial.X_ne_zero).1 hX2
  have hc0 : AF.ρ * nRest AF i * nX AF i ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero AF.ρ_ne ?_) (nX_ne H i)
    exact Finset.prod_ne_zero_iff.2 fun j _ => nX_ne H j
  have hXD : Polynomial.X ∣ aeval ptS Den := by
    rcases (Polynomial.prime_X (R := 𝕂)).dvd_or_dvd hX1 with h | h
    · rw [Polynomial.X_dvd_iff, Polynomial.coeff_C_zero] at h; exact absurd h hc0
    · exact h
  have hvD : aeval (ptY w i y) Den = 0 := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, eval_aeval', hevS, zero_smul,
      add_zero] at hXD
    exact hXD
  exact hcop F hF.1 hFN (dvd_of_graphPt H hΔ0 hw hy hF hDen hslD hvD)

/-- **the skeleton's `gap_mult`, over any trio** (circle and quarter) -/
theorem gapMult_trio {AF : ActiveForm ED' Δ' Dx s'} (H : LeafData Dx AF) {w : 𝕂}
    (hΔ0 : 0 < Δ'.card) (hw : w ^ Δ'.card = polyBar (X none))
    (hmix : ∀ u v : Idx m₁ m₂ m₃, listOf u ≠ listOf v →
      Dx u (Dx v (Sval 𝕂 T AF.ρ AF.nv) / Sval 𝕂 T AF.ρ AF.nv) = 0)
    (hB6 : ∀ i, ∃ y, CP.QGraphPointAt AF i y) :
    ∀ F : Fin 3 → Pwx m₁ m₂ m₃, (∀ i, TP.IsSepFactor S3 AF w Δ'.card i (F i)) →
      ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval 𝕂 T AF.ρ AF.nv * evw w Den = evw w Num →
        (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
        ∃ Num₁, Num = (∏ l, F l) * Num₁ ∧ ∀ l, ¬ F l ∣ Num₁ := by
  classical
  intro F hF Num Den hDen hrat hcop
  choose y hy using hB6
  have h1 := fun l => sepF_mult_one H hΔ0 hw hmix (hy l) (hF l) hDen hrat hcop
  have hpr : ∀ l, Prime (F l) := fun l => (hF l).1.prime
  have hf0 : ∀ l, S3.f l ≠ 0 := fun l => (S3.hf l).2.1.ne_zero
  have hFl : ∀ l, OnlyList l (F l) := fun l => onlyList_of_dvd_cover hΔ0 (hf0 l) (S3.hf l).1.1 (hF l).2.1
  -- the three factors are pairwise non-associate
  have hna : ∀ l l', l ≠ l' → ¬ F l ∣ F l' := by
    intro l l' hll' hd
    have hass : Associated (F l) (F l') := (hF l).1.associated_of_dvd (hF l').1 hd
    have hl' : OnlyList l (F l') := onlyList_of_assoc' hass (hFl l)
    obtain ⟨hmem, hn⟩ := graphPt_mem_leafT H (hy l')
    have hv := (hF l').2.2 (y l') hmem hn
    rw [aeval_ptY_off hll' hl'] at hv
    exact (hF l').1.ne_zero (CP.evw_injective hΔ0 hw (by rw [hv, map_zero]))
  obtain ⟨A, hA⟩ := (h1 0).1
  have h1A : F 1 ∣ A := by
    rcases (hpr 1).dvd_or_dvd (hA ▸ (h1 1).1) with h | h
    · exact absurd h (hna 1 0 (by decide))
    · exact h
  obtain ⟨B, hB⟩ := h1A
  have h2B : F 2 ∣ B := by
    have : F 2 ∣ (F 0 * F 1) * B := by rw [mul_assoc, ← hB, ← hA]; exact (h1 2).1
    rcases (hpr 2).dvd_or_dvd this with h | h
    · rcases (hpr 2).dvd_or_dvd h with h' | h'
      · exact absurd h' (hna 2 0 (by decide))
      · exact absurd h' (hna 2 1 (by decide))
    · exact h
  obtain ⟨C₁, hC⟩ := h2B
  have hNum : Num = (∏ l, F l) * C₁ := by
    rw [Fin.prod_univ_three, hA, hB, hC]; ring
  refine ⟨C₁, hNum, fun l hl => (h1 l).2 ?_⟩
  obtain ⟨E, hE⟩ := hl
  have hsplit : ∏ l', F l' = F l * ∏ l' ∈ Finset.univ.erase l, F l' :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ l)).symm
  refine ⟨(∏ l' ∈ Finset.univ.erase l, F l') * E, ?_⟩
  rw [hNum, hsplit, hE]; ring

end Final

/-- **the circle skeleton's `gap_mult`** (`gapMult_trio` at a matched minimum) -/
theorem gapMult_of {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED' : EigenData MM.T}
    {Δ' : Finset (Fin ED'.n)} {s' : Fin ED'.n} {AF : ActiveForm ED' Δ' Dx s'} (H : LeafData Dx AF) {w : 𝕂}
    (hΔ0 : 0 < Δ'.card) (hw : w ^ Δ'.card = polyBar (X none))
    (hmix : ∀ u v : Idx m₁ m₂ m₃, listOf u ≠ listOf v →
      Dx u (Dx v (Sval 𝕂 MM.T AF.ρ AF.nv) / Sval 𝕂 MM.T AF.ρ AF.nv) = 0)
    (hB6 : ∀ i, ∃ y, GraphPointAt S3 AF w i y) :
    ∀ F : Fin 3 → Pwx m₁ m₂ m₃, (∀ i, IsSepFactor S3 AF w Δ'.card i (F i)) →
      ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval 𝕂 MM.T AF.ρ AF.nv * evw w Den = evw w Num →
        (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
        ∃ Num₁, Num = (∏ l, F l) * Num₁ ∧ ∀ l, ¬ F l ∣ Num₁ :=
  gapMult_trio (S3 := S3) H hΔ0 hw hmix
    (fun i => (hB6 i).imp fun _ h => ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)

end Sep

end S45

end Circle
