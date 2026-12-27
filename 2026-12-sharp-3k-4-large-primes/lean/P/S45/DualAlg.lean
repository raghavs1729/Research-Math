import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# S45/DualAlg — B4.6, the differential algebra (activepotential.md l.32–113)

`K` a field with commuting derivations `D a` (`a ∈ ι`), coordinates `x a` with `D b (x a) = δ_{ab}`,
covectors `n i` (`i : Fin 3`) with `n i a = 0` unless `lst a = i`, `n i (e i) = 1`, `s i = n_i(x) ≠ 0`,
`α i = n i / s i`, `S = ρ ∏ s i ≠ 0`, and the logarithmic equations `D a S = (Σ_i α i a) S`.
Put `ν_i(v, p) = Σ_a (d_v n_i)(a) p_a`. Then
* `sym` — `Σ_i ν_i(v, p − α_i(p) x)/s_i` is symmetric in `v, p`;
* `fibre_iff` — `d` kills `ρ` and all `n_i` iff `ν_i(v, d − α_i(d) x) = 0` for all `v, i`, given that
  `x ↦ (n_1, n_2, n_3)` is a submersion onto the product (`Indep`);
* `finrank_L` — the dimension of `L_i`.
-/

open Module

noncomputable section

namespace Circle.S45

variable {K ι : Type*} [Field K] [Algebra ℂ K] [Fintype ι] [DecidableEq ι]

/-- `d_v c = Σ v_b D_b c` -/
def dv (D : ι → Derivation ℂ K K) (v : ι → K) (c : K) : K := ∑ b, v b * D b c

/-- the data of B4.4 for one active form -/
structure LogData (D : ι → Derivation ℂ K K) (lst : ι → Fin 3) where
  x : ι → K
  n : Fin 3 → ι → K
  ρ : K
  e : Fin 3 → ι
  hcomm : ∀ a b c, D a (D b c) = D b (D a c)
  hx : ∀ a b, D b (x a) = if a = b then 1 else 0
  n_off : ∀ i a, lst a ≠ i → n i a = 0
  n_e : ∀ i, n i (e i) = 1
  s_ne : ∀ i, ∑ a, n i a * x a ≠ 0
  ρ_ne : ρ ≠ 0
  hlog : ∀ a, D a (ρ * ∏ i, ∑ a, n i a * x a) =
    (∑ i, n i a / ∑ b, n i b * x b) * (ρ * ∏ i, ∑ a, n i a * x a)

namespace LogData

variable {D : ι → Derivation ℂ K K} {lst : ι → Fin 3} (Q : LogData D lst)

/-- `s_i = n_i(x)` -/
def s (i : Fin 3) : K := ∑ a, Q.n i a * Q.x a
/-- `α_i(p)` -/
def al (i : Fin 3) (p : ι → K) : K := (∑ a, Q.n i a * p a) / Q.s i
/-- `ν_i(v, p)` -/
def nu (i : Fin 3) (v p : ι → K) : K := ∑ a, dv D v (Q.n i a) * p a

omit [DecidableEq ι] in
theorem dv_mul (v : ι → K) (c c' : K) : dv D v (c * c') = dv D v c * c' + c * dv D v c' := by
  simp only [dv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Derivation.leibniz,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq ι] in
theorem dv_sum {κ : Type*} (v : ι → K) (t : Finset κ) (c : κ → K) :
    dv D v (∑ k ∈ t, c k) = ∑ k ∈ t, dv D v (c k) := by
  simp only [dv, map_sum, Finset.mul_sum]; exact Finset.sum_comm

omit [DecidableEq ι] in
theorem dv_div (v : ι → K) (c : K) {c' : K} (h : c' ≠ 0) :
    dv D v (c / c') = dv D v c / c' - c * dv D v c' / c' ^ 2 := by
  have h1 := dv_mul (D := D) v (c / c') c'
  rw [div_mul_cancel₀ _ h] at h1
  field_simp
  rw [h1]; field_simp; ring

theorem s_ne' (i : Fin 3) : Q.s i ≠ 0 := Q.s_ne i

theorem dv_x (v : ι → K) (a : ι) : dv D v (Q.x a) = v a := by
  simp [dv, Q.hx]

theorem dv_s (v : ι → K) (i : Fin 3) : dv D v (Q.s i) = Q.nu i v Q.x + Q.s i * Q.al i v := by
  rw [al, mul_div_cancel₀ _ (Q.s_ne' i), s, dv_sum, nu, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [dv_mul, dv_x]

theorem nu_sub (i : Fin 3) (v p q : ι → K) : Q.nu i v (p - q) = Q.nu i v p - Q.nu i v q := by
  simp only [nu, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem nu_smul (i : Fin 3) (v p : ι → K) (c : K) : Q.nu i v (c • p) = c * Q.nu i v p := by
  simp only [nu, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- the scalar `S` -/
def S : K := Q.ρ * ∏ i, Q.s i

theorem S_ne : Q.S ≠ 0 := mul_ne_zero Q.ρ_ne (Finset.prod_ne_zero_iff.2 fun i _ => Q.s_ne' i)

/-- `d log S` as a covector -/
def A (a : ι) : K := ∑ i, Q.n i a / Q.s i

theorem hlog' (a : ι) : D a Q.S = Q.A a * Q.S := Q.hlog a

/-- `d log S` is closed -/
theorem closed (a b : ι) : D b (Q.A a) = D a (Q.A b) := by
  have h := Q.hcomm b a Q.S
  rw [hlog', hlog', Derivation.leibniz, Derivation.leibniz, hlog', hlog'] at h
  simp only [smul_eq_mul] at h
  apply mul_right_cancel₀ Q.S_ne
  linear_combination h

theorem pair_A (v p : ι → K) : ∑ a, dv D v (Q.A a) * p a =
    ∑ i, (Q.nu i v (p - Q.al i p • Q.x) / Q.s i - Q.al i p * Q.al i v) := by
  simp only [A, dv_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := Q.s_ne' i
  rw [nu_sub, nu_smul]
  have h1 : ∑ a, dv D v (Q.n i a / Q.s i) * p a =
      Q.nu i v p / Q.s i - (∑ a, Q.n i a * p a) * dv D v (Q.s i) / Q.s i ^ 2 := by
    rw [nu, Finset.sum_div, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [dv_div v _ hs]; ring
  have h2 : ∑ a, Q.n i a * p a = Q.s i * Q.al i p := by rw [al, mul_div_cancel₀ _ hs]
  rw [h1, dv_s, h2]
  field_simp
  ring

theorem sym (v p : ι → K) : ∑ i, Q.nu i v (p - Q.al i p • Q.x) / Q.s i =
    ∑ i, Q.nu i p (v - Q.al i v • Q.x) / Q.s i := by
  have h1 := Q.pair_A v p
  have h2 := Q.pair_A p v
  have h3 : ∑ a, dv D v (Q.A a) * p a = ∑ a, dv D p (Q.A a) * v a := by
    simp only [dv, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [Q.closed b a]; ring
  rw [h3, h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
  have h4 : ∑ i, Q.al i v * Q.al i p = ∑ i, Q.al i p * Q.al i v :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h4] at h1
  exact (sub_left_injective h1).symm

/-- `x ↦ (n_1, n_2, n_3)` is a submersion onto the product of the three images -/
def Indep : Prop := ∀ w : Fin 3 → ι → K, (∀ v, ∑ i, Q.nu i v (w i) = 0) → ∀ i v, Q.nu i v (w i) = 0

theorem al_of_ne {i j : Fin 3} (hij : i ≠ j) {p : ι → K} (hp : ∀ a, lst a ≠ j → p a = 0) :
    Q.al i p = 0 := by
  rw [al, Finset.sum_eq_zero, zero_div]
  intro a _
  by_cases h : lst a = j
  · rw [Q.n_off i a (by rw [h]; exact hij.symm), zero_mul]
  · rw [hp a h, mul_zero]

theorem nu_of_ne {i j : Fin 3} (hij : i ≠ j) (v : ι → K) {p : ι → K}
    (hp : ∀ a, lst a ≠ j → p a = 0) : Q.nu i v p = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h : lst a = j
  · rw [Q.n_off i a (by rw [h]; exact hij.symm)]; simp [dv]
  · rw [hp a h, mul_zero]

theorem nu_single (i : Fin 3) (v : ι → K) (a : ι) :
    Q.nu i v (Pi.single a 1) = dv D v (Q.n i a) := by
  rw [nu, Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]; simp

theorem al_single (i : Fin 3) (a : ι) : Q.al i (Pi.single a 1) = Q.n i a / Q.s i := by
  rw [al, Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]; simp

/-- tangency to the fibre of `x ↦ σ` -/
theorem fibre_of (d : ι → K) (h : ∀ i v, Q.nu i v (d - Q.al i d • Q.x) = 0) :
    dv D d Q.ρ = 0 ∧ ∀ i a, dv D d (Q.n i a) = 0 := by
  have h0 : ∀ v, ∑ i, Q.nu i d (v - Q.al i v • Q.x) / Q.s i = 0 := fun v => by
    rw [← Q.sym v d]; exact Finset.sum_eq_zero fun i _ => by rw [h, zero_div]
  have h1 : ∀ j a, lst a = j → dv D d (Q.n j a) - Q.n j a / Q.s j * Q.nu j d Q.x = 0 := by
    intro j a ha
    have hp : ∀ b, lst b ≠ j → (Pi.single a 1 : ι → K) b = 0 := fun b hb => by
      rw [Pi.single_eq_of_ne]; rintro rfl; exact hb ha
    have h2 := h0 (Pi.single a 1)
    rw [Finset.sum_eq_single j (fun i _ hi => by
      rw [Q.al_of_ne hi hp, zero_smul, sub_zero, Q.nu_of_ne hi d hp, zero_div]) (by simp)] at h2
    have h3 := (div_eq_zero_iff.1 h2).resolve_right (Q.s_ne' j)
    rwa [nu_sub, nu_smul, nu_single, al_single] at h3
  have h2 : ∀ j, Q.nu j d Q.x = 0 := by
    intro j
    have he : lst (Q.e j) = j := by
      by_contra hne
      have := Q.n_e j
      rw [Q.n_off j _ hne] at this
      exact zero_ne_one this
    have h3 := h1 j _ he
    rw [Q.n_e] at h3
    have h4 : dv D d (1 : K) = 0 := by simp [dv]
    rw [h4, zero_sub, neg_eq_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left (div_ne_zero one_ne_zero (Q.s_ne' j))
  have h3 : ∀ i a, dv D d (Q.n i a) = 0 := by
    intro i a
    by_cases ha : lst a = i
    · have := h1 i a ha
      rwa [h2, mul_zero, sub_zero] at this
    · rw [Q.n_off i a ha]; simp [dv]
  refine ⟨?_, h3⟩
  have h4 : dv D d Q.S = (∑ i, Q.al i d) * Q.S := by
    have h7 : ∀ i, Q.al i d = ∑ a, Q.n i a * d a / Q.s i := fun i => by rw [al, Finset.sum_div]
    simp only [dv, hlog', A, h7, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  have h5 : ∀ i, dv D d (Q.s i) = Q.s i * Q.al i d := fun i => by rw [dv_s, h2, zero_add]
  have h6 : dv D d (∏ i, Q.s i) = (∑ i, Q.al i d) * ∏ i, Q.s i := by
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, dv_mul, h5]; ring
  rw [S, dv_mul, h6] at h4
  have h7 : dv D d Q.ρ * ∏ i, Q.s i = 0 := by linear_combination h4
  exact (mul_eq_zero.1 h7).resolve_right (Finset.prod_ne_zero_iff.2 fun i _ => Q.s_ne' i)

/-- the converse, from the submersion property -/
theorem of_fibre (hI : Q.Indep) (d : ι → K) (h : ∀ i a, dv D d (Q.n i a) = 0) (i : Fin 3)
    (v : ι → K) : Q.nu i v (d - Q.al i d • Q.x) = 0 := by
  have h0 : ∀ v, ∑ i, Q.nu i v ((Q.s i)⁻¹ • (d - Q.al i d • Q.x)) = 0 := fun v => by
    have h1 : ∑ i, Q.nu i d (v - Q.al i v • Q.x) / Q.s i = 0 := Finset.sum_eq_zero fun i _ => by
      rw [show Q.nu i d (v - Q.al i v • Q.x) = 0 from
        Finset.sum_eq_zero fun a _ => by rw [h, zero_mul], zero_div]
    rw [← Q.sym v d] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [nu_smul]; ring
  have h1 := hI _ h0 i v
  rw [nu_smul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (Q.s_ne' i))

/-! ### The dimension of `L_i` -/

/-- vectors on list `i` killed by all `ν_i(v, ·)` -/
def W (i : Fin 3) : Submodule K (ι → K) where
  carrier := {p | (∀ a, lst a ≠ i → p a = 0) ∧ ∀ b, ∑ a, D b (Q.n i a) * p a = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => by simp⟩
  add_mem' := fun hp hq => ⟨fun a ha => by simp [hp.1 a ha, hq.1 a ha], fun b => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hp.2 b, hq.2 b, add_zero]⟩
  smul_mem' := fun c p hp => ⟨fun a ha => by simp [hp.1 a ha], fun b => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hp.2 b, mul_zero]⟩

/-- the vectors supported on list `i` -/
def onL (lst : ι → Fin 3) (i : Fin 3) : Submodule K (ι → K) where
  carrier := {p | ∀ a, lst a ≠ i → p a = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hp hq a ha => by simp [hp a ha, hq a ha]
  smul_mem' := fun c p hp a ha => by simp [hp a ha]

omit [Algebra ℂ K] [DecidableEq ι] in
theorem finrank_onL (i : Fin 3) :
    finrank K (onL (K := K) lst i) = (Finset.univ.filter fun a => lst a = i).card := by
  classical
  let f : onL (K := K) lst i ≃ₗ[K] ({a // lst a = i} → K) :=
    { toFun := fun p a => p.1 a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun q => ⟨fun a => if h : lst a = i then q ⟨a, h⟩ else 0, fun a ha => by simp [ha]⟩
      left_inv := fun p => by
        ext a; by_cases h : lst a = i
        · simp [h]
        · simp [h, p.2 a h]
      right_inv := fun q => by ext a; simp [a.2] }
  rw [f.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_subtype]

theorem finrank_W (i : Fin 3) : finrank K (Q.W i) +
    (Matrix.of fun a b => D b (Q.n i a)).rank = (Finset.univ.filter fun a => lst a = i).card := by
  set M : Matrix ι ι K := Matrix.of fun a b => D b (Q.n i a)
  let g := M.transpose.mulVecLin.domRestrict (onL lst i)
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 : LinearMap.range g = LinearMap.range M.transpose.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩
    · rintro _ ⟨p, rfl⟩
      refine ⟨⟨fun a => if lst a = i then p a else 0, fun a ha => by simp [ha]⟩, ?_⟩
      funext b
      simp only [g, LinearMap.domRestrict_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : lst a = i
      · simp [ha]
      · simp [M, Q.n_off i a ha]
  have h3 : finrank K (LinearMap.ker g) = finrank K (Q.W i) := by
    have : (LinearMap.ker g).map (onL lst i).subtype = Q.W i := by
      ext p
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.2, fun b => congrFun hq b⟩
      · intro hp
        exact ⟨⟨p, hp.1⟩, funext fun b => hp.2 b, rfl⟩
    rw [← this, Submodule.finrank_map_subtype_eq]
  rw [h2, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, h3, finrank_onL] at h1
  omega

/-- `x` on list `i` -/
def xi (i : Fin 3) : ι → K := fun a => if lst a = i then Q.x a else 0

theorem al_xi (i : Fin 3) : Q.al i (Q.xi i) = 1 := by
  have : ∑ a, Q.n i a * Q.xi i a = Q.s i := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : lst a = i
    · simp [xi, h]
    · simp [Q.n_off i a h]
  rw [al, this, div_self (Q.s_ne' i)]

/-- `α_i` as a functional -/
def alL (i : Fin 3) : (ι → K) →ₗ[K] K where
  toFun := Q.al i
  map_add' p q := by simp only [al, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c p := by
    simp only [al, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc,
      RingHom.id_apply]

/-- `L_i = {p on list i : ν_i(v, p − α_i(p) x_i) = 0 for all v}` -/
def L (i : Fin 3) : Submodule K (ι → K) :=
  onL lst i ⊓ (Q.W i).comap (LinearMap.id - (Q.alL i).smulRight (Q.xi i))

theorem mem_L (i : Fin 3) (p : ι → K) : p ∈ Q.L i ↔ (∀ a, lst a ≠ i → p a = 0) ∧
    ∀ b, ∑ a, D b (Q.n i a) * (p - Q.al i p • Q.xi i) a = 0 := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha => ?_, h2⟩
    show p a - Q.al i p * Q.xi i a = 0
    simp [h1 a ha, xi, ha]

theorem finrank_L (i : Fin 3) : finrank K (Q.L i) = finrank K (Q.W i) := by
  have he : lst (Q.e i) = i := by
    by_contra hne
    have := Q.n_e i
    rw [Q.n_off i _ hne] at this
    exact zero_ne_one this
  let e' : ι → K := Q.s i • Pi.single (Q.e i) 1
  have hα : Q.alL i (e' - Q.xi i) = 0 := by
    rw [map_sub, map_smul]
    show Q.s i • Q.al i _ - Q.al i _ = 0
    rw [al_single, al_xi, Q.n_e, smul_eq_mul, mul_one_div_cancel (Q.s_ne' i), sub_self]
  have hα' : Q.alL i (Q.xi i - e') = 0 := by rw [← neg_sub, map_neg, hα, neg_zero]
  let φ : (ι → K) ≃ₗ[K] (ι → K) := LinearEquiv.ofLinearMap
    (LinearMap.id + (Q.alL i).smulRight (e' - Q.xi i))
    (LinearMap.id + (Q.alL i).smulRight (Q.xi i - e'))
    (by
      refine LinearMap.ext fun p => ?_
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_smul, hα']
      module)
    (by
      refine LinearMap.ext fun p => ?_
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_smul, hα]
      module)
  have heW : e' ∈ Q.W i := by
    refine ⟨fun a ha => ?_, fun b => ?_⟩
    · have : a ≠ Q.e i := by rintro rfl; exact ha he
      simp [e', this]
    · rw [Finset.sum_eq_single (Q.e i) (fun a _ ha => by simp [e', ha]) (by simp), Q.n_e]
      simp
  have hφ : ∀ p, φ p = (p - Q.al i p • Q.xi i) + Q.al i p • e' := fun p => by
    show p + Q.al i p • (e' - Q.xi i) = _
    module
  have hmap : (Q.L i).map φ.toLinearMap = Q.W i := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      show φ p ∈ Q.W i
      rw [hφ]
      exact Submodule.add_mem _ hp.2 (Submodule.smul_mem _ _ heW)
    · intro hw
      obtain ⟨p, rfl⟩ := φ.surjective w
      refine ⟨p, ?_, rfl⟩
      have h1 : p - Q.al i p • Q.xi i ∈ Q.W i := by
        rw [hφ] at hw
        have := Submodule.sub_mem _ hw (Submodule.smul_mem _ (Q.al i p) heW)
        rwa [add_sub_cancel_right] at this
      refine ⟨fun a ha => ?_, h1⟩
      have h2 : p a - Q.al i p * Q.xi i a = 0 := h1.1 a ha
      simpa [xi, ha] using h2
  rw [← hmap, LinearEquiv.finrank_map_eq]

end LogData

end Circle.S45
