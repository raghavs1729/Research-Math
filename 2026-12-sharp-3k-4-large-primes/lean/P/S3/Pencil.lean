import P.S3.Block
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The pencil `x = y + s w` through a rank-drop point (B3.2–B3.3, linear algebra)

w2-a6.tex, Lemmas `w2-normal`(c), `w2-product`; focalpole.md l.20–91. Abstract setting: `τ` an alternating
trilinear form on a finite-dimensional space `V` over `ℂ`, `y ∈ V`, `K = ker τ(y,·,·)`, vectors
`ũ₀, ũ₁, ũ₂ ∈ K` with `η = τ(ũ₀,ũ₁,ũ₂) ≠ 0`, and the normal map `N(d)_l = τ(d, ũ_a, ũ_b)` (`(a,b,l)`
cyclic). The one geometric input is `hT`: `N(d) = 0` implies `τ(d, K, K) = 0` (the kernel of the normal map is
the tangent space of the graph).

* `kill`: `τ(h, k, d) = 0` for `h ∈ H₀ = K ∩ ker N`, `k ∈ K`, `d ∈ V`;
* `ker_pencil`: for small `s ≠ 0` and `w = Σ a_l ũ_l ≠ 0` the kernel of `τ(y + s w)` has dimension
  `dim K − 2`;
* `exists_pencil`: if a combination of second forms has a nonzero minor of order `b` on `H₀` (responses taken
  at `y`), and `N p, N q` are independent, then at some `x = y + s w` a combination of the same second
  forms and of the one of `(p, q)` has a nonzero minor of order `b + 1` on `ker τ(x)`: the simple pole of
  `B_{p,q}(w, w)` with residue `τ(w, νp, νq)` borders the minor.

The complement of `K` is taken inside `T = ker N`, so that `τ(x)` is exactly block diagonal
(as in the proof of Lemma `w2-central`(a)).
-/

open Matrix Module Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- alternating trilinear forms -/
structure Alt3 (τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ) : Prop where
  h12 : ∀ a b c, τ b a c = -τ a b c
  h23 : ∀ a b c, τ a c b = -τ a b c

namespace Alt3

variable {τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ} (hτ : Alt3 τ)
include hτ

theorem self23 (a b : V) : τ a b b = 0 := by have := hτ.h23 a b b; linear_combination this / 2
theorem self12 (a b : V) : τ a a b = 0 := by have := hτ.h12 a a b; linear_combination this / 2
theorem self13 (a b : V) : τ a b a = 0 := by rw [hτ.h23, hτ.self12, neg_zero]
theorem cyc (a b c : V) : τ b c a = τ a b c := by rw [hτ.h23, hτ.h12, neg_neg]
theorem cyc' (a b c : V) : τ c a b = τ a b c := by rw [hτ.cyc b c a, hτ.cyc a b c]

end Alt3

/-- the normal map -/
def nrm (τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (u : Fin 3 → V) : V →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.pi ![(τ.flip (u 1)).flip (u 2), (τ.flip (u 2)).flip (u 0), (τ.flip (u 0)).flip (u 1)]

theorem nrm_zero (τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (u : Fin 3 → V) (d : V) : nrm τ u d 0 = τ d (u 1) (u 2) := rfl
theorem nrm_one (τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (u : Fin 3 → V) (d : V) : nrm τ u d 1 = τ d (u 2) (u 0) := rfl
theorem nrm_two (τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (u : Fin 3 → V) (d : V) : nrm τ u d 2 = τ d (u 0) (u 1) := rfl

/-- the point of `U` with given normal coordinates (up to `η`) -/
def uComb (u : Fin 3 → V) (a : Fin 3 → ℂ) : V := ∑ l, a l • u l

theorem uComb_eq (u : Fin 3 → V) (a : Fin 3 → ℂ) : uComb u a = a 0 • u 0 + a 1 • u 1 + a 2 • u 2 := by
  rw [uComb, Fin.sum_univ_three]

/-- determinant of three vectors of `ℂ³` -/
def det3 (a b c : Fin 3 → ℂ) : ℂ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- the data at a rank-drop point -/
structure NormalData (τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (y : V) (u : Fin 3 → V) : Prop where
  alt : Alt3 τ
  ker : ∀ l, τ y (u l) = 0
  vol : τ (u 0) (u 1) (u 2) ≠ 0
  tan : ∀ d, nrm τ u d = 0 → ∀ k k', τ y k = 0 → τ y k' = 0 → τ d k k' = 0

namespace NormalData

variable {τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ} {y : V} {u : Fin 3 → V} (D : NormalData τ y u)
include D

theorem nrm_uComb (a : Fin 3 → ℂ) : nrm τ u (uComb u a) = τ (u 0) (u 1) (u 2) • a := by
  have h := D.alt
  funext l
  rw [uComb_eq]
  fin_cases l
  · show nrm τ u _ 0 = _
    simp only [nrm_zero, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h.self12, h.self13, Pi.smul_apply]
    simp; ring
  · show nrm τ u _ 1 = _
    simp only [nrm_one, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h.self12, h.self13, h.cyc (u 0) (u 1) (u 2), Pi.smul_apply]
    simp; ring
  · show nrm τ u _ 2 = _
    simp only [nrm_two, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h.self12, h.self13, h.cyc' (u 0) (u 1) (u 2), Pi.smul_apply]
    simp; ring

theorem tau_uComb (a b c : Fin 3 → ℂ) :
    τ (uComb u a) (uComb u b) (uComb u c) = τ (u 0) (u 1) (u 2) * det3 a b c := by
  have h := D.alt
  have e1 : τ (u 0) (u 2) (u 1) = -τ (u 0) (u 1) (u 2) := h.h23 _ _ _
  have e2 : τ (u 1) (u 0) (u 2) = -τ (u 0) (u 1) (u 2) := h.h12 _ _ _
  have e3 : τ (u 1) (u 2) (u 0) = τ (u 0) (u 1) (u 2) := h.cyc _ _ _
  have e4 : τ (u 2) (u 0) (u 1) = τ (u 0) (u 1) (u 2) := h.cyc' _ _ _
  have e5 : τ (u 2) (u 1) (u 0) = -τ (u 0) (u 1) (u 2) := by rw [h.h12, e3]
  simp only [uComb_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h.self12, h.self13, h.self23, e1, e2, e3, e4, e5, det3]
  ring

theorem ker_uComb (a : Fin 3 → ℂ) : τ y (uComb u a) = 0 := by
  rw [uComb, map_sum]
  exact Finset.sum_eq_zero fun l _ => by rw [map_smul, D.ker, smul_zero]

/-- `ν d ∈ U`, the normal component -/
def nu (_ : NormalData τ y u) (d : V) : V := uComb u ((τ (u 0) (u 1) (u 2))⁻¹ • nrm τ u d)

theorem nrm_nu (d : V) : nrm τ u (D.nu d) = nrm τ u d := by
  rw [nu, D.nrm_uComb, smul_smul, mul_inv_cancel₀ D.vol, one_smul]

theorem nrm_sub_nu (d : V) : nrm τ u (d - D.nu d) = 0 := by rw [map_sub, D.nrm_nu, sub_self]

theorem ker_nu (d : V) : τ y (D.nu d) = 0 := D.ker_uComb _

/-- `τ(H₀, K, V) = 0` -/
theorem kill {h k : V} (hh : τ y h = 0) (hN : nrm τ u h = 0) (hk : τ y k = 0) (d : V) : τ h k d = 0 := by
  have h1 : τ (d - D.nu d) h k = 0 := D.tan _ (D.nrm_sub_nu d) h k hh hk
  have h2 : τ h k (D.nu d) = 0 := D.tan _ hN k (D.nu d) hk (D.ker_nu d)
  rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero] at h1
  rw [D.alt.cyc d h k, h1, ← D.alt.cyc (D.nu d) h k]; exact h2

/-- a basis of a complement of `H₀` in `T = ker N`, on which `τ(y)` is nonsingular -/
theorem exists_split : ∃ (n : ℕ) (b : Fin n → V), (∀ i, nrm τ u (b i) = 0) ∧
    (Matrix.of fun i j => τ y (b i) (b j)).det ≠ 0 ∧
    ∀ v, ∃ (c : Fin n → ℂ) (h : V) (a : Fin 3 → ℂ), τ y h = 0 ∧ nrm τ u h = 0 ∧
      v = ∑ i, c i • b i + h + uComb u a := by
  set T := LinearMap.ker (nrm τ u)
  set H₀ := LinearMap.ker (τ y) ⊓ T
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl H₀
  set W := C ⊓ T
  set bW := Module.finBasis ℂ W
  have hdec : ∀ v, ∃ (c : Fin (finrank ℂ W) → ℂ) (h : V) (a : Fin 3 → ℂ), τ y h = 0 ∧ nrm τ u h = 0 ∧
      v = ∑ i, c i • (bW i : V) + h + uComb u a := by
    intro v
    obtain ⟨h, hh, r, hr, e⟩ := Submodule.mem_sup.1
      (hC.sup_eq_top ▸ Submodule.mem_top : v - D.nu v ∈ H₀ ⊔ C)
    have hrT : r ∈ T := by
      have : r = (v - D.nu v) - h := by rw [← e]; abel
      rw [this]; exact T.sub_mem (D.nrm_sub_nu v) hh.2
    refine ⟨bW.repr ⟨r, hr, hrT⟩, h, (τ (u 0) (u 1) (u 2))⁻¹ • nrm τ u v, hh.1, hh.2, ?_⟩
    · have h1 : ∑ i, bW.repr ⟨r, hr, hrT⟩ i • (bW i : V) = r := by
        have := congrArg W.subtype (bW.sum_repr ⟨r, hr, hrT⟩)
        rw [map_sum] at this
        simp only [map_smul] at this
        exact this
      rw [h1, add_comm r h, e]
      show v = v - D.nu v + D.nu v
      abel
  refine ⟨finrank ℂ W, fun i => bW i, fun i => (bW i).2.2, ?_, hdec⟩
  intro h0
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  set r : V := ∑ i, c i • (bW i : V)
  have hrW : r ∈ W := W.sum_mem fun i _ => W.smul_mem _ (bW i).2
  have hrb : ∀ j, τ y r (bW j) = 0 := fun j => by
    have := congrFun hc0 j
    simpa [r, Matrix.vecMul, dotProduct, map_sum, LinearMap.sum_apply] using this
  have hr0 : τ y r = 0 := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨c', h, a, hh, -, rfl⟩ := hdec v
    rw [map_add, map_add, map_sum, Finset.sum_eq_zero (fun i _ => by rw [map_smul, hrb, smul_zero]),
      D.alt.h23, hh, D.alt.h23 y (uComb u a), D.ker_uComb]
    simp
  have hr : r = 0 := (Submodule.disjoint_def.1 hC.disjoint) r ⟨hr0, hrW.2⟩ hrW.1
  have hli := bW.linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  exact hc (funext (hli c (Subtype.ext (by simpa [r] using hr))))

/-- the kernel of `τ(y + s w)`, and its dimension, when `τ(y + s w)` is nonsingular on the block `b` -/
theorem mem_ker_pencil {n : ℕ} {b : Fin n → V} (hbN : ∀ i, nrm τ u (b i) = 0)
    (hdec : ∀ v, ∃ (c : Fin n → ℂ) (h : V) (a : Fin 3 → ℂ), τ y h = 0 ∧ nrm τ u h = 0 ∧
      v = ∑ i, c i • b i + h + uComb u a) {a : Fin 3 → ℂ} (ha : a ≠ 0) {s : ℂ} (hs : s ≠ 0)
    (hdet : (Matrix.of fun i j => τ (y + s • uComb u a) (b i) (b j)).det ≠ 0) (k : V) :
    τ (y + s • uComb u a) k = 0 ↔ τ y k = 0 ∧ ∃ c : ℂ, nrm τ u k = c • a := by
  have hA := D.alt
  set w := uComb u a
  have hw : τ y w = 0 := D.ker_uComb a
  have hyw : ∀ k', τ (y + s • w) k' = τ y k' + s • τ w k' := fun k' => by
    rw [map_add, map_smul]; rfl
  -- `τ(w, b, K) = 0`
  have hbK : ∀ i k', τ y k' = 0 → τ w (b i) k' = 0 := fun i k' hk' => by
    rw [hA.h12, D.tan _ (hbN i) w k' hw hk', neg_zero]
  constructor
  · intro hk
    obtain ⟨c, h, a', hh, hhN, rfl⟩ := hdec k
    have hU : ∀ v, τ (y + s • w) h v = 0 := fun v => by
      rw [hyw, LinearMap.add_apply, hh, LinearMap.smul_apply, hA.h12, D.kill hh hhN hw]; simp
    have hc : c = 0 := by
      apply Matrix.eq_zero_of_vecMul_eq_zero hdet
      funext j
      have h1 := LinearMap.congr_fun hk (b j)
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hU, LinearMap.zero_apply, add_zero,
        hyw (uComb u a'), LinearMap.add_apply, D.ker_uComb, LinearMap.smul_apply, hA.h23 w (b j),
        hbK j _ (D.ker_uComb a')] at h1
      simp only [LinearMap.zero_apply, add_zero, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, neg_zero, mul_zero] at h1
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
      exact h1
    subst hc
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hk ⊢
    refine ⟨by rw [map_add, hh, D.ker_uComb, add_zero], ?_⟩
    have hdet3 : ∀ a'', det3 a a' a'' = 0 := fun a'' => by
      have h1 := LinearMap.congr_fun hk (uComb u a'')
      rw [map_add, LinearMap.add_apply, hU, zero_add, hyw, LinearMap.add_apply, D.ker_uComb,
        LinearMap.zero_apply, zero_add, LinearMap.smul_apply, D.tau_uComb, smul_eq_mul] at h1
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hs)).resolve_left D.vol
    have e0 : a 1 * a' 2 - a 2 * a' 1 = 0 := by
      have := hdet3 ![1, 0, 0]; simp [det3] at this; linear_combination this
    have e1 : a 2 * a' 0 - a 0 * a' 2 = 0 := by
      have := hdet3 ![0, 1, 0]; simp [det3] at this; linear_combination this
    have e2 : a 0 * a' 1 - a 1 * a' 0 = 0 := by
      have := hdet3 ![0, 0, 1]; simp [det3] at this; linear_combination this
    obtain ⟨l, hl⟩ := Function.ne_iff.1 ha
    refine ⟨τ (u 0) (u 1) (u 2) * a' l / a l, ?_⟩
    rw [map_add, hhN, zero_add, D.nrm_uComb]
    have hl' : a l ≠ 0 := hl
    funext m
    simp only [Pi.smul_apply, smul_eq_mul]
    have key : a l * a' m = a' l * a m := by
      fin_cases l <;> fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        first
        | ring1
        | linear_combination e0
        | linear_combination -e0
        | linear_combination e1
        | linear_combination -e1
        | linear_combination e2
        | linear_combination -e2
    field_simp
    linear_combination τ (u 0) (u 1) (u 2) * key
  · rintro ⟨hk, c, hc⟩
    set h := k - (c * (τ (u 0) (u 1) (u 2))⁻¹) • w
    have hh : τ y h = 0 := by rw [map_sub, hk, map_smul, hw, smul_zero, sub_zero]
    have hhN : nrm τ u h = 0 := by
      rw [map_sub, hc, map_smul, D.nrm_uComb, smul_smul, mul_assoc, inv_mul_cancel₀ D.vol, mul_one,
        sub_self]
    have hkh : k = h + (c * (τ (u 0) (u 1) (u 2))⁻¹) • w := by simp [h]
    refine LinearMap.ext fun v => ?_
    rw [hyw, LinearMap.add_apply, hk, LinearMap.smul_apply, hkh, map_add, map_smul, LinearMap.add_apply,
      hA.h12 h w, D.kill hh hhN hw, LinearMap.smul_apply, hA.self12]
    simp

/-- dimension of the kernel along the pencil -/
theorem finrank_ker_pencil {n : ℕ} {b : Fin n → V} (hbN : ∀ i, nrm τ u (b i) = 0)
    (hdec : ∀ v, ∃ (c : Fin n → ℂ) (h : V) (a : Fin 3 → ℂ), τ y h = 0 ∧ nrm τ u h = 0 ∧
      v = ∑ i, c i • b i + h + uComb u a) {a : Fin 3 → ℂ} (ha : a ≠ 0) {s : ℂ} (hs : s ≠ 0)
    (hdet : (Matrix.of fun i j => τ (y + s • uComb u a) (b i) (b j)).det ≠ 0) :
    finrank ℂ (LinearMap.ker (τ (y + s • uComb u a))) + 2 = finrank ℂ (LinearMap.ker (τ y)) := by
  have hmem := D.mem_ker_pencil hbN hdec ha hs hdet
  set Kx := LinearMap.ker (τ (y + s • uComb u a))
  set Ky := LinearMap.ker (τ y)
  -- both kernels of the normal map restricted are `H₀`
  have hH : Kx ⊓ LinearMap.ker (nrm τ u) = Ky ⊓ LinearMap.ker (nrm τ u) := by
    ext k
    simp only [Submodule.mem_inf, Kx, Ky, LinearMap.mem_ker, hmem]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, 0, by rw [h.2, zero_smul]⟩, h.2⟩⟩
  have key : ∀ S : Submodule ℂ V, finrank ℂ S = finrank ℂ (S.map (nrm τ u)) +
      finrank ℂ (S ⊓ LinearMap.ker (nrm τ u) : Submodule ℂ V) := by
    intro S
    have h1 := LinearMap.finrank_range_add_finrank_ker ((nrm τ u).domRestrict S)
    have h2 : LinearMap.range ((nrm τ u).domRestrict S) = S.map (nrm τ u) := by
      rw [LinearMap.range_domRestrict]
    have h3 : finrank ℂ (LinearMap.ker ((nrm τ u).domRestrict S)) =
        finrank ℂ (S ⊓ LinearMap.ker (nrm τ u) : Submodule ℂ V) := by
      rw [← Submodule.map_comap_subtype, ← LinearMap.ker_domRestrict]
      exact (Submodule.finrank_map_subtype_eq S _).symm
    rw [← h1, h2, h3]
  have hy : Ky.map (nrm τ u) = ⊤ := by
    rw [eq_top_iff]
    rintro c -
    refine ⟨uComb u ((τ (u 0) (u 1) (u 2))⁻¹ • c), D.ker_uComb _, ?_⟩
    rw [D.nrm_uComb, smul_smul, mul_inv_cancel₀ D.vol, one_smul]
  have hx : Kx.map (nrm τ u) = Submodule.span ℂ {a} := by
    apply le_antisymm
    · rintro _ ⟨k, hk, rfl⟩
      obtain ⟨-, c, hc⟩ := (hmem k).1 hk
      rw [hc]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨uComb u ((τ (u 0) (u 1) (u 2))⁻¹ • a), (hmem _).2 ⟨D.ker_uComb _, 1, ?_⟩, ?_⟩ <;>
      rw [D.nrm_uComb, smul_smul, mul_inv_cancel₀ D.vol, one_smul]
  rw [key Kx, key Ky, hy, hx, hH, finrank_span_singleton ha, finrank_top]
  simp
  ring

end NormalData

end S3
