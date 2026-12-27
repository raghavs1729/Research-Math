import P.Grid.SimulCore

/-!
# Grid/OverlapCore — the grid-algebra core of B2.11 (gradientoverlap.md l.212–229)

The overlap identity (6) is obtained in the source from a matrix `Δ(u, v)` on `A₀ × B₀` (the
difference of the two sides of (6) without the constants `d_s`) by two steps, both proved here:

* `span_eval`: a vector on a digit set orthogonal to the coefficient vectors of `W_X` (inputs
  vanishing on the run) is a combination of the run characters `u ↦ ζ^{su}`, `s ∈ S`;
* `overlap_core`: if `Δ` is orthogonal to `W_A ⊗ V_B` and to `V_A ⊗ W_B` (so it factors through
  evaluations on `S` on both sides, `Δ = Σ d_{st} ζ^{su+tv}`) and satisfies the shift identity
  `Δ(u+1, v) = Δ(u, v+1)` on consecutive digits (`R` of them on each side), then
  `(ζ^s − ζ^t) d_{st} = 0`, i.e. `Δ(u, v) = Σ_s d_s ζ^{s(u+v)}` — the constants `d_s` of (6).

The full statement of (6)/(7) needs the gradients `α_X` of the separated functions `F_X`
(`lineStructure`, not yet proved); this file is what remains of B2.11 once those are fixed.
-/

open Finset

noncomputable section

namespace Circle.Grid

variable (Q : ℕ) [NeZero Q]

/-- vanishing on the run in terms of the coefficient vector -/
theorem transformOf_sk (R : ℕ) (hRQ : R < Q) (A0 : Finset (ZMod Q)) (a : ZMod Q → ℂ)
    (ha : ∀ u ∉ A0, a u = 0) (k : Fin R) :
    transformOf Q a (sk Q k) = ∑ u ∈ A0, a u * zeta Q ^ ((1 + k.1) * u.val) := by
  unfold transformOf
  rw [← Finset.sum_subset (subset_univ A0) (fun u _ hu => by rw [ha u hu, zero_mul]), sk_val Q hRQ]

/-- **span of run characters**: a vector orthogonal to `W_X`-coefficients is a combination of the
characters of the run on the digit set -/
theorem span_eval (R : ℕ) (hRQ : R < Q) (A0 : Finset (ZMod Q)) (y : ZMod Q → ℂ)
    (hy : ∀ a : ZMod Q → ℂ, (∀ u ∉ A0, a u = 0) → (∀ s ∈ Srun Q R, transformOf Q a s = 0) →
      ∑ u ∈ A0, a u * y u = 0) :
    ∃ c : Fin R → ℂ, ∀ u ∈ A0, y u = ∑ k, c k * zeta Q ^ ((1 + k.1) * u.val) := by
  classical
  let extE : (A0 → ℂ) →ₗ[ℂ] (ZMod Q → ℂ) :=
    { toFun := fun a u => if h : u ∈ A0 then a ⟨u, h⟩ else 0
      map_add' := fun a b => by funext u; by_cases h : u ∈ A0 <;> simp [h]
      map_smul' := fun c a => by funext u; by_cases h : u ∈ A0 <;> simp [h] }
  have hsupp : ∀ a : A0 → ℂ, ∀ u ∉ A0, extE a u = 0 := fun a u hu => by simp [extE, hu]
  have hsum : ∀ (a : A0 → ℂ) (g : ZMod Q → ℂ), ∑ u ∈ A0, extE a u * g u = ∑ u : A0, a u * g u.1 := by
    intro a g
    rw [← Finset.sum_coe_sort A0]
    exact Finset.sum_congr rfl fun u _ => by simp [extE, u.2]
  let L : Fin R → ((A0 → ℂ) →ₗ[ℂ] ℂ) := fun k =>
    { toFun := fun a => ∑ u : A0, a u * zeta Q ^ ((1 + k.1) * u.1.val)
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.mul_sum, mul_assoc] }
  let K : (A0 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun a => ∑ u : A0, a u * y u.1
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.mul_sum, mul_assoc] }
  have hker : ⨅ k, LinearMap.ker (L k) ≤ LinearMap.ker K := by
    intro a ha
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at ha
    rw [LinearMap.mem_ker]
    have := hy (extE a) (hsupp a) (fun s hs => by
      obtain ⟨h1, h2⟩ := hs
      have e := transformOf_sk Q R hRQ A0 (extE a) (hsupp a) ⟨s.val - 1, by omega⟩
      rw [sk, show 1 + (s.val - 1) = s.val by omega, ZMod.natCast_zmod_val] at e
      rw [e, hsum]
      have := ha ⟨s.val - 1, by omega⟩
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk] at this
      rwa [show 1 + (s.val - 1) = s.val by omega] at this)
    rw [hsum] at this
    exact this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker hker)
  refine ⟨c, fun u hu => ?_⟩
  have := congrArg (fun φ : (A0 → ℂ) →ₗ[ℂ] ℂ => φ (Pi.single ⟨u, hu⟩ 1)) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at this
  have e1 : K (Pi.single ⟨u, hu⟩ 1) = y u := by
    change ∑ x : A0, (Pi.single (⟨u, hu⟩ : A0) (1 : ℂ) : A0 → ℂ) x * y x.1 = y u
    rw [Fintype.sum_eq_single ⟨u, hu⟩ (fun b hb => by simp [hb])]
    simp
  have e2 : ∀ k, L k (Pi.single ⟨u, hu⟩ 1) = zeta Q ^ ((1 + k.1) * u.val) := by
    intro k
    change ∑ x : A0, (Pi.single (⟨u, hu⟩ : A0) (1 : ℂ) : A0 → ℂ) x *
      zeta Q ^ ((1 + k.1) * x.1.val) = _
    rw [Fintype.sum_eq_single ⟨u, hu⟩ (fun b hb => by simp [hb])]
    simp
  rw [← e1, ← this]
  exact Finset.sum_congr rfl fun k _ => by rw [e2]

/-- independence of the run characters on `R` residues -/
theorem run_chars_indep (R : ℕ) (W : Finset (ZMod Q)) (hW : R ≤ W.card) (g : Fin R → ℂ)
    (h : ∀ u ∈ W, ∑ k, g k * zeta Q ^ ((1 + k.1) * u.val) = 0) : ∀ k, g k = 0 := by
  have hv := vandermonde_consec Q R (fun n => if h : n < R then g ⟨n, h⟩ else 0) W hW (by
    intro u hu
    have hz : zeta Q ^ u.val ≠ 0 := pow_ne_zero _ (zeta_ne_zero Q)
    apply (mul_eq_zero.1 (?_ : zeta Q ^ u.val * _ = 0)).resolve_left hz
    rw [Finset.mul_sum, ← h u hu, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [k.2, dite_true, Fin.eta]
    rw [add_mul, one_mul, pow_add]; ring)
  intro k
  have := hv k.1 k.2
  simpa [k.2] using this

theorem zeta_pow_mul_val_add (n : ℕ) (u v : ZMod Q) :
    zeta Q ^ (n * (u + v).val) = zeta Q ^ (n * u.val) * zeta Q ^ (n * v.val) := by
  rw [← pow_add]; apply zeta_pow_eq_of_cast; push_cast
  simp only [ZMod.natCast_zmod_val]; ring

theorem zeta_pow_mul_val_add_one (n : ℕ) (u : ZMod Q) :
    zeta Q ^ (n * (u + 1).val) = zeta Q ^ (n * u.val) * zeta Q ^ n := by
  rw [zeta_pow_mul_val_add]
  congr 1
  apply zeta_pow_eq_of_cast; push_cast; simp only [ZMod.natCast_zmod_val, ZMod.natCast_val,
    ZMod.cast_id', id, mul_one]

/-- **B2.11 core** (gradientoverlap.md l.212–229): a matrix orthogonal to `W_A ⊗ V_B` and
`V_A ⊗ W_B` with the shift identity on consecutive digits is `Σ_s d_s ζ^{s(u+v)}`. -/
theorem overlap_core (R : ℕ) (hRQ : R < Q) (A0 B0 DA DB : Finset (ZMod Q))
    (hDA : ∀ u ∈ DA, u ∈ A0 ∧ u + 1 ∈ A0) (hDB : ∀ v ∈ DB, v ∈ B0 ∧ v + 1 ∈ B0)
    (hRA : R ≤ DA.card) (hRB : R ≤ DB.card) (Δ : ZMod Q → ZMod Q → ℂ)
    (hleft : ∀ a : ZMod Q → ℂ, (∀ u ∉ A0, a u = 0) → (∀ s ∈ Srun Q R, transformOf Q a s = 0) →
      ∀ v ∈ B0, ∑ u ∈ A0, a u * Δ u v = 0)
    (hright : ∀ b : ZMod Q → ℂ, (∀ v ∉ B0, b v = 0) → (∀ s ∈ Srun Q R, transformOf Q b s = 0) →
      ∀ u ∈ A0, ∑ v ∈ B0, b v * Δ u v = 0)
    (hshift : ∀ u ∈ DA, ∀ v ∈ DB, Δ (u + 1) v = Δ u (v + 1)) :
    ∃ d : Fin R → ℂ, ∀ u ∈ A0, ∀ v ∈ B0,
      Δ u v = ∑ k, d k * zeta Q ^ ((1 + k.1) * (u + v).val) := by
  -- columns
  have F1 : ∀ v ∈ B0, ∃ c : Fin R → ℂ, ∀ u ∈ A0, Δ u v = ∑ k, c k * zeta Q ^ ((1 + k.1) * u.val) :=
    fun v hv => span_eval Q R hRQ A0 (fun u => Δ u v) fun a ha hW => hleft a ha hW v hv
  choose! cf hcf using F1
  have hAind : ∀ g : Fin R → ℂ, (∀ u ∈ A0, ∑ k, g k * zeta Q ^ ((1 + k.1) * u.val) = 0) →
      ∀ k, g k = 0 := fun g h =>
    run_chars_indep Q R DA hRA g fun u hu => h u (hDA u hu).1
  -- rows
  have F2 : ∀ k : Fin R, ∃ d : Fin R → ℂ, ∀ v ∈ B0,
      cf v k = ∑ l, d l * zeta Q ^ ((1 + l.1) * v.val) := by
    intro k
    apply span_eval Q R hRQ B0 (fun v => cf v k)
    intro b hb hW
    have := hAind (fun k => ∑ v ∈ B0, b v * cf v k) (by
      intro u hu
      rw [← hright b hb hW u hu]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hcf v hv u hu, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring)
    exact this k
  choose dd hdd using F2
  have hrep : ∀ u ∈ A0, ∀ v ∈ B0, Δ u v = ∑ k, ∑ l, dd k l *
      zeta Q ^ ((1 + k.1) * u.val) * zeta Q ^ ((1 + l.1) * v.val) := by
    intro u hu v hv
    rw [hcf v hv u hu]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hdd k v hv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  -- the shift identity kills the off-diagonal coefficients
  have hoff : ∀ k l, dd k l * (zeta Q ^ (1 + k.1) - zeta Q ^ (1 + l.1)) = 0 := by
    have hv : ∀ v ∈ DB, ∀ k, ∑ l, dd k l * (zeta Q ^ (1 + k.1) - zeta Q ^ (1 + l.1)) *
        zeta Q ^ ((1 + l.1) * v.val) = 0 := by
      intro v hvD
      apply run_chars_indep Q R DA hRA
      intro u hu
      have h := hshift u hu v hvD
      rw [hrep _ (hDA u hu).2 _ (hDB v hvD).1, hrep _ (hDA u hu).1 _ (hDB v hvD).2] at h
      rw [← sub_eq_zero.2 h, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [zeta_pow_mul_val_add_one, zeta_pow_mul_val_add_one]
      ring
    intro k l
    exact run_chars_indep Q R DB hRB _ (fun v hvD => hv v hvD k) l
  refine ⟨fun k => dd k k, fun u hu v hv => ?_⟩
  rw [hrep u hu v hv]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · rw [zeta_pow_mul_val_add]; ring
  · intro l _ hlk
    have hne : zeta Q ^ (1 + k.1) - zeta Q ^ (1 + l.1) ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      have := (zeta_prim Q).pow_inj (by omega) (by omega) h
      exact hlk (Fin.ext (by omega))
    rw [(mul_eq_zero.1 (hoff k l)).resolve_right hne]; ring
  · simp

end Circle.Grid
