import P.S45.Chart4Spec
import P.S45.DistChart

/-!
# S45/Chart4Bridge — the chart input (N) over `K̄` from its pointwise form on an open set

`PtNormal T e z x Kp ρ ν` is the normal form (N) at one complex point `(z, x)` for a subspace `Kp ⊆ ℂ^D`:
`ρ ≠ 0`, `ν` listwise with `ν_i(e_i) = 1`, `τ_z = ρ (νh × νl)·νq` on `Kp × Kp × D`, `ν(Kp) = ℂ³`, `ν_i(x) ≠ 0`
(`eq:w2-detrho`, `prop:w2-planes`; the same as `DistNormal`, read at a point).

`distNormal_of_spec`: if `b` spans `K_{s₀}` over `K̄` and, at every point `p` of the open set `V` of a
specialization (`Chart4Spec`), the values of `b` span a subspace `Kp` for which `PtNormal` holds with some
`ρ_p, ν_p`, then `DistNormal ED s₀` holds over `K̄`, with `ρ, ν` whose values are `ρ_p, ν_p` (`ν` exactly,
`ρ` up to the factor of the construction, see `NormalOfSpec`).
-/

open Matrix MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

/-- `τ_z(a, b, c)` at a complex value `z` -/
def tauPt (T : Trio m₁ m₂ m₃) (z : ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, a i * b j * c k * T.tauZ z i j k

/-- `ν(h)` over `ℂ` -/
def nvecC (ν : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (h : Idx m₁ m₂ m₃ → ℂ) : Fin 3 → ℂ := fun i => ∑ a, ν i a * h a

/-- **the normal form (N) at a point** -/
def PtNormal (T : Trio m₁ m₂ m₃) (e : Fin 3 → Idx m₁ m₂ m₃) (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ)
    (Kp : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) (ρ : ℂ) (ν : Fin 3 → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ρ ≠ 0 ∧ (∀ i a, listOf a ≠ i → ν i a = 0) ∧ (∀ i, ν i (e i) = 1) ∧
  (∀ h ∈ Kp, ∀ l ∈ Kp, ∀ q, tauPt T z h l q = ρ * ((nvecC ν h ⨯₃ nvecC ν l) ⬝ᵥ nvecC ν q)) ∧
  (∀ j, ∃ h ∈ Kp, nvecC ν h = Pi.single j 1) ∧ (∀ i, nvecC ν x i ≠ 0)

/-! ### Ring-generic forms -/

section Gen

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `Σ a_i b_j c_k t_{ijk}` -/
def tauG (tz : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (a b c : Idx m₁ m₂ m₃ → R) : R :=
  ∑ i, ∑ j, ∑ k, a i * b j * c k * tz i j k

/-- `ν(h)` -/
def nvecG (ν : Fin 3 → Idx m₁ m₂ m₃ → R) (h : Idx m₁ m₂ m₃ → R) : Fin 3 → R := fun i => ∑ a, ν i a * h a

/-- the scalar triple product -/
def trip (u w y : Fin 3 → R) : R :=
  (u 1 * w 2 - u 2 * w 1) * y 0 + (u 2 * w 0 - u 0 * w 2) * y 1 + (u 0 * w 1 - u 1 * w 0) * y 2

theorem trip_eq (u w y : Fin 3 → R) : (u ⨯₃ w) ⬝ᵥ y = trip u w y := by
  simp only [cross_apply, vec3_dotProduct, trip, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem map_tauG (ψ : R →+* S) (tz : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R)
    (a b c : Idx m₁ m₂ m₃ → R) :
    ψ (tauG tz a b c) = tauG (fun i j k => ψ (tz i j k)) (fun i => ψ (a i)) (fun i => ψ (b i))
      (fun i => ψ (c i)) := by
  simp only [tauG, map_sum, map_mul]

theorem map_nvecG (ψ : R →+* S) (ν : Fin 3 → Idx m₁ m₂ m₃ → R) (h : Idx m₁ m₂ m₃ → R) (i : Fin 3) :
    ψ (nvecG ν h i) = nvecG (fun i a => ψ (ν i a)) (fun a => ψ (h a)) i := by
  simp only [nvecG, map_sum, map_mul]

theorem map_trip (ψ : R →+* S) (u w y : Fin 3 → R) :
    ψ (trip u w y) = trip (fun i => ψ (u i)) (fun i => ψ (w i)) (fun i => ψ (y i)) := by
  simp only [trip, map_add, map_sub, map_mul]

theorem trip_single (u w : Fin 3 → R) (i : Fin 3) (c : R) :
    trip u w (Pi.single i c) = c * trip u w (Pi.single i 1) := by
  fin_cases i <;> simp [trip] <;> ring

theorem tauG_add3 (tz : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (a b c c' : Idx m₁ m₂ m₃ → R) :
    tauG tz a b (c + c') = tauG tz a b c + tauG tz a b c' := by
  simp only [tauG, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem tauG_smul3 (tz : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (a b c : Idx m₁ m₂ m₃ → R) (r : R) :
    tauG tz a b (r • c) = r * tauG tz a b c := by
  simp only [tauG, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem tauG_add1 (tz : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (a a' b c : Idx m₁ m₂ m₃ → R) :
    tauG tz (a + a') b c = tauG tz a b c + tauG tz a' b c := by
  simp only [tauG, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem tauG_smul1 (tz : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (a b c : Idx m₁ m₂ m₃ → R) (r : R) :
    tauG tz (r • a) b c = r * tauG tz a b c := by
  simp only [tauG, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem tauG_add2 (tz : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (a b b' c : Idx m₁ m₂ m₃ → R) :
    tauG tz a (b + b') c = tauG tz a b c + tauG tz a b' c := by
  simp only [tauG, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem tauG_smul2 (tz : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (a b c : Idx m₁ m₂ m₃ → R) (r : R) :
    tauG tz a (r • b) c = r * tauG tz a b c := by
  simp only [tauG, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem nvecG_add (ν : Fin 3 → Idx m₁ m₂ m₃ → R) (h h' : Idx m₁ m₂ m₃ → R) :
    nvecG ν (h + h') = nvecG ν h + nvecG ν h' := by
  funext i; simp only [nvecG, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem nvecG_smul (ν : Fin 3 → Idx m₁ m₂ m₃ → R) (r : R) (h : Idx m₁ m₂ m₃ → R) :
    nvecG ν (r • h) = r • nvecG ν h := by
  funext i; simp only [nvecG, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem trip_add1 (u u' w y : Fin 3 → R) : trip (u + u') w y = trip u w y + trip u' w y := by
  simp only [trip, Pi.add_apply]; ring
theorem trip_smul1 (u w y : Fin 3 → R) (r : R) : trip (r • u) w y = r * trip u w y := by
  simp only [trip, Pi.smul_apply, smul_eq_mul]; ring
theorem trip_add2 (u w w' y : Fin 3 → R) : trip u (w + w') y = trip u w y + trip u w' y := by
  simp only [trip, Pi.add_apply]; ring
theorem trip_smul2 (u w y : Fin 3 → R) (r : R) : trip u (r • w) y = r * trip u w y := by
  simp only [trip, Pi.smul_apply, smul_eq_mul]; ring
theorem trip_add3 (u w y y' : Fin 3 → R) : trip u w (y + y') = trip u w y + trip u w y' := by
  simp only [trip, Pi.add_apply]; ring
theorem trip_smul3 (u w y : Fin 3 → R) (r : R) : trip u w (r • y) = r * trip u w y := by
  simp only [trip, Pi.smul_apply, smul_eq_mul]; ring

end Gen

/-- a bilinear map vanishing on pairs of generators vanishes on the span -/
theorem bilin_zero_of_gen {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {r : ℕ} (w : Fin r → V)
    (B : V →ₗ[F] V →ₗ[F] F) (hcon : ∀ k k', B (w k) (w k') = 0) {h l : V}
    (hh : h ∈ Submodule.span F (Set.range w)) (hl : l ∈ Submodule.span F (Set.range w)) : B h l = 0 := by
  have h1 : ∀ k', ∀ u ∈ Submodule.span F (Set.range w), B u (w k') = 0 := fun k' u hu => by
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hcon k k'
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  induction hl using Submodule.span_induction with
  | mem x hx => obtain ⟨k', rfl⟩ := hx; exact h1 k' h hh
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-- a bilinear function nonzero on a span is nonzero on a pair of spanning vectors -/
theorem exists_pair_ne {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ} (w : Fin r → V)
    (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) {h l : V} (hh : h ∈ Submodule.span ℂ (Set.range w))
    (hl : l ∈ Submodule.span ℂ (Set.range w)) (hne : B h l ≠ 0) : ∃ k k', B (w k) (w k') ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have h1 : ∀ k', ∀ u ∈ Submodule.span ℂ (Set.range w), B u (w k') = 0 := fun k' u hu => by
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hcon k k'
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  have h2 : ∀ v ∈ Submodule.span ℂ (Set.range w), B h v = 0 := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨k', rfl⟩ := hx; exact h1 k' h hh
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  exact hne (h2 l hl)

/-! ### Pointwise consequences of `PtNormal` -/

section Pt

variable {e : Fin 3 → Idx m₁ m₂ m₃} (he : ∀ i, listOf (e i) = i) {z : ℂ} {x : Idx m₁ m₂ m₃ → ℂ}
  {Kp : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)} {ρ : ℂ} {ν : Fin 3 → Idx m₁ m₂ m₃ → ℂ}
  (hN : PtNormal T e z x Kp ρ ν)
include hN

theorem PtNormal.nvec_onList {i : Fin 3} {d : Idx m₁ m₂ m₃ → ℂ} (hd : ∀ a, listOf a ≠ i → d a = 0) :
    nvecC ν d = Pi.single i (nvecC ν d i) := by
  funext c
  by_cases hc : c = i
  · subst hc; simp
  · rw [Pi.single_eq_of_ne hc]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : listOf a = i
    · rw [hN.2.1 c a (by rw [ha]; exact Ne.symm hc), zero_mul]
    · rw [hd a ha, mul_zero]

include he in
theorem PtNormal.nvec_e (i : Fin 3) : nvecC ν (Pi.single (e i) 1) = Pi.single i 1 := by
  rw [hN.nvec_onList (i := i) (fun a ha => by
    rw [Pi.single_apply, if_neg]; rintro rfl; exact ha (he i))]
  congr 1
  simp only [nvecC, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  exact hN.2.2.1 i

include he in
theorem PtNormal.tau_onList {h l : Idx m₁ m₂ m₃ → ℂ} (hh : h ∈ Kp) (hl : l ∈ Kp) {i : Fin 3}
    {d : Idx m₁ m₂ m₃ → ℂ} (hd : ∀ a, listOf a ≠ i → d a = 0) :
    tauPt T z h l d = nvecC ν d i * tauPt T z h l (Pi.single (e i) 1) := by
  rw [hN.2.2.2.1 h hh l hl, hN.2.2.2.1 h hh l hl, hN.nvec_onList hd, hN.nvec_e he, trip_eq, trip_eq,
    trip_single _ _ i (nvecC ν d i), Pi.single_eq_same]
  ring

include he in
theorem PtNormal.exists_tau_ne (i : Fin 3) :
    ∃ h ∈ Kp, ∃ l ∈ Kp, tauPt T z h l (Pi.single (e i) 1) ≠ 0 := by
  obtain ⟨h, hh, hνh⟩ := hN.2.2.2.2.1 (i + 1)
  obtain ⟨l, hl, hνl⟩ := hN.2.2.2.2.1 (i + 2)
  refine ⟨h, hh, l, hl, ?_⟩
  rw [hN.2.2.2.1 h hh l hl, hN.nvec_e he, hνh, hνl, trip_eq]
  have : trip (Pi.single (i + 1) (1 : ℂ)) (Pi.single (i + 2) 1) (Pi.single i 1) = 1 := by
    fin_cases i <;> simp [trip]
  rw [this, mul_one]
  exact hN.1

include he in
theorem PtNormal.exists_trip_ne :
    ∃ h ∈ Kp, ∃ l ∈ Kp, trip (nvecC ν h) (nvecC ν l) (Pi.single 2 1) ≠ 0 := by
  obtain ⟨h, hh, hνh⟩ := hN.2.2.2.2.1 0
  obtain ⟨l, hl, hνl⟩ := hN.2.2.2.2.1 1
  exact ⟨h, hh, l, hl, by rw [hνh, hνl]; simp [trip]⟩

end Pt

/-! ### Values of `z`, `τ_z` -/

theorem genPt_ne_zero (o : ZX m₁ m₂ m₃) : (genPt o : Kzx m₁ m₂ m₃) ≠ 0 := by
  rw [genPt, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact MvPolynomial.X_ne_zero o

theorem gco_ne_zero (o : ZX m₁ m₂ m₃) : gco o ≠ 0 := by
  rw [gco, ne_eq, map_eq_zero_iff _ (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).injective]
  exact genPt_ne_zero o

section Mem

variable {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃}

theorem zpow_mem (o : ZX m₁ m₂ m₃) (hi : (gco o)⁻¹ ∈ specAlg f) (n : ℤ) : gco o ^ n ∈ specAlg f := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact pow_mem (gco_mem f o) m
  · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem hi m

theorem altExtend_mem {g : Fin m₁ → Fin m₂ → Fin m₃ → Kbar m₁ m₂ m₃} (hg : ∀ i j l, g i j l ∈ specAlg f)
    (a b c : Idx m₁ m₂ m₃) : altExtend g a b c ∈ specAlg f := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c
  all_goals first | exact zero_mem _ | exact hg _ _ _ | exact neg_mem (hg _ _ _)

theorem tauZ_mem (hi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) (a b c : Idx m₁ m₂ m₃) :
    T.tauZ (zF (Kbar m₁ m₂ m₃) T) a b c ∈ specAlg f :=
  altExtend_mem (fun i j l => zpow_mem none hi _) a b c

theorem tauF_mem (hi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) {a b c : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃}
    (ha : ∀ i, a i ∈ specAlg f) (hb : ∀ i, b i ∈ specAlg f) (hc : ∀ i, c i ∈ specAlg f) :
    tauF (Kbar m₁ m₂ m₃) T a b c ∈ specAlg f :=
  Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ => Subalgebra.sum_mem _ fun k _ =>
    mul_mem (mul_mem (mul_mem (ha i) (hb j)) (hc k)) (tauZ_mem hi i j k)

end Mem

namespace Spec

variable {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ Sp.V)

theorem val_zpow (o : ZX m₁ m₂ m₃) (hi : (gco o)⁻¹ ∈ specAlg f) (n : ℤ) :
    Sp.val hp (gco o ^ n) (zpow_mem o hi n) = p o ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simp only [zpow_natCast]
    rw [Sp.val_congr hp rfl _ (pow_mem (gco_mem f o) m), Sp.val_pow hp _ (gco_mem f o), Sp.val_gco]
  · have e : gco o ^ (-(m : ℤ)) = (gco o)⁻¹ ^ m := by rw [_root_.zpow_neg, zpow_natCast, inv_pow]
    rw [Sp.val_congr hp e _ (pow_mem hi m), Sp.val_pow hp _ hi,
      Sp.val_inv hp _ (gco_mem f o) (gco_ne_zero o) hi, Sp.val_gco, _root_.zpow_neg, zpow_natCast, inv_pow]

theorem val_altExtend {g : Fin m₁ → Fin m₂ → Fin m₃ → Kbar m₁ m₂ m₃} (hg : ∀ i j l, g i j l ∈ specAlg f)
    (a b c : Idx m₁ m₂ m₃) : Sp.val hp (altExtend g a b c) (altExtend_mem hg a b c) =
      altExtend (fun i j l => Sp.val hp (g i j l) (hg i j l)) a b c := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c
  all_goals first | exact Sp.val_zero hp | rfl | exact Sp.val_neg hp _ (hg _ _ _)

theorem val_tauZ (hi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) (a b c : Idx m₁ m₂ m₃) :
    Sp.val hp (T.tauZ (zF (Kbar m₁ m₂ m₃) T) a b c) (tauZ_mem hi a b c) = T.tauZ (p none) a b c := by
  have := Sp.val_altExtend hp (fun i j l => zpow_mem none hi (-(T.K i j l))) a b c
  refine this.trans ?_
  unfold Trio.tauZ
  congr 1
  funext i j l
  exact Sp.val_zpow hp none hi _

/-- vectors with entries in `R` and their values -/
def valV (v : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hv : ∀ a, v a ∈ specAlg f) : Idx m₁ m₂ m₃ → ℂ :=
  fun a => Sp.val hp (v a) (hv a)

theorem val_tauF (hi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) {a b c : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃}
    (ha : ∀ i, a i ∈ specAlg f) (hb : ∀ i, b i ∈ specAlg f) (hc : ∀ i, c i ∈ specAlg f) :
    Sp.val hp (tauF (Kbar m₁ m₂ m₃) T a b c) (tauF_mem hi ha hb hc) =
      tauPt T (p none) (Sp.valV hp a ha) (Sp.valV hp b hb) (Sp.valV hp c hc) := by
  unfold tauF tauPt
  rw [Sp.val_sum hp]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Sp.val_sum hp]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Sp.val_sum hp]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [Sp.val_mul hp _ _ (mul_mem (mul_mem (ha i) (hb j)) (hc l)) (tauZ_mem hi i j l),
          Sp.val_mul hp _ _ (mul_mem (ha i) (hb j)) (hc l), Sp.val_mul hp _ _ (ha i) (hb j), Sp.val_tauZ hp hi]
        rfl
      · exact fun l => mul_mem (mul_mem (mul_mem (ha i) (hb j)) (hc l)) (tauZ_mem hi i j l)
    · exact fun j => Subalgebra.sum_mem _ fun l _ =>
        mul_mem (mul_mem (mul_mem (ha i) (hb j)) (hc l)) (tauZ_mem hi i j l)
  · exact fun i => Subalgebra.sum_mem _ fun j _ => Subalgebra.sum_mem _ fun l _ =>
      mul_mem (mul_mem (mul_mem (ha i) (hb j)) (hc l)) (tauZ_mem hi i j l)

end Spec

end S45

end Circle
