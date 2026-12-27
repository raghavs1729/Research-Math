import P.S45.FocalLie
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# S45/FocalAbstract — B4.1 (1), (3) for a skew form with self-adjoint operators

The linear algebra of focaltriangular.md l.31–92, for a skew bilinear form `ω` on `D` with radical `R`,
a subspace `Tt` with `Tt + R = D` which is the sum of its list parts `L i`, self-adjoint operators `A i`,
and `B i = [A (i+1), A (i+2)]` commuting with `A (i+1)`, `A (i+2)` and killing `L (i+1)`, `L (i+2)`
(all modulo `R`). The identities (3) are proved on `V = D/R` from `serre_b` and `words_zero`.
-/

namespace Circle.S45

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K] {D : Type*} [AddCommGroup D] [Module K D]

/-- `B i = [A (i+1), A (i+2)]` -/
def brk (A : Fin 3 → End K D) (i : Fin 3) : End K D :=
  A (i + 1) * A (i + 2) - A (i + 2) * A (i + 1)

/-- the Serre relations of the brackets -/
theorem brk_serre (A : Fin 3 → End K D) (ha : ∀ i, A (i + 1) * brk A i = brk A i * A (i + 1))
    (hb : ∀ i, A (i + 2) * brk A i = brk A i * A (i + 2)) (i j : Fin 3) (hij : i ≠ j) :
    ⁅brk A i, ⁅brk A i, brk A j⁆⁆ = 0 := by
  have hB : ∀ i, brk A i = ⁅A (i + 1), A (i + 2)⁆ := fun i => rfl
  have ha' : ∀ i, ⁅A (i + 1), ⁅A (i + 1), A (i + 2)⁆⁆ = 0 := fun i => by
    rw [← hB, Ring.lie_def, ha, sub_self]
  have hb' : ∀ i, ⁅A (i + 2), ⁅A (i + 1), A (i + 2)⁆⁆ = 0 := fun i => by
    rw [← hB, Ring.lie_def, hb, sub_self]
  have hb'' : ∀ i, ⁅A (i + 2), ⁅A (i + 2), A (i + 1)⁆⁆ = 0 := fun i => by
    rw [← lie_skew (A (i + 2)) (A (i + 1)), lie_neg, hb', neg_zero]
  have a0 := ha' 0; have a1 := ha' 1; have a2 := ha' 2
  have b0 := hb'' 0; have b1 := hb'' 1; have b2 := hb'' 2
  have B0 := hB 0; have B1 := hB 1; have B2 := hB 2
  simp only [Fin.isValue, Fin.reduceAdd] at a0 a1 a2 b0 b1 b2 B0 B1 B2
  have neg3 : ∀ x y : End K D, ⁅-x, ⁅-x, -y⁆⁆ = 0 → ⁅x, ⁅x, y⁆⁆ = 0 := fun x y h => by
    simpa only [lie_neg, neg_lie, neg_neg, neg_eq_zero] using h
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, B0, B1, B2]
  · exact serre_b K (A 0) (A 1) (A 2) b2 a0 a1 b0
  · apply neg3; rw [lie_skew, lie_skew]; exact serre_b K (A 0) (A 2) (A 1) a1 b0 b2 a0
  · apply neg3; rw [lie_skew, lie_skew]; exact serre_b K (A 1) (A 0) (A 2) a2 b1 b0 a1
  · exact serre_b K (A 1) (A 2) (A 0) b0 a1 a2 b1
  · exact serre_b K (A 2) (A 0) (A 1) b1 a2 a0 b2
  · apply neg3; rw [lie_skew, lie_skew]; exact serre_b K (A 2) (A 1) (A 0) a0 b2 b1 a2

variable (ω : D →ₗ[K] D →ₗ[K] K) (hsk : ∀ u v, ω u v = -ω v u) (A : Fin 3 → End K D)
  (hsa : ∀ i z p, ω (A i z) p = ω z (A i p))

include hsa in
omit [CharZero K] in
theorem brk_adj (i : Fin 3) (z p : D) : ω (brk A i z) p = -ω z (brk A i p) := by
  simp only [brk, LinearMap.sub_apply, mul_apply_eq_comp, map_sub, hsa]; ring

variable (Tt : Submodule K D) (L : Fin 3 → Submodule K D) (hL : ∀ i, L i ≤ Tt)
  (hLs : ∀ z ∈ Tt, ∃ p : Fin 3 → D, (∀ i, p i ∈ L i) ∧ z = ∑ i, p i)
  (hBL : ∀ i, ∀ z ∈ L i, ∀ p ∈ Tt, ω (brk A (i + 1) z) p = 0 ∧ ω (brk A (i + 2) z) p = 0)

include hBL in
omit [CharZero K] in
theorem brk_kill {i j : Fin 3} (hij : j ≠ i) {z p : D} (hz : z ∈ L i) (hp : p ∈ Tt) :
    ω (brk A j z) p = 0 := by
  have h : j = i + 1 ∨ j = i + 2 := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp
  rcases h with rfl | rfl
  exacts [(hBL i z hz p hp).1, (hBL i z hz p hp).2]

include hsk hsa hL hLs hBL in
omit [CharZero K] in
/-- directness of the images -/
theorem brk_indep (z : Fin 3 → D) (hz : ∀ i, z i ∈ Tt)
    (h : ∀ p ∈ Tt, ω (∑ i, brk A i (z i)) p = 0) (i : Fin 3) (p : D) (hp : p ∈ Tt) :
    ω (brk A i (z i)) p = 0 := by
  have h0 : ∀ m l : Fin 3, m ≠ l → ∀ q ∈ L l, ω (brk A m (z m)) q = 0 := fun m l hml q hq => by
    rw [brk_adj ω A hsa, hsk, brk_kill ω A Tt L hBL hml hq (hz m), neg_zero, neg_zero]
  obtain ⟨q, hq, rfl⟩ := hLs p hp
  rw [map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hil : i = l
  · subst hil
    have h1 := h (q i) (hL i (hq i))
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i
      (fun m _ hm => h0 m i hm _ (hq i)) (by simp)] at h1
    exact h1
  · exact h0 i l hil _ (hq l)

variable (hTK : ∀ z, ∃ z' ∈ Tt, ∀ p, ω (z - z') p = 0)
  (ha : ∀ i z p, ω ((A (i + 1) * brk A i - brk A i * A (i + 1)) z) p = 0)
  (hb : ∀ i z p, ω ((A (i + 2) * brk A i - brk A i * A (i + 2)) z) p = 0)

include hsk hsa hL hLs hBL hTK ha hb in
/-- (3): `B_j B_i² = B_i² B_j = B_i B_j B_i = 0` modulo the radical -/
theorem brk_words (i j : Fin 3) (hij : i ≠ j) (z p : D) :
    ω (brk A j (brk A i (brk A i z))) p = 0 ∧ ω (brk A i (brk A i (brk A j z))) p = 0 ∧
      ω (brk A i (brk A j (brk A i z))) p = 0 := by
  let R := LinearMap.ker ω
  have hR : ∀ u, u ∈ R ↔ ∀ p, ω u p = 0 := fun u => by
    rw [LinearMap.mem_ker]; exact ⟨fun h p => by rw [h]; rfl, fun h => LinearMap.ext h⟩
  have hAR : ∀ i, R ≤ R.comap (A i) := fun i u hu => (hR _).2 fun p => by
    rw [hsa]; exact (hR u).1 hu _
  let Ab : Fin 3 → End K (D ⧸ R) := fun i => R.mapQ R (A i) (hAR i)
  have hAb : ∀ i u, Ab i (R.mkQ u) = R.mkQ (A i u) := fun i u => rfl
  have hBb : ∀ i u, brk Ab i (R.mkQ u) = R.mkQ (brk A i u) := fun i u => by
    simp only [brk, LinearMap.sub_apply, mul_apply_eq_comp, hAb, map_sub]
  have hq : ∀ u, R.mkQ u = 0 ↔ ∀ p, ω u p = 0 := fun u => by
    rw [← hR, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hR' : ∀ u, R ≤ LinearMap.ker (ω u) := fun u w hw => by
    rw [LinearMap.mem_ker, hsk, (hR w).1 hw, neg_zero]
  let ωb : LinearMap.BilinForm K (D ⧸ R) :=
    R.liftQ (LinearMap.mk₂ K (fun u (w : D ⧸ R) => R.liftQ (ω u) (hR' u) w)
      (fun u u' w => by
        obtain ⟨w, rfl⟩ := R.mkQ_surjective w; simp)
      (fun c u w => by obtain ⟨w, rfl⟩ := R.mkQ_surjective w; simp)
      (fun u w w' => map_add _ _ _) (fun c u w => map_smul _ _ _)) (fun u hu => by
        rw [LinearMap.mem_ker]
        refine LinearMap.ext fun w => ?_
        obtain ⟨w, rfl⟩ := R.mkQ_surjective w
        simpa using (hR u).1 hu w)
  have hωb : ∀ u w, ωb (R.mkQ u) (R.mkQ w) = ω u w := fun u w => by simp [ωb]
  have hnd : ∀ u, (∀ w, ωb u w = 0) → u = 0 := by
    intro u h
    obtain ⟨u, rfl⟩ := R.mkQ_surjective u
    exact (hq u).2 fun p => by rw [← hωb]; exact h _
  have hadj : ∀ i u w, ωb (brk Ab i u) w = -ωb u (brk Ab i w) := by
    intro i u w
    obtain ⟨u, rfl⟩ := R.mkQ_surjective u
    obtain ⟨w, rfl⟩ := R.mkQ_surjective w
    rw [hBb, hBb, hωb, hωb]; exact brk_adj ω A hsa i u w
  have hca : ∀ i, Ab (i + 1) * brk Ab i = brk Ab i * Ab (i + 1) := fun i => by
    refine LinearMap.ext fun u => ?_
    obtain ⟨u, rfl⟩ := R.mkQ_surjective u
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hBb, hAb, hAb, hBb, ← sub_eq_zero, ← map_sub, hq]
    exact ha i u
  have hcb : ∀ i, Ab (i + 2) * brk Ab i = brk Ab i * Ab (i + 2) := fun i => by
    refine LinearMap.ext fun u => ?_
    obtain ⟨u, rfl⟩ := R.mkQ_surjective u
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hBb, hAb, hAb, hBb, ← sub_eq_zero, ← map_sub, hq]
    exact hb i u
  -- every class has a representative in `Tt`
  have hrep : ∀ u : D ⧸ R, ∃ z ∈ Tt, R.mkQ z = u := by
    intro u
    obtain ⟨u, rfl⟩ := R.mkQ_surjective u
    obtain ⟨z, hz, h⟩ := hTK u
    refine ⟨z, hz, ?_⟩
    rw [eq_comm, ← sub_eq_zero, ← map_sub, hq]; exact h
  have hind : iSupIndep fun i => LinearMap.range (brk Ab i) := by
    classical
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro S v hv hsum m hm
    have hvm : ∀ m, ∃ z ∈ Tt, R.mkQ (brk A m z) = if m ∈ S then v m else 0 := by
      intro m
      by_cases hm : m ∈ S
      · obtain ⟨w, hw⟩ := hv m hm
        obtain ⟨z, hz, rfl⟩ := hrep w
        exact ⟨z, hz, by rw [← hBb, hw, ite_eq_left hm]⟩
      · exact ⟨0, Tt.zero_mem, by rw [ite_eq_right hm, map_zero, map_zero]⟩
    choose z hz hzv using hvm
    have h0 : ∑ m, R.mkQ (brk A m (z m)) = 0 := by
      rw [Finset.sum_congr rfl fun m _ => hzv m, Finset.sum_ite_mem, Finset.univ_inter, hsum]
    rw [← map_sum, hq] at h0
    have h1 := brk_indep ω hsk A hsa Tt L hL hLs hBL z hz (fun p _ => h0 p) m
    have h2 := hzv m
    rw [ite_eq_left hm] at h2
    rw [← h2, hq]
    intro p
    obtain ⟨p', hp', h3⟩ := hTK p
    have h4 : ω (brk A m (z m)) (p - p') = 0 := by rw [hsk, h3, neg_zero]
    rw [map_sub, h1 p' hp', sub_zero] at h4
    exact h4
  have key := words_zero (brk Ab) ωb hnd hadj hind (brk_serre Ab hca hcb) i j hij
  have fin : ∀ a b c : Fin 3, brk Ab a * brk Ab b * brk Ab c = 0 →
      ω (brk A a (brk A b (brk A c z))) p = 0 := by
    intro a b c h
    have h1 := LinearMap.congr_fun h (R.mkQ z)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hBb, hBb, hBb, LinearMap.zero_apply, hq] at h1
    exact h1 p
  exact ⟨fin _ _ _ key.1, fin _ _ _ key.2.1, fin _ _ _ key.2.2⟩

end Circle.S45
