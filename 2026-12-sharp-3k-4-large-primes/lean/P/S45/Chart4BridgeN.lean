import P.S45.Chart4Bridge

/-!
# S45/Chart4BridgeN — (N) over `K̄` from `PtNormal` at the points of a specialization

Construction: for each list `i`, a pair of spanning vectors `b_j, b_j'` of `K_{s₀}` with
`c_i = τ(b_j, b_j', e_i) ≠ 0`; `ν_i(d) = τ(b_j, b_j', π_i d) / c_i` (`prop:w2-planes` (a): the projection of `D_i` to
the plane is a line, detected by `τ(K, K, ·)`); `ρ = τ(b_k, b_k', e_3) / (νb_k × νb_k')·ε₃`. Their values at every
point of `V` are the `ν_p` (and `ρ_p`) of `PtNormal`, and the identities of `DistNormal` hold in `K̄` because they
hold at every point (`Spec.eq_of_val`), and the rank statement `ν(K_{s₀}) = K̄³` because the specializations do not
increase the rank (`Spec.rank_val_le`).
-/

open Matrix MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

section Main

variable {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)
  (hb : ∀ j a, b j a ∈ specAlg f)

/-- the values of `b` at `p` span `Kp` -/
def Spec.Kpt {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ Sp.V) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) :=
  Submodule.span ℂ (Set.range fun j => Sp.valV hp (b j) (hb j))

theorem single_mem (c : Idx m₁ m₂ m₃) (a : Idx m₁ m₂ m₃) :
    (Pi.single c (1 : Kbar m₁ m₂ m₃) : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) a ∈ specAlg f := by
  rw [Pi.single_apply]; split_ifs
  exacts [one_mem _, zero_mem _]

theorem Spec.valV_single {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ Sp.V) (c : Idx m₁ m₂ m₃) :
    Sp.valV hp (Pi.single c 1) (single_mem c) = Pi.single c 1 := by
  funext a
  simp only [Spec.valV]
  by_cases h : a = c
  · subst h; simp only [Pi.single_eq_same]; exact Sp.val_one hp
  · rw [Sp.val_congr hp (Pi.single_eq_of_ne h 1) _ (zero_mem _), Sp.val_zero, Pi.single_eq_of_ne h]

theorem xF_mem (a : Idx m₁ m₂ m₃) : xF (Kbar m₁ m₂ m₃) T a ∈ specAlg f := gco_mem f (some a)

theorem Spec.valV_xF {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ Sp.V) :
    Sp.valV hp (xF (Kbar m₁ m₂ m₃) T) xF_mem = fun a => p (some a) := by
  funext a; exact Sp.val_gco hp (some a) _

theorem nvec_mem {ν : Fin 3 → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃} (hν : ∀ i a, ν i a ∈ specAlg f)
    {v : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃} (hv : ∀ a, v a ∈ specAlg f) (i : Fin 3) : nvec ν v i ∈ specAlg f :=
  Subalgebra.sum_mem _ fun a _ => mul_mem (hν i a) (hv a)

theorem Spec.val_nvec {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ Sp.V) {ν : Fin 3 → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃}
    (hν : ∀ i a, ν i a ∈ specAlg f) {v : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃} (hv : ∀ a, v a ∈ specAlg f) (i : Fin 3) :
    Sp.val hp (nvec ν v i) (nvec_mem hν hv i) =
      nvecC (fun i a => Sp.val hp (ν i a) (hν i a)) (Sp.valV hp v hv) i := by
  unfold nvec nvecC
  rw [Sp.val_sum hp _ _ (fun a => mul_mem (hν i a) (hv a))]
  exact Finset.sum_congr rfl fun a _ => Sp.val_mul hp _ _ (hν i a) (hv a)

theorem trip_mem {u w y : Fin 3 → Kbar m₁ m₂ m₃} (hu : ∀ i, u i ∈ specAlg f) (hw : ∀ i, w i ∈ specAlg f)
    (hy : ∀ i, y i ∈ specAlg f) : trip u w y ∈ specAlg f := by
  unfold trip
  exact add_mem (add_mem (mul_mem (sub_mem (mul_mem (hu 1) (hw 2)) (mul_mem (hu 2) (hw 1))) (hy 0))
    (mul_mem (sub_mem (mul_mem (hu 2) (hw 0)) (mul_mem (hu 0) (hw 2))) (hy 1)))
    (mul_mem (sub_mem (mul_mem (hu 0) (hw 1)) (mul_mem (hu 1) (hw 0))) (hy 2))

theorem Spec.val_trip {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ Sp.V) {u w y : Fin 3 → Kbar m₁ m₂ m₃}
    (hu : ∀ i, u i ∈ specAlg f) (hw : ∀ i, w i ∈ specAlg f) (hy : ∀ i, y i ∈ specAlg f) :
    Sp.val hp (trip u w y) (trip_mem hu hw hy) =
      trip (fun i => Sp.val hp (u i) (hu i)) (fun i => Sp.val hp (w i) (hw i)) (fun i => Sp.val hp (y i) (hy i)) := by
  have := map_trip (Sp.hom hp).toRingHom (fun i => (⟨u i, hu i⟩ : specAlg f)) (fun i => ⟨w i, hw i⟩)
    (fun i => ⟨y i, hy i⟩)
  have e : (⟨trip u w y, trip_mem hu hw hy⟩ : specAlg f) =
      trip (fun i => (⟨u i, hu i⟩ : specAlg f)) (fun i => ⟨w i, hw i⟩) (fun i => ⟨y i, hy i⟩) := by
    apply Subtype.ext; simp [trip]
  rw [Spec.val, e]
  exact this

end Main

section Construct

variable {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)
  (hb : ∀ j a, b j a ∈ specAlg f)

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- `τ_z(a, b, ·)` as a bilinear map in `(a, b)` at a point -/
def tauPtL (T : Trio m₁ m₂ m₃) (z : ℂ) (q : Idx m₁ m₂ m₃ → ℂ) :
    (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun a b => tauPt T z a b q) (fun a a' b => tauG_add1 _ a a' b q)
    (fun c a b => tauG_smul1 _ a b q c) (fun a b b' => tauG_add2 _ a b b' q) (fun c a b => tauG_smul2 _ a b q c)

/-- `(ν a × ν b)·y` as a bilinear map at a point -/
def tripL (ν : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (y : Fin 3 → ℂ) :
    (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun a b => trip (nvecC ν a) (nvecC ν b) y)
    (fun a a' b => by rw [show nvecC ν (a + a') = nvecC ν a + nvecC ν a' from nvecG_add ν a a', trip_add1])
    (fun c a b => by rw [show nvecC ν (c • a) = c • nvecC ν a from nvecG_smul ν c a, trip_smul1, smul_eq_mul])
    (fun a b b' => by rw [show nvecC ν (b + b') = nvecC ν b + nvecC ν b' from nvecG_add ν b b', trip_add2])
    (fun c a b => by rw [show nvecC ν (c • b) = c • nvecC ν b from nvecG_smul ν c b, trip_smul2, smul_eq_mul])

set_option maxHeartbeats 1000000 in
/-- **(N) over `K̄` from `PtNormal` at every point of a specialization** -/
theorem distNormal_of_spec (ED : EigenData T) (s₀ : Fin ED.n) (e : Fin 3 → Idx m₁ m₂ m₃)
    (he : ∀ i, listOf (e i) = i) (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) (hbK : ∀ j, b j ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s₀))
    (hbsp : jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s₀) ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range b))
    (hci : ∀ i j j', (tauF (Kbar m₁ m₂ m₃) T (b j) (b j') (Pi.single (e i) 1))⁻¹ ∈ specAlg f)
    (H : ∀ p (hp : p ∈ Sp.V), ∃ ρ ν, PtNormal T e (p none) (fun a => p (some a)) (Sp.Kpt b hb hp) ρ ν) :
    ∃ N : DistNormal ED s₀, N.e = e ∧ ∃ hν : ∀ i a, N.ν i a ∈ specAlg f,
      ∀ p (hp : p ∈ Sp.V) ρp νp, PtNormal T e (p none) (fun a => p (some a)) (Sp.Kpt b hb hp) ρp νp →
        ∀ i a, Sp.val hp (N.ν i a) (hν i a) = νp i a := by
  classical
  -- notation for the values
  have hbe : ∀ (c : Idx m₁ m₂ m₃) a, (Pi.single c (1 : 𝕂) : Idx m₁ m₂ m₃ → 𝕂) a ∈ specAlg f :=
    fun c a => single_mem c a
  have hτ : ∀ j j' (v : Idx m₁ m₂ m₃ → 𝕂) (hv : ∀ a, v a ∈ specAlg f),
      tauF 𝕂 T (b j) (b j') v ∈ specAlg f := fun j j' v hv => tauF_mem hzi (hb j) (hb j') hv
  have vτ : ∀ p (hp : p ∈ Sp.V) j j' (v : Idx m₁ m₂ m₃ → 𝕂) (hv : ∀ a, v a ∈ specAlg f),
      Sp.val hp (tauF 𝕂 T (b j) (b j') v) (hτ j j' v hv) =
        tauPt T (p none) (Sp.valV hp (b j) (hb j)) (Sp.valV hp (b j') (hb j')) (Sp.valV hp v hv) :=
    fun p hp j j' v hv => Sp.val_tauF hp hzi (hb j) (hb j') hv
  have hbKp : ∀ p (hp : p ∈ Sp.V) j, Sp.valV hp (b j) (hb j) ∈ Sp.Kpt b hb hp :=
    fun p hp j => Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨p₀, hp₀⟩ := Sp.nonempty
  obtain ⟨ρ₀, ν₀, hN₀⟩ := H p₀ hp₀
  -- step 1: the pairs
  have hpair : ∀ i, ∃ j j', Sp.val hp₀ (tauF 𝕂 T (b j) (b j') (Pi.single (e i) 1)) (hτ j j' _ (hbe _)) ≠ 0 := by
    intro i
    obtain ⟨h, hh, l, hl, hne⟩ := hN₀.exists_tau_ne he i
    obtain ⟨j, j', hjj⟩ := exists_pair_ne (fun j => Sp.valV hp₀ (b j) (hb j))
      (tauPtL T (p₀ none) (Pi.single (e i) 1)) hh hl hne
    refine ⟨j, j', ?_⟩
    rw [vτ p₀ hp₀ _ _ _ (hbe _), Sp.valV_single]
    exact hjj
  choose ji ji' hji using hpair
  set c : Fin 3 → 𝕂 := fun i => tauF 𝕂 T (b (ji i)) (b (ji' i)) (Pi.single (e i) 1)
  have hcm : ∀ i, c i ∈ specAlg f := fun i => hτ _ _ _ (hbe _)
  have hc0 : ∀ i, c i ≠ 0 := fun i => Sp.ne_zero_of_val hp₀ _ (hcm i) (hji i)
  set ν : Fin 3 → Idx m₁ m₂ m₃ → 𝕂 := fun i a =>
    if listOf a = i then tauF 𝕂 T (b (ji i)) (b (ji' i)) (Pi.single a 1) * (c i)⁻¹ else 0
  have hνm : ∀ i a, ν i a ∈ specAlg f := fun i a => by
    simp only [ν]; split_ifs
    · exact mul_mem (hτ _ _ _ (hbe _)) (hci _ _ _)
    · exact zero_mem _
  -- step 2: the values of `ν`
  have hνval : ∀ p (hp : p ∈ Sp.V) ρp νp, PtNormal T e (p none) (fun a => p (some a)) (Sp.Kpt b hb hp) ρp νp →
      ∀ i a, Sp.val hp (ν i a) (hνm i a) = νp i a := by
    intro p hp ρp νp hN i a
    by_cases ha : listOf a = i
    · have e1 : ν i a = tauF 𝕂 T (b (ji i)) (b (ji' i)) (Pi.single a 1) * (c i)⁻¹ := if_pos ha
      rw [Sp.val_congr hp e1 _ (mul_mem (hτ _ _ _ (hbe _)) (hci _ _ _)),
        Sp.val_mul hp _ _ (hτ _ _ _ (hbe _)) (hci _ _ _), Sp.val_inv hp _ (hcm i) (hc0 i) (hci _ _ _)]
      have hv0 : Sp.val hp (c i) (hcm i) ≠ 0 := Sp.val_ne_zero_of_inv hp _ (hcm i) (hc0 i) (hci _ _ _)
      have e2 := hN.tau_onList he (hbKp p hp (ji i)) (hbKp p hp (ji' i)) (i := i) (d := Pi.single a 1)
        (fun a' ha' => by rw [Pi.single_apply, if_neg]; rintro rfl; exact ha' ha)
      have e3 : Sp.val hp (c i) (hcm i) = tauPt T (p none) (Sp.valV hp (b (ji i)) (hb _))
          (Sp.valV hp (b (ji' i)) (hb _)) (Pi.single (e i) 1) := by
        rw [vτ p hp _ _ _ (hbe _), Sp.valV_single]
      rw [vτ p hp _ _ _ (hbe _), Sp.valV_single, e2, ← e3]
      have e4 : nvecC νp (Pi.single a 1) i = νp i a := by
        simp [nvecC, Pi.single_apply]
      rw [e4]; field_simp
    · have e1 : ν i a = 0 := if_neg ha
      rw [Sp.val_congr hp e1 _ (zero_mem _), Sp.val_zero, hN.2.1 i a ha]
  have hvalν : ∀ p (hp : p ∈ Sp.V) ρp νp,
      PtNormal T e (p none) (fun a => p (some a)) (Sp.Kpt b hb hp) ρp νp →
      (fun i a => Sp.val hp (ν i a) (hνm i a)) = νp := fun p hp ρp νp hN => by
    funext i a; exact hνval p hp ρp νp hN i a
  have hnm : ∀ (v : Idx m₁ m₂ m₃ → 𝕂) (hv : ∀ a, v a ∈ specAlg f) i, nvec ν v i ∈ specAlg f :=
    fun v hv i => nvec_mem hνm hv i
  have hvn : ∀ p (hp : p ∈ Sp.V) ρp νp, PtNormal T e (p none) (fun a => p (some a)) (Sp.Kpt b hb hp) ρp νp →
      ∀ (v : Idx m₁ m₂ m₃ → 𝕂) (hv : ∀ a, v a ∈ specAlg f),
        (fun i => Sp.val hp (nvec ν v i) (hnm v hv i)) = nvecC νp (Sp.valV hp v hv) := by
    intro p hp ρp νp hN v hv
    funext i
    rw [Sp.val_nvec hp hνm hv i, hvalν p hp ρp νp hN]
  have hs3 : ∀ (c : Fin 3) i, (Pi.single c (1 : 𝕂) : Fin 3 → 𝕂) i ∈ specAlg f := fun c i => by
    rw [Pi.single_apply]; split_ifs
    exacts [one_mem _, zero_mem _]
  have hv3 : ∀ p (hp : p ∈ Sp.V) (c : Fin 3),
      (fun i => Sp.val hp ((Pi.single c (1 : 𝕂) : Fin 3 → 𝕂) i) (hs3 c i)) = Pi.single c 1 := by
    intro p hp c; funext i
    by_cases h : i = c
    · subst h; simp only [Pi.single_eq_same]; exact Sp.val_one hp
    · rw [Sp.val_congr hp (Pi.single_eq_of_ne h 1) _ (zero_mem _), Sp.val_zero, Pi.single_eq_of_ne h]
  -- step 3: the pair for `ρ`
  have hpairD : ∃ j j', Sp.val hp₀ (trip (nvec ν (b j)) (nvec ν (b j')) (Pi.single 2 1))
      (trip_mem (hnm _ (hb j)) (hnm _ (hb j')) (hs3 2)) ≠ 0 := by
    obtain ⟨h, hh, l, hl, hne⟩ := hN₀.exists_trip_ne he
    obtain ⟨j, j', hjj⟩ := exists_pair_ne (fun j => Sp.valV hp₀ (b j) (hb j)) (tripL ν₀ (Pi.single 2 1)) hh hl hne
    refine ⟨j, j', ?_⟩
    rw [Sp.val_trip hp₀ (hnm _ (hb j)) (hnm _ (hb j')) (hs3 2), hvn p₀ hp₀ ρ₀ ν₀ hN₀, hvn p₀ hp₀ ρ₀ ν₀ hN₀,
      hv3 p₀ hp₀]
    exact hjj
  obtain ⟨jd, jd', hD⟩ := hpairD
  set D := trip (nvec ν (b jd)) (nvec ν (b jd')) (Pi.single 2 1)
  have hDm : D ∈ specAlg f := trip_mem (hnm _ (hb jd)) (hnm _ (hb jd')) (hs3 2)
  have hD0 : D ≠ 0 := Sp.ne_zero_of_val hp₀ _ hDm hD
  set cρ := tauF 𝕂 T (b jd) (b jd') (Pi.single (e 2) 1)
  have hcρm : cρ ∈ specAlg f := hτ _ _ _ (hbe _)
  -- the values of `D` and `cρ`
  have hvD : ∀ p (hp : p ∈ Sp.V) ρp νp, PtNormal T e (p none) (fun a => p (some a)) (Sp.Kpt b hb hp) ρp νp →
      Sp.val hp D hDm = trip (nvecC νp (Sp.valV hp (b jd) (hb jd))) (nvecC νp (Sp.valV hp (b jd') (hb jd')))
        (Pi.single 2 1) := by
    intro p hp ρp νp hN
    rw [Sp.val_trip hp (hnm _ (hb jd)) (hnm _ (hb jd')) (hs3 2), hvn p hp ρp νp hN, hvn p hp ρp νp hN, hv3 p hp]
  have hvcρ : ∀ p (hp : p ∈ Sp.V) ρp νp, PtNormal T e (p none) (fun a => p (some a)) (Sp.Kpt b hb hp) ρp νp →
      Sp.val hp cρ hcρm = ρp * Sp.val hp D hDm := by
    intro p hp ρp νp hN
    rw [vτ p hp _ _ _ (hbe _), Sp.valV_single, hN.2.2.2.1 _ (hbKp p hp jd) _ (hbKp p hp jd'), hN.nvec_e he,
      hvD p hp ρp νp hN, trip_eq]
  -- (★)
  have hstar : ∀ a a' (c' : Idx m₁ m₂ m₃), D * tauF 𝕂 T (b a) (b a') (Pi.single c' 1) =
      cρ * trip (nvec ν (b a)) (nvec ν (b a')) (nvec ν (Pi.single c' 1)) := by
    intro a a' c'
    refine Sp.eq_of_val _ _ (mul_mem hDm (hτ _ _ _ (hbe _)))
      (mul_mem hcρm (trip_mem (hnm _ (hb a)) (hnm _ (hb a')) (hnm _ (hbe c')))) fun p hp => ?_
    obtain ⟨ρp, νp, hN⟩ := H p hp
    rw [Sp.val_mul hp _ _ hDm (hτ _ _ _ (hbe _)), Sp.val_mul hp _ _ hcρm
      (trip_mem (hnm _ (hb a)) (hnm _ (hb a')) (hnm _ (hbe c'))), hvcρ p hp ρp νp hN,
      Sp.val_trip hp (hnm _ (hb a)) (hnm _ (hb a')) (hnm _ (hbe c')), hvn p hp ρp νp hN _ (hb a),
      hvn p hp ρp νp hN _ (hb a'), hvn p hp ρp νp hN _ (hbe c'), vτ p hp _ _ _ (hbe _), Sp.valV_single,
      hN.2.2.2.1 _ (hbKp p hp a) _ (hbKp p hp a'), trip_eq]
    ring
  -- step 4: `ρ` and the normal form
  set ρ := cρ / D
  have hρ0 : ρ ≠ 0 := by
    refine div_ne_zero (Sp.ne_zero_of_val hp₀ _ hcρm ?_) hD0
    rw [hvcρ p₀ hp₀ ρ₀ ν₀ hN₀]
    exact mul_ne_zero hN₀.1 hD
  have hbase : ∀ a a' (c' : Idx m₁ m₂ m₃), tauF 𝕂 T (b a) (b a') (Pi.single c' 1) =
      ρ * trip (nvec ν (b a)) (nvec ν (b a')) (nvec ν (Pi.single c' 1)) := by
    intro a a' c'
    have := hstar a a' c'
    rw [show ρ = cρ / D from rfl, div_mul_eq_mul_div, eq_div_iff hD0, mul_comm]
    exact this
  have hnq : ∀ (q : Idx m₁ m₂ m₃ → 𝕂), nvec ν q = ∑ c', q c' • nvec ν (Pi.single c' 1) := by
    intro q; funext i
    simp only [nvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun a _ => by ring
  have htripsum : ∀ (u w : Fin 3 → 𝕂) (q : Idx m₁ m₂ m₃ → 𝕂),
      trip u w (∑ c', q c' • nvec ν (Pi.single c' 1)) = ∑ c', q c' * trip u w (nvec ν (Pi.single c' 1)) := by
    intro u w q
    induction (Finset.univ : Finset (Idx m₁ m₂ m₃)) using Finset.induction_on with
    | empty => simp [trip]
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, trip_add3, trip_smul3, ih]
  have htausum : ∀ (h l q : Idx m₁ m₂ m₃ → 𝕂), tauF 𝕂 T h l q = ∑ c', q c' * tauF 𝕂 T h l (Pi.single c' 1) := by
    intro h l q
    rw [← T3_eq_tauF]
    conv_lhs => rw [show q = ∑ c', q c' • (Pi.single c' 1 : Idx m₁ m₂ m₃ → 𝕂) by
      funext a; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    exact Finset.sum_congr rfl fun c' _ => by rw [map_smul, smul_eq_mul, T3_eq_tauF]
  have hnormal : Normalized 𝕂 T ED.lam s₀ ρ ν := by
    intro h hh l hl q
    rw [simpleForm_eq, trip_eq]
    -- the bilinear map `(h, l) ↦ τ(h, l, q) − ρ (νh × νl)·νq`
    let Φ : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂 :=
      LinearMap.mk₂ 𝕂 (fun h l => tauF 𝕂 T h l q - ρ * trip (nvec ν h) (nvec ν l) (nvec ν q))
        (fun h h' l => by
          rw [← T3_eq_tauF, ← T3_eq_tauF, ← T3_eq_tauF, map_add, LinearMap.add_apply, LinearMap.add_apply,
            nvec_add, trip_add1]; ring)
        (fun c h l => by
          rw [← T3_eq_tauF, ← T3_eq_tauF, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
            nvec_smul, trip_smul1, smul_eq_mul]; ring)
        (fun h l l' => by
          rw [← T3_eq_tauF, ← T3_eq_tauF, ← T3_eq_tauF, map_add, LinearMap.add_apply, nvec_add, trip_add2]; ring)
        (fun c h l => by
          rw [← T3_eq_tauF, ← T3_eq_tauF, map_smul, LinearMap.smul_apply, smul_eq_mul, nvec_smul, trip_smul2,
            smul_eq_mul]; ring)
    have hΦ : ∀ a a', Φ (b a) (b a') = 0 := by
      intro a a'
      show tauF 𝕂 T (b a) (b a') q - ρ * trip (nvec ν (b a)) (nvec ν (b a')) (nvec ν q) = 0
      rw [htausum, hnq q, htripsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun c' _ => ?_
      rw [hbase]; ring
    have := bilin_zero_of_gen b Φ hΦ (hbsp hh) (hbsp hl)
    exact (sub_eq_zero.1 this).symm
  -- step 5: `ν` maps `K_{s₀}` onto `K̄³`
  set A : Matrix (Fin 3) (Fin r) 𝕂 := fun i j => nvec ν (b j) i
  have hAm : ∀ i j, A i j ∈ specAlg f := fun i j => hnm _ (hb j) i
  have hrk0 : (Sp.valM hp₀ A hAm).rank = 3 := by
    have hcol : ∀ i : Fin 3, ∃ α : Fin r → ℂ, (Sp.valM hp₀ A hAm) *ᵥ α = Pi.single i 1 := by
      intro i
      obtain ⟨h, hh, hνh⟩ := hN₀.2.2.2.2.1 i
      obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hh
      refine ⟨α, ?_⟩
      rw [← hνh, ← hα]
      funext i'
      have e1 : ∀ j, Sp.valM hp₀ A hAm i' j = nvecC ν₀ (Sp.valV hp₀ (b j) (hb j)) i' := fun j =>
        congrFun (hvn p₀ hp₀ ρ₀ ν₀ hN₀ (b j) (hb j)) i'
      simp only [mulVec, dotProduct, e1, nvecC, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      first
      | (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
      | exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    choose α hα using hcol
    have htop : LinearMap.range (Sp.valM hp₀ A hAm).mulVecLin = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine ⟨∑ i, y i • α i, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, hα]
      funext a; simp [Finset.sum_apply, Pi.single_apply]
    rw [← Matrix.finrank_range_mulVecLin, htop, finrank_top, Module.finrank_fin_fun]
  have hrkA : A.rank = 3 :=
    le_antisymm (by simpa using A.rank_le_card_height) ((le_of_eq hrk0.symm).trans (Sp.rank_val_le hp₀ A hAm))
  have hAtop : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin, hrkA, Module.finrank_fin_fun]
  have honto : ∀ j : Fin 3, ∃ h ∈ jointSpace 𝕂 T (ED.lam s₀), nvec ν h = Pi.single j 1 := by
    intro j
    obtain ⟨β, hβ⟩ : Pi.single j 1 ∈ LinearMap.range A.mulVecLin := hAtop ▸ Submodule.mem_top
    refine ⟨∑ a, β a • b a, Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hbK a), ?_⟩
    rw [← hβ, Matrix.mulVecLin_apply]
    funext i
    simp only [nvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
      mulVec, dotProduct, A]
    first
    | (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    | exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  -- step 6: `ν_i(x) ≠ 0`
  have hatx : ∀ i, nvec ν (xF 𝕂 T) i ≠ 0 := by
    intro i
    refine Sp.ne_zero_of_val hp₀ _ (hnm _ xF_mem i) ?_
    have := congrFun (hvn p₀ hp₀ ρ₀ ν₀ hN₀ (xF 𝕂 T) xF_mem) i
    rw [this, Sp.valV_xF]
    exact hN₀.2.2.2.2.2 i
  refine ⟨{ ρ := ρ, ν := ν, e := e, e_list := he
            list := fun i a ha => if_neg ha
            normed := fun i => by
              show (if listOf (e i) = i then _ else _) = 1
              rw [if_pos (he i)]
              exact mul_inv_cancel₀ (hc0 i)
            ρ_ne := hρ0
            normal := hnormal
            onto := honto
            at_x := hatx }, rfl, hνm, hνval⟩

end Construct

end S45

end Circle
