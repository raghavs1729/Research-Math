import P.S45.Chart4Tri
import P.S3.ChartNormal

/-!
# S45/Chart4TriChart — B4.2 at a chart point: the statement `TriNilpAt` and its reduction

`TriNilpAt G T t v ρ` (**B4.2 at a chart point**, `prop:w2-tri`, conclusion, read at the chart point `(t, v)`):
on `V = D/K` (`K = G.Kker`), the operators induced by the representing operators `A_g` (`ω(A_g z, p) = θ(g, z, p)`),
`g ∈ K`, generate a nilpotent Lie algebra. This is the form `lem:w2-leaves` ("Weight spaces at the chart") uses;
`tri_weights` (`Chart4Tri`) turns it into the weight decomposition.

`ChartTriFacts` collects the facts at the point that the reduction uses; each is a conclusion of a section 3
theorem proved on sub-charts at generic base points (`S3.normalMaps_generic` (i), (iv), (v), (vi);
`S3.hessianIdentities_generic` (2), (3)); `chartTri` is the data `TriData` of `prop:w2-tri` on `D/K` built from
them (with B4.1 (`focalLie_of`) for `B_j L_i = 0`), and `triNilpAt_of` proves `TriNilpAt` from the named inputs
`TriAlgebra` (algebraic core) and `(chartTri F).IsoU` (`eq:w2-isoU`, part (iii) of `prop:w2-tri`).
-/

open Module Matrix

noncomputable section

namespace Circle

namespace S45

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m₁ m₂ m₃ : ℕ} (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ)
  (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ)


/-- `K` as a submodule -/
def Ksub : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) := LinearMap.ker (T.Lt t (G.y t v)).mulVecLin

theorem mem_Ksub {h : Idx m₁ m₂ m₃ → ℂ} : h ∈ Ksub G T t v ↔ h ∈ G.Kker T t v := Iff.rfl

/-- the operators induced on `D/K` by the representing operators `A_g`, `g ∈ K` -/
def triOps : Set (Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v)) :=
  {Q | ∃ g ∈ G.Kker T t v, ∃ A : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ), ∃ hA : Ksub G T t v ≤ (Ksub G T t v).comap A,
    G.Represents T t v ρ g A ∧ Q = (Ksub G T t v).mapQ (Ksub G T t v) A hA}

/-- **B4.2 at a chart point** (`prop:w2-tri`: the `A_g`, `g ∈ K`, generate a nilpotent Lie algebra on
`V = D/K ≅ T/H₀`) -/
def TriNilpAt : Prop := LieRing.IsNilpotent (lieGen (triOps G T t v ρ))

/-- the facts at a chart point used by the reduction (conclusions of `normalMaps_generic` and
`hessianIdentities_generic` at the point, for lifts `vs` and representing operators `A`) -/
structure ChartTriFacts (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) :
    Prop where
  -- B3.5 (i): `ν` maps `K` onto `ℂ³`
  hν : ∀ c : Fin 3 → ℂ, ∃ h ∈ G.Kker T t v, G.nu t v h = c
  -- B3.5 (iv): `θ(K, K, D) = 0`
  hθ : ∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v, ∀ p, G.theta T t v ρ h l p = 0
  -- B3.5 (v): `K` is the radical of `ω`
  hrad : ∀ z, (∀ p, G.ωth T t v ρ z p = 0) ↔ z ∈ G.Kker T t v
  -- B3.5 (vi)
  hrep : ∀ h ∈ G.Kker T t v, ∃ A, G.Represents T t v ρ h A
  hsa : ∀ h ∈ G.Kker T t v, ∀ A, G.Represents T t v ρ h A → ∀ z p, G.ωth T t v ρ (A z) p = G.ωth T t v ρ z (A p)
  -- lifts
  hvs : ∀ j, vs j ∈ G.Kker T t v
  hνvs : ∀ j, G.nu t v (vs j) = Pi.single j 1
  hA : ∀ j, G.Represents T t v ρ (vs j) (A j)
  -- B3.7 (2)
  h2 : ∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v, ∀ Ah Al,
      G.Represents T t v ρ h Ah → G.Represents T t v ρ l Al →
      ∀ z ∈ G.Ttan t v, ∀ p ∈ G.Ttan t v, G.ωth T t v ρ (Ah (Al z) - Al (Ah z)) p =
        FocalChart.det3 (G.nu t v h) (G.nu t v l) (fun i => G.Theta t v ρ i z p)
  -- B3.7 (3): commutation and nilpotency
  h3 : ∀ i j k : Fin 3, j = i + 1 → k = i + 2 →
      let Bi := A j ∘ₗ A k - A k ∘ₗ A j
      (∀ z p, G.ωth T t v ρ ((A j ∘ₗ Bi - Bi ∘ₗ A j) z) p = 0) ∧
      (∀ z p, G.ωth T t v ρ ((A k ∘ₗ Bi - Bi ∘ₗ A k) z) p = 0) ∧
      ∃ n : ℕ, ∀ z, (Bi ^ n) z ∈ G.Kker T t v

/-- the images `L_i` of `D_i ∩ T` in `D/K` -/
def chartL (i : Fin 3) : Submodule ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) :=
  ((onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ⊓ LinearMap.ker (nuL G t v)).map (Ksub G T t v).mkQ

namespace ChartTriFacts

variable {G T t v ρ} {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
  (F : ChartTriFacts G T t v ρ vs A)
include F

theorem ωth_sub (z z' p : Idx m₁ m₂ m₃ → ℂ) :
    G.ωth T t v ρ (z - z') p = G.ωth T t v ρ z p - G.ωth T t v ρ z' p := by
  rw [← ωL_apply, map_sub, LinearMap.sub_apply, ωL_apply, ωL_apply]

theorem ωth_K_left {z : Idx m₁ m₂ m₃ → ℂ} (hz : z ∈ G.Kker T t v) (p : Idx m₁ m₂ m₃ → ℂ) :
    G.ωth T t v ρ z p = 0 := (F.hrad z).2 hz p

theorem ωth_K_right (z : Idx m₁ m₂ m₃ → ℂ) {p : Idx m₁ m₂ m₃ → ℂ} (hp : p ∈ G.Kker T t v) :
    G.ωth T t v ρ z p = 0 := by
  rw [ωth_skew, F.ωth_K_left hp, neg_zero]

/-- representing operators preserve `K` -/
theorem rep_le {g : Idx m₁ m₂ m₃ → ℂ} (hg : g ∈ G.Kker T t v) {B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hB : G.Represents T t v ρ g B) : Ksub G T t v ≤ (Ksub G T t v).comap B := fun z hz =>
  (F.hrad (B z)).1 fun p => by rw [hB z p]; exact F.hθ g hg z hz p

/-- representing operators are unique modulo `K` -/
theorem rep_sub {g : Idx m₁ m₂ m₃ → ℂ} {B B' : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hB : G.Represents T t v ρ g B) (hB' : G.Represents T t v ρ g B') (z : Idx m₁ m₂ m₃ → ℂ) :
    B z - B' z ∈ G.Kker T t v :=
  (F.hrad _).1 fun p => by rw [F.ωth_sub, hB, hB', sub_self]

/-- every vector is congruent modulo `K` to a vector of `T` -/
theorem exists_T (z : Idx m₁ m₂ m₃ → ℂ) : ∃ h ∈ G.Kker T t v, z - h ∈ G.Ttan t v := by
  obtain ⟨h, hh, hν⟩ := F.hν (G.nu t v z)
  refine ⟨h, hh, ?_⟩
  show G.nu t v (z - h) = 0
  rw [← nuL_apply, map_sub, nuL_apply, nuL_apply, hν, sub_self]

/-- an operator preserving `K` and `ω`-killing `T × T` maps into `K` -/
theorem into_K {X : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hX : Ksub G T t v ≤ (Ksub G T t v).comap X)
    (hT : ∀ z ∈ G.Ttan t v, ∀ p ∈ G.Ttan t v, G.ωth T t v ρ (X z) p = 0) (z : Idx m₁ m₂ m₃ → ℂ) :
    X z ∈ G.Kker T t v := by
  refine (F.hrad _).1 fun p => ?_
  obtain ⟨h, hh, hzT⟩ := F.exists_T z
  obtain ⟨k, hk, hpT⟩ := F.exists_T p
  have e1 : X z = X (z - h) + X h := by rw [map_sub, sub_add_cancel]
  have hXh : X h ∈ G.Kker T t v := hX hh
  have e2 : G.ωth T t v ρ (X z) p = G.ωth T t v ρ (X (z - h)) (p - k) := by
    have a1 : G.ωth T t v ρ (X z) p = G.ωth T t v ρ (X (z - h)) p := by
      rw [e1, ← ωL_apply, map_add, LinearMap.add_apply, ωL_apply, ωL_apply, F.ωth_K_left hXh, add_zero]
    have a2 : G.ωth T t v ρ (X (z - h)) (p - k) = G.ωth T t v ρ (X (z - h)) p := by
      rw [← ωL_apply, map_sub, ωL_apply, ωL_apply, F.ωth_K_right _ hk, sub_zero]
    rw [a1, a2]
  rw [e2]
  exact hT _ hzT _ hpT

/-- the form `ω` on `D/K` -/
def ωq : ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) →ₗ[ℂ] ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) →ₗ[ℂ] ℂ :=
  ((Ksub G T t v).liftQ ((Ksub G T t v).liftQ (ωL G T t v ρ) fun z hz =>
      LinearMap.mem_ker.2 (LinearMap.ext fun p => F.ωth_K_left hz p)).flip fun p hp =>
    LinearMap.mem_ker.2 (LinearMap.ext fun u => by
      induction u using Submodule.Quotient.induction_on with
      | H z => exact F.ωth_K_right z hp)).flip

theorem ωq_mk (z p : Idx m₁ m₂ m₃ → ℂ) :
    F.ωq (Submodule.Quotient.mk z) (Submodule.Quotient.mk p) = G.ωth T t v ρ z p := rfl

/-- the operator induced on `D/K` -/
def opq {g : Idx m₁ m₂ m₃ → ℂ} (hg : g ∈ G.Kker T t v) {B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hB : G.Represents T t v ρ g B) : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) :=
  (Ksub G T t v).mapQ (Ksub G T t v) B (F.rep_le hg hB)

theorem mk_eq_iff {z z' : Idx m₁ m₂ m₃ → ℂ} :
    (Submodule.Quotient.mk z : (Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) = Submodule.Quotient.mk z' ↔
      z - z' ∈ G.Kker T t v := Submodule.Quotient.eq _

/-- equality of induced operators -/
theorem endq_ext {Q Q' : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v)}
    (h : ∀ z, Q (Submodule.Quotient.mk z) = Q' (Submodule.Quotient.mk z)) : Q = Q' := by
  refine LinearMap.ext fun u => ?_
  induction u using Submodule.Quotient.induction_on with
  | H z => exact h z

theorem opq_mk {g : Idx m₁ m₂ m₃ → ℂ} (hg : g ∈ G.Kker T t v) {B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hB : G.Represents T t v ρ g B) (z : Idx m₁ m₂ m₃ → ℂ) :
    F.opq hg hB (Submodule.Quotient.mk z) = Submodule.Quotient.mk (B z) := rfl

/-- the lifted operators `A_i` on `D/K` -/
def Aq (i : Fin 3) : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) := F.opq (F.hvs i) (F.hA i)

theorem Aq_mk (i : Fin 3) (z : Idx m₁ m₂ m₃ → ℂ) :
    F.Aq i (Submodule.Quotient.mk z) = Submodule.Quotient.mk (A i z) := rfl

theorem A_le (i : Fin 3) : Ksub G T t v ≤ (Ksub G T t v).comap (A i) := F.rep_le (F.hvs i) (F.hA i)

theorem A_mem (i : Fin 3) {z : Idx m₁ m₂ m₃ → ℂ} (hz : z ∈ Ksub G T t v) : A i z ∈ Ksub G T t v :=
  F.A_le i hz

theorem brk_mk (i : Fin 3) (z : Idx m₁ m₂ m₃ → ℂ) :
    brk F.Aq i (Submodule.Quotient.mk z) = Submodule.Quotient.mk (brk A i z) := by
  simp only [brk, LinearMap.sub_apply, Module.End.mul_apply, Aq_mk, Submodule.Quotient.mk_sub]

theorem brk_pow_mk (i : Fin 3) (n : ℕ) (z : Idx m₁ m₂ m₃ → ℂ) :
    (brk F.Aq i ^ n) (Submodule.Quotient.mk z) = Submodule.Quotient.mk ((brk A i ^ n) z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, brk_mk, ih, pow_succ, Module.End.mul_apply]

/-- the operators `A_g`, `g ∈ H₀`, on `D/K` -/
def Zq : Set (Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v)) :=
  {Q | ∃ g, ∃ hg : g ∈ G.Kker T t v, g ∈ G.Ttan t v ∧ ∃ B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ),
    ∃ hB : G.Represents T t v ρ g B, Q = F.opq hg hB}


/-- commutators with `A_g`, `g ∈ H₀`, vanish on `D/K` (`lem:w2-central` (c), from `eq:w2-hess`) -/
theorem comm_H0 {g l : Idx m₁ m₂ m₃ → ℂ} (hg : g ∈ G.Kker T t v) (hgT : g ∈ G.Ttan t v)
    (hl : l ∈ G.Kker T t v) {B B' : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hB : G.Represents T t v ρ g B)
    (hB' : G.Represents T t v ρ l B') : F.opq hg hB * F.opq hl hB' = F.opq hl hB' * F.opq hg hB := by
  refine F.endq_ext fun z => ?_
  simp only [Module.End.mul_apply, opq_mk]
  rw [F.mk_eq_iff]
  have hX : Ksub G T t v ≤ (Ksub G T t v).comap (B * B' - B' * B) := fun x hx => by
    show (B * B' - B' * B) x ∈ Ksub G T t v
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    exact Submodule.sub_mem _ (F.rep_le hg hB (F.rep_le hl hB' hx)) (F.rep_le hl hB' (F.rep_le hg hB hx))
  have := F.into_K hX (fun x hx p hp => by
    have h := F.h2 g hg l hl B B' hB hB' x hx p hp
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    rw [h]
    have h0 : G.nu t v g = 0 := hgT
    rw [h0]
    simp [FocalChart.det3, Matrix.det_fin_three]) z
  simpa [LinearMap.sub_apply, Module.End.mul_apply] using this

/-- **the data of `prop:w2-tri` at the chart point** -/
def chartTri : TriData ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) where
  ω := F.ωq
  skew u w := by
    induction u using Submodule.Quotient.induction_on with
    | H z => induction w using Submodule.Quotient.induction_on with
      | H p => exact ωth_skew G T t v ρ z p
  nondeg u hu := by
    induction u using Submodule.Quotient.induction_on with
    | H z =>
      rw [Submodule.Quotient.mk_eq_zero]
      exact (F.hrad z).1 fun p => hu (Submodule.Quotient.mk p)
  A := F.Aq
  sa i u w := by
    induction u using Submodule.Quotient.induction_on with
    | H z => induction w using Submodule.Quotient.induction_on with
      | H p => exact F.hsa _ (F.hvs i) _ (F.hA i) z p
  Z := F.Zq
  Z_sa Q hQ u w := by
    obtain ⟨g, hg, -, B, hB, rfl⟩ := hQ
    induction u using Submodule.Quotient.induction_on with
    | H z => induction w using Submodule.Quotient.induction_on with
      | H p => exact F.hsa _ hg _ hB z p
  Z_comm Q hQ := by
    obtain ⟨g, hg, hgT, B, hB, rfl⟩ := hQ
    refine ⟨fun i => F.comm_H0 hg hgT (F.hvs i) hB (F.hA i), fun Q' hQ' => ?_⟩
    obtain ⟨g', hg', -, B', hB', rfl⟩ := hQ'
    exact F.comm_H0 hg hgT hg' hB hB'
  comm1 i := by
    refine F.endq_ext fun z => ?_
    simp only [Module.End.mul_apply, Aq_mk, brk_mk]
    rw [F.mk_eq_iff]
    have := (F.hrad _).1 ((F.h3 i (i + 1) (i + 2) rfl rfl).1 z)
    simpa [brk, LinearMap.sub_apply, Module.End.mul_apply] using this
  comm2 i := by
    refine F.endq_ext fun z => ?_
    simp only [Module.End.mul_apply, Aq_mk, brk_mk]
    rw [F.mk_eq_iff]
    have := (F.hrad _).1 ((F.h3 i (i + 1) (i + 2) rfl rfl).2.1 z)
    simpa [brk, LinearMap.sub_apply, Module.End.mul_apply] using this
  nilB i := by
    obtain ⟨n, hn⟩ := (F.h3 i (i + 1) (i + 2) rfl rfl).2.2
    refine ⟨n, F.endq_ext fun z => ?_⟩
    rw [brk_pow_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact hn z
  L := chartL G T t v
  span := by
    rw [eq_top_iff]
    intro u _
    induction u using Submodule.Quotient.induction_on with
    | H z =>
      obtain ⟨h, hh, hzT⟩ := F.exists_T z
      have e : (Submodule.Quotient.mk z : (Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) =
          ∑ i, Submodule.Quotient.mk (part i (z - h)) := by
        have := map_sum (Ksub G T t v).mkQ (fun i => part i (z - h)) Finset.univ
        simp only [Submodule.mkQ_apply] at this
        rw [← this, sum_part, F.mk_eq_iff, sub_sub_cancel]
        exact hh
      rw [e]
      refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨part i (z - h), ⟨part_mem i _, ?_⟩, rfl⟩
      show G.nu t v (part i (z - h)) = 0
      funext l
      by_cases hil : i = l
      · subst hil; rw [nu_part_same]; exact congrFun hzT i
      · exact nu_of_mem G t v hil (part_mem i _)
  kill i u hu p := by
    obtain ⟨z, ⟨hzi, hzT⟩, rfl⟩ := hu
    induction p using Submodule.Quotient.induction_on with
    | H p =>
      have FL := focalLie_of G T t v ρ F.hν F.hrad F.hsa F.h2 vs F.hvs F.hνvs A F.hA
        (fun i j k hj hk => ⟨(F.h3 i j k hj hk).1, (F.h3 i j k hj hk).2.1⟩)
      obtain ⟨k, hk, hpT⟩ := F.exists_T p
      have hred : ∀ j, F.ωq (brk F.Aq j (Submodule.Quotient.mk z)) (Submodule.Quotient.mk p) =
          G.ωth T t v ρ (brk A j z) (p - k) := fun j => by
        rw [brk_mk, ωq_mk, ← ωL_apply, ← ωL_apply, map_sub, ωL_apply, ωL_apply, F.ωth_K_right _ hk, sub_zero]
      simp only [Submodule.mkQ_apply]
      rw [hred, hred]
      exact FL.2.1 i z hzT hzi (p - k) hpT

/-- the generators: `A_g` for `g ∈ K` is `A_{h₀} + Σ c_j A_j` modulo `K`, `h₀ ∈ H₀` -/
theorem triOps_eq : lieGen (triOps G T t v ρ) = lieGen (Set.range F.chartTri.A ∪ F.chartTri.Z) := by
  apply le_antisymm
  · rw [LieSubalgebra.lieSpan_le]
    rintro Q ⟨g, hg, B, hBle, hB, rfl⟩
    set c := G.nu t v g
    set h₀ := g - ∑ j, c j • vs j
    have hh₀K : h₀ ∈ G.Kker T t v := by
      show h₀ ∈ Ksub G T t v
      exact Submodule.sub_mem _ hg (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (F.hvs j))
    have hh₀T : h₀ ∈ G.Ttan t v := by
      show G.nu t v h₀ = 0
      rw [← nuL_apply, map_sub, map_sum]
      simp only [map_smul, nuL_apply, F.hνvs]
      funext l
      simp [c, Finset.sum_apply, Pi.single_apply]
    obtain ⟨B₀, hB₀⟩ := F.hrep h₀ hh₀K
    have hrepsum : G.Represents T t v ρ g (B₀ + ∑ j, c j • A j) := by
      intro z p
      have e : g = h₀ + ∑ j, c j • vs j := by simp [h₀]
      rw [e, S3.theta_add1]
      have hs : ∀ (s : Finset (Fin 3)), G.ωth T t v ρ ((∑ j ∈ s, c j • A j) z) p =
          G.theta T t v ρ (∑ j ∈ s, c j • vs j) z p := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty, LinearMap.zero_apply]
          have e0 : G.ωth T t v ρ 0 p = 0 := by rw [← ωL_apply, map_zero, LinearMap.zero_apply]
          have := S3.theta_smul1 (G := G) (t := t) (v := v) (T := T) ρ (0 : Idx m₁ m₂ m₃ → ℂ) z p (0 : ℂ)
          rw [zero_smul, zero_mul] at this
          rw [e0, this]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.add_apply, ← ωL_apply, map_add,
            LinearMap.add_apply, ωL_apply, ωL_apply, ih, S3.theta_add1, LinearMap.smul_apply, ← ωL_apply,
            map_smul, LinearMap.smul_apply, ωL_apply, F.hA a z p, S3.theta_smul1, smul_eq_mul]
      rw [LinearMap.add_apply, ← ωL_apply, map_add, LinearMap.add_apply, ωL_apply, ωL_apply, hB₀ z p, hs]
    have hQ : (Ksub G T t v).mapQ (Ksub G T t v) B hBle =
        F.opq hh₀K hB₀ + ∑ j, c j • F.Aq j := by
      refine F.endq_ext fun z => ?_
      rw [Submodule.mapQ_apply, LinearMap.add_apply, opq_mk, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, Aq_mk]
      have hs : ∑ d, c d • (Submodule.Quotient.mk (A d z) : (Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) =
          Submodule.Quotient.mk (∑ d, c d • A d z) := by
        have := map_sum (Ksub G T t v).mkQ (fun d => c d • A d z) Finset.univ
        simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_smul] at this
        exact this.symm
      rw [hs, ← Submodule.Quotient.mk_add, F.mk_eq_iff]
      have := F.rep_sub hB hrepsum z
      simpa [LinearMap.add_apply, LinearMap.sum_apply] using this
    rw [hQ]
    refine add_mem (LieSubalgebra.subset_lieSpan (Or.inr ⟨h₀, hh₀K, hh₀T, B₀, hB₀, rfl⟩)) ?_
    exact Submodule.sum_mem (LieSubalgebra.lieSpan ℂ _ _).toSubmodule fun j _ =>
      Submodule.smul_mem _ _ (LieSubalgebra.subset_lieSpan (Or.inl ⟨j, rfl⟩))
  · rw [LieSubalgebra.lieSpan_le]
    rintro Q (⟨j, rfl⟩ | ⟨g, hg, -, B, hB, rfl⟩)
    · exact LieSubalgebra.subset_lieSpan ⟨vs j, F.hvs j, A j, F.A_le j, F.hA j, rfl⟩
    · exact LieSubalgebra.subset_lieSpan ⟨g, hg, B, F.rep_le hg hB, hB, rfl⟩

/-- **B4.2 at a chart point from the named inputs** `TriAlgebra` (algebraic core of `prop:w2-tri`) and
`eq:w2-isoU` for the data at the point -/
theorem triNilpAt_of (hTA : TriAlgebra) (hIso : F.chartTri.IsoU) : TriNilpAt G T t v ρ := by
  unfold TriNilpAt
  rw [F.triOps_eq]
  exact hTA _ F.chartTri hIso

end ChartTriFacts

end S45

end Circle
