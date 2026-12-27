import P.S45.OrbScalar
import P.S3.BdTransfer

/-!
# S45/OrbLinesTransport — `OrbitLinesGen ED sℓ → OrbitLines ED sℓ G`

Source: `w2-a7.tex` l.198–216 (the block computation at `x = y + w_a`) and `w2-a6.tex` l.981–983.

At a chart point with `ChartTriFacts`, `PtFacts`, `GoodPt`, with `E = I + A_a`, `P_g = A_{h₀} + β A_a − c E` on
`V = D/K` for `g = h₀ + β w_a`:

* `stepF`, `stepB`: the relation `τ(x, u₁, ·) = τ(g, u, ·) − c τ(x, u, ·)` in `D` is `E [u₁] = P_g [u]` in `V`
  (for all `u, u₁` in one direction, for `u, u₁ ∈ T` in the other);
* `chainB`, `toJ`: the image in `V` (after the diagonal change `Z_t`) of the pointwise joint space
  `PtJointSp` of a form `lam` with `PairForm F a μ ψ lam` lies in `JointSp a μ ψ`;
* `chainA`, `fromJ`: every vector of `T` whose class lies in `JointSp a μ ψ` lies (after `Z_t`) in `PtJointSp`;
* `orbitLines_of_gen`: the transport.
-/

open Module MvPolynomial Matrix

noncomputable section

namespace Circle.S45.Iso3

/-! ## Algebra -/

section Alg

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- commuting operators nilpotent at `ξ` have a sum nilpotent at `ξ` -/
theorem pow_add_kill {N₁ N₂ : End ℂ V} (hc : Commute N₁ N₂) :
    ∀ (m n : ℕ) (ξ : V), (N₁ ^ m) ξ = 0 → (N₂ ^ n) ξ = 0 → ((N₁ + N₂) ^ (m + n)) ξ = 0 := by
  have c1 : ∀ (k : ℕ) (η : V), (N₂ ^ k) (N₁ η) = N₁ ((N₂ ^ k) η) := fun k η => by
    rw [← mul_apply_eq_comp, ← (hc.pow_right k).eq, mul_apply_eq_comp]
  have c2 : ∀ (k : ℕ) (η : V), (N₁ ^ k) (N₂ η) = N₂ ((N₁ ^ k) η) := fun k η => by
    rw [← mul_apply_eq_comp, (hc.pow_left k).eq, mul_apply_eq_comp]
  intro m
  induction m with
  | zero =>
    intro n ξ h1 _
    have : ξ = 0 := by simpa using h1
    subst this; simp
  | succ m ihm =>
    intro n
    induction n with
    | zero =>
      intro ξ _ h2
      have : ξ = 0 := by simpa using h2
      subst this; simp
    | succ n ihn =>
      intro ξ h1 h2
      have a1 : m + 1 + (n + 1) = (m + (n + 1)) + 1 := by ring
      have a2 : m + 1 + n = m + (n + 1) := by ring
      have i1 := ihm (n + 1) (N₁ ξ) (by rw [← mul_apply_eq_comp, ← pow_succ]; exact h1)
        (by rw [c1, h2, map_zero])
      have i2 := ihn (N₂ ξ) (by rw [c2, h1, map_zero])
        (by rw [← mul_apply_eq_comp, ← pow_succ]; exact h2)
      rw [a2] at i2
      rw [a1, pow_succ, mul_apply_eq_comp, LinearMap.add_apply, map_add, i1, i2, add_zero]

theorem comm_shift {X Y : End ℂ V} (h : Commute X Y) (r s : ℂ) :
    Commute (X - r • (1 : End ℂ V)) (Y - s • (1 : End ℂ V)) :=
  (h.sub_right ((Commute.one_right X).smul_right s)).sub_left ((Commute.one_left _).smul_left r)

variable [FiniteDimensional ℂ V]

theorem J_A (D : TriData V) (a : Fin 3 → ℂ) (μ : ℂ) (ψ : End ℂ V → ℂ) {ξ : V}
    (hu : ξ ∈ D.JointSp a μ ψ) : D.Aa a ξ ∈ D.JointSp a μ ψ :=
  ⟨Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) μ hu.1,
    (Submodule.mem_iInf _).2 fun z =>
      Module.End.mapsTo_maxGenEigenspace_of_comm (D.comAz a z.2).symm _ ((Submodule.mem_iInf _).1 hu.2 z)⟩

theorem J_Z (D : TriData V) (a : Fin 3 → ℂ) (μ : ℂ) (ψ : End ℂ V → ℂ) {Q : End ℂ V} (hQ : Q ∈ D.Z) {ξ : V}
    (hu : ξ ∈ D.JointSp a μ ψ) : Q ξ ∈ D.JointSp a μ ψ :=
  ⟨Module.End.mapsTo_maxGenEigenspace_of_comm (D.comAz a hQ) μ hu.1,
    (Submodule.mem_iInf _).2 fun z =>
      Module.End.mapsTo_maxGenEigenspace_of_comm ((D.Z_comm z.1 z.2).2 Q hQ) _ ((Submodule.mem_iInf _).1 hu.2 z)⟩

theorem J_E (D : TriData V) (a : Fin 3 → ℂ) (μ : ℂ) (ψ : End ℂ V → ℂ) {ξ : V}
    (hu : ξ ∈ D.JointSp a μ ψ) : (1 + D.Aa a) ξ ∈ D.JointSp a μ ψ := by
  rw [LinearMap.add_apply]
  exact Submodule.add_mem _ hu (J_A D a μ ψ hu)

theorem J_P (D : TriData V) (a : Fin 3 → ℂ) (μ : ℂ) (ψ : End ℂ V → ℂ) {Q : End ℂ V} (hQ : Q ∈ D.Z) (β c : ℂ)
    {ξ : V} (hu : ξ ∈ D.JointSp a μ ψ) : (Q + β • D.Aa a - c • (1 + D.Aa a)) ξ ∈ D.JointSp a μ ψ := by
  rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (J_Z D a μ ψ hQ hu) (Submodule.smul_mem _ _ (J_A D a μ ψ hu)))
    (Submodule.smul_mem _ _ (J_E D a μ ψ hu))

omit [FiniteDimensional ℂ V] in
theorem P_dec (D : TriData V) (a : Fin 3 → ℂ) (μ : ℂ) (Q : End ℂ V) (ψQ β c : ℂ)
    (hc : (1 + μ) * c = ψQ + β * μ) :
    Q + β • D.Aa a - c • (1 + D.Aa a) =
      (Q - ψQ • (1 : End ℂ V)) + (β - c) • (D.Aa a - μ • (1 : End ℂ V)) := by
  have hψ : ψQ = (1 + μ) * c - β * μ := by linear_combination -hc
  rw [hψ]
  module

theorem comm_AP (D : TriData V) (a : Fin 3 → ℂ) {Q : End ℂ V} (hQ : Q ∈ D.Z) (β c : ℂ) :
    Commute (D.Aa a) (Q + β • D.Aa a - c • (1 + D.Aa a)) :=
  ((D.comAz a hQ).add_right ((Commute.refl _).smul_right β)).sub_right
    (((Commute.one_right _).add_right (Commute.refl _)).smul_right c)

theorem comm_EP (D : TriData V) (a : Fin 3 → ℂ) {Q : End ℂ V} (hQ : Q ∈ D.Z) (β c : ℂ) :
    Commute (1 + D.Aa a) (Q + β • D.Aa a - c • (1 + D.Aa a)) :=
  (Commute.one_left _).add_left (comm_AP D a hQ β c)

/-- on the joint space of `(μ, ψ)`, `P = Q + β A_a − c (1 + A_a)` is nilpotent when `(1 + μ) c = ψ(Q) + β μ` -/
theorem nil_on_J (D : TriData V) (a : Fin 3 → ℂ) (μ : ℂ) (ψ : End ℂ V → ℂ) {Q : End ℂ V} (hQ : Q ∈ D.Z)
    (β c : ℂ) (hc : (1 + μ) * c = ψ Q + β * μ) {ξ : V} (hξ : ξ ∈ D.JointSp a μ ψ) :
    ∃ n : ℕ, ((Q + β • D.Aa a - c • (1 + D.Aa a)) ^ n) ξ = 0 := by
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hξ.1
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 ((Submodule.mem_iInf _).1 hξ.2 ⟨Q, hQ⟩)
  refine ⟨n + m, ?_⟩
  rw [P_dec D a μ Q (ψ Q) β c hc]
  exact pow_add_kill ((comm_shift (D.comAz a hQ).symm (ψ Q) μ).smul_right (β - c)) n m ξ hn
    (by rw [smul_pow, LinearMap.smul_apply, hm, smul_zero])

end Alg

/-! ## The diagonal change of coordinates -/

variable {m₁ m₂ m₃ : ℕ}

/-- the inverse of `Z_t` -/
def Zi (T : Trio m₁ m₂ m₃) (t : ℂ) : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) where
  toFun u i := Complex.exp (-(t * (T.startOf i : ℂ))) * u i
  map_add' a b := by funext i; simp [mul_add]
  map_smul' c a := by funext i; simp; ring

theorem Zt_Zi (T : Trio m₁ m₂ m₃) (t : ℂ) (u : Idx m₁ m₂ m₃ → ℂ) : S3.G16.Zt T t (Zi T t u) = u := by
  funext i
  show Complex.exp (t * (T.startOf i : ℂ)) * (Complex.exp (-(t * (T.startOf i : ℂ))) * u i) = u i
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem Zi_Zt (T : Trio m₁ m₂ m₃) (t : ℂ) (u : Idx m₁ m₂ m₃ → ℂ) : Zi T t (S3.G16.Zt T t u) = u := by
  funext i
  show Complex.exp (-(t * (T.startOf i : ℂ))) * (Complex.exp (t * (T.startOf i : ℂ)) * u i) = u i
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

theorem Zt_sub (T : Trio m₁ m₂ m₃) (t : ℂ) (u u' : Idx m₁ m₂ m₃ → ℂ) :
    S3.G16.Zt T t (u - u') = S3.G16.Zt T t u - S3.G16.Zt T t u' := by
  funext i
  simp only [S3.G16.Zt, Pi.sub_apply]; ring

theorem triZ (T : Trio m₁ m₂ m₃) (t : ℂ) (x u q : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) x u q =
      tri (T.tauZ (Complex.exp t)) (S3.G16.Zt T t x) (S3.G16.Zt T t u) (S3.G16.Zt T t q) :=
  S3.tri_tauExp_eq T t x u q

theorem Zt_mem_onList (T : Trio m₁ m₂ m₃) (t : ℂ) {y : Idx m₁ m₂ m₃ → ℂ} {l : Fin 3}
    (hy : y ∈ (onList l : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    S3.G16.Zt T t y ∈ (onList l : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
  S3.shV_mem_onList T t hy

theorem mem_genK_succ {T : Trio m₁ m₂ m₃} {z : ℂ} {X g : Idx m₁ m₂ m₃ → ℂ} {c : ℂ} {k : ℕ}
    {u : Idx m₁ m₂ m₃ → ℂ} :
    u ∈ genK T z X g c (k + 1) ↔ ∃ u₁ ∈ genK T z X g c k,
      ∀ q, tri (T.tauZ z) X u₁ q = tri (T.tauZ z) g u q - c * tri (T.tauZ z) X u q := by
  show u ∈ Submodule.comap _ (Submodule.map _ _) ↔ _
  rw [Submodule.mem_comap, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, e⟩
    exact ⟨y, hy, fun q => by rw [e]; simp⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨y, hy, LinearMap.ext fun q => by rw [e]; simp⟩

theorem kerZ_iff (T : Trio m₁ m₂ m₃) (t : ℂ) (x u' : Idx m₁ m₂ m₃ → ℂ) :
    u' ∈ LinearMap.ker (tri (T.tauZ (Complex.exp t)) (S3.G16.Zt T t x)) ↔
      tri (T.tauExp t) x (Zi T t u') = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    refine LinearMap.ext fun q => ?_
    rw [triZ, Zt_Zi, h]; rfl
  · intro h
    refine LinearMap.ext fun q' => ?_
    have := LinearMap.congr_fun h (Zi T t q')
    rw [triZ, Zt_Zi, Zt_Zi] at this
    simpa using this

/-! ## At a chart point -/

section Chart

variable {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
  {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

local notation "mkK" => Submodule.Quotient.mk (p := Ksub G T t v)

theorem kerx_iff {w : Idx m₁ m₂ m₃ → ℂ} (hgood : GoodPt G T t v w) (u : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) (G.y t v + w) u = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, u = h₀ + c • w := by
  rw [← S3.mem_ker_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact hgood.2.2.2 u

theorem rep_zero : G.Represents T t v ρ 0 0 := by
  intro z p
  have e0 : G.ωth T t v ρ 0 p = 0 := by rw [← ωL_apply, map_zero, LinearMap.zero_apply]
  have := S3.theta_smul1 (G := G) (t := t) (v := v) (T := T) ρ (0 : Idx m₁ m₂ m₃ → ℂ) z p (0 : ℂ)
  rw [zero_smul, zero_mul] at this
  rw [LinearMap.zero_apply, e0, this]

theorem rep_add {h h' : Idx m₁ m₂ m₃ → ℂ} {B B' : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hB : G.Represents T t v ρ h B) (hB' : G.Represents T t v ρ h' B') :
    G.Represents T t v ρ (h + h') (B + B') := by
  intro z p
  rw [LinearMap.add_apply, ← ωL_apply, map_add, LinearMap.add_apply, ωL_apply, ωL_apply, hB z p, hB' z p,
    S3.theta_add1]

theorem rep_smul {h : Idx m₁ m₂ m₃ → ℂ} {B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hB : G.Represents T t v ρ h B) (s : ℂ) : G.Represents T t v ρ (s • h) (s • B) := by
  intro z p
  rw [LinearMap.smul_apply, ← ωL_apply, map_smul, LinearMap.smul_apply, ωL_apply, hB z p, S3.theta_smul1,
    smul_eq_mul]

theorem zero_H0 : (0 : Idx m₁ m₂ m₃ → ℂ) ∈ G.H0 T t v :=
  ⟨(Ksub G T t v).zero_mem, by show G.nu t v 0 = 0; rw [← nuL_apply, map_zero]⟩

variable (F : ChartTriFacts G T t v ρ vs A)
include F

theorem wOf_mem (a : Fin 3 → ℂ) : wOf vs a ∈ G.Kker T t v := by
  show wOf vs a ∈ Ksub G T t v
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (F.hvs j)

theorem rep_w (a : Fin 3 → ℂ) : G.Represents T t v ρ (wOf vs a) (∑ m, a m • A m) := by
  have : ∀ s : Finset (Fin 3), G.Represents T t v ρ (∑ m ∈ s, a m • vs m) (∑ m ∈ s, a m • A m) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact rep_zero
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb]; exact rep_add (rep_smul (F.hA b) _) ih
  exact this Finset.univ

theorem opq_w (a : Fin 3 → ℂ) : F.opq (wOf_mem F a) (rep_w F a) = F.chartTri.Aa a := by
  refine F.endq_ext fun z => ?_
  rw [ChartTriFacts.opq_mk]
  show _ = (∑ m, a m • F.Aq m) (Submodule.Quotient.mk z)
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, ChartTriFacts.Aq_mk]
  have := map_sum (Ksub G T t v).mkQ (fun d => a d • A d z) Finset.univ
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_smul] at this
  exact this

theorem opq_zero : F.opq (zero_H0 (G := G) (T := T) (t := t) (v := v)).1 (rep_zero (ρ := ρ)) = 0 := by
  refine F.endq_ext fun z => ?_
  rw [ChartTriFacts.opq_mk, LinearMap.zero_apply, LinearMap.zero_apply, Submodule.Quotient.mk_zero]

theorem mk_T (z : Idx m₁ m₂ m₃ → ℂ) : ∃ z', z' ∈ G.Ttan t v ∧ (mkK z) = mkK z' := by
  obtain ⟨κ, hκ, hT⟩ := F.exists_T z
  exact ⟨z - κ, hT, by rw [F.mk_eq_iff, sub_sub_cancel]; exact hκ⟩

theorem g_mem (a : Fin 3 → ℂ) {h₀ : Idx m₁ m₂ m₃ → ℂ} (hh : h₀ ∈ G.H0 T t v) (β : ℂ) : h₀ + β • wOf vs a ∈ G.Kker T t v :=
  (Ksub G T t v).add_mem hh.1 ((Ksub G T t v).smul_mem β (wOf_mem F a))

theorem opq_Z {h₀ : Idx m₁ m₂ m₃ → ℂ} (hh : h₀ ∈ G.H0 T t v) {B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hB : G.Represents T t v ρ h₀ B) : F.opq hh.1 hB ∈ F.chartTri.Z :=
  ⟨h₀, hh.1, hh.2, B, hB, rfl⟩

variable (PF : PtFacts G T t v ρ) (a : Fin 3 → ℂ)
include PF

theorem x_mem : G.y t v + wOf vs a ∈ G.Kker T t v :=
  (Ksub G T t v).add_mem PF.yK (wOf_mem F a)

theorem K1T {z : Idx m₁ m₂ m₃ → ℂ} (hz : z ∈ G.Ttan t v) (q : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) (G.y t v + wOf vs a) z q =
      t * F.ωq ((1 + F.chartTri.Aa a) (mkK z)) (mkK q) := by
  rw [PF.block_T (rep_w F a) hz q]
  show _ = t * F.ωq (mkK z + F.chartTri.Aa a (mkK z)) (mkK q)
  rw [← opq_w F a, ChartTriFacts.opq_mk, ← Submodule.Quotient.mk_add, ChartTriFacts.ωq_mk]

theorem K2T {h₀ : Idx m₁ m₂ m₃ → ℂ} (hh : h₀ ∈ G.H0 T t v) {B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hB : G.Represents T t v ρ h₀ B) (β : ℂ) {z : Idx m₁ m₂ m₃ → ℂ} (hz : z ∈ G.Ttan t v)
    (q : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) (h₀ + β • wOf vs a) z q =
      t * F.ωq ((F.opq hh.1 hB + β • F.chartTri.Aa a) (mkK z)) (mkK q) := by
  rw [PF.block_T' (rep_add hB (rep_smul (rep_w F a) β)) hz q]
  show t * G.ωth T t v ρ (B z + β • (∑ m, a m • A m) z) q =
    t * F.ωq (F.opq hh.1 hB (mkK z) + β • F.chartTri.Aa a (mkK z)) (mkK q)
  rw [← opq_w F a, ChartTriFacts.opq_mk, ChartTriFacts.opq_mk, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add, ChartTriFacts.ωq_mk]

theorem ext_KT {ξ : Idx m₁ m₂ m₃ → ℂ} (hξ : ξ ∈ G.Kker T t v)
    (R : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v))
    (h : ∀ z ∈ G.Ttan t v, ∀ q, tri (T.tauExp t) ξ z q = t * F.ωq (R (mkK z)) (mkK q))
    (u : Idx m₁ m₂ m₃ → ℂ) {q : Idx m₁ m₂ m₃ → ℂ} (hq : q ∈ G.Ttan t v) :
    tri (T.tauExp t) ξ u q = t * F.ωq (R (mkK u)) (mkK q) := by
  obtain ⟨κ, hκ, huT⟩ := F.exists_T u
  have e : (mkK u) = mkK (u - κ) := by rw [F.mk_eq_iff, sub_sub_cancel]; exact hκ
  rw [e, ← h _ huT q]
  have e2 : tri (T.tauExp t) ξ u q = tri (T.tauExp t) ξ κ q + tri (T.tauExp t) ξ (u - κ) q := by
    rw [← LinearMap.add_apply, ← map_add, add_sub_cancel]
  rw [e2, PF.block_KT hξ hκ hq, zero_add]

theorem K1 (u : Idx m₁ m₂ m₃ → ℂ) {q : Idx m₁ m₂ m₃ → ℂ} (hq : q ∈ G.Ttan t v) :
    tri (T.tauExp t) (G.y t v + wOf vs a) u q =
      t * F.ωq ((1 + F.chartTri.Aa a) (mkK u)) (mkK q) :=
  ext_KT F PF (x_mem F PF a) _ (fun _ hz q => K1T F PF a hz q) u hq

theorem K2 {h₀ : Idx m₁ m₂ m₃ → ℂ} (hh : h₀ ∈ G.H0 T t v) {B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hB : G.Represents T t v ρ h₀ B) (β : ℂ) (u : Idx m₁ m₂ m₃ → ℂ) {q : Idx m₁ m₂ m₃ → ℂ}
    (hq : q ∈ G.Ttan t v) :
    tri (T.tauExp t) (h₀ + β • wOf vs a) u q =
      t * F.ωq ((F.opq hh.1 hB + β • F.chartTri.Aa a) (mkK u)) (mkK q) :=
  ext_KT F PF (g_mem F a hh β) _ (fun _ hz q => K2T F PF a hh hB β hz q) u hq

/-- `τ(x, u₁, ·) = τ(g, u, ·) − c τ(x, u, ·)` gives `E [u₁] = P_g [u]` -/
theorem stepF {h₀ : Idx m₁ m₂ m₃ → ℂ} (hh : h₀ ∈ G.H0 T t v) {B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hB : G.Represents T t v ρ h₀ B) (β c : ℂ) (u u₁ : Idx m₁ m₂ m₃ → ℂ)
    (h : ∀ q, tri (T.tauExp t) (G.y t v + wOf vs a) u₁ q =
      tri (T.tauExp t) (h₀ + β • wOf vs a) u q - c * tri (T.tauExp t) (G.y t v + wOf vs a) u q) :
    (1 + F.chartTri.Aa a) (mkK u₁) =
      (F.opq hh.1 hB + β • F.chartTri.Aa a - c • (1 + F.chartTri.Aa a)) (mkK u) := by
  rw [← sub_eq_zero]
  refine F.chartTri.nondeg _ fun η => ?_
  obtain ⟨q₀, rfl⟩ := Submodule.Quotient.mk_surjective _ η
  obtain ⟨q, hqT, e⟩ := mk_T F q₀
  rw [e]
  have h' := h q
  rw [K1 F PF a u₁ hqT, K2 F PF a hh hB β u hqT, K1 F PF a u hqT] at h'
  show F.ωq _ _ = 0
  have ht := PF.ht
  simp only [map_sub, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    smul_eq_mul] at h' ⊢
  apply mul_left_cancel₀ ht
  linear_combination h'

/-- for `u, u₁ ∈ T`, `E [u₁] = P_g [u]` gives `τ(x, u₁, ·) = τ(g, u, ·) − c τ(x, u, ·)` -/
theorem stepB {h₀ : Idx m₁ m₂ m₃ → ℂ} (hh : h₀ ∈ G.H0 T t v) {B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hB : G.Represents T t v ρ h₀ B) (β c : ℂ) {u u₁ : Idx m₁ m₂ m₃ → ℂ} (hu : u ∈ G.Ttan t v)
    (hu₁ : u₁ ∈ G.Ttan t v)
    (h : (1 + F.chartTri.Aa a) (mkK u₁) =
      (F.opq hh.1 hB + β • F.chartTri.Aa a - c • (1 + F.chartTri.Aa a)) (mkK u))
    (q : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) (G.y t v + wOf vs a) u₁ q =
      tri (T.tauExp t) (h₀ + β • wOf vs a) u q - c * tri (T.tauExp t) (G.y t v + wOf vs a) u q := by
  rw [K1T F PF a hu₁ q, K2T F PF a hh hB β hu q, K1T F PF a hu q, h]
  simp only [map_sub, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    smul_eq_mul]
  ring

variable (hgood : GoodPt G T t v (wOf vs a))
include hgood

omit PF in
theorem ker_K {u' : Idx m₁ m₂ m₃ → ℂ}
    (hu' : u' ∈ LinearMap.ker (tri (T.tauZ (Complex.exp t)) (S3.G16.Zt T t (G.y t v + wOf vs a)))) :
    Zi T t u' ∈ Ksub G T t v := by
  obtain ⟨h', hh', c', hc'⟩ := (kerx_iff hgood _).1 ((kerZ_iff T t _ u').1 hu')
  rw [hc']
  exact g_mem F a hh' c'

/-- `E = I + A_a` is injective on `D/K` -/
theorem E_inj (ξ : (Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) (h : (1 + F.chartTri.Aa a) ξ = 0) : ξ = 0 := by
  obtain ⟨z₀, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨z, hzT, e⟩ := mk_T F z₀
  rw [e] at h ⊢
  have h0 : tri (T.tauExp t) (G.y t v + wOf vs a) z = 0 := LinearMap.ext fun q => by
    rw [K1T F PF a hzT q, h]; simp
  obtain ⟨h₀, hh, c, hc⟩ := (kerx_iff hgood _).1 h0
  rw [Submodule.Quotient.mk_eq_zero, hc]
  exact g_mem F a hh c

/-- the chain in `D` (full coordinates) maps into the chain of `P_g` in `D/K` -/
theorem chainB {h₀ : Idx m₁ m₂ m₃ → ℂ} (hh : h₀ ∈ G.H0 T t v) {B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hB : G.Represents T t v ρ h₀ B) (β c : ℂ) :
    ∀ (k : ℕ) (u' : Idx m₁ m₂ m₃ → ℂ),
      u' ∈ genK T (Complex.exp t) (S3.G16.Zt T t (G.y t v + wOf vs a))
        (S3.G16.Zt T t (h₀ + β • wOf vs a)) c k →
      ((F.opq hh.1 hB + β • F.chartTri.Aa a - c • (1 + F.chartTri.Aa a)) ^ k) (mkK (Zi T t u')) = 0 := by
  have hEP := comm_EP F.chartTri a (opq_Z F hh hB) β c
  intro k
  induction k with
  | zero =>
    intro u' hu'
    have hK := ker_K F a hgood hu'
    rw [pow_zero, (Submodule.Quotient.mk_eq_zero _).2 hK, map_zero]
  | succ k ih =>
    intro u' hu'
    obtain ⟨u₁', hu₁', hid⟩ := mem_genK_succ.1 hu'
    have hs := stepF F PF a hh hB β c (Zi T t u') (Zi T t u₁') fun q => by
      have := hid (S3.G16.Zt T t q)
      rw [triZ, triZ, triZ, Zt_Zi, Zt_Zi]
      exact this
    rw [pow_succ, mul_apply_eq_comp, ← hs, ← mul_apply_eq_comp, ← (hEP.pow_right k).eq,
      mul_apply_eq_comp, ih _ hu₁', map_zero]

/-- a vector of `T` whose class is in the joint space and is killed by `P_g^k` lies in the chain in `D` -/
theorem chainA {μ : ℂ} {ψ : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) → ℂ}
    {h₀ : Idx m₁ m₂ m₃ → ℂ} (hh : h₀ ∈ G.H0 T t v) {B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hB : G.Represents T t v ρ h₀ B) (β c : ℂ) :
    ∀ (k : ℕ) (z : Idx m₁ m₂ m₃ → ℂ), z ∈ G.Ttan t v → (mkK z) ∈ F.chartTri.JointSp a μ ψ →
      ((F.opq hh.1 hB + β • F.chartTri.Aa a - c • (1 + F.chartTri.Aa a)) ^ k) (mkK z) = 0 →
      S3.G16.Zt T t z ∈ genK T (Complex.exp t) (S3.G16.Zt T t (G.y t v + wOf vs a))
        (S3.G16.Zt T t (h₀ + β • wOf vs a)) c k := by
  have hQ := opq_Z F hh hB
  have hEP := comm_EP F.chartTri a hQ β c
  intro k
  induction k with
  | zero =>
    intro z hz _ hk
    have hzK : z ∈ Ksub G T t v := by
      rw [← Submodule.Quotient.mk_eq_zero]; simpa using hk
    show S3.G16.Zt T t z ∈ LinearMap.ker _
    rw [kerZ_iff, Zi_Zt]
    exact (kerx_iff hgood _).2 ⟨z, ⟨hzK, hz⟩, 0, by simp⟩
  | succ k ih =>
    intro z hz hJ hk
    set P := F.opq hh.1 hB + β • F.chartTri.Aa a - c • (1 + F.chartTri.Aa a) with hP
    set W : Submodule ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) :=
      F.chartTri.JointSp a μ ψ ⊓ LinearMap.ker (P ^ k) with hW
    have hEW : ∀ η ∈ W, (1 + F.chartTri.Aa a) η ∈ W := fun η hη =>
      ⟨J_E F.chartTri a μ ψ hη.1, by
        show (P ^ k) ((1 + F.chartTri.Aa a) η) = 0
        rw [← mul_apply_eq_comp, ← (hEP.pow_right k).eq, mul_apply_eq_comp,
          LinearMap.mem_ker.1 hη.2, map_zero]⟩
    have hinj : Function.Injective ((1 + F.chartTri.Aa a).restrict hEW) :=
      (injective_iff_map_eq_zero _).2 fun η h =>
        Subtype.ext (E_inj F PF a hgood η.1 (congrArg Subtype.val h))
    have hsurj := LinearMap.injective_iff_surjective.1 hinj
    have hPW : P (mkK z) ∈ W :=
      ⟨J_P F.chartTri a μ ψ hQ β c hJ, by
        show (P ^ k) (P (mkK z)) = 0
        rw [← mul_apply_eq_comp, ← pow_succ]; exact hk⟩
    obtain ⟨⟨ξ₁, hξ₁⟩, hE⟩ := hsurj ⟨_, hPW⟩
    have hE' : (1 + F.chartTri.Aa a) ξ₁ = P (mkK z) := congrArg Subtype.val hE
    obtain ⟨z₁₀, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ₁
    obtain ⟨z₁, hz₁T, e⟩ := mk_T F z₁₀
    rw [e] at hξ₁ hE'
    have ih' := ih z₁ hz₁T hξ₁.1 (LinearMap.mem_ker.1 hξ₁.2)
    refine mem_genK_succ.2 ⟨S3.G16.Zt T t z₁, ih', fun q' => ?_⟩
    have := stepB F PF a hh hB β c hz hz₁T hE' (Zi T t q')
    rw [triZ, triZ, triZ, Zt_Zi] at this
    exact this

/-- the image in `D/K` of the pointwise joint space of `lam` lies in the joint space of `(μ, ψ)` -/
theorem toJ {μ : ℂ} {ψ : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) → ℂ} {lam : Idx m₁ m₂ m₃ → ℂ}
    (hPF : PairForm F a μ ψ lam) {u' : Idx m₁ m₂ m₃ → ℂ}
    (hu' : u' ∈ PtJointSp T (Complex.exp t) (S3.G16.Zt T t (G.y t v + wOf vs a)) lam) :
    (mkK (Zi T t u')) ∈ F.chartTri.JointSp a μ ψ := by
  have key : ∀ {h₀ : Idx m₁ m₂ m₃ → ℂ} (hh : h₀ ∈ G.H0 T t v) {B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
      (hB : G.Represents T t v ρ h₀ B) (β : ℂ),
      ∃ k : ℕ, ((F.opq hh.1 hB + β • F.chartTri.Aa a -
        formAt T t lam (h₀ + β • wOf vs a) • (1 + F.chartTri.Aa a)) ^ k) (mkK (Zi T t u')) = 0 := by
    intro h₀ hh B hB β
    have hg : S3.G16.Zt T t (h₀ + β • wOf vs a) ∈
        LinearMap.ker (tri (T.tauZ (Complex.exp t)) (S3.G16.Zt T t (G.y t v + wOf vs a))) := by
      rw [kerZ_iff, Zi_Zt]
      exact (kerx_iff hgood _).2 ⟨h₀, hh, β, rfl⟩
    have h1 : u' ∈ ⨆ k, genK T (Complex.exp t) (S3.G16.Zt T t (G.y t v + wOf vs a))
        (S3.G16.Zt T t (h₀ + β • wOf vs a)) (formAt T t lam (h₀ + β • wOf vs a)) k :=
      (Submodule.mem_iInf _).1 hu' ⟨_, hg⟩
    have hle : (⨆ k, genK T (Complex.exp t) (S3.G16.Zt T t (G.y t v + wOf vs a))
        (S3.G16.Zt T t (h₀ + β • wOf vs a)) (formAt T t lam (h₀ + β • wOf vs a)) k) ≤
        (Module.End.maxGenEigenspace (F.opq hh.1 hB + β • F.chartTri.Aa a -
          formAt T t lam (h₀ + β • wOf vs a) • (1 + F.chartTri.Aa a)) 0).comap
          ((Ksub G T t v).mkQ ∘ₗ Zi T t) :=
      iSup_le fun k u hu => by
        rw [Submodule.mem_comap, Module.End.mem_maxGenEigenspace]
        exact ⟨k, by rw [zero_smul, sub_zero]; exact chainB F PF a hgood hh hB β _ k u hu⟩
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 (hle h1)
    exact ⟨k, by rwa [zero_smul, sub_zero] at hk⟩
  have h0 : formAt T t lam (0 + (0 : ℂ) • wOf vs a) = 0 := by simp [formAt, S3.G16.Zt]
  have hψ0 := hPF 0 zero_H0 0 rep_zero 0
  rw [h0, mul_zero, zero_mul, add_zero] at hψ0
  have hA : (mkK (Zi T t u')) ∈ (F.chartTri.Aa a).maxGenEigenspace μ := by
    obtain ⟨k, hk⟩ := key zero_H0 rep_zero 1
    have hc1 : (1 + μ) * formAt T t lam (0 + (1 : ℂ) • wOf vs a) = μ := by
      have := hPF 0 zero_H0 0 rep_zero 1
      rw [← hψ0] at this
      linear_combination this
    have e1 : (1 + μ) • (F.opq (zero_H0 (G := G) (T := T) (t := t) (v := v)).1 (rep_zero (ρ := ρ)) +
        (1 : ℂ) • F.chartTri.Aa a -
        formAt T t lam (0 + (1 : ℂ) • wOf vs a) • (1 + F.chartTri.Aa a)) =
        F.chartTri.Aa a - ((1 + μ) * formAt T t lam (0 + (1 : ℂ) • wOf vs a)) • 1 +
          (μ - (1 + μ) * formAt T t lam (0 + (1 : ℂ) • wOf vs a)) • F.chartTri.Aa a := by
      rw [opq_zero F]; module
    rw [hc1, sub_self, zero_smul, add_zero] at e1
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨k, by rw [← e1, smul_pow, LinearMap.smul_apply, hk, smul_zero]⟩
  refine ⟨hA, (Submodule.mem_iInf _).2 fun z => ?_⟩
  obtain ⟨g, hg, hgT, B, hB, hzeq⟩ := z.2
  have hh : g ∈ G.H0 T t v := ⟨hg, hgT⟩
  obtain ⟨k, hk⟩ := key hh hB 0
  have hc := hPF g hh B hB 0
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hA
  have hQ := opq_Z F hh hB
  have hdec := P_dec F.chartTri a μ (F.opq hh.1 hB) (ψ (F.opq hh.1 hB)) 0 _ hc
  have hN : F.opq hh.1 hB - ψ (F.opq hh.1 hB) • (1 : Module.End ℂ _) =
      (F.opq hh.1 hB + (0 : ℂ) • F.chartTri.Aa a -
        formAt T t lam (g + (0 : ℂ) • wOf vs a) • (1 + F.chartTri.Aa a)) +
      formAt T t lam (g + (0 : ℂ) • wOf vs a) • (F.chartTri.Aa a - μ • (1 : Module.End ℂ _)) := by
    rw [hdec]; module
  rw [hzeq, Module.End.mem_maxGenEigenspace]
  refine ⟨k + m, ?_⟩
  rw [hN]
  exact pow_add_kill (((comm_AP F.chartTri a hQ 0 _).symm.sub_right
    ((Commute.one_right _).smul_right μ)).smul_right _) k m _ hk
    (by rw [smul_pow, LinearMap.smul_apply, hm, smul_zero])

/-- a vector of `T` whose class is in the joint space of `(μ, ψ)` lies in the pointwise joint space of `lam` -/
theorem fromJ {μ : ℂ} {ψ : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) → ℂ} {lam : Idx m₁ m₂ m₃ → ℂ}
    (hPF : PairForm F a μ ψ lam) {z : Idx m₁ m₂ m₃ → ℂ} (hz : z ∈ G.Ttan t v)
    (hJ : (mkK z) ∈ F.chartTri.JointSp a μ ψ) :
    S3.G16.Zt T t z ∈ PtJointSp T (Complex.exp t) (S3.G16.Zt T t (G.y t v + wOf vs a)) lam := by
  unfold PtJointSp
  rw [Submodule.mem_iInf]
  rintro ⟨g', hg'⟩
  obtain ⟨h₀, hh, β, hg⟩ := (kerx_iff hgood _).1 ((kerZ_iff T t _ g').1 hg')
  have hg'' : g' = S3.G16.Zt T t (h₀ + β • wOf vs a) := by rw [← hg, Zt_Zi]
  subst hg''
  obtain ⟨B, hB⟩ := F.hrep h₀ hh.1
  have hc := hPF h₀ hh B hB β
  obtain ⟨n, hn⟩ := nil_on_J F.chartTri a μ ψ (opq_Z F hh hB) β _ hc hJ
  exact Submodule.mem_iSup_of_mem n (chainA F PF a hgood hh hB β _ n z hz hJ hn)

end Chart

/-! ## The transport -/

/-- **`OrbitLines` from `OrbitLinesGen`** (same `cZ`) -/
theorem orbitLines_of_gen {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T) (sℓ : Fin ED.n)
    (G : FocalChart m₁ m₂ m₃) : OrbitLinesGen ED sℓ → OrbitLines ED sℓ G := by
  rintro ⟨cZ, hcZ, H⟩
  refine ⟨cZ, hcZ, fun t v ρ vs A F PF a hgood hc Lam hLam s hs μ ψ hPF i => ?_⟩
  obtain ⟨e, he⟩ := H (chartPt G T t v vs a) hc Lam hLam s hs i
  have he' : ∀ q ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
      ∀ u ∈ PtJointSp T (Complex.exp t) (S3.G16.Zt T t (G.y t v + wOf vs a)) (Lam s),
        (∀ u' ∈ PtJointSp T (Complex.exp t) (S3.G16.Zt T t (G.y t v + wOf vs a)) (Lam s),
          tri (T.tauZ (Complex.exp t)) (S3.G16.Zt T t (G.y t v + wOf vs a)) (q - u) u' = 0) →
        ∃ c : ℂ, u - c • e ∈
          LinearMap.ker (tri (T.tauZ (Complex.exp t)) (S3.G16.Zt T t (G.y t v + wOf vs a))) := he
  refine ⟨Submodule.Quotient.mk (Zi T t e), fun p hp x hx horth => ?_⟩
  obtain ⟨q', ⟨hq'i, hq'T⟩, rfl⟩ := hp
  obtain ⟨z₀, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z, hzT, e0⟩ := mk_T F z₀
  rw [e0] at hx horth ⊢
  have hq'T' : G.nu t v q' = 0 := hq'T
  have hzT' : G.nu t v z = 0 := hzT
  have hqzT : q' - z ∈ G.Ttan t v := by
    show G.nu t v (q' - z) = 0
    rw [← nuL_apply, map_sub, nuL_apply, nuL_apply, hq'T', hzT', sub_self]
  obtain ⟨c, hker⟩ := he' (S3.G16.Zt T t q') (Zt_mem_onList T t hq'i) (S3.G16.Zt T t z)
    (fromJ F PF a hgood hPF hzT hx) (fun u' hu' => by
      have hJ' := toJ F PF a hgood hPF hu'
      rw [← Zt_Zi T t u', ← Zt_sub, ← triZ, K1T F PF a hqzT (Zi T t u')]
      have sa : F.ωq ((1 + F.chartTri.Aa a) (Submodule.Quotient.mk (q' - z)))
          (Submodule.Quotient.mk (Zi T t u')) =
          F.ωq (Submodule.Quotient.mk (q' - z))
            ((1 + F.chartTri.Aa a) (Submodule.Quotient.mk (Zi T t u'))) := by
        rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply]
        exact congrArg _ (F.chartTri.saA a _ _)
      have h0 : F.ωq (Submodule.Quotient.mk (q' - z))
          ((1 + F.chartTri.Aa a) (Submodule.Quotient.mk (Zi T t u'))) = 0 :=
        horth _ (J_E F.chartTri a μ ψ hJ')
      rw [sa, h0, mul_zero])
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, F.mk_eq_iff]
  have h2 : Zi T t (S3.G16.Zt T t z - c • e) = z - c • Zi T t e := by
    rw [map_sub, map_smul, Zi_Zt]
  rw [← h2]
  exact ker_K F a hgood hker

end Circle.S45.Iso3

#print axioms Circle.S45.Iso3.orbitLines_of_gen
#print axioms Circle.S45.Iso3.toJ
#print axioms Circle.S45.Iso3.fromJ
