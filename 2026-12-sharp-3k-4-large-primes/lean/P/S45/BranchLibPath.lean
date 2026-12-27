import P.S45.BranchLibLift
import P.S45.BranchLibGen
import P.S45.Chart4Loop

/-!
# S45/BranchLibPath — continuation of branches along paths: proof of `PathBranch`

`BranchLib.Model.exists_point`: every ring map `φ₀` on `ℂ[X, f]` over a point `q` with `d(q) e(q) ≠ 0` is the
evaluation at `(q, G_i(q, t) / d(q))` for a root `t` of `m_q`. `BranchLib.path_branch`: with `c = a d e`, the root
continues along every path avoiding `{c = 0}` (`exists_root_path`), hence `φ₀` does.
`pathBranch`: the library statement `PathBranch` of `Chart4Loop`, verbatim.
-/

open MvPolynomial Topology

noncomputable section

namespace Circle

namespace S45

namespace BranchLib

open AlgBranch

variable {σ : Type*} {L : Type*} [Field L] [Algebra (MvPolynomial σ ℂ) L] [Algebra ℂ L]
  {k : ℕ} {f : Fin k → L}

/-- a ring map which kills the kernel of `g` descends to the range of `g` -/
theorem exists_desc {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C]
    (g : A →ₐ[ℂ] B) (h : A →ₐ[ℂ] C) (hk : ∀ P, g P = 0 → h P = 0) :
    ∃ φ : g.range →ₐ[ℂ] C, ∀ P, φ (g.rangeRestrict P) = h P := by
  have hk' : ∀ P ∈ RingHom.ker (g : A →+* B), h P = 0 := fun P hP => hk P (RingHom.mem_ker.1 hP)
  refine ⟨(Ideal.Quotient.liftₐ _ h hk').comp (Ideal.quotientKerEquivRange g).symm.toAlgHom, fun P => ?_⟩
  have h1 : (Ideal.quotientKerEquivRange g).symm (g.rangeRestrict P) = Ideal.Quotient.mk _ P := by
    rw [AlgEquiv.symm_apply_eq]; exact Subtype.ext rfl
  show (Ideal.Quotient.liftₐ _ h hk') ((Ideal.quotientKerEquivRange g).symm _) = _
  rw [h1]
  rfl

/-- the coordinates lie in `ℂ[X, f]` -/
theorem coord_mem (f : Fin k → L) (o : σ) : algebraMap (MvPolynomial σ ℂ) L (X o) ∈ (evL (σ := σ) f).range :=
  ⟨X (Sum.inl o), by simp⟩

/-- the map `A → ℂ[X, f]` -/
def iotaA (f : Fin k → L) : MvPolynomial σ ℂ →ₐ[ℂ] (evL (σ := σ) f).range :=
  (evL (σ := σ) f).rangeRestrict.comp (rename Sum.inl)

theorem coe_iotaA [IsScalarTower ℂ (MvPolynomial σ ℂ) L] (a : MvPolynomial σ ℂ) :
    ((iotaA (σ := σ) f a : (evL (σ := σ) f).range) : L) = algebraMap (MvPolynomial σ ℂ) L a := evL_inl f a

theorem hom_iotaA (φ : (evL (σ := σ) f).range →ₐ[ℂ] ℂ) {q : σ → ℂ}
    (hφ : ∀ o, φ ⟨algebraMap (MvPolynomial σ ℂ) L (X o), coord_mem f o⟩ = q o) (a : MvPolynomial σ ℂ) :
    φ (iotaA f a) = eval q a := by
  have : φ.comp (iotaA f) = aeval q := by
    ext o
    rw [AlgHom.comp_apply, aeval_X, ← hφ o]
    congr 1
    exact Subtype.ext (by simp [iotaA])
  exact congrArg (fun h => h a) this

/-- two ring maps on `ℂ[X, f]` with the values `u` are the evaluation at `u` -/
theorem hom_eq_eval (φ : (evL (σ := σ) f).range →ₐ[ℂ] ℂ) {q : σ → ℂ} {y : Fin k → ℂ}
    (hφ : ∀ o, φ ⟨algebraMap (MvPolynomial σ ℂ) L (X o), coord_mem f o⟩ = q o)
    (hf : ∀ i, φ ((evL (σ := σ) f).rangeRestrict (X (Sum.inr i))) = y i) (P : MvPolynomial (σ ⊕ Fin k) ℂ) :
    φ ((evL (σ := σ) f).rangeRestrict P) = eval (Sum.elim q y) P := by
  have : φ.comp (evL (σ := σ) f).rangeRestrict = aeval (Sum.elim q y) := by
    ext o
    rw [AlgHom.comp_apply, aeval_X]
    rcases o with o | i
    · rw [Sum.elim_inl, ← hφ o]
      congr 1
      exact Subtype.ext (by simp)
    · exact hf i
  exact congrArg (fun h => h P) this

namespace Model

variable (M : Model (σ := σ) f)

/-- the ring map of a point of the model -/
theorem exists_hom [IsScalarTower ℂ (MvPolynomial σ ℂ) L] {q : σ → ℂ} {t : ℂ} (ht : M.m.eval₂ (eval q) t = 0)
    (hd : eval q M.d ≠ 0) : ∃ φ : (evL (σ := σ) f).range →ₐ[ℂ] ℂ,
      ∀ P, φ ((evL (σ := σ) f).rangeRestrict P) = eval (Sum.elim q (M.F q t)) P :=
  exists_desc (evL f) (aeval (Sum.elim q (M.F q t))) fun P hP => M.eval_rel ht hd P hP

/-- **every ring map on `ℂ[X, f]` over a point with `d, e ≠ 0` is a point of the model** -/
theorem exists_point [IsScalarTower ℂ (MvPolynomial σ ℂ) L] (φ : (evL (σ := σ) f).range →ₐ[ℂ] ℂ) {q : σ → ℂ}
    (hφ : ∀ o, φ ⟨algebraMap (MvPolynomial σ ℂ) L (X o), coord_mem f o⟩ = q o)
    (hd : eval q M.d ≠ 0) (he : eval q M.e ≠ 0) :
    ∃ t, M.m.eval₂ (eval q) t = 0 ∧
      ∀ P, φ ((evL (σ := σ) f).rangeRestrict P) = eval (Sum.elim q (M.F q t)) P := by
  set u := (evL (σ := σ) f).rangeRestrict M.Q
  set t := φ u / eval q M.e with ht
  have hu : (u : L) = algebraMap (MvPolynomial σ ℂ) L M.e * M.θ := M.hQ.symm
  have hut : φ u = eval q M.e * t := by rw [ht]; field_simp
  -- values of `g(θ)`, denominators cleared
  have key : ∀ g : Polynomial (MvPolynomial σ ℂ), ∃ s : (evL (σ := σ) f).range,
      (s : L) = algebraMap (MvPolynomial σ ℂ) L M.e ^ g.natDegree * Polynomial.aeval M.θ g ∧
      φ s = eval q M.e ^ g.natDegree * g.eval₂ (eval q) t := fun g => by
    refine ⟨(Polynomial.scaleRoots g M.e).eval₂ (iotaA f).toRingHom u, ?_, ?_⟩
    · have h1 := Polynomial.hom_eval₂ (Polynomial.scaleRoots g M.e) (iotaA f).toRingHom
        (evL (σ := σ) f).range.val.toRingHom u
      have h2 : ((evL (σ := σ) f).range.val.toRingHom).comp (iotaA f).toRingHom =
          algebraMap (MvPolynomial σ ℂ) L := RingHom.ext fun a => coe_iotaA a
      rw [h2] at h1
      refine h1.trans ?_
      show Polynomial.eval₂ _ (u : L) _ = _
      rw [hu, Polynomial.scaleRoots_eval₂_mul]
      rfl
    · have h1 := Polynomial.hom_eval₂ (Polynomial.scaleRoots g M.e) (iotaA f).toRingHom φ.toRingHom u
      have h2 : (φ.toRingHom).comp (iotaA f).toRingHom = eval q := RingHom.ext fun a => hom_iotaA φ hφ a
      rw [h2] at h1
      refine h1.trans ?_
      show Polynomial.eval₂ _ (φ u) _ = _
      rw [hut, Polynomial.scaleRoots_eval₂_mul]
  refine ⟨t, ?_, hom_eq_eval φ hφ fun i => ?_⟩
  · obtain ⟨s, h1, h2⟩ := key M.m
    rw [M.root, mul_zero] at h1
    have h3 : s = 0 := Subtype.ext h1
    rw [h3, map_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ he)
  · obtain ⟨s, h1, h2⟩ := key (M.G i)
    have h3 : s = iotaA f (M.e ^ (M.G i).natDegree * M.d) * (evL (σ := σ) f).rangeRestrict (X (Sum.inr i)) := by
      refine Subtype.ext ?_
      rw [h1, ← M.hG i]
      show _ = ((iotaA f _ : (evL (σ := σ) f).range) : L) * evL f (X (Sum.inr i))
      rw [coe_iotaA, map_mul, map_pow, evL, aeval_X, Sum.elim_inr, mul_assoc]
    rw [h3, map_mul, hom_iotaA φ hφ, map_mul, map_pow, mul_assoc] at h2
    have h4 := mul_left_cancel₀ (pow_ne_zero _ he) h2
    rw [F, ← h4]
    field_simp

end Model

/-- **continuation of branches along paths** (general form) -/
theorem path_branch [Fintype σ] {K : Type*} [Field K] [Algebra (MvPolynomial σ ℂ) K]
    [IsFractionRing (MvPolynomial σ ℂ) K] [Algebra K L] [IsScalarTower (MvPolynomial σ ℂ) K L]
    [Algebra.IsAlgebraic K L] [IsScalarTower ℂ (MvPolynomial σ ℂ) L] (f : Fin k → L) :
    ∃ c : MvPolynomial σ ℂ, c ≠ 0 ∧ ∀ γ : ℝ → (σ → ℂ), Continuous γ →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, eval (γ s) c ≠ 0) → ∀ φ₀ : (evL (σ := σ) f).range →ₐ[ℂ] ℂ,
        (∀ o, φ₀ ⟨algebraMap (MvPolynomial σ ℂ) L (X o), coord_mem f o⟩ = γ 0 o) →
        ∃ φ : ℝ → ((evL (σ := σ) f).range →ₐ[ℂ] ℂ), φ 0 = φ₀ ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ o, φ s ⟨algebraMap (MvPolynomial σ ℂ) L (X o), coord_mem f o⟩ = γ s o) ∧
          ∀ r, ContinuousOn (fun s => φ s r) (Set.Icc 0 1) := by
  obtain ⟨M⟩ := exists_model (σ := σ) (K := K) f
  refine ⟨M.a * M.d * M.e, mul_ne_zero (mul_ne_zero M.a_ne M.d_ne) M.e_ne, fun γ hγ hc φ₀ hφ₀ => ?_⟩
  have ha : ∀ s ∈ Set.Icc (0 : ℝ) 1, eval (γ s) M.a ≠ 0 := fun s hs h => hc s hs (by simp [h])
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, eval (γ s) M.d ≠ 0 := fun s hs h => hc s hs (by simp [h])
  have he : ∀ s ∈ Set.Icc (0 : ℝ) 1, eval (γ s) M.e ≠ 0 := fun s hs h => hc s hs (by simp [h])
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨t₀, ht₀, hP₀⟩ := M.exists_point φ₀ hφ₀ (hd 0 h01) (he 0 h01)
  obtain ⟨Θ, hΘc, hΘ0, hΘ⟩ := exists_root_path M.monic (γ := fun x : unitInterval => γ x)
    (hγ.comp continuous_subtypeVal) (fun x t ht => M.simple ht (ha x x.2)) t₀ ht₀
  let pr : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have hpr : ∀ s ∈ Set.Icc (0 : ℝ) 1, ((pr s : unitInterval) : ℝ) = s := fun s hs => by
    simp only [pr, Set.projIcc_of_mem zero_le_one hs]
  choose φ hφ using fun s : ℝ => M.exists_hom (hΘ (pr s)) (hd _ (pr s).2)
  have hsurj := (evL (σ := σ) f).rangeRestrict_surjective
  have hp0 : pr 0 = 0 := Subtype.ext (hpr 0 h01)
  refine ⟨φ, ?_, fun s hs o => ?_, fun r => ?_⟩
  · refine AlgHom.ext fun r => ?_
    obtain ⟨P, rfl⟩ := hsurj r
    rw [hφ, hP₀, hp0, hΘ0]
    rfl
  · have h1 := hφ s (X (Sum.inl o))
    rw [eval_X, Sum.elim_inl, hpr s hs] at h1
    rw [← h1]
    congr 1
    exact Subtype.ext (by simp)
  · obtain ⟨P, rfl⟩ := hsurj r
    simp only [hφ]
    refine Continuous.continuousOn ?_
    have hprc : Continuous pr := continuous_projIcc
    have hγ' : Continuous fun s : ℝ => γ (pr s) := hγ.comp (continuous_subtypeVal.comp hprc)
    refine ((contDiff_eval P (n := 0)).continuous).comp (continuous_pi fun o => ?_)
    rcases o with o | i
    · exact (continuous_apply o).comp hγ'
    · have h1 : Continuous fun u : (σ → ℂ) × ℂ => (M.G i).eval₂ (eval u.1) u.2 :=
        (contDiff_eval₂ (M.G i) (n := 0)).continuous
      have h2 : Continuous fun s : ℝ => (γ (pr s), Θ (pr s)) := hγ'.prodMk (hΘc.comp hprc)
      have h3 : Continuous fun q : σ → ℂ => eval q M.d := (contDiff_eval M.d (n := 0)).continuous
      exact (h1.comp h2).div (h3.comp hγ') fun s => hd _ (pr s).2

end BranchLib

/-- **`PathBranch` holds** for all list sizes -/
theorem pathBranch (m₁ m₂ m₃ : ℕ) : PathBranch m₁ m₂ m₃ := fun _ f =>
  BranchLib.path_branch (K := Kzx m₁ m₂ m₃) f

end S45

end Circle
