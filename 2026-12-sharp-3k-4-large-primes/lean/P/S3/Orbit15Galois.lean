import P.S3.OrbitInputs
import P.S3.OrdOneProof

/-!
# S3/Orbit15Galois — Galois conjugation permutes the eigenforms (B3.15, first step)

Source: w2-a6.tex l.921–923 (proof of Proposition `prop:w2-orbit`): "the joint eigenforms and their joint
multiplicities are defined over `K̄`, and `Gal` permutes them preserving multiplicities".

For an `EigenData` with all `d s ≥ 1` and a minor `J` with `det ω_J ≠ 0` (`|J| = rank ω`):
* `exists_sep`: a vector `h₀ ∈ H` separating all forms (`K = ℂ(z,x)` is infinite);
* `perm_at`: at a separating `h`, `σ(λ_s(h)) = λ_t(h)` with `d t = d s` (roots of
  `∏ (μ − λ_s(h))^{2 d_s} = det(μ ω_J − τ(h)_J)/det ω_J`, whose coefficients lie in `K`);
* `perm_global`: one `t` works for every `h ∈ H` (two good constants `c₁ ≠ c₂` in `h₀ + c h`, pigeonhole);
* `orbitSet`: the Galois orbit of an index; `isOrbit_orbitSet`, `d_orbitSet` (constant `d`),
  `active_orbit` (active sets of subspaces of `H` are unions of orbits), `orbit_symm`.
-/

open Circle

noncomputable section

namespace S3.O15

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-! ## generic: avoiding finitely many hyperplanes over an infinite field -/

/-- the set of constants `c` with `φ (h₀ + c • h) = 0` has at most one element when `φ h₀ ≠ 0` -/
theorem bad_subsingleton {F M N : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [NoZeroSMulDivisors F N] (φ : M →ₗ[F] N) (h₀ h : M) (hφ : φ h₀ ≠ 0 ∨ φ h ≠ 0) :
    {c : F | φ (h₀ + c • h) = 0}.Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  simp only [Set.mem_setOf_eq, map_add, map_smul] at hc₁ hc₂
  have h12 : (c₁ - c₂) • φ h = 0 := by
    have e : (c₁ - c₂) • φ h = (φ h₀ + c₁ • φ h) - (φ h₀ + c₂ • φ h) := by rw [sub_smul]; abel
    rw [e, hc₁, hc₂, sub_zero]
  rcases smul_eq_zero.1 h12 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    rw [h, smul_zero, add_zero] at hc₁
    rcases hφ with h' | h'
    · exact h' hc₁
    · exact h' h

theorem bad_finite {F M N ι : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [NoZeroSMulDivisors F N] (φ : ι → M →ₗ[F] N) (S : Finset ι) (h₀ h : M)
    (hφ : ∀ i ∈ S, φ i h₀ ≠ 0 ∨ φ i h ≠ 0) :
    {c : F | ∃ i ∈ S, φ i (h₀ + c • h) = 0}.Finite := by
  have : {c : F | ∃ i ∈ S, φ i (h₀ + c • h) = 0} = ⋃ i ∈ S, {c : F | φ i (h₀ + c • h) = 0} := by
    ext c; simp
  rw [this]
  exact Set.Finite.biUnion S.finite_toSet fun i hi => (bad_subsingleton (φ i) h₀ h (hφ i hi)).finite

/-- **a vector avoiding finitely many hyperplanes** of a subspace -/
theorem exists_forall_ne_zero {F M N ι : Type*} [Field F] [Infinite F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] [NoZeroSMulDivisors F N] [DecidableEq ι] (H : Submodule F M)
    (φ : ι → M →ₗ[F] N) (S : Finset ι) (hφ : ∀ i ∈ S, ∃ h ∈ H, φ i h ≠ 0) :
    ∃ h ∈ H, ∀ i ∈ S, φ i h ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, H.zero_mem, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨h, hH, hS⟩ := ih fun i hi => hφ i (Finset.mem_insert_of_mem hi)
    obtain ⟨hj', hjH, hjne⟩ := hφ j (Finset.mem_insert_self _ _)
    have hfin := bad_finite φ (insert j S) h hj' (fun i hi => by
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact Or.inr hjne
      · exact Or.inl (hS i hi))
    obtain ⟨c, -, hc⟩ := (Set.infinite_univ.diff hfin).nonempty
    refine ⟨h + c • hj', H.add_mem hH (H.smul_mem _ hjH), fun i hi hz => hc ⟨i, hi, hz⟩⟩

/-! ## the forms as `K`-linear maps on `K^D` -/

/-- `toBar` as a `K`-linear map -/
def toBarL : (Idx m₁ m₂ m₃ → K) →ₗ[K] (Idx m₁ m₂ m₃ → Kb) :=
  (Algebra.linearMap K Kb).compLeft _

theorem toBarL_apply (h : Idx m₁ m₂ m₃ → K) : toBarL h = toBar h := rfl

/-- `h ↦ λ_s(h)` as a `K`-linear map -/
def lamK {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) : (Idx m₁ m₂ m₃ → K) →ₗ[K] Kb :=
  ((ED.lam s).restrictScalars K).comp toBarL

theorem lamK_apply {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (h : Idx m₁ m₂ m₃ → K) :
    lamK ED s h = ED.lam s (toBar h) := rfl

/-- the generic point `x` -/
def xK : Idx m₁ m₂ m₃ → K := fun v => genPt (some v)

theorem lamK_x {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) : lamK ED s xK = 1 := ED.at_x s

/-- **a separating vector** -/
theorem exists_sep {T : Trio m₁ m₂ m₃} (ED : EigenData T) :
    ∃ h₀ ∈ Hgen T, ∀ s t, s ≠ t → ED.lam s (toBar h₀) ≠ ED.lam t (toBar h₀) := by
  classical
  have hinf : Infinite K := inferInstance
  set S : Finset (Fin ED.n × Fin ED.n) := Finset.univ.filter fun p => p.1 ≠ p.2
  obtain ⟨h, hH, hS⟩ := exists_forall_ne_zero (Hgen T) (fun p => lamK ED p.1 - lamK ED p.2) S
    (fun p hp => by
      obtain ⟨h, hh, hne⟩ := ED.distinct p.1 p.2 (Finset.mem_filter.1 hp).2
      exact ⟨h, hh, by simpa [lamK_apply, sub_eq_zero] using hne⟩)
  refine ⟨h, hH, fun s t hst he => hS (s, t) (by simp [S, hst]) ?_⟩
  simp [lamK_apply, he]

/-! ## the characteristic polynomial at a vector of `H` -/

/-- `∏_s (X − λ_s(h))^{2 d_s}` -/
def charP {T : Trio m₁ m₂ m₃} (ED : EigenData T) (h : Idx m₁ m₂ m₃ → K) : Polynomial Kb :=
  ∏ s, (Polynomial.X - Polynomial.C (ED.lam s (toBar h))) ^ (2 * ED.d s)

theorem toBar_sub_smul (μ : K) (h : Idx m₁ m₂ m₃ → K) :
    toBar (μ • xK - h) = (algebraMap K Kb μ) • toBar xK - toBar h := by
  rw [← toBarL_apply, map_sub, map_smul, toBarL_apply, toBarL_apply, algebraMap_smul]

/-- the value of `∏ (μ − λ_s(h))^{2d_s}` at `μ ∈ K` lies in `K` -/
theorem charP_eval_mem {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    {h : Idx m₁ m₂ m₃ → K} (hh : h ∈ Hgen T) (μ : K) :
    ∃ y : K, (charP ED h).eval (algebraMap K Kb μ) = algebraMap K Kb y := by
  have hw : μ • xK - h ∈ Hgen T := (Hgen T).sub_mem ((Hgen T).smul_mem _ (S45.x_mem_Hgen' T)) hh
  have hf := ED.factor J hJ _ hw
  have hlam : ∀ s, ED.lam s (toBar (μ • xK - h)) = algebraMap K Kb μ - ED.lam s (toBar h) := by
    intro s; rw [toBar_sub_smul, map_sub, map_smul, show ED.lam s (toBar xK) = 1 from ED.at_x s, smul_eq_mul, mul_one]
  simp only [hlam] at hf
  set A : Matrix J J K := Matrix.of fun a b : J => contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) (μ • xK - h) a.1 b.1
  set B : Matrix J J K := Matrix.of fun a b : J => omegaGen T a.1 b.1
  have hA : (Matrix.of fun a b : J => algebraMap K Kb
      (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) (μ • xK - h) a.1 b.1)).det = algebraMap K Kb A.det := by
    rw [RingHom.map_det]; rfl
  have hB : (Matrix.of fun a b : J => algebraMap K Kb (omegaGen T a.1 b.1)).det = algebraMap K Kb B.det := by
    rw [RingHom.map_det]; rfl
  rw [hA, hB] at hf
  refine ⟨A.det / B.det, ?_⟩
  have hB0 : algebraMap K Kb B.det ≠ 0 := (map_ne_zero _).2 hdet
  rw [map_div₀, hf, charP, Polynomial.eval_prod]
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  field_simp

/-- `σ` fixes `charP` -/
theorem charP_map {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    {h : Idx m₁ m₂ m₃ → K} (hh : h ∈ Hgen T) (σ : Kb ≃ₐ[K] Kb) :
    ∏ s, (Polynomial.X - Polynomial.C (σ (ED.lam s (toBar h)))) ^ (2 * ED.d s) = charP ED h := by
  have hmap : (charP ED h).map (σ : Kb →+* Kb) =
      ∏ s, (Polynomial.X - Polynomial.C (σ (ED.lam s (toBar h)))) ^ (2 * ED.d s) := by
    simp [charP, Polynomial.map_prod, Polynomial.map_pow]
  rw [← hmap]
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := Set.range (algebraMap K Kb))
  · rintro _ ⟨μ, rfl⟩
    simp only [Set.mem_setOf_eq]
    obtain ⟨y, hy⟩ := charP_eval_mem ED J hJ hdet hh μ
    have : Polynomial.eval (algebraMap K Kb μ) ((charP ED h).map (σ : Kb →+* Kb)) =
        σ ((charP ED h).eval (algebraMap K Kb μ)) := by
      have hx : algebraMap K Kb μ = σ (algebraMap K Kb μ) := (σ.commutes μ).symm
      rw [Polynomial.eval_map]
      conv_lhs => rw [hx]
      exact Polynomial.eval₂_at_apply (σ : Kb →+* Kb) _
    rw [this, hy, AlgEquiv.commutes]
  · exact Set.infinite_range_of_injective (algebraMap K Kb).injective

/-- multiplicity of a root in a product of distinct linear factors -/
theorem rootMult_prod {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq R] (b : ι → R)
    (hb : Function.Injective b) (e : ι → ℕ) (i : ι) :
    (∏ j, (Polynomial.X - Polynomial.C (b j)) ^ e j).rootMultiplicity (b i) = e i := by
  classical
  have hne : (∏ j, (Polynomial.X - Polynomial.C (b j)) ^ e j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [← Polynomial.count_roots, Polynomial.roots_prod _ _ hne, Multiset.count_bind]
  simp only [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.count_nsmul, Multiset.count_singleton]
  show ∑ x, (e x * if b i = b x then 1 else 0) = e i
  simp only [hb.eq_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]


/-! ## permutation of the forms -/

theorem lam_add_smul {T : Trio m₁ m₂ m₃} (ED : EigenData T) (u : Fin ED.n) (h₀ h : Idx m₁ m₂ m₃ → K) (c : K) :
    ED.lam u (toBar (h₀ + c • h)) = ED.lam u (toBar h₀) + algebraMap K Kb c * ED.lam u (toBar h) := by
  rw [← lamK_apply, map_add, map_smul, lamK_apply, lamK_apply, Algebra.smul_def]

/-- **at a separating vector**, `σ` maps the value of a form to the value of a form with the same `d` -/
theorem perm_at {T : Trio m₁ m₂ m₃} (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    {h : Idx m₁ m₂ m₃ → K} (hh : h ∈ Hgen T)
    (hsep : ∀ s t, s ≠ t → ED.lam s (toBar h) ≠ ED.lam t (toBar h)) (σ : Kb ≃ₐ[K] Kb) (s : Fin ED.n) :
    ∃ t, σ (ED.lam s (toBar h)) = ED.lam t (toBar h) ∧ ED.d t = ED.d s := by
  classical
  set a : Fin ED.n → Kb := fun t => ED.lam t (toBar h) with ha
  have hai : Function.Injective a := fun s t hst => by
    by_contra hne; exact hsep s t hne hst
  have hσa : Function.Injective (fun t => σ (a t)) := σ.injective.comp hai
  have hP := charP_map ED J hJ hdet hh σ
  have hroot : (charP ED h).eval (σ (a s)) = 0 := by
    rw [← hP, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    have : 2 * ED.d s ≠ 0 := by have := hd s; omega
    simp [a, zero_pow this]
  rw [charP, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨t, -, ht⟩ := hroot
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at ht
  have hst : σ (a s) = a t := sub_eq_zero.1 (pow_eq_zero_iff (by have := hd t; omega) |>.1 ht)
  refine ⟨t, hst, ?_⟩
  have h1 := rootMult_prod (fun u => σ (a u)) hσa (fun u => 2 * ED.d u) s
  have h2 := rootMult_prod a hai (fun u => 2 * ED.d u) t
  rw [hP, hst] at h1
  change (charP ED h).rootMultiplicity (a t) = 2 * ED.d t at h2
  omega

/-- **one permutation for all of `H`** -/
theorem perm_global {T : Trio m₁ m₂ m₃} (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (σ : Kb ≃ₐ[K] Kb) (s : Fin ED.n) :
    ∃ t, ED.d t = ED.d s ∧ ∀ h ∈ Hgen T, ED.lam t (toBar h) = σ (ED.lam s (toBar h)) := by
  classical
  obtain ⟨h₀, h₀H, hsep⟩ := exists_sep ED
  obtain ⟨t, ht, hdt⟩ := perm_at ED hd J hJ hdet h₀H hsep σ s
  refine ⟨t, hdt, fun h hh => ?_⟩
  set S : Finset (Fin ED.n × Fin ED.n) := Finset.univ.filter fun p => p.1 ≠ p.2
  set φ : Fin ED.n × Fin ED.n → (Idx m₁ m₂ m₃ → K) →ₗ[K] Kb := fun p => lamK ED p.1 - lamK ED p.2
  have hfin := bad_finite φ S h₀ h (fun p hp => Or.inl (by
    simpa [φ, lamK_apply, sub_eq_zero] using hsep p.1 p.2 (Finset.mem_filter.1 hp).2))
  set G : Set K := Set.univ \ {c : K | ∃ i ∈ S, φ i (h₀ + c • h) = 0}
  have hG : G.Infinite := Set.infinite_univ.diff hfin
  have hsepc : ∀ c ∈ G, ∀ u v, u ≠ v → ED.lam u (toBar (h₀ + c • h)) ≠ ED.lam v (toBar (h₀ + c • h)) := by
    intro c hc u v huv he
    apply hc.2
    exact ⟨(u, v), by simp [S, huv], by simp [φ, lamK_apply, he]⟩
  have hmem : ∀ c, h₀ + c • h ∈ Hgen T := fun c => (Hgen T).add_mem h₀H ((Hgen T).smul_mem _ hh)
  haveI : Nonempty (Fin ED.n) := ⟨s⟩
  choose! f hf using fun c (hc : c ∈ G) => perm_at ED hd J hJ hdet (hmem c) (hsepc c hc) σ s
  obtain ⟨c₁, hc₁, c₂, hc₂, hne, heq⟩ :=
    hG.exists_ne_map_eq_of_mapsTo (f := f) (Set.mapsTo_univ _ _) Set.finite_univ
  have e1 := (hf c₁ hc₁).1
  have e2 := (hf c₂ hc₂).1
  rw [heq] at e1
  set t' := f c₂
  rw [lam_add_smul, lam_add_smul, map_add, map_mul, AlgEquiv.commutes] at e1 e2
  have hne' : algebraMap K Kb c₁ - algebraMap K Kb c₂ ≠ 0 := by
    rw [sub_ne_zero]; exact fun h => hne ((algebraMap K Kb).injective h)
  have hB : σ (ED.lam s (toBar h)) = ED.lam t' (toBar h) := by
    have : (algebraMap K Kb c₁ - algebraMap K Kb c₂) * (σ (ED.lam s (toBar h)) - ED.lam t' (toBar h)) = 0 := by
      linear_combination e1 - e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hne')
  have hA : σ (ED.lam s (toBar h₀)) = ED.lam t' (toBar h₀) := by
    rw [hB] at e1; linear_combination e1
  have htt : t = t' := by
    by_contra hne2; exact hsep t t' hne2 (by rw [← ht, hA])
  rw [htt, hB]

/-! ## Galois orbits of indices -/

/-- the Galois orbit of an index -/
def orbitSet {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) : Set (Fin ED.n) :=
  {t | ∃ σ : Kb ≃ₐ[K] Kb, ∀ h ∈ Hgen T, ED.lam t (toBar h) = σ (ED.lam s (toBar h))}

theorem mem_orbitSet_self {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) : s ∈ orbitSet ED s :=
  ⟨AlgEquiv.refl, fun _ _ => rfl⟩

theorem orbit_symm {T : Trio m₁ m₂ m₃} {ED : EigenData T} {s t : Fin ED.n} (h : t ∈ orbitSet ED s) :
    s ∈ orbitSet ED t := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ.symm, fun h hh => by rw [hσ h hh, AlgEquiv.symm_apply_apply]⟩

theorem orbit_trans {T : Trio m₁ m₂ m₃} {ED : EigenData T} {s t u : Fin ED.n} (h1 : t ∈ orbitSet ED s)
    (h2 : u ∈ orbitSet ED t) : u ∈ orbitSet ED s := by
  obtain ⟨σ, hσ⟩ := h1
  obtain ⟨τ, hτ⟩ := h2
  exact ⟨σ.trans τ, fun h hh => by rw [hτ h hh, hσ h hh, AlgEquiv.trans_apply]⟩

theorem isOrbit_orbitSet {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) : ED.IsOrbit (orbitSet ED s) :=
  ⟨⟨s, mem_orbitSet_self ED s⟩, fun t ht t' ht' => orbit_trans (orbit_symm ht) ht'⟩

theorem eq_of_lam_eq {T : Trio m₁ m₂ m₃} (ED : EigenData T) {t t' : Fin ED.n}
    (h : ∀ h ∈ Hgen T, ED.lam t (toBar h) = ED.lam t' (toBar h)) : t = t' := by
  by_contra hne
  obtain ⟨h₀, hh₀, hne'⟩ := ED.distinct t t' hne
  exact hne' (h h₀ hh₀)

/-- `d` is constant on an orbit -/
theorem d_orbitSet {T : Trio m₁ m₂ m₃} (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    {s t : Fin ED.n} (ht : t ∈ orbitSet ED s) : ED.d t = ED.d s := by
  obtain ⟨σ, hσ⟩ := ht
  obtain ⟨t', hd', ht'⟩ := perm_global ED hd J hJ hdet σ s
  have : t = t' := eq_of_lam_eq ED fun h hh => by rw [hσ h hh, ht' h hh]
  rw [this, hd']

/-- active sets of subspaces of `H` are unions of orbits -/
theorem active_orbit {T : Trio m₁ m₂ m₃} (ED : EigenData T)
    {𝒰 : Submodule K (Idx m₁ m₂ m₃ → K)} (hU : 𝒰 ≤ Hgen T) {s t : Fin ED.n} (hs : s ∈ ED.active 𝒰)
    (ht : t ∈ orbitSet ED s) : t ∈ ED.active 𝒰 := by
  obtain ⟨Y, hY, hne⟩ := hs
  obtain ⟨σ, hσ⟩ := ht
  exact ⟨Y, hY, by rw [hσ Y (hU hY)]; exact fun h => hne (σ.injective (by rw [h, map_zero]))⟩

/-- the orbit as a `Finset` -/
def orbitFinset {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) : Finset (Fin ED.n) :=
  by classical exact Finset.univ.filter (· ∈ orbitSet ED s)

theorem coe_orbitFinset {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) :
    (↑(orbitFinset ED s) : Set (Fin ED.n)) = orbitSet ED s := by
  ext t; simp [orbitFinset]

end S3.O15
