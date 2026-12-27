import P.S45.TanGraphStmt
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# S45/TanGraphZero — the library input `ZeroSetDense`, proved

`zeroSetDense : ZeroSetDense`: for relatively prime `F, E ∈ ℂ[X_σ]` (`σ` finite), every zero of `F` is a limit
of zeros of `F` at which `E ≠ 0`.

Proof (elementary; no dimension theory). Let `F(x) = 0`, `F ≠ 0`, `N = deg F ≥ 1`, and choose `d` with
`F_N(d) ≠ 0` (`F_N` the top homogeneous part). Put `Θ_d : ℂ[Y] → ℂ[Y][s]`, `Y_i ↦ Y_i + s d_i`.
* `Θ_d F` has degree `N` in `s` and leading coefficient the constant `F_N(d)` (`theta_coeff`).
* `Θ_d` extends to an automorphism of `ℂ[Y][s]` (`s ↦ s`), so `Θ_d F, Θ_d E` are relatively prime there.
* Gauss (`ℂ[Y]` integrally closed, `Θ_d F` monic up to a constant): they are coprime over `ℂ(Y)[s]`; clearing
  denominators, `A Θ_dF + B Θ_dE = r` with `0 ≠ r ∈ ℂ[Y]` (`exists_bezout`).
* For `y` near `x`, `F(y + s d) = F_N(d) ∏ (s − s_i)` has a root `s_i` with `|s_i|^N ≤ |F(y)| / |F_N(d)|`, small.
  If `E(y + s_i d) = 0` for all such `y`, then `r(y) = 0` on an open set, so `r = 0`.
-/

open MvPolynomial Polynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace TG

namespace ZD

variable {σ : Type} [Fintype σ]

local notation "R" => MvPolynomial σ ℂ

/-- `Θ_d : Y_i ↦ Y_i + s d_i` -/
def theta (d : σ → ℂ) : R →+* R[X] :=
  MvPolynomial.eval₂Hom ((Polynomial.C).comp (MvPolynomial.C))
    fun i => Polynomial.C (MvPolynomial.X i) + Polynomial.X * Polynomial.C (MvPolynomial.C (d i))

theorem theta_C (d : σ → ℂ) (c : ℂ) : theta d (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simp [theta]

theorem theta_X (d : σ → ℂ) (i : σ) :
    theta d (MvPolynomial.X i) =
      Polynomial.C (MvPolynomial.X i) + Polynomial.X * Polynomial.C (MvPolynomial.C (d i)) := by
  simp [theta]

/-- evaluating `Θ_d P` at `(y, s)` gives `P(y + s d)` -/
theorem eval₂_theta (d y : σ → ℂ) (s : ℂ) (P : R) :
    (theta d P).eval₂ (MvPolynomial.eval y) s = MvPolynomial.eval (y + s • d) P := by
  have : (Polynomial.eval₂RingHom (MvPolynomial.eval y) s).comp (theta d) =
      MvPolynomial.eval (y + s • d) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [theta]
    · intro i
      simp only [RingHom.comp_apply, theta_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
        Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      try ring
  exact congrArg (fun f : R →+* ℂ => f P) this

theorem coeff_mul_of_le {A : Type*} [CommRing A] {p q : A[X]} {a b : ℕ} (hp : p.natDegree ≤ a)
    (hq : q.natDegree ≤ b) : (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rcases lt_trichotomy i a with h | h | h
    · have : b < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq this), mul_zero]
    · exact absurd (Prod.ext h (by simp at hij; omega)) hne
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h), zero_mul]
  · intro h; exact absurd (Finset.mem_antidiagonal.2 (rfl : a + b = a + b)) h

theorem coeff_prod_of_le {A ι : Type*} [CommRing A] (s : Finset ι) (f : ι → A[X]) (n : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨natDegree_mul_le_of_le ha' h1, by rw [coeff_mul_of_le ha' h1, h2]⟩

theorem natDegree_lin_le (a b : R) :
    (Polynomial.C a + Polynomial.X * Polynomial.C b).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine (natDegree_mul_le).trans ?_
  simp

theorem coeff_lin_one (a b : R) : (Polynomial.C a + Polynomial.X * Polynomial.C b).coeff 1 = b := by
  simp [Polynomial.coeff_X_mul]

/-- `Θ_d` of a monomial: degree at most `|m|`, coefficient of `s^{|m|}` the value at `d` -/
theorem theta_monomial (d : σ → ℂ) (m : σ →₀ ℕ) (c : ℂ) :
    (theta d (monomial m c)).natDegree ≤ m.degree ∧
      (theta d (monomial m c)).coeff m.degree =
        MvPolynomial.C (MvPolynomial.eval d (monomial m c)) := by
  classical
  have hθ : theta d (monomial m c) = Polynomial.C (MvPolynomial.C c) *
      ∏ i ∈ m.support, (Polynomial.C (MvPolynomial.X i) +
        Polynomial.X * Polynomial.C (MvPolynomial.C (d i))) ^ m i := by
    simp [theta, eval₂Hom_monomial, Finsupp.prod]
  have hdeg : ∀ i ∈ m.support, ((Polynomial.C (MvPolynomial.X i) +
      Polynomial.X * Polynomial.C (MvPolynomial.C (d i))) ^ m i).natDegree ≤ m i := by
    intro i _
    refine natDegree_pow_le.trans ?_
    have := natDegree_lin_le (MvPolynomial.X i) (MvPolynomial.C (d i) : R)
    calc m i * _ ≤ m i * 1 := Nat.mul_le_mul_left _ this
      _ = m i := mul_one _
  have hdegm : m.degree = ∑ i ∈ m.support, m i := rfl
  obtain ⟨hp1, hp2⟩ := coeff_prod_of_le m.support _ _ hdeg
  rw [hθ]
  constructor
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [hdegm]; exact hp1
  · rw [Polynomial.coeff_C_mul, hdegm, hp2]
    simp only [MvPolynomial.eval_monomial, Finsupp.prod, map_mul, map_prod, map_pow]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 := coeff_pow_of_natDegree_le (m := m i) (natDegree_lin_le (MvPolynomial.X i)
      (MvPolynomial.C (d i) : R))
    rw [mul_one] at h1
    rw [h1, coeff_lin_one]

/-- `Θ_d P` has degree at most `deg P` in `s`, with top coefficient `P_top(d)` -/
theorem theta_top (d : σ → ℂ) (P : R) :
    (theta d P).natDegree ≤ P.totalDegree ∧
      (theta d P).coeff P.totalDegree =
        MvPolynomial.C (MvPolynomial.eval d (homogeneousComponent P.totalDegree P)) := by
  classical
  set N := P.totalDegree
  have hsum : theta d P = ∑ m ∈ P.support, theta d (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hle : ∀ m ∈ P.support, m.degree ≤ N := fun m hm => le_totalDegree hm
  constructor
  · rw [hsum]
    refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (theta_monomial d m _).1.trans (hle m hm)
  · rw [hsum, Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    split_ifs with h
    · rw [← h]; exact (theta_monomial d m _).2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
      exact lt_of_le_of_lt (theta_monomial d m _).1 (lt_of_le_of_ne (hle m hm) h)

/-- a direction where the top homogeneous part does not vanish -/
theorem exists_dir {P : R} (hP : P ≠ 0) :
    ∃ d : σ → ℂ, MvPolynomial.eval d (homogeneousComponent P.totalDegree P) ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  have h0 : homogeneousComponent P.totalDegree P = 0 :=
    MvPolynomial.funext fun x => by rw [h x, map_zero]
  obtain ⟨m, hm, hmd⟩ := Finset.exists_max_image P.support (fun m => m.degree)
    (MvPolynomial.support_nonempty.2 hP)
  have hdeg : m.degree = P.totalDegree := by
    refine le_antisymm (le_totalDegree hm) ?_
    rw [totalDegree]
    exact Finset.sup_le fun m' hm' => hmd m' hm'
  have := congrArg (fun q : R => q.coeff m) h0
  simp only [coeff_homogeneousComponent, if_pos hdeg] at this
  exact (MvPolynomial.mem_support_iff.1 hm) (by simpa using this)

/-! ## the automorphism `Y ↦ Y + s d`, `s ↦ s` of `ℂ[Y][s]` -/

/-- `Φ_d` on `ℂ[Y][s]` -/
def phi (d : σ → ℂ) : R[X] →+* R[X] := Polynomial.eval₂RingHom (theta d) Polynomial.X

theorem phi_C (d : σ → ℂ) (a : R) : phi d (Polynomial.C a) = theta d a := by simp [phi]

theorem phi_comp (d : σ → ℂ) : (phi (-d)).comp (phi d) = RingHom.id _ := by
  apply Polynomial.ringHom_ext'
  · apply MvPolynomial.ringHom_ext
    · intro c; simp [phi, theta]
    · intro i
      simp only [RingHom.comp_apply, RingHom.id_apply, phi_C, theta_X, map_add, map_mul,
        Polynomial.eval₂_X, phi, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Pi.neg_apply,
        map_neg, theta_C]
      ring
  · simp [phi]

/-- `Φ_d` as a ring automorphism -/
def phiEquiv (d : σ → ℂ) : R[X] ≃+* R[X] :=
  RingEquiv.ofRingHom (phi d) (phi (-d)) (by simpa using phi_comp (-d)) (phi_comp d)

theorem isRelPrime_map_equiv {A : Type*} [CommRing A] (e : A ≃+* A) {a b : A} (h : IsRelPrime a b) :
    IsRelPrime (e a) (e b) := by
  intro k hka hkb
  have h1 : e.symm k ∣ a := by simpa using map_dvd e.symm hka
  have h2 : e.symm k ∣ b := by simpa using map_dvd e.symm hkb
  simpa using (h h1 h2).map e

theorem isRelPrime_C {a b : R} (ha : a ≠ 0) (h : IsRelPrime a b) :
    IsRelPrime (Polynomial.C a) (Polynomial.C b) := by
  intro k hka hkb
  have hk0 : k.natDegree = 0 := by
    have := natDegree_le_of_dvd hka (by simpa using ha)
    simpa using this
  rw [Polynomial.eq_C_of_natDegree_eq_zero hk0] at hka hkb ⊢
  have h1 : k.coeff 0 ∣ a := by simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).1 hka 0
  have h2 : k.coeff 0 ∣ b := by simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).1 hkb 0
  exact (h h1 h2).map Polynomial.C

/-- coprimality survives `Θ_d` -/
theorem isRelPrime_theta (d : σ → ℂ) {F E : R} (hF : F ≠ 0) (h : IsRelPrime F E) :
    IsRelPrime (theta d F) (theta d E) := by
  have := isRelPrime_map_equiv (phiEquiv d) (isRelPrime_C hF h)
  simpa [phiEquiv, phi_C] using this

/-! ## Bezout with cleared denominators -/

/-- **Gauss**: a monic `G` relatively prime to `E'` in `ℂ[Y][s]` gives `A G + B E' = r ≠ 0` in `ℂ[Y]` -/
theorem exists_bezout_K (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] {G E' : R[X]}
    (hG : G.Monic) (h : IsRelPrime G E') :
    ∃ r : R, r ≠ 0 ∧ ∃ A B : R[X], A * G + B * E' = Polynomial.C r := by
  classical
  have hφ : Function.Injective (algebraMap R K) := IsFractionRing.injective R _
  have hcop : IsCoprime (G.map (algebraMap R K))
      (E'.map (algebraMap R K)) := by
    refine IsRelPrime.isCoprime ?_
    intro k hk1 hk2
    have hGm : G.map (algebraMap R K) ≠ 0 := (hG.map _).ne_zero
    have hk0 : k ≠ 0 := ne_zero_of_dvd_ne_zero hGm hk1
    obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hG hk1
    have hlc : k.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hk0
    have hg'k : g'.map (algebraMap R K) = k * Polynomial.C k.leadingCoeff⁻¹ := by
      calc g'.map (algebraMap R K)
          = g'.map (algebraMap R K) * Polynomial.C k.leadingCoeff *
              Polynomial.C k.leadingCoeff⁻¹ := by
            rw [mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hlc, Polynomial.C_1, mul_one]
        _ = k * Polynomial.C k.leadingCoeff⁻¹ := by rw [hg']
    have hg'm : (g'.map (algebraMap R K)).Monic := by
      rw [hg'k]; exact monic_mul_leadingCoeff_inv hk0
    have hg'mon : g'.Monic := by
      rw [Polynomial.Monic, ← hφ.eq_iff, ← Polynomial.leadingCoeff_map_of_injective hφ, map_one]
      exact hg'm
    have hdk : g'.map (algebraMap R K) ∣ k := ⟨Polynomial.C k.leadingCoeff, hg'.symm⟩
    have h1 : g' ∣ G := hG.dvd_of_fraction_map_dvd_fraction_map hg'mon (hdk.trans hk1)
    have h2 : g' ∣ E' := by
      have hdE : g'.map (algebraMap R K) ∣ E'.map (algebraMap R K) :=
        hdk.trans hk2
      have hsplit := Polynomial.modByMonic_add_div E' g'
      have hmod : g'.map (algebraMap R K) ∣
          (E' %ₘ g').map (algebraMap R K) := by
        have : (E' %ₘ g').map (algebraMap R K) =
            E'.map (algebraMap R K) - g'.map (algebraMap R K) *
              (E' /ₘ g').map (algebraMap R K) := by
          rw [← Polynomial.map_mul, ← Polynomial.map_sub, eq_sub_iff_add_eq.2 hsplit]
        rw [this]; exact dvd_sub hdE (dvd_mul_right _ _)
      have hdeg : ((E' %ₘ g').map (algebraMap R K)).degree <
          (g'.map (algebraMap R K)).degree := by
        rw [Polynomial.degree_map_eq_of_injective hφ, Polynomial.degree_map_eq_of_injective hφ]
        exact Polynomial.degree_modByMonic_lt _ hg'mon
      have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt hmod hdeg
      have h00 : E' %ₘ g' = 0 :=
        Polynomial.map_injective _ hφ (by rw [h0, Polynomial.map_zero])
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hg'mon).1 h00
    have hu : g' = 1 := hg'mon.isUnit_iff.1 (h h1 h2)
    rw [hu, Polynomial.map_one] at hg'k
    exact IsUnit.of_mul_eq_one _ hg'k.symm
  obtain ⟨A', B', hAB⟩ := hcop
  obtain ⟨b₁, hb₁, h₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) A'
  obtain ⟨b₂, hb₂, h₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) B'
  refine ⟨b₁ * b₂, mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂),
    Polynomial.C b₂ * IsLocalization.integerNormalization (nonZeroDivisors R) A',
    Polynomial.C b₁ * IsLocalization.integerNormalization (nonZeroDivisors R) B', ?_⟩
  apply Polynomial.map_injective _ hφ
  have hs : ∀ (b : R) (q : K[X]),
      b • q = Polynomial.C (algebraMap R K b) * q := by
    intro b q
    rw [Algebra.smul_def, Polynomial.algebraMap_apply]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, h₁, h₂, hs]
  calc Polynomial.C (algebraMap R K b₂) *
          (Polynomial.C (algebraMap R K b₁) * A') *
          G.map (algebraMap R K) +
        Polynomial.C (algebraMap R K b₁) *
          (Polynomial.C (algebraMap R K b₂) * B') *
          E'.map (algebraMap R K)
      = Polynomial.C (algebraMap R K (b₁ * b₂)) *
          (A' * G.map (algebraMap R K) + B' * E'.map (algebraMap R K)) := by
        rw [map_mul, Polynomial.C_mul]; ring
    _ = Polynomial.C (algebraMap R K (b₁ * b₂)) := by rw [hAB, mul_one]

theorem exists_bezout {G E' : R[X]} (hG : G.Monic) (h : IsRelPrime G E') :
    ∃ r : R, r ≠ 0 ∧ ∃ A B : R[X], A * G + B * E' = Polynomial.C r :=
  exists_bezout_K (FractionRing R) hG h

/-! ## a small root -/

theorem norm_pow_le_prod (s : Multiset ℂ) (a : ℂ) (h : ∀ x ∈ s, ‖a‖ ≤ ‖x‖) :
    ‖a‖ ^ Multiset.card s ≤ ‖(s.map fun x => -x).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_neg,
      mul_comm ‖b‖]
    exact mul_le_mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)) (h b (Multiset.mem_cons_self b s))
      (norm_nonneg _) (norm_nonneg _)

/-- a polynomial of degree `N ≥ 1` with leading coefficient `c` has a root `s` with `|s|^N |c| ≤ |g(0)|` -/
theorem exists_small_root {g : ℂ[X]} {N : ℕ} (hN : 1 ≤ N) (hdeg : g.natDegree = N) :
    ∃ s : ℂ, g.eval s = 0 ∧ ‖s‖ ^ N * ‖g.leadingCoeff‖ ≤ ‖g.eval 0‖ := by
  classical
  have hcard : Multiset.card g.roots = g.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hne : g.roots ≠ 0 := by
    intro h; rw [h, Multiset.card_zero, hdeg] at hcard; omega
  obtain ⟨a, ha, hmin⟩ := Multiset.exists_min_image (fun x : ℂ => ‖x‖) hne
  refine ⟨a, (Polynomial.mem_roots'.1 ha).2, ?_⟩
  have h0 : g.eval 0 = g.leadingCoeff * (g.roots.map fun x => -x).prod := by
    conv_lhs => rw [← hfac]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    rw [show (Polynomial.eval 0 ∘ fun a => Polynomial.X - Polynomial.C a) = fun x : ℂ => -x from
      funext fun x => by simp]
  rw [h0, norm_mul, mul_comm ‖g.leadingCoeff‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have := norm_pow_le_prod g.roots a hmin
  rwa [hcard, hdeg] at this

/-- a polynomial over `ℂ` vanishing on a nonempty open set is zero -/
theorem eq_zero_of_open' {V : Set (σ → ℂ)} (hV : IsOpen V) (hne : V.Nonempty) {f : R}
    (h : ∀ y ∈ V, MvPolynomial.eval y f = 0) : f = 0 := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV y₀ hy₀
  refine funext_set (fun i => Metric.ball (y₀ i) ε) (fun i => ?_) fun y hy => ?_
  · exact infinite_of_mem_nhds (y₀ i) (Metric.ball_mem_nhds _ hε)
  · rw [map_zero]
    refine h y (hb ?_)
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    exact fun i => hy i (Set.mem_univ i)

end ZD

open ZD in
/-- **`ZeroSetDense`, proved** -/
theorem zeroSetDense : ZeroSetDense := by
  intro σ _ F E hrel x hx ε hε
  classical
  by_cases hF : F = 0
  · have hE : IsUnit E := hrel (by rw [hF]; exact dvd_zero E) dvd_rfl
    obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hE
    refine ⟨x, by rw [dist_self]; exact hε, by rw [hF, map_zero], ?_⟩
    rw [MvPolynomial.eval_C]; exact hc.ne_zero
  obtain ⟨d, hd⟩ := exists_dir hF
  set N := F.totalDegree with hNdef
  set c₀ := MvPolynomial.eval d (homogeneousComponent N F) with hc₀
  have hN : 1 ≤ N := by
    by_contra h0
    have h00 : F.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at h00
    rw [h00, MvPolynomial.eval_C] at hx
    exact hF (by rw [h00, hx, map_zero])
  obtain ⟨hG1, hG2⟩ := theta_top d F
  set G := theta d F with hG
  have hGc : G.coeff N ≠ 0 := by
    rw [hG2]; exact fun h => hd (MvPolynomial.C_injective σ ℂ (by rw [h, map_zero]))
  have hGdeg : G.natDegree = N := natDegree_eq_of_le_of_coeff_ne_zero hG1 hGc
  have hGlc : G.leadingCoeff = MvPolynomial.C c₀ := by
    rw [Polynomial.leadingCoeff, hGdeg, hG2]
  set G' := Polynomial.C (MvPolynomial.C c₀⁻¹) * G with hG'
  have hG'm : G'.Monic := by
    refine monic_C_mul_of_mul_leadingCoeff_eq_one ?_
    rw [hGlc, ← map_mul, inv_mul_cancel₀ hd, map_one]
  have hrel' : IsRelPrime G' (theta d E) := by
    intro k hk1 hk2
    refine isRelPrime_theta d hF hrel ?_ hk2
    have : G = Polynomial.C (MvPolynomial.C c₀) * G' := by
      rw [hG', ← mul_assoc, ← Polynomial.C_mul, ← map_mul, mul_inv_cancel₀ hd, map_one,
        Polynomial.C_1, one_mul]
    show k ∣ G
    rw [this]; exact hk1.mul_left _
  obtain ⟨r, hr, A, B, hAB⟩ := exists_bezout hG'm hrel'
  by_contra hcon
  push_neg at hcon
  -- radii
  set η : ℝ := ε / (2 * (‖d‖ + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηd : η * ‖d‖ < ε / 2 := by
    rw [hη, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg d]
  have hc₀0 : 0 < ‖c₀‖ := norm_pos_iff.2 hd
  have hev : ∀ᶠ y in 𝓝 x, ‖MvPolynomial.eval y F‖ < ‖c₀‖ * η ^ N := by
    have hcont : Continuous fun y => ‖MvPolynomial.eval y F‖ := (MvPolynomial.continuous_eval F).norm
    refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
    show ‖MvPolynomial.eval x F‖ < _
    rw [hx, norm_zero]; positivity
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hev
  apply hr
  refine eq_zero_of_open' (V := Metric.ball x (min δ (ε / 2))) Metric.isOpen_ball
    ⟨x, Metric.mem_ball_self (by positivity)⟩ fun y hy => ?_
  rw [Metric.mem_ball] at hy
  have hyδ : dist y x < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hyε : dist y x < ε / 2 := lt_of_lt_of_le hy (min_le_right _ _)
  -- the small root
  set g : ℂ[X] := G.map (MvPolynomial.eval y) with hg
  have hgeval : ∀ s, g.eval s = MvPolynomial.eval (y + s • d) F := fun s => by
    rw [hg, Polynomial.eval_map, eval₂_theta]
  have hgdeg : g.natDegree = N := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_map_le).trans hG1 |>.trans le_rfl) ?_
    rw [hg, Polynomial.coeff_map, hG2, MvPolynomial.eval_C]; exact hd
  have hglc : g.leadingCoeff = c₀ := by
    rw [Polynomial.leadingCoeff, hgdeg, hg, Polynomial.coeff_map, hG2, MvPolynomial.eval_C]
  obtain ⟨s, hs0, hsb⟩ := exists_small_root hN hgdeg
  rw [hglc, hgeval, zero_smul, add_zero] at hsb
  rw [hgeval] at hs0
  have hsη : ‖s‖ < η := by
    have h1 : ‖s‖ ^ N < η ^ N := by
      have := hδb hyδ
      have h2 : ‖s‖ ^ N * ‖c₀‖ < η ^ N * ‖c₀‖ := by linarith
      exact lt_of_mul_lt_mul_right h2 hc₀0.le
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hη0.le (by omega)).1 h1
  have hdist : dist (y + s • d) x < ε := by
    calc dist (y + s • d) x ≤ dist (y + s • d) y + dist y x := dist_triangle _ _ _
      _ = ‖s • d‖ + dist y x := by rw [dist_eq_norm, add_sub_cancel_left]
      _ ≤ η * ‖d‖ + dist y x := by
          rw [norm_smul]; gcongr
      _ < ε := by linarith
  have hEs : MvPolynomial.eval (y + s • d) E = 0 := hcon _ hdist hs0
  -- evaluate the Bezout identity at `(y, s)`
  have hev2 := congrArg (fun q : (MvPolynomial σ ℂ)[X] => q.eval₂ (MvPolynomial.eval y) s) hAB
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hev2
  rw [eval₂_theta, hEs, hG', Polynomial.eval₂_mul, Polynomial.eval₂_C, eval₂_theta, hs0] at hev2
  simpa using hev2.symm

end TG

end S45

end Circle
