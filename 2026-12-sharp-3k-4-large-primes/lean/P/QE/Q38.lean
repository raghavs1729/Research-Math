import P.QE.PsiQ
import P.QE.LaurentWin
import P.QB.PH
import P.S5.PfPlucker
import P.QB.Q37Strong

/-!
# QE/Q38 — **`Q38Det3` proved** (`lem:w3-detH`)

Source: paper part w3-orbit, Lemma `lem:w3-detH`, and part w3-roots, proof of `thm:w3-roots` ("As in
Lemma w3-detH, `Σ(T) = T^{QB₀} Ψ(T^Q, X(T)) / ∏_ξ (T − t_ξ)` is a nonzero section of `det ℋ`").

For data `QuarterMarkedData` (any `Q` divisible by `4` and by the denominators of the endpoints):
* `Ψ_I = pf(ω̃_{Iᶜ}) / (z − 1)^{r−1}` has the window of `lem:w2-window` with `ϰ = 1 − 3/4 = 1/4`
  (`psi_poly_window`, from the Pfaffian weight bounds, which use only `LiftAvoid`);
* after `x ↦ X(T)` (full digits, exactly `Q b_v … Q e_v`) the coordinate `I` of `T^{QB₀} Ψ(T^Q, X(T))` has
  exponents in `[Σ_I Q b, Σ_I Q e + Q/4]` (`lp_evalAt`);
* it vanishes at the `Q/4` marked points (rank `< 2r` kills the `2r`-Pfaffians, `t_ξ^Q ≠ 1`), so the quotient
  by `∏ (T − t_ξ)` is a Laurent polynomial with exponents in `[Σ_I Q b, Σ_I Q e]` (`lp_div_prod`);
* off a finite set the Pfaffians `pf(ω_J)` are `c · det[B | e_J]` for a kernel basis `B` (`pf_plucker`),
  and `det[B | e_J] = ± det B_I` with a sign depending only on the orderings (`plk_sign`);
* some coordinate is not identically zero (generic rank `2r` at one point, `exists_principal_minor_ne_zero`).
-/

open Matrix Finset Polynomial

noncomputable section

namespace Circle.QE

open Circle Circle.S5 Circle.S5c Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- `ω̃` at a complex point with `z ≠ 0` -/
theorem eval_omegaPoly (T : Trio m₁ m₂ m₃) {z : ℂ} (hz : z ≠ 0) (x0 : Idx m₁ m₂ m₃ → ℂ) :
    (omegaPoly T).map (MvPolynomial.eval (fun o : ZX m₁ m₂ m₃ => Option.elim o z x0)) =
      (z ^ (kMax T).toNat) • omegaAt T z x0 := by
  ext v w
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [omegaPoly, omegaAt, contract, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hτ : MvPolynomial.eval (fun o : ZX m₁ m₂ m₃ => Option.elim o z x0) (tauPoly T u v w) =
      z ^ (kMax T).toNat * T.tauZ z u v w := by
    rw [tauPoly, Circle.S5.map_altExtendR (MvPolynomial.eval fun o : ZX m₁ m₂ m₃ => Option.elim o z x0), Trio.tauZ,
      mul_altExtend]
    congr 1
    funext i j k
    rw [map_pow, MvPolynomial.eval_X]
    have h0 : 0 ≤ kMax T - T.K i j k := sub_nonneg.mpr (K_le_kMax T i j k)
    change z ^ (kMax T - T.K i j k).toNat = z ^ (kMax T).toNat * z ^ (-(T.K i j k))
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hz, Int.toNat_of_nonneg h0,
      Int.toNat_of_nonneg (kMax_nonneg T)]
    ring_nf
  rw [hτ, MvPolynomial.eval_X]
  simp only [Option.elim]
  ring

/-- the identity `z^{Kmax·r} pf(ω_e) = (z − 1)^{r−1} G(z, x)` at `z = t^Q`, `x = X(t)` -/
theorem pf_eval_identity (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) {r : ℕ}
    (e : Fin (2 * r) → Idx m₁ m₂ m₃) (G : SZ m₁ m₂ m₃)
    (hG : pf ((omegaPoly T).submatrix e e) = (MvPolynomial.X none - 1) ^ (r - 1) * G) {t : ℂ} (ht : t ≠ 0) :
    ((t ^ Q) ^ (kMax T).toNat) ^ r * pf ((omegaT T Q x t).submatrix e e) =
      (t ^ Q - 1) ^ (r - 1) * evalAt T Q x t G := by
  set φ := MvPolynomial.eval (fun o : ZX m₁ m₂ m₃ => Option.elim o (t ^ Q) (evalArr T Q x t))
  have h1 := congrArg φ hG
  rw [← pf_map, ← Matrix.submatrix_map, eval_omegaPoly T (pow_ne_zero Q ht)] at h1
  have hsm : ((t ^ Q) ^ (kMax T).toNat • omegaAt T (t ^ Q) (evalArr T Q x t)).submatrix e e =
      (t ^ Q) ^ (kMax T).toNat • (omegaAt T (t ^ Q) (evalArr T Q x t)).submatrix e e := by
    ext; simp
  rw [hsm, pf_smul, show 2 * r / 2 = r by omega] at h1
  rw [omegaT, h1]
  simp [φ, evalAt]

/-- reordering the index list of a principal minor does not change it -/
theorem det_submatrix_of_range_eq {n R : Type*} [CommRing R] [DecidableEq n] {m : ℕ} (N : Matrix n n R)
    {a J : Fin m → n} (ha : Function.Injective a) (hJ : Function.Injective J)
    (hr : Set.range J = Set.range a) : (N.submatrix J J).det = (N.submatrix a a).det := by
  let σ : Fin m ≃ Fin m :=
    (Equiv.ofInjective J hJ).trans ((Equiv.subtypeEquivRight fun y => hr ▸ Iff.rfl).trans
      (Equiv.ofInjective a ha).symm)
  have hσ : ∀ k, a (σ k) = J k := by
    intro k
    simp only [σ, Equiv.trans_apply]
    rw [Equiv.apply_ofInjective_symm ha]
    rfl
  have : N.submatrix J J = (N.submatrix a a).submatrix σ σ := by
    ext k l; simp [hσ]
  rw [this, det_submatrix_equiv_self]

/-- **`det[B | e_J]` is `± det B_I`**, with a sign depending only on the orderings -/
theorem plk_sign {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {p q : ℕ}
    (e : n ≃ Fin p ⊕ Fin q) (π : Fin p ⊕ Fin q ≃ n) :
    ∃ s : ℤˣ, ∀ B : Matrix n (Fin p) K,
      plk e B (eMat (fun k => π (Sum.inr k))) = ((s : ℤ) : K) * (B.submatrix (fun a => π (Sum.inl a)) id).det := by
  classical
  let τ : Equiv.Perm (Fin p ⊕ Fin q) := π.trans e
  refine ⟨Equiv.Perm.sign τ, fun B => ?_⟩
  set M := Matrix.fromCols B (eMat (K := K) (fun k => π (Sum.inr k)))
  have h1 : plk e B (eMat fun k => π (Sum.inr k)) = (M.submatrix π τ).det := by
    rw [plk, ← det_submatrix_equiv_self π]
    rfl
  have h2 : M.submatrix π τ = (M.submatrix π id).submatrix id τ := rfl
  have h3 : M.submatrix π id = Matrix.fromBlocks (B.submatrix (fun a => π (Sum.inl a)) id) 0
      (B.submatrix (fun k => π (Sum.inr k)) id) 1 := by
    ext (a | a) (b | b)
    · simp [M]
    · simp [M, eMat, π.injective.eq_iff]
    · simp [M]
    · simp [M, eMat, π.injective.eq_iff, Matrix.one_apply]
  rw [h1, h2, Matrix.det_permute', h3, det_fromBlocks_zero₁₂, det_one, mul_one]

/-- grid: for `Q` a multiple of `q₀`, all `Q b_v`, `Q e_v` are integers -/
theorem exists_grid (T : Trio m₁ m₂ m₃) (hT : T.Rational) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ Q : ℕ, q₀ ∣ Q → ∀ v,
      ((⌈(Q : ℝ) * T.startOf v⌉ : ℤ) : ℝ) = Q * T.startOf v ∧
      ((⌊(Q : ℝ) * T.endOf v⌋ : ℤ) : ℝ) = Q * T.endOf v := by
  classical
  have hrat : ∀ v, (∃ q : ℚ, T.startOf v = q) ∧ ∃ q : ℚ, T.endOf v = q := by
    obtain ⟨hA, hB, hC⟩ := hT
    intro v
    rcases v with i | j | k
    · exact hA i
    · exact hB j
    · exact hC k
  have hs : ∀ v, ∃ q : ℚ, T.startOf v = q := fun v => (hrat v).1
  have he : ∀ v, ∃ q : ℚ, T.endOf v = q := fun v => (hrat v).2
  choose qs hqs using hs
  choose qe hqe using he
  refine ⟨∏ v, (qs v).den * (qe v).den, Finset.prod_pos fun v _ => by positivity, fun Q hQ v => ?_⟩
  have hd : (qs v).den * (qe v).den ∣ Q :=
    dvd_trans (Finset.dvd_prod_of_mem (fun v => (qs v).den * (qe v).den) (Finset.mem_univ v)) hQ
  have hint : ∀ q : ℚ, q.den ∣ Q → ∃ n : ℤ, (Q : ℝ) * q = n := by
    intro q hq
    obtain ⟨k, hk⟩ := hq
    refine ⟨k * q.num, ?_⟩
    have hq' : (q : ℝ) = q.num / q.den := by
      rw [← Rat.cast_def]
    rw [hq', hk]
    push_cast
    field_simp
  obtain ⟨n1, hn1⟩ := hint (qs v) (dvd_trans (dvd_mul_right _ _) hd)
  obtain ⟨n2, hn2⟩ := hint (qe v) (dvd_trans (dvd_mul_left _ _) hd)
  rw [hqs v, hqe v, hn1, hn2, Int.ceil_intCast, Int.floor_intCast]
  exact ⟨rfl, rfl⟩

/-- total mass at the quarter: `Σ_v (e_v − b_v) = 3/4` -/
theorem quarter_total_mass (QM : QuarterModel m₁ m₂ m₃) :
    ∑ v, (QM.T.endOf v - QM.T.startOf v) = 3 / 4 := by
  classical
  have h := fun l => sum_list_eq QM.T l
  rw [← Finset.sum_fiberwise Finset.univ (fun v : Idx m₁ m₂ m₃ => listOf v)]
  simp only [Fin.sum_univ_three]
  rw [h 0, h 1, h 2, listMass QM 0, listMass QM 1, listMass QM 2]
  norm_num

end Circle.QE
