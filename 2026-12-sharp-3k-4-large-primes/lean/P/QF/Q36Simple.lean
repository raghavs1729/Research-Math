import P.QB.Q36Simple
import P.QF.SqKey
import P.QF.Bezout

/-!
# QF/Q36Simple — **`Q36RootSimple` proved** (`lem:w3-phases`: generic simple nonzero roots of `P`)

`P = f_l(T^Q, X(T))` with generic full-digit coefficients `ξ` is, as a polynomial over `ℂ[ξ]`, the image
of `θ(f) = f(w^Q, s)` (`map_eval_theta`). By `sq_key` (the substitution `y_v = X_v(T)` and the norm
argument) its only repeated irreducible factor over `ℂ[ξ]` is `w`; `generic_simple` (Gauss, Bezout over
`ℂ(ξ)`, clearing denominators) gives a nonzero `c ∈ ℂ[ξ]` off whose zeros `P_ξ` and `P_ξ'` have no common
nonzero root, i.e. all nonzero roots of `P_ξ` are simple.
-/

open MvPolynomial

noncomputable section

namespace Circle.QF

open Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- the generic `θ(f)` specializes to `rootPoly` -/
lemma map_eval_theta (T : Trio m₁ m₂ m₃) (Q N : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ) :
    (optionEquivLeft ℂ _ (theta (fullDigits T Q) (fun _ u => (u + N).toNat) Q f)).map
        (MvPolynomial.eval ξ) =
      rootPoly Q f (shiftFam T Q N fun a u => ξ (a, u)) := by
  have : (Polynomial.mapRingHom (MvPolynomial.eval ξ)).comp
      ((optionEquivLeft ℂ (Idx m₁ m₂ m₃ × ℤ)).toRingHom.comp
        (theta (fullDigits T Q) (fun _ u => (u + N).toNat) Q).toRingHom) =
      (MvPolynomial.aeval (fun o => Option.elim o (Polynomial.X ^ Q)
        (shiftFam T Q N fun a u => ξ (a, u)))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [theta, optionEquivLeft_C]
    · rintro (_ | v)
      · simp [theta, optionEquivLeft_X_none]
      · simp [theta, sv, shiftFam, optionEquivLeft_X_some, optionEquivLeft_X_none, Polynomial.map_sum]
  have h := congrArg (fun φ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* Polynomial ℂ => φ f) this
  simpa [rootPoly] using h

/-- **Q36, simple roots** (`lem:w3-phases`): proved -/
theorem q36RootSimple_proved : Q36RootSimple := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD
  classical
  obtain ⟨-, hirr, hLP, -⟩ := S3.hf l
  set Q₄ := ∑ v : Idx m₁ m₂ m₃, ⌈1 / (QM.T.endOf v - QM.T.startOf v)⌉₊
  refine ⟨1, Q₄ + 1, one_pos, fun Q _ _ hQ0 => ?_⟩
  have hQpos : 0 < Q := by omega
  set D := fullDigits QM.T Q
  set cE : Idx m₁ m₂ m₃ → ℤ → ℕ := fun _ u => (u + shiftN QM.T Q).toNat
  set u₀ : Idx m₁ m₂ m₃ → ℤ := fun v => ⌈(Q : ℝ) * QM.T.startOf v⌉
  have hD : ∀ v, u₀ v ∈ D v := by
    intro a
    apply exists_digit QM.T a
    have h3 : ⌈1 / (QM.T.endOf a - QM.T.startOf a)⌉₊ ≤ Q₄ :=
      Finset.single_le_sum (f := fun v => ⌈1 / (QM.T.endOf v - QM.T.startOf v)⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have h4 : (⌈1 / (QM.T.endOf a - QM.T.startOf a)⌉₊ : ℝ) ≤ Q := by exact_mod_cast (by omega : _ ≤ Q)
    have h5 := le_trans (Nat.le_ceil (1 / (QM.T.endOf a - QM.T.startOf a))) h4
    rw [div_le_iff₀ (arc_len_pos QM.T a)] at h5
    linarith
  obtain ⟨w, hw⟩ := exists_x_var hirr hLP.1 hLP.2
  set P := optionEquivLeft ℂ _ (theta D cE Q (S3.f l))
  have hθ : theta D cE Q (S3.f l) ≠ 0 := by
    rw [theta_eq (u₀ := u₀)]
    intro h0
    rw [map_eq_zero_iff _ (Phi_injective hD), map_eq_zero_iff _ (rho_injective hQpos),
      map_eq_zero_iff _ (rename_injective _ (ren_injective u₀))] at h0
    exact hirr.ne_zero h0
  have hP : P ≠ 0 := by
    rw [Ne, EmbeddingLike.map_eq_zero_iff]; exact hθ
  have hkey : ∀ g, Irreducible g → g ^ 2 ∣ P → Associated g Polynomial.X := by
    intro g hg hsq
    set g' := (optionEquivLeft ℂ (Idx m₁ m₂ m₃ × ℤ)).symm g
    have hg' : Prime g' := UniqueFactorizationMonoid.irreducible_iff_prime.1
      ((MulEquiv.irreducible_iff (optionEquivLeft ℂ (Idx m₁ m₂ m₃ × ℤ)).symm.toMulEquiv).2 hg)
    have hsq' : g' ^ 2 ∣ theta D cE Q (S3.f l) := by
      have := map_dvd (optionEquivLeft ℂ (Idx m₁ m₂ m₃ × ℤ)).symm hsq
      rwa [map_pow, AlgEquiv.symm_apply_apply] at this
    have h6 := (sq_key hD hQpos hirr hLP.1 hw hg' hsq').map (optionEquivLeft ℂ (Idx m₁ m₂ m₃ × ℤ))
    rwa [AlgEquiv.apply_symm_apply, optionEquivLeft_X_none] at h6
  obtain ⟨c, hc, hgen⟩ := generic_simple P hP hkey
  refine ⟨c, hc, fun ξ hξ r hr => ?_⟩
  have hmap := map_eval_theta QM.T Q (shiftN QM.T Q) (S3.f l) ξ
  rw [← hmap] at hr ⊢
  simp only [nzRoots, Finset.mem_filter, Multiset.mem_toFinset] at hr
  obtain ⟨hr1, hr0⟩ := hr
  have hne : P.map (MvPolynomial.eval ξ) ≠ 0 := fun h => by rw [h] at hr1; simp at hr1
  have hroot := (Polynomial.mem_roots hne).1 hr1
  have h1 : 0 < Polynomial.rootMultiplicity r (P.map (MvPolynomial.eval ξ)) :=
    (Polynomial.rootMultiplicity_pos hne).2 hroot
  have h2 : ¬ 1 < Polynomial.rootMultiplicity r (P.map (MvPolynomial.eval ξ)) := fun h =>
    hgen ξ hξ r hr0 hroot ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hne).1 h).2
  exact le_antisymm (not_lt.1 h2) h1

end Circle.QF
