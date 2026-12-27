import P.S45.SepHFactor

/-!
# S45/SepFacOne — `SepConjAt` from one factor per list

If for each `i` ONE irreducible factor `p` of `f_i(w^d,x)` has pairwise non-associate rotations, then every
irreducible factor does: by `cover_norm` every irreducible factor is associated to a rotation of `p`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

theorem rot_rot_mul (a b : ℂ) (f : Pwx m₁ m₂ m₃) : rot a (rot b f) = rot (a * b) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [rot]
  | add p q hp hq => simp only [rot, map_add] at *; rw [hp, hq]
  | mul_X p o hp =>
    simp only [rot, map_mul] at *
    rw [hp]
    rcases o with _ | x
    · simp only [aeval_X, Option.elim, map_mul, aeval_C, algebraMap_eq]; ring
    · simp

theorem rot_one_eq (f : Pwx m₁ m₂ m₃) : rot 1 f = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [rot]
  | add p q hp hq => simp only [rot, map_add] at *; rw [hp, hq]
  | mul_X p o hp =>
    simp only [rot, map_mul] at *
    rw [hp]
    rcases o with _ | x <;> simp

/-- `f ↦ f(ζ w, x)` is a multiplicative automorphism for `ζ ≠ 0` -/
def rotEquiv (ζ : ℂ) (hζ : ζ ≠ 0) : Pwx m₁ m₂ m₃ ≃* Pwx m₁ m₂ m₃ where
  toFun := rot ζ
  invFun := rot ζ⁻¹
  left_inv f := by rw [rot_rot_mul, inv_mul_cancel₀ hζ, rot_one_eq]
  right_inv f := by rw [rot_rot_mul, mul_inv_cancel₀ hζ, rot_one_eq]
  map_mul' a b := by simp [rot]

theorem sepConjAt_of_one {MM : MatchedMinimum m₁ m₂ m₃} (S3 : S3Data MM.T) {d : ℕ} (hd : 0 < d)
    (h : ∀ i : Fin 3, ∃ p : Pwx m₁ m₂ m₃, Irreducible p ∧ p ∣ coverSubst d (S3.f i) ∧
      ∀ j < d, ∀ k < d, j ≠ k → ¬ Associated (rot (zetaPow d j) p) (rot (zetaPow d k) p)) :
    SepConjAt S3 d := by
  intro i q hq hqd j hj k hk hjk hass
  obtain ⟨p, hp, hpd, hconj⟩ := h i
  obtain ⟨c, hc, heq⟩ := cover_norm hd (S3.hf i).2.1 hp hpd hconj
  rw [heq] at hqd
  have hqp := hq.prime
  rcases hqp.dvd_or_dvd hqd with h1 | h1
  · exact hq.not_isUnit (isUnit_of_dvd_unit h1 ((IsUnit.mk0 c hc).map C))
  · obtain ⟨j₀, -, hj₀⟩ := hqp.exists_mem_finset_dvd h1
    have hirr : Irreducible (rot (zetaPow d j₀) p) :=
      (MulEquiv.irreducible_iff (rotEquiv (zetaPow d j₀) (zetaPow_ne d j₀))).2 hp
    have hqa : Associated q (rot (zetaPow d j₀) p) := hq.associated_of_dvd hirr hj₀
    have key : ∀ n, Associated (rot (zetaPow d n) q) (rot (zetaPow d ((n + j₀) % d)) p) := by
      intro n
      have h2 : Associated (rot (zetaPow d n) q) (rot (zetaPow d n) (rot (zetaPow d j₀) p)) :=
        hqa.map (rotEquiv (zetaPow d n) (zetaPow_ne d n))
      have e : rot (zetaPow d n) (rot (zetaPow d j₀) p) = rot (zetaPow d ((n + j₀) % d)) p := by
        rw [rot_rot_mul]
        congr 1
        rw [zetaPow_eq d n, zetaPow_eq d j₀, zetaPow_eq d ((n + j₀) % d), ← pow_add,
          pow_eq_pow_mod _ (zetaPow_primitive hd).pow_eq_one]
      rw [← e]; exact h2
    have h3 := ((key j).symm.trans hass).trans (key k)
    have hne : (j + j₀) % d ≠ (k + j₀) % d := by
      intro e
      have e' : j + j₀ ≡ k + j₀ [MOD d] := e
      exact hjk (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' _ e') hj hk)
    exact hconj _ (Nat.mod_lt _ hd) _ (Nat.mod_lt _ hd) hne h3

end Sep

end S45

end Circle
