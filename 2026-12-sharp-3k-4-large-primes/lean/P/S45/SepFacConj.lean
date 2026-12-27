import P.S45.SepHFactor

/-!
# S45/SepFacConj — `F_conj` reduced to the two sentences of the paper's proof of `prop:w2-sep` (d)

Source: w2-a7.tex l.781–785: "By (c) and Lemma `lem:w2-log`, `ℓ(Y) = α_i(Y) = d_i log S_*(Y) = dF_i(Y)/F_i`. If
`F_i(ζ^s w,·)` and `F_i(ζ^{s'} w,·)` were associate, conjugating this identity would make two members of `Δ` agree on
all positive fields, impossible by Lemma `lem:w2-polar`."

* `LogDerOn ED s₀ w i p 𝒴` (P1): `ℓ(Y) · p(w,x) = d_i p(w,x)(Y)` for the polynomial fields `Y ∈ 𝒴`.
* `SepOn ED Δ 𝒴` (P2): two members of `Δ` that agree on every `Y ∈ 𝒴` are equal.
* **`rot_not_assoc`**: on an orbit `Δ` with `w^{|Δ|} = z`, P1 and P2 (for a set `𝒴` of polynomial kernel fields) give
  that the rotations `p(ζ^j w, x)`, `j < |Δ|`, are pairwise non-associate.

The proof is the paper's, with a count in place of the choice of an automorphism: every `t ∈ Δ` is `σ ℓ` for some
automorphism `σ`, and `σ w = ζ^n w`; conjugating P1, `λ_t(Y) · p(ζ^n w, x) = d_i p(ζ^n w, x)(Y)`. By P2 the map
`t ↦ n` is injective, hence onto `{0, …, |Δ|−1}`. If `p(ζ^j w,x)` and `p(ζ^k w,x)` were associate, the members of `Δ`
over `j` and `k` would agree on `𝒴`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}

/-- a polynomial field, over `ℂ(z,x)` -/
def fieldK (Y : Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃) : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ :=
  fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)

/-- **(P1)** `ℓ(Y) · p(w,x) = d_i p(w,x)(Y)` for `Y ∈ 𝒴` (w2-a7.tex l.781–782, `dF_i(Y)/F_i = ℓ(Y)`) -/
def LogDerOn (ED : EigenData T) (s₀ : Fin ED.n) (w : 𝕂) (i : Fin 3) (p : Pwx m₁ m₂ m₃)
    (𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃)) : Prop :=
  ∀ Y ∈ 𝒴, ED.lam s₀ (toBar (fieldK Y)) * evw w p =
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      evw w (pderiv (some a) p) * polyBar (Y a)

/-- **(P2)** two members of `Δ` agreeing on `𝒴` are equal (w2-a7.tex l.783–785, by `lem:w2-polar`) -/
def SepOn (ED : EigenData T) (Δ : Finset (Fin ED.n)) (𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃)) : Prop :=
  ∀ s ∈ Δ, ∀ t ∈ Δ, (∀ Y ∈ 𝒴, ED.lam s (toBar (fieldK Y)) = ED.lam t (toBar (fieldK Y))) → s = t

theorem zetaPow_pow_card {d : ℕ} (hd : 0 < d) (n : ℕ) : zetaPow d n ^ d = 1 := by
  rw [zetaPow_eq, ← pow_mul, mul_comm, pow_mul, (zetaPow_primitive hd).pow_eq_one, one_pow]

theorem rotRoot_pow {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none)) (n : ℕ) :
    (algebraMap ℂ 𝕂 (zetaPow d n) * w) ^ d = polyBar (X none) := by
  rw [mul_pow, ← map_pow, zetaPow_pow_card hd, map_one, one_mul, hw]

theorem gal_polyBar (σ : Gal m₁ m₂ m₃) (f : Pwx m₁ m₂ m₃) : σ (polyBar f) = polyBar f :=
  σ.commutes _

/-- P1 conjugated: every `t ∈ Δ` satisfies P1 at some root `ζ^n w` -/
theorem logDer_conj (horb : ED.IsOrbit ↑Δ) (hs₀ : s₀ ∈ Δ) {w : 𝕂} {d : ℕ} (hd : 0 < d)
    (hw : w ^ d = polyBar (X none)) {i : Fin 3} {p : Pwx m₁ m₂ m₃}
    {𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃)} (h𝒴 : ∀ Y ∈ 𝒴, fieldK Y ∈ Hgen T)
    (hlog : LogDerOn ED s₀ w i p 𝒴) {t : Fin ED.n} (ht : t ∈ Δ) :
    ∃ n < d, LogDerOn ED t (algebraMap ℂ 𝕂 (zetaPow d n) * w) i p 𝒴 := by
  obtain ⟨σ, hσ⟩ := conj_of_orbit horb hs₀ ht
  obtain ⟨n, hn, hσw⟩ := gal_w_root hd hw σ
  refine ⟨n, hn, fun Y hY => ?_⟩
  have h1 := congrArg σ (hlog Y hY)
  rw [map_mul, conj_apply_toBar hσ (h𝒴 Y hY), gal_evw, hσw, map_sum] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, gal_evw, hσw, gal_polyBar]

/-- **`F_conj` from P1 and P2** (w2-a7.tex l.781–785) -/
theorem rot_not_assoc (hDx : PdExt Dx) (horb : ED.IsOrbit ↑Δ) (hs₀ : s₀ ∈ Δ) {w : 𝕂}
    (hw : w ^ Δ.card = polyBar (X none)) {i : Fin 3} {p : Pwx m₁ m₂ m₃} (hp : p ≠ 0)
    {𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃)} (h𝒴 : ∀ Y ∈ 𝒴, fieldK Y ∈ Hgen T)
    (hlog : LogDerOn ED s₀ w i p 𝒴) (hsep : SepOn ED Δ 𝒴) :
    ∀ j < Δ.card, ∀ k < Δ.card, j ≠ k →
      ¬ Associated (rot (zetaPow Δ.card j) p) (rot (zetaPow Δ.card k) p) := by
  classical
  have hd : 0 < Δ.card := Finset.card_pos.2 ⟨s₀, hs₀⟩
  set d := Δ.card with hdd
  set W : ℕ → 𝕂 := fun n => algebraMap ℂ 𝕂 (zetaPow d n) * w with hW
  have hWd : ∀ n, W n ^ d = polyBar (X none) := fun n => rotRoot_pow hd hw n
  have hE : ∀ n, evw (W n) p ≠ 0 := fun n => evw_ne_zero hd (hWd n) hp
  -- the index of each member of `Δ`
  choose nf hnf hnlog using fun t : Δ => logDer_conj horb hs₀ hd hw h𝒴 hlog t.2
  set N : Δ → Fin d := fun t => ⟨nf t, hnf t⟩ with hN
  have hinj : Function.Injective N := by
    intro t t' htt
    have hnn : nf t = nf t' := congrArg Fin.val htt
    refine Subtype.ext (hsep _ t.2 _ t'.2 fun Y hY => ?_)
    have h1 := hnlog t Y hY
    have h2 := hnlog t' Y hY
    rw [← hnn] at h2
    exact mul_right_cancel₀ (hE (nf t)) (h1.trans h2.symm)
  have hcard : Fintype.card Δ = Fintype.card (Fin d) := by
    rw [Fintype.card_coe, Fintype.card_fin]
  have hsurj : Function.Surjective N :=
    ((Fintype.bijective_iff_injective_and_card N).2 ⟨hinj, hcard⟩).2
  intro j hj k hk hjk hass
  obtain ⟨t, htj⟩ := hsurj ⟨j, hj⟩
  obtain ⟨t', htk⟩ := hsurj ⟨k, hk⟩
  have htj' : nf t = j := congrArg Fin.val htj
  have htk' : nf t' = k := congrArg Fin.val htk
  -- the unit is a constant
  obtain ⟨u, hu⟩ := hass
  obtain ⟨c, hc, huc⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 u.isUnit
  have hc0 : c ≠ 0 := hc.ne_zero
  set e : 𝕂 := polyBar (C c : Pwx m₁ m₂ m₃) with he
  have he0 : e ≠ 0 := by
    intro h0
    have h1 : (C c : Pwx m₁ m₂ m₃) = 0 := polyBar_injective (by rw [← he, h0, polyBar_zero'])
    exact hc0 (by simpa using h1)
  have hDe : ∀ a, Dx a e = 0 := fun a => by
    rw [he, polyBar_pderiv Dx hDx, pderiv_C, polyBar_zero']
  -- `p(ζ^j w, x) · c = p(ζ^k w, x)`
  have hrel : evw (W j) p * e = evw (W k) p := by
    have h1 := congrArg (evw w) hu
    rw [map_mul, evw_rot, evw_rot, huc, evw_C] at h1
    exact h1
  have hrel' : ∀ a, evw (W j) (pderiv (some a) p) * e = evw (W k) (pderiv (some a) p) := fun a => by
    have h1 := congrArg (Dx a) hrel
    rw [Derivation.leibniz, hDe, smul_zero, zero_add, smul_eq_mul, Dx_evw hDx hd (hWd j),
      Dx_evw hDx hd (hWd k), mul_comm e] at h1
    exact h1
  have hteq : t = t' := by
    refine Subtype.ext (hsep _ t.2 _ t'.2 fun Y hY => ?_)
    have h1 := hnlog t Y hY
    have h2 := hnlog t' Y hY
    rw [htj'] at h1
    rw [htk'] at h2
    have h3 : ED.lam (↑t') (toBar (fieldK Y)) * (evw (W j) p * e) =
        ED.lam (↑t) (toBar (fieldK Y)) * (evw (W j) p * e) := by
      rw [hrel, h2]
      rw [← hrel, ← mul_assoc, h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hrel' a]; ring
    exact (mul_right_cancel₀ (mul_ne_zero (hE j) he0) h3).symm
  exact hjk (by rw [← htj', ← htk', hteq])

end Sep

end S45

end Circle
