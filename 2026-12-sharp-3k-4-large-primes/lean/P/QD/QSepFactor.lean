import P.QD.BQVan
import P.S45.SepFactorT

/-!
# QD/QSepFactor — the quarter separation factor `F_i`, pinned by a graph point

Paper: w2-a7.tex l.756–758 (`F_i` = the irreducible equation of the projected distinguished graph), l.785–786
("`f_i(w^d,·)` vanishes on the projected graph, so `F_i` … divides it"); at the quarter `prop:w3-sep`
(w3-norm.tex l.201–229, l.215–218).

If `f_i(w^d,·)` vanishes at a graph point `y` (`QGraphPointAt`), some irreducible factor `p` of `f_i(w^d,x)` vanishes
at `y` (unique factorization); `p` involves list `i` only (`onlyList_of_dvd_cover`) and so vanishes on all of
`L_i ∩ ker n_i` (`hvan_of_point`). So `p` is a separation factor in the sense of `SepHFactor` (over the
trio, `S45.Sep.TP.IsSepFactor`). Stated over any trio (used at `T = QM.T`). No uniqueness of the vanishing factor is claimed.

* `exists_sepFactor_at_point`; `qSepFAt` (the chosen factor, vanishing at `y`) and `qSepFAt_spec`;
* `sepFactorExists_of_points` : graph points on every list give `TP.SepFactorExists` (with `d = |Δ|`).
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45 S45.Sep CP BQ

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {T : Trio m₁ m₂ m₃} {S3 : S3Data T} {ED : EigenData T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}

/-- a nonzero polynomial vanishing at a point has an irreducible factor vanishing there -/
theorem exists_irred_factor_vanish {g : Pwx m₁ m₂ m₃} (hg : g ≠ 0) {v : ZX m₁ m₂ m₃ → 𝕂}
    (h0 : aeval v g = 0) : ∃ p, Irreducible p ∧ p ∣ g ∧ aeval v p = 0 := by
  classical
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hg
  have hprod : aeval v (UniqueFactorizationMonoid.factors g).prod * aeval v (u : Pwx m₁ m₂ m₃) = 0 := by
    rw [← map_mul, hu, h0]
  have hu0 : aeval v (u : Pwx m₁ m₂ m₃) ≠ 0 := (u.isUnit.map (aeval v)).ne_zero
  have hp0 : aeval v (UniqueFactorizationMonoid.factors g).prod = 0 :=
    (mul_eq_zero.1 hprod).resolve_right hu0
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hp0
  obtain ⟨p, hp, hpv⟩ := hp0
  exact ⟨p, UniqueFactorizationMonoid.irreducible_of_factor p hp,
    UniqueFactorizationMonoid.dvd_of_mem_factors hp, hpv⟩

/-- **a separation factor through a graph point** -/
theorem exists_sepFactor_at_point (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s₀) (i : Fin 3) {w : 𝕂} {d : ℕ}
    (hd : 0 < d) (hw : w ^ d = polyBar (X none)) {y : Idx m₁ m₂ m₃ → 𝕂} (hy : QGraphPointAt AF i y)
    (h0 : aeval (ptY w i y) (coverSubst d (S3.f i)) = 0) :
    ∃ p, TP.IsSepFactor S3 AF w d i p ∧ aeval (ptY w i y) p = 0 := by
  have hf0 : S3.f i ≠ 0 := (S3.hf i).2.1.ne_zero
  obtain ⟨p, hp, hpd, hpv⟩ := exists_irred_factor_vanish (coverSubst_ne_zero hd hf0) h0
  have hpl : OnlyList i p := onlyList_of_dvd_cover hd hf0 (S3.hf i).1.1 hpd
  exact ⟨p, ⟨hp, hpd, hvan_of_point hDx AF i hd hw hpl hy hpv⟩, hpv⟩

open Classical in
/-- the quarter `F_i`: a separation factor vanishing at the graph point `y` (`1` if there is none) -/
def qSepFAt (S3 : S3Data T) (AF : ActiveForm ED Δ Dx s₀) (w : 𝕂) (d : ℕ) (i : Fin 3)
    (y : Idx m₁ m₂ m₃ → 𝕂) : Pwx m₁ m₂ m₃ :=
  if h : ∃ p, TP.IsSepFactor S3 AF w d i p ∧ aeval (ptY w i y) p = 0 then h.choose else 1

theorem qSepFAt_spec (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s₀) (i : Fin 3) {w : 𝕂} {d : ℕ}
    (hd : 0 < d) (hw : w ^ d = polyBar (X none)) {y : Idx m₁ m₂ m₃ → 𝕂} (hy : QGraphPointAt AF i y)
    (h0 : aeval (ptY w i y) (coverSubst d (S3.f i)) = 0) :
    TP.IsSepFactor S3 AF w d i (qSepFAt S3 AF w d i y) ∧ aeval (ptY w i y) (qSepFAt S3 AF w d i y) = 0 := by
  classical
  have h := exists_sepFactor_at_point hDx AF i hd hw hy h0
  unfold qSepFAt
  rw [dif_pos h]
  exact h.choose_spec

/-- the quarter `F_i` involves list `i` only -/
theorem qSepFAt_onlyList (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s₀) (i : Fin 3) {w : 𝕂} {d : ℕ}
    (hd : 0 < d) (hw : w ^ d = polyBar (X none)) {y : Idx m₁ m₂ m₃ → 𝕂} (hy : QGraphPointAt AF i y)
    (h0 : aeval (ptY w i y) (coverSubst d (S3.f i)) = 0) : OnlyList i (qSepFAt S3 AF w d i y) :=
  onlyList_of_dvd_cover hd (S3.hf i).2.1.ne_zero (S3.hf i).1.1 (qSepFAt_spec hDx AF i hd hw hy h0).1.2.1

/-- **`SepFactorExists` (over the trio) from graph points on every list** at which `f_i(w^{|Δ|},·)` vanishes -/
theorem sepFactorExists_of_points (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s₀) {w : 𝕂}
    (hd : 0 < Δ.card) (hw : w ^ Δ.card = polyBar (X none))
    (hpt : ∀ i, ∃ y, QGraphPointAt AF i y ∧ aeval (ptY w i y) (coverSubst Δ.card (S3.f i)) = 0) :
    TP.SepFactorExists S3 AF w := fun i => by
  obtain ⟨y, hy, h0⟩ := hpt i
  obtain ⟨p, hp, -⟩ := exists_sepFactor_at_point hDx AF i hd hw hy h0
  exact ⟨p, hp⟩

end Circle.QD
