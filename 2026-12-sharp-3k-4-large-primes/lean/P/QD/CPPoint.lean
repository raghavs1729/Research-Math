import P.QD.CPRational
import P.QD.CPGauss
import P.S45.GraphGenAlg

/-!
# QD/CPPoint — the graph point (block B5): membership and algebraic independence

`QGraphPointAt AF i y` is the chart input `GraphPointAt` (`P/S45/GraphGen.lean`) without its
clause (Y1): (Y2) `n_i(y) = 0`, (Y3a) `n_i` is conormal to the projected graph at `y`, (Y3b) `x ↦ y` is a submersion onto
the projected graph (tangent space `ker n_i`). Source: `w2-a7.tex` l.700–706, l.757–759.

* `point_mem` (B5a): `y ∈ L_i` and `n_i(y) = 0`.
* `point_injective` (B5b): `w` and the coordinates `y_a` (`a` on list `i`, `a ≠ e_i`) are algebraically independent
  over `ℂ`, in the form: `ℂ[w][x_a] → K̄` is injective.
-/

open MvPolynomial

noncomputable section

namespace Circle.CP

open S45 S45.Sep QD

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)} {s₀ : Fin ED.n}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- the chart input: `y` is the graph point of list `i` at the generic point (`GraphPointAt` without (Y1)) -/
def QGraphPointAt (AF : ActiveForm ED Δ Dx s₀) (i : Fin 3) (y : Idx m₁ m₂ m₃ → 𝕂) : Prop :=
  y = listPart i y ∧
  ∑ a, AF.nv i a * y a = 0 ∧
  (∀ b, ∑ a, AF.nv i a * Dx b (y a) = 0) ∧
  (∀ u : Idx m₁ m₂ m₃ → 𝕂, u = listPart i u → ∑ a, AF.nv i a * u a = 0 →
    ∃ v : Idx m₁ m₂ m₃ → 𝕂, ∀ a, dDir Dx v (y a) = u a)

/-- the directional derivation `d_v = Σ_b v_b ∂_b` -/
def dirD (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (v : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) :
    Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃) := ∑ b, v b • Dx b

theorem dirD_apply (v : Idx m₁ m₂ m₃ → 𝕂) (c : 𝕂) : dirD Dx v c = dDir Dx v c := by
  classical
  have : ∀ s : Finset (Idx m₁ m₂ m₃), (∑ b ∈ s, v b • Dx b) c = ∑ b ∈ s, v b * Dx b c := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
        smul_eq_mul]
  exact this Finset.univ

/-- the common constants of a family of derivations -/
def constSub {κ : Type*} (δ : κ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) : Subfield (Kbar m₁ m₂ m₃) where
  carrier := {x | ∀ j, δ j x = 0}
  mul_mem' := by
    intro x y hx hy j
    rw [Derivation.leibniz, hx j, hy j, smul_zero, smul_zero, add_zero]
  one_mem' := fun j => (δ j).map_one_eq_zero
  add_mem' := by
    intro x y hx hy j
    rw [map_add, hx j, hy j, add_zero]
  zero_mem' := fun j => map_zero _
  neg_mem' := by
    intro x hx j
    rw [map_neg, hx j, neg_zero]
  inv_mem' := by
    intro x hx j
    by_cases h0 : x = 0
    · rw [h0, inv_zero, map_zero]
    · have h1 : δ j (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ h0]; exact (δ j).map_one_eq_zero
      rw [Derivation.leibniz, hx j, smul_zero, add_zero, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left h0

/-- **B5a**: the graph point lies in `L_i ∩ ker n_i` -/
theorem point_mem {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T} {Δ : Finset (Fin ED.n)}
    (pre : QSepCoverPre QM S3 ED Δ Dx) (i : Fin 3) {y : Idx m₁ m₂ m₃ → 𝕂}
    (hy : QGraphPointAt pre.AF i y) : y ∈ potKer pre.AF i ∧ ∑ a, pre.AF.nv i a * y a = 0 := by
  obtain ⟨hl, hn, hc, -⟩ := hy
  refine ⟨(potKer_iff pre i y hn).2 ⟨fun a ha => ?_, fun b => ?_⟩, hn⟩
  · rw [hl]
    show (if listOf a = i then y a else 0) = 0
    rw [if_neg ha]
  · have h1 : Dx b (∑ a, pre.AF.nv i a * y a) = 0 := by rw [hn, map_zero]
    rw [map_sum] at h1
    have h2 : ∀ a, Dx b (pre.AF.nv i a * y a) = pre.AF.nv i a * Dx b (y a) + Dx b (pre.AF.nv i a) * y a := by
      intro a
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_add_distrib, hc b, zero_add] at h1
    exact h1

/-- `w` is transcendental over `ℂ` -/
theorem w_transcendental {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none))
    (p : Polynomial ℂ) (hp : Polynomial.aeval w p = 0) : p = 0 := by
  by_contra hp0
  have hint : IsIntegral ℂ w := isAlgebraic_iff_isIntegral.1 ⟨p, hp0, hp⟩
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ w hdeg
  have h1 : evw w (X none - C c : Pwx m₁ m₂ m₃) = 0 := by
    rw [map_sub, evw_X_none, show (C c : Pwx m₁ m₂ m₃) = algebraMap ℂ _ c from rfl, AlgHom.commutes]
    exact sub_eq_zero.2 hc.symm
  have h2 : (X none - C c : Pwx m₁ m₂ m₃) = 0 := evw_injective hd hw (h1.trans (map_zero _).symm)
  have h3 := congrArg (MvPolynomial.eval (fun _ : ZX m₁ m₂ m₃ => c + 1)) h2
  simp at h3

/-- **B5b**: `w` and the coordinates `y_a` (`a` on list `i`, `a ≠ e_i`) are algebraically independent over `ℂ` -/
theorem point_injective (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s₀) (i : Fin 3) {w : 𝕂} {d : ℕ} (hd : 0 < d)
    (hw : w ^ d = polyBar (X none)) {y : Idx m₁ m₂ m₃ → 𝕂} (hy : QGraphPointAt AF i y) :
    Function.Injective (MvPolynomial.eval₂Hom
      ((Polynomial.aeval w : Polynomial ℂ →ₐ[ℂ] 𝕂) : Polynomial ℂ →+* 𝕂)
      (fun a : {a : Idx m₁ m₂ m₃ // listOf a = i ∧ a ≠ AF.e i} => y a.1)) := by
  classical
  obtain ⟨-, -, -, hsub⟩ := hy
  set e := AF.e i with he
  let J := {a : Idx m₁ m₂ m₃ // listOf a = i ∧ a ≠ e}
  -- the directions
  have hv : ∀ a : J, ∃ v : Idx m₁ m₂ m₃ → 𝕂, ∀ a' : J, dDir Dx v (y a'.1) = if a = a' then 1 else 0 := by
    intro a
    let u : Idx m₁ m₂ m₃ → 𝕂 := fun b => (if b = a.1 then 1 else 0) - AF.nv i a.1 * (if b = e then 1 else 0)
    have hu1 : u = listPart i u := by
      funext b
      show u b = if listOf b = i then u b else 0
      split_ifs with hb
      · rfl
      · have hba : b ≠ a.1 := fun h => hb (h ▸ a.2.1)
        have hbe : b ≠ e := fun h => hb (h ▸ AF.e_list i)
        show (if b = a.1 then (1 : 𝕂) else 0) - AF.nv i a.1 * (if b = e then 1 else 0) = 0
        rw [if_neg hba, if_neg hbe, mul_zero, sub_zero]
    have hu2 : ∑ b, AF.nv i b * u b = 0 := by
      have : ∀ b, AF.nv i b * u b =
          (if b = a.1 then AF.nv i b else 0) - AF.nv i a.1 * (if b = e then AF.nv i b else 0) := by
        intro b
        show AF.nv i b * ((if b = a.1 then (1 : 𝕂) else 0) - AF.nv i a.1 * (if b = e then 1 else 0)) = _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun b _ => this b, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq' Finset.univ a.1, Finset.sum_ite_eq' Finset.univ e, if_pos (Finset.mem_univ _),
        if_pos (Finset.mem_univ _), AF.normed, mul_one, sub_self]
    obtain ⟨v, hvy⟩ := hsub u hu1 hu2
    refine ⟨v, fun a' => ?_⟩
    rw [hvy]
    show (if a'.1 = a.1 then (1 : 𝕂) else 0) - AF.nv i a.1 * (if a'.1 = e then 1 else 0) = _
    rw [if_neg a'.2.2, mul_zero, sub_zero]
    by_cases h : a = a'
    · rw [if_pos h, if_pos (congrArg Subtype.val h.symm)]
    · rw [if_neg h, if_neg (fun h' => h (Subtype.ext h'.symm))]
  choose v hvJ using hv
  let E : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let δ : Fin (Fintype.card J) → Derivation ℂ 𝕂 𝕂 := fun k => dirD Dx (v (E.symm k))
  let N : Subfield 𝕂 := constSub δ
  have hG0 : AlgebraicIndependent N (fun k : Fin (Fintype.card J) => y (E.symm k).1) := by
    refine GraphGenAlg.algebraicIndependent_of_derivations N δ (fun j a ha => ha j) _ fun j k => ?_
    show dirD Dx (v (E.symm j)) (y (E.symm k).1) = _
    rw [dirD_apply, hvJ]
    by_cases h : j = k
    · rw [if_pos h, if_pos (congrArg E.symm h)]
    · rw [if_neg h, if_neg (fun h' => h (E.symm.injective h'))]
  have hJ : AlgebraicIndependent N (fun a : J => y a.1) := by
    have := hG0.comp E E.injective
    convert this using 1
    funext a
    simp
  have hCN : ∀ a : ℂ, algebraMap ℂ 𝕂 a ∈ N := fun a j => (δ j).map_algebraMap a
  have hwN : w ∈ N := by
    intro j
    show dirD Dx (v (E.symm j)) w = 0
    rw [dirD_apply]
    exact Finset.sum_eq_zero fun b _ => by rw [Dx_w hDx hd hw, mul_zero]
  exact injective_of_transcendental_of_algebraicIndependent N hCN w hwN (w_transcendental hd hw) _ hJ

end Circle.CP
