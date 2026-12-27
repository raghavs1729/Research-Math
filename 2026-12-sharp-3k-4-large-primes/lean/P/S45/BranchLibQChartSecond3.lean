import P.S45.BranchLibQBase
import P.S45.BranchLibQChartSecond2

/-!
# B3.6 `secondForms_identity` at a good point: conclusion

`secondForms_pt`: at a chart point with the product structure (`hsep`), `NondegPt`, and `BEGood` (some combination of
the forms `ω(A_g p, A_{g'} q)`, `p, q` in one list, has a nonsingular `b_E × b_E` minor on `H₀`), with claim (4)
`b_D = b_E`, conclusion of `secondForms_identity` holds.
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}

/-- a combination of rank `b_E` on `H₀` at the point -/
def BEGood (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) : Prop :=
  ∃ (N : ℕ) (l : Fin N → Fin 3) (ps qs : Fin N → Idx m₁ m₂ m₃ → ℂ) (coef : Fin N → ℂ)
    (g g' : Fin (bEs T) → Idx m₁ m₂ m₃ → ℂ) (r r' : Fin N → Fin (bEs T) → Idx m₁ m₂ m₃ → ℂ),
    (∀ a, ps a ∈ (onList (l a) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) ∧
    (∀ a, qs a ∈ (onList (l a) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) ∧
    (∀ i, g i ∈ G.H0 T t v) ∧ (∀ i, g' i ∈ G.H0 T t v) ∧
    (∀ a i z, G.ωth T t v ρ (r a i) z = G.theta T t v ρ (g i) (ps a) z) ∧
    (∀ a i z, G.ωth T t v ρ (r' a i) z = G.theta T t v ρ (g' i) (qs a) z) ∧
    (Matrix.of fun i j => ∑ a, coef a * G.ωth T t v ρ (r a i) (r' a j)).det ≠ 0

namespace GoodPt

variable (Q : GoodPt G T t v)

/-- `K` as a submodule -/
def KS (_ : GoodPt G T t v) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) := LinearMap.ker (T.Lt t (G.y t v)).mulVecLin

theorem mem_KS (k : Idx m₁ m₂ m₃ → ℂ) : k ∈ Q.KS ↔ k ∈ G.Kker T t v := by
  rw [KS, LinearMap.mem_ker, Matrix.mulVecLin_apply]; rfl

/-- the forms `Bt` on `K` -/
def BtL (p q : Idx m₁ m₂ m₃ → ℂ) : Q.KS →ₗ[ℂ] Q.KS →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun h h' => Q.Bt p q h h')
    (fun h₁ h₂ h' => by
      rw [Q.Bt_eq_theta ((Q.mem_KS _).1 (h₁ + h₂).2), Q.Bt_eq_theta ((Q.mem_KS _).1 h₁.2),
        Q.Bt_eq_theta ((Q.mem_KS _).1 h₂.2), Submodule.coe_add, theta_add1])
    (fun c h h' => by
      rw [Q.Bt_eq_theta ((Q.mem_KS _).1 (c • h).2), Q.Bt_eq_theta ((Q.mem_KS _).1 h.2), Submodule.coe_smul,
        theta_smul1, smul_eq_mul])
    (fun h h₁ h₂ => by
      rw [Q.Bt_eq_theta' ((Q.mem_KS _).1 (h₁ + h₂).2), Q.Bt_eq_theta' ((Q.mem_KS _).1 h₁.2),
        Q.Bt_eq_theta' ((Q.mem_KS _).1 h₂.2), Submodule.coe_add, theta_add1]; ring)
    (fun c h h' => by
      rw [Q.Bt_eq_theta' ((Q.mem_KS _).1 (c • h').2), Q.Bt_eq_theta' ((Q.mem_KS _).1 h'.2), Submodule.coe_smul,
        theta_smul1, smul_eq_mul]; ring)

theorem BtL_apply (p q : Idx m₁ m₂ m₃ → ℂ) (h h' : Q.KS) : Q.BtL p q h h' = Q.Bt p q h h' := rfl

/-- symmetrized -/
def BsL (p q : Idx m₁ m₂ m₃ → ℂ) : Q.KS →ₗ[ℂ] Q.KS →ₗ[ℂ] ℂ := Q.BtL p q + (Q.BtL p q).flip

theorem BsL_apply (p q : Idx m₁ m₂ m₃ → ℂ) (h h' : Q.KS) : Q.BsL p q h h' = Q.Bt p q h h' + Q.Bt p q h' h := rfl

/-- combinations -/
def comb {m : Type*} [Fintype m] (ps qs : m → Idx m₁ m₂ m₃ → ℂ) (coef : m → ℂ) : Q.KS →ₗ[ℂ] Q.KS →ₗ[ℂ] ℂ :=
  ∑ a, coef a • Q.BsL (ps a) (qs a)

theorem comb_apply {m : Type*} [Fintype m] (ps qs : m → Idx m₁ m₂ m₃ → ℂ) (coef : m → ℂ) (h h' : Q.KS) :
    Q.comb ps qs coef h h' = ∑ a, coef a * (Q.Bt (ps a) (qs a) h h' + Q.Bt (ps a) (qs a) h' h) := by
  simp only [comb, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, BsL_apply]

theorem comb_symm {m : Type*} [Fintype m] (ps qs : m → Idx m₁ m₂ m₃ → ℂ) (coef : m → ℂ) (h h' : Q.KS) :
    Q.comb ps qs coef h h' = Q.comb ps qs coef h' h := by
  rw [comb_apply, comb_apply]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `H₀` inside `K` -/
def H0S : Submodule ℂ Q.KS := LinearMap.ker ((nuL_Q G t v).comp Q.KS.subtype)

theorem mem_H0S (k : Q.KS) : k ∈ Q.H0S ↔ G.nu t v k = 0 := by
  rw [H0S, LinearMap.mem_ker]; rfl

theorem mem_line {w x : Q.KS} (hx : x ∈ Q.H0S ⊔ ℂ ∙ w) : ∃ c : ℂ, G.nu t v ((x : Idx m₁ m₂ m₃ → ℂ) - c • w) = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
  refine ⟨c, ?_⟩
  simp only [Submodule.coe_add, Submodule.coe_smul, add_sub_cancel_right]
  exact (Q.mem_H0S a).1 ha

/-- **the line bound for combinations** -/
theorem lineBound (hbound : twoR T ≤ twoK T + 2) (hrk : (T.Lt t (G.y t v)).rank = twoK T)
    (hb4 : bDs T = bEs T) {m : Type*} [Fintype m] (l : m → Fin 3) (ps qs : m → Idx m₁ m₂ m₃ → ℂ)
    (hps : ∀ a, ps a ∈ (onList (l a) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hqs : ∀ a, qs a ∈ (onList (l a) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (coef : m → ℂ) :
    LineBound (Q.comb ps qs coef) Q.H0S (bEs T) := by
  classical
  intro w h h' hh hh'
  -- a vector `w'` off `H₀` whose line contains the given one
  obtain ⟨w', hw'K, hw'⟩ : ∃ w' : Q.KS, G.nu t v w' ≠ 0 ∧ Q.H0S ⊔ ℂ ∙ w ≤ Q.H0S ⊔ ℂ ∙ w' := by
    by_cases hw : G.nu t v w = 0
    · obtain ⟨k, hk, hkν⟩ := Q.hi (Pi.single 0 1)
      refine ⟨⟨k, (Q.mem_KS k).2 hk⟩, by rw [show ((⟨k, _⟩ : Q.KS) : Idx m₁ m₂ m₃ → ℂ) = k from rfl, hkν]; simp, ?_⟩
      exact sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.mem_sup_left ((Q.mem_H0S w).2 hw)))
    · exact ⟨w, hw, le_rfl⟩
  choose c hc using fun i => Q.mem_line (hw' (hh i))
  choose c' hc' using fun i => Q.mem_line (hw' (hh' i))
  by_contra hdet
  have hsym : ∀ a i j, Q.Bt (ps a) (qs a) (h' j) (h i) = Q.Bt (ps a) (qs a) (h i) (h' j) := fun a i j =>
    (Q.Bt_symm hbound hrk ((Q.mem_KS _).1 w'.2) hw'K (hps a) (hqs a) ((Q.mem_KS _).1 (h i).2)
      ((Q.mem_KS _).1 (h' j).2) (hc i) (hc' j)).symm
  have e : Gm (Q.comb ps qs coef) h h' =
      Matrix.of fun i j => ∑ a, (2 * coef a) * Q.Bt (ps a) (qs a) (h i) (h' j) := by
    ext i j
    simp only [Gm, Matrix.of_apply, comb_apply, hsym]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e] at hdet
  have := Q.Bt_bound hbound hrk ((Q.mem_KS _).1 w'.2) hw'K l ps qs hps hqs (fun a => 2 * coef a)
    (fun i => (h i : Idx m₁ m₂ m₃ → ℂ)) (fun i => (h' i : Idx m₁ m₂ m₃ → ℂ)) c c'
    (fun i => (Q.mem_KS _).1 (h i).2) (fun i => (Q.mem_KS _).1 (h' i).2) hc hc' hdet
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, hb4] at this
  omega

include Q in
/-- **B3.6 at a good point** -/
theorem secondForms_pt (hbound : twoR T ≤ twoK T + 2) (hrk : (T.Lt t (G.y t v)).rank = twoK T)
    (hb4 : bDs T = bEs T) {ρ : ℂ} (hρ : DetRel G T t v ρ) (hbE : BEGood G T t v ρ) :
    ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ G.Kker T t v) ∧
      (∀ j, G.nu t v (vs j) = Pi.single j 1) ∧
      ∀ (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
        (∀ j, G.Represents T t v ρ (vs j) (A j)) →
        ∀ (i : Fin 3) (p q : Idx m₁ m₂ m₃ → ℂ), p ∈ onList i → q ∈ onList i → ∀ j k,
          G.ωth T t v ρ (A j p) (A k q) = -G.ωth T t v ρ (A k p) (A j q) := by
  classical
  obtain rfl : ρ = Q.ρ₀ := Q.rho_eq hρ
  obtain ⟨N, l, ps, qs, coef, g, g', r, r', hps, hqs, hg, hg', hr, hr', hdet⟩ := hbE
  have hgK : ∀ i, g i ∈ Q.KS := fun i => (Q.mem_KS _).2 (hg i).1
  have hg'K : ∀ i, g' i ∈ Q.KS := fun i => (Q.mem_KS _).2 (hg' i).1
  -- the minor in terms of `Bt`
  have hdetB : (Matrix.of fun i j => ∑ a, coef a * Q.Bt (ps a) (qs a) (g i) (g' j)).det ≠ 0 := by
    have e : (Matrix.of fun i j => ∑ a, coef a * G.ωth T t v Q.ρ₀ (r a i) (r' a j)) =
        Matrix.of fun i j => ∑ a, coef a * Q.Bt (ps a) (qs a) (g i) (g' j) := by
      ext i j
      simp only [Matrix.of_apply]
      exact Finset.sum_congr rfl fun a _ => by rw [Q.Bt_indep (hg i).1 (hr a i) (hr' a j) (hg' j).1]
    rwa [e] at hdet
  -- symmetry on `H₀`
  obtain ⟨k₀, hk₀, hk₀ν⟩ := Q.hi (Pi.single 0 1)
  have hνk₀ : G.nu t v k₀ ≠ 0 := by rw [hk₀ν]; simp
  have hsymH : ∀ a i j, Q.Bt (ps a) (qs a) (g' j) (g i) = Q.Bt (ps a) (qs a) (g i) (g' j) := fun a i j =>
    (Q.Bt_symm hbound hrk hk₀ hνk₀ (hps a) (hqs a) (hg i).1 (hg' j).1 (c := 0) (c' := 0)
      (by rw [zero_smul, sub_zero]; exact (hg i).2) (by rw [zero_smul, sub_zero]; exact (hg' j).2)).symm
  set β₀ := Q.comb ps qs coef
  set gS : Fin (bEs T) → Q.KS := fun i => ⟨g i, hgK i⟩
  set g'S : Fin (bEs T) → Q.KS := fun i => ⟨g' i, hg'K i⟩
  have hgH : ∀ i, gS i ∈ Q.H0S := fun i => (Q.mem_H0S _).2 (hg i).2
  have hg'H : ∀ i, g'S i ∈ Q.H0S := fun i => (Q.mem_H0S _).2 (hg' i).2
  have hG : (Gm β₀ gS g'S).det ≠ 0 := by
    have e : Gm β₀ gS g'S = (2 : ℂ) • Matrix.of fun i j => ∑ a, coef a * Q.Bt (ps a) (qs a) (g i) (g' j) := by
      ext i j
      simp only [Gm, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, β₀, comb_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [show ((gS i : Q.KS) : Idx m₁ m₂ m₃ → ℂ) = g i from rfl,
          show ((g'S j : Q.KS) : Idx m₁ m₂ m₃ → ℂ) = g' j from rfl, hsymH]; ring
    rw [e, det_smul]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hdetB
  obtain ⟨g'', hg''H, hG''⟩ := exists_principal_sym (fun a _ a' _ => Q.comb_symm ps qs coef a a') gS g'S hgH hg'H hG
  -- the lifts
  have hlift : ∀ j : Fin 3, ∃ vj : Q.KS, (∀ i, β₀ vj (g'' i) = 0) ∧ G.nu t v vj = Pi.single j 1 := by
    intro j
    obtain ⟨k, hk, hkν⟩ := Q.hi (Pi.single j 1)
    obtain ⟨c, hc⟩ := exists_orth_decomp (fun a a' => Q.comb_symm ps qs coef a a') g'' hG'' ⟨k, (Q.mem_KS k).2 hk⟩
    refine ⟨⟨k, (Q.mem_KS k).2 hk⟩ - ∑ i, c i • g'' i, hc, ?_⟩
    rw [Submodule.coe_sub, ← nuL_apply_Q, map_sub, nuL_apply_Q, nuL_apply_Q]
    simp only [Submodule.coe_sum, Submodule.coe_smul, hkν]
    rw [← nuL_apply_Q, map_sum]
    simp only [map_smul, nuL_apply_Q, (Q.mem_H0S _).1 (hg''H _), smul_zero, Finset.sum_const_zero, sub_zero]
  choose vS hvS0 hvSν using hlift
  refine ⟨fun j => vS j, fun j => (Q.mem_KS _).1 (vS j).2, hvSν, fun A hA i p q hp hq j k => ?_⟩
  -- isotropy for the pair `(p, q)`
  have hiso : Q.BsL p q (vS j) (vS k) = 0 := by
    refine isotropic β₀ (Q.BsL p q) (H := Q.H0S) (b := bEs T) (fun lam a a' => ?_) (fun lam => ?_) g'' hg''H hG''
      (hvS0 j) (hvS0 k)
    · have hs : β₀ a a' = β₀ a' a := Q.comb_symm ps qs coef a a'
      simp only [LinearMap.add_apply, LinearMap.smul_apply, BsL_apply, smul_eq_mul, hs]
      ring
    · have e : β₀ + lam • Q.BsL p q = Q.comb (Option.elim · p ps) (Option.elim · q qs)
          (Option.elim · lam coef) := by
        refine LinearMap.ext fun a => LinearMap.ext fun a' => ?_
        simp only [β₀, comb, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, Fintype.sum_option,
          Option.elim_none, Option.elim_some, smul_eq_mul]
        ring
      rw [e]
      exact Q.lineBound hbound hrk hb4 (Option.elim · i l) _ _ (by rintro (_ | a); exacts [hp, hps a])
        (by rintro (_ | a); exacts [hq, hqs a]) _
  rw [BsL_apply] at hiso
  rw [Q.Bt_indep ((Q.mem_KS _).1 (vS j).2) (hA j p) (hA k q) ((Q.mem_KS _).1 (vS k).2),
    Q.Bt_indep ((Q.mem_KS _).1 (vS k).2) (hA k p) (hA j q) ((Q.mem_KS _).1 (vS j).2)]
  linear_combination hiso

end GoodPt

/-- **B3.6, corrected (pointwise)**: the original statement with two added hypotheses at the point,
`NondegPt` and `BEGood` -/
theorem secondForms_identity_good (hU : True) (_hstrip : StripTheorem)
    (MM : TrioN m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    (hb4 : bDs MM.T = bEs MM.T)
    (ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (hpt : G.Pt t v)
    (hρ : ∀ p, ∀ h ∈ G.Kker MM.T t v, ∀ l ∈ G.Kker MM.T t v,
      tau3 MM.T t p h l = ρ t v * FocalChart.det3 (G.nu t v p) (G.nu t v h) (G.nu t v l))
    (hnd : NondegPt MM.T G t v) (hbE : BEGood G MM.T t v (ρ t v)) :
    ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ G.Kker MM.T t v) ∧
      (∀ j, G.nu t v (vs j) = Pi.single j 1) ∧
      ∀ (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
        (∀ j, G.Represents MM.T t v (ρ t v) (vs j) (A j)) →
        ∀ (i : Fin 3) (p q : Idx m₁ m₂ m₃ → ℂ), p ∈ onList i → q ∈ onList i → ∀ j k,
          G.ωth MM.T t v (ρ t v) (A j p) (A k q) = -G.ωth MM.T t v (ρ t v) (A k p) (A j q) := by
  have hn := nonempty3_of_MM MM
  obtain ⟨Q⟩ := exists_goodPt hn hG hsep hpt hnd
  exact Q.secondForms_pt MM.rank (pt_rank hG hpt) hb4 hρ hbE

end S3Q
