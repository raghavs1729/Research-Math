import P.S45.TriCyc
import P.S45.Chart4Tri
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Nilpotent

/-!
# S45/TriMain — `TriAlgebra`: the algebraic core of `prop:w2-tri` (B4.2, triangularization)

Proof without the library inputs (Q1)–(Q3) of the paper (`w2-a7.tex`, `alg-inputs.tex`):
1. `C`, `C'` commute with every `A_i` (`TriCyc`), so `U` and `V₀` are stable under the `A_i`, `B_i`.
2. `U = 0` (`U_eq_bot`): for `(i,j,l)` cyclic, `p ∈ B_j B_l B_i U` and `q ∈ B_l B_j B_i U` are killed by `B_j, B_l`,
   hence are projections of elements of `L_i` (`lift_L`); `eq:w2-isoU` with `n = 2` gives
   `ω((A_j A_l + A_l A_j) p, q) = 0`, while `ω(A_l p, A_j q) = 0`; so `ω(B_i p, q) = 0`, i.e.
   `C² B_i = C'² B_i = 0` on `U`, where `C + C'` is injective.
3. So `C + C'` is nilpotent, long words in the `B_i` vanish, and `nilp_of_words` (`TriNil`) applies.
-/

namespace Circle.S45

open Module Tri

attribute [local instance 100] LieRing.ofAssociativeRing

set_option linter.unusedSectionVars false

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (D : TriData V)

namespace TriData

theorem adj (i : Fin 3) (u w : V) : D.ω (brk D.A i u) w = -D.ω u (brk D.A i w) := brk_adj D.ω D.A D.sa i u w

theorem killL {i m : Fin 3} (hm : m ≠ i) {v : V} (hv : v ∈ D.L i) : brk D.A m v = 0 := by
  refine D.nondeg _ fun p => ?_
  rcases cases3 i m with rfl | rfl | rfl
  exacts [absurd rfl hm, (D.kill i v hv p).1, (D.kill i v hv p).2]

theorem decomp (z : V) : ∃ p : Fin 3 → V, (∀ i, p i ∈ D.L i) ∧ z = ∑ i, p i := by
  have hz : z ∈ ⨆ i, D.L i := by rw [D.span]; trivial
  obtain ⟨p, hp⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hz
  exact ⟨p, hp.1, by rw [← hp.2, Finsupp.sum_fintype _ _ (fun _ => rfl)]⟩

theorem words (i j : Fin 3) (hij : i ≠ j) (z p : V) :
    D.ω (brk D.A j (brk D.A i (brk D.A i z))) p = 0 ∧ D.ω (brk D.A i (brk D.A i (brk D.A j z))) p = 0 ∧
      D.ω (brk D.A i (brk D.A j (brk D.A i z))) p = 0 :=
  brk_words D.ω D.skew D.A D.sa ⊤ D.L (fun _ => le_top)
    (fun z _ => D.decomp z) (fun i z hz p _ => D.kill i z hz p) (fun z => ⟨z, trivial, fun p => by simp⟩)
    (fun i z p => by rw [D.comm1, sub_self]; simp) (fun i z p => by rw [D.comm2, sub_self]; simp) i j hij z p

theorem rel : Rel D.A where
  serre := by
    have a1 : ∀ i, ⁅D.A (i + 1), ⁅D.A (i + 1), D.A (i + 2)⁆⁆ = 0 := fun i => by
      change ⁅D.A (i + 1), brk D.A i⁆ = 0
      rw [Ring.lie_def, D.comm1, sub_self]
    have a2 : ∀ i, ⁅D.A (i + 2), ⁅D.A (i + 2), D.A (i + 1)⁆⁆ = 0 := fun i => by
      rw [← lie_skew (D.A (i + 2)) (D.A (i + 1)), lie_neg]
      change -⁅D.A (i + 2), brk D.A i⁆ = 0
      rw [Ring.lie_def, D.comm2, sub_self, neg_zero]
    intro i j
    rcases cases3 i j with rfl | rfl | rfl
    · rw [lie_self, lie_zero]
    · have := a1 (i + 2); rwa [f21, f22] at this
    · have := a2 (i + 1); rwa [f12, f11] at this
  comm := fun i j hij => by
    rcases cases3 j i with rfl | rfl | rfl
    exacts [absurd rfl hij, D.comm1 j, D.comm2 j]
  w1 := fun i j hij => LinearMap.ext fun z => D.nondeg _ fun p => (D.words i j hij z p).2.1
  w2 := fun i j hij => LinearMap.ext fun z => D.nondeg _ fun p => (D.words i j hij z p).1
  w3 := fun i j hij => LinearMap.ext fun z => D.nondeg _ fun p => (D.words i j hij z p).2.2

theorem cc_eq : D.cc = Cp D.A + Cm D.A := by
  simp only [cc, Cp, Cm, CC, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add]; abel

theorem cc_A (i : Fin 3) : D.A i * D.cc = D.cc * D.A i := by
  rw [cc_eq, mul_add, add_mul, Cp_A D.rel, Cm_A D.rel]

theorem cc_B (i : Fin 3) : brk D.A i * D.cc = D.cc * brk D.A i := comm_brk D.cc_A i

variable {D} in
theorem U_stable {T : End ℂ V} (hT : Commute T D.cc) {u : V} (hu : u ∈ D.U) : T u ∈ D.U := by
  rw [U, Submodule.mem_iInf] at hu ⊢
  intro k
  obtain ⟨w, rfl⟩ := hu k
  exact ⟨T w, by rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, (hT.pow_right k).eq]⟩

theorem mem_V0 {v : V} : v ∈ D.V0 ↔ ∃ k : ℕ, (D.cc ^ k) v = 0 := by
  rw [V0, Submodule.mem_iSup_of_directed]
  · rfl
  · exact (monotone_nat_of_le_succ fun k v hv => by
      rw [LinearMap.mem_ker] at hv ⊢; rw [pow_succ', mul_apply_eq_comp, hv, map_zero]).directed_le

variable {D} in
theorem V0_stable {T : End ℂ V} (hT : Commute T D.cc) {v : V} (hv : v ∈ D.V0) : T v ∈ D.V0 := by
  obtain ⟨k, hk⟩ := D.mem_V0.1 hv
  exact D.mem_V0.2 ⟨k, by
    rw [← mul_apply_eq_comp, ← (hT.pow_right k).eq, mul_apply_eq_comp, hk, map_zero]⟩

theorem compl : IsCompl D.V0 D.U := LinearMap.isCompl_iSup_ker_pow_iInf_range_pow D.cc

theorem U_V0 {u : V} (hu : u ∈ D.U) (hv : u ∈ D.V0) : u = 0 :=
  Submodule.disjoint_def.1 D.compl.disjoint u hv hu

theorem inj {u : V} (hu : u ∈ D.U) (h : D.cc u = 0) : u = 0 :=
  D.U_V0 hu (D.mem_V0.2 ⟨1, by simpa using h⟩)

theorem inj_B {u : V} (hu : u ∈ D.U) (h : ∀ i, brk D.A i u = 0) : u = 0 := by
  refine D.inj hu ?_
  simp [cc, h]

theorem comA (i : Fin 3) : Commute (D.A i) D.cc := D.cc_A i
theorem comB (i : Fin 3) : Commute (brk D.A i) D.cc := D.cc_B i

/-- an element of `U` killed by `B_j`, `B_l` is the projection of an element of `L_i` -/
theorem lift_L (i : Fin 3) {u : V} (hu : u ∈ D.U) (h : ∀ m, m ≠ i → brk D.A m u = 0) :
    ∃ v ∈ D.L i, v - u ∈ D.V0 := by
  obtain ⟨v, hv, hs⟩ := D.decomp u
  have hd : ∀ m, ∃ a ∈ D.U, v m - a ∈ D.V0 := fun m => by
    have : v m ∈ D.V0 ⊔ D.U := by rw [D.compl.sup_eq_top]; trivial
    obtain ⟨w, hw, a, ha, e⟩ := Submodule.mem_sup.1 this
    exact ⟨a, ha, by rw [← e, add_sub_cancel_right]; exact hw⟩
  choose a ha hva using hd
  have hsum : u = ∑ m, a m := by
    rw [← sub_eq_zero]
    refine D.U_V0 (sub_mem hu (sum_mem fun m _ => ha m)) ?_
    nth_rewrite 1 [hs]
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun m _ => hva m
  have hk : ∀ m n, m ≠ n → brk D.A m (a n) = 0 := fun m n hmn => by
    refine D.U_V0 (U_stable (D.comB m) (ha n)) ?_
    have := V0_stable (D.comB m) (hva n)
    rw [map_sub, D.killL hmn (hv n), zero_sub] at this
    exact neg_mem_iff.1 this
  have h0 : ∀ m, m ≠ i → a m = 0 := fun m hm => by
    refine D.inj_B (ha m) fun n => ?_
    by_cases hn : n = m
    · subst hn
      have := h n hm
      rwa [hsum, map_sum, Finset.sum_eq_single n (fun b _ hb => hk n b hb.symm) (by simp)] at this
    · exact hk n m hn
  refine ⟨v i, hv i, ?_⟩
  rw [hsum, Finset.sum_eq_single i (fun b _ hb => h0 b hb) (by simp)]
  exact hva i

/-- `eq:w2-isoU` for `n = 2`, polarized -/
theorem iso2 (hI : D.IsoU) (i j l : Fin 3) {p q : V} (hp : p ∈ D.U) (hq : q ∈ D.U)
    (hp' : ∀ m, m ≠ i → brk D.A m p = 0) (hq' : ∀ m, m ≠ i → brk D.A m q = 0) :
    D.ω (D.A j (D.A l p)) q + D.ω (D.A l (D.A j p)) q = 0 := by
  obtain ⟨v, hv, hvp⟩ := D.lift_L i hp hp'
  obtain ⟨w, hw, hwq⟩ := D.lift_L i hq hq'
  have key := fun a => hI a 2 i v hv w hw p hp q hq hvp hwq
  have s1 : ∀ j, ∑ m, (Pi.single j 1 : Fin 3 → ℂ) m • D.A m = D.A j := fun j => by
    simp [Pi.single_apply, ite_smul]
  have s2 : ∑ m, (Pi.single j 1 + Pi.single l 1 : Fin 3 → ℂ) m • D.A m = D.A j + D.A l := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, s1]
  have k1 := key (Pi.single j 1); have k2 := key (Pi.single l 1); have k3 := key (Pi.single j 1 + Pi.single l 1)
  rw [s1] at k1 k2
  rw [s2] at k3
  simp only [pow_two, mul_apply_eq_comp, LinearMap.add_apply, map_add] at k1 k2 k3
  linear_combination k3 - k1 - k2

/-- applying a vanishing word -/
theorem w3' {i j : Fin 3} (hij : i ≠ j) (x : V) : brk D.A i (brk D.A j (brk D.A i x)) = 0 :=
  LinearMap.congr_fun (D.rel.w3 i j hij) x
theorem w1' {i j : Fin 3} (hij : i ≠ j) (x : V) : brk D.A i (brk D.A i (brk D.A j x)) = 0 :=
  LinearMap.congr_fun (D.rel.w1 i j hij) x
theorem cA' {i j : Fin 3} (hij : i ≠ j) (x : V) : D.A i (brk D.A j x) = brk D.A j (D.A i x) :=
  LinearMap.congr_fun (D.rel.comm i j hij) x

/-- `C_{ijl}` for `(i,j,l) = (i,i+1,i+2)` and its reverse -/
theorem cc_FG (i : Fin 3) : D.cc = CC (brk D.A) i (i + 1) (i + 2) + CC (brk D.A) i (i + 2) (i + 1) := by
  simp only [cc, CC, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, zero_add] <;>
    abel

theorem CC_comB {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (m : Fin 3) (x : V) :
    CC (brk D.A) i j l (brk D.A m x) = brk D.A m (CC (brk D.A) i j l x) := by
  have : ∀ m, brk D.A m * CC (brk D.A) i j l = CC (brk D.A) i j l * brk D.A m := by
    rcases CC_cases (A := D.A) hij hil hjl with h | h <;> rw [h]
    exacts [comm_brk (Cp_A D.rel), comm_brk (Cm_A D.rel)]
  exact (LinearMap.congr_fun (this m) x).symm

/-- `C_{ijl} B_i = B_i B_j B_l B_i` -/
theorem CC_B' {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (x : V) :
    CC (brk D.A) i j l (brk D.A i x) = brk D.A i (brk D.A j (brk D.A l (brk D.A i x))) :=
  LinearMap.congr_fun (CC_B D.rel hij hil) x

theorem CC_comA {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (m : Fin 3) (x : V) :
    CC (brk D.A) i j l (D.A m x) = D.A m (CC (brk D.A) i j l x) := by
  have : ∀ m, D.A m * CC (brk D.A) i j l = CC (brk D.A) i j l * D.A m := by
    rcases CC_cases (A := D.A) hij hil hjl with h | h <;> rw [h]
    exacts [Cp_A D.rel, Cm_A D.rel]
  exact (LinearMap.congr_fun (this m) x).symm

/-- `ω(B_i p, q) = 0` for `p = B_j B_l B_i x`, `q = B_l B_j B_i y` -/
theorem pair_zero (hI : D.IsoU) (i : Fin 3) {x y : V} (hx : x ∈ D.U) (hy : y ∈ D.U) :
    D.ω (brk D.A i (brk D.A (i + 1) (brk D.A (i + 2) (brk D.A i x))))
      (brk D.A (i + 2) (brk D.A (i + 1) (brk D.A i y))) = 0 := by
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have hil : i ≠ i + 2 := by fin_cases i <;> decide
  have hjl : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  set j := i + 1 with hj
  set l := i + 2 with hl
  have hm : ∀ m, m ≠ i → m = j ∨ m = l := fun m hm => (cases3 i m).resolve_left hm
  have sB := fun m {u : V} (hu : u ∈ D.U) => U_stable (D.comB m) hu
  have sA := fun m {u : V} (hu : u ∈ D.U) => U_stable (D.comA m) hu
  set p := brk D.A j (brk D.A l (brk D.A i x)) with hp
  set q := brk D.A l (brk D.A j (brk D.A i y)) with hq
  have hpU : p ∈ D.U := sB j (sB l (sB i hx))
  have hqU : q ∈ D.U := sB l (sB j (sB i hy))
  have h2 := D.iso2 hI i j l hpU hqU
    (fun m h => by
      rcases hm m h with rfl | rfl
      · exact D.w1' hjl _
      · exact D.w3' hjl.symm _)
    (fun m h => by
      rcases hm m h with rfl | rfl
      · exact D.w3' hjl _
      · exact D.w1' hjl.symm _)
  -- `B_l A_l p = 0`
  have h3 : brk D.A l (D.A l p) = 0 := by
    refine D.inj (sB l (sA l hpU)) ?_
    rw [D.cc_FG i, LinearMap.add_apply]
    have e1 : CC (brk D.A) i j l (brk D.A l (D.A l p)) = 0 := by
      rw [← CC_rot, ← CC_rot, D.CC_B' hil.symm hjl.symm, hp, D.cA' hjl.symm, D.w3' hjl, map_zero, map_zero]
    have e2 : CC (brk D.A) i l j (brk D.A l (D.A l p)) = 0 := by
      rw [D.CC_comB hil hij hjl.symm, D.CC_comA hil hij hjl.symm, hp, D.CC_comB hil hij hjl.symm,
        D.CC_comB hil hij hjl.symm, D.CC_B' hil hij, D.w3' hil.symm]
      simp
    rw [e1, e2, add_zero]
  have h4 : D.ω (D.A l p) (D.A j q) = 0 := by
    rw [hq, D.cA' hjl, ← neg_eq_zero, ← D.adj, h3]; simp
  have h5 : D.ω (D.A j (D.A l p)) q = 0 := by rw [D.sa]; exact h4
  have e : brk D.A i p = D.A j (D.A l p) - D.A l (D.A j p) := rfl
  rw [e, map_sub, LinearMap.sub_apply]
  linear_combination 2 * h5 - h2

theorem cc_adj (u w : V) : D.ω (D.cc u) w = -D.ω u (D.cc w) := by
  simp only [cc, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add, LinearMap.add_apply, mul_apply_eq_comp,
    map_add, D.adj, neg_neg]
  ring

theorem U_orth_V0 {u v : V} (hu : u ∈ D.U) (hv : v ∈ D.V0) : D.ω u v = 0 := by
  obtain ⟨k, hk⟩ := D.mem_V0.1 hv
  rw [U, Submodule.mem_iInf] at hu
  obtain ⟨w, rfl⟩ := hu k
  have : ∀ k w v, D.ω ((D.cc ^ k) w) v = (-1) ^ k * D.ω w ((D.cc ^ k) v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro w v
      rw [pow_succ', mul_apply_eq_comp, D.cc_adj, ih, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']; ring
  rw [this, hk, map_zero, mul_zero]

/-- `ω` is nondegenerate on `U` -/
theorem nondeg_U {u : V} (hu : u ∈ D.U) (h : ∀ w ∈ D.U, D.ω u w = 0) : u = 0 := by
  refine D.nondeg u fun w => ?_
  have : w ∈ D.V0 ⊔ D.U := by rw [D.compl.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 this
  rw [map_add, D.U_orth_V0 hu ha, h b hb, add_zero]

theorem adj' (i : Fin 3) (u w : V) : D.ω u (brk D.A i w) = -D.ω (brk D.A i u) w := by rw [D.adj, neg_neg]

/-- **`U = 0`** (`prop:w2-tri`, part (iv)) -/
theorem U_eq_bot (hI : D.IsoU) : D.U = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  refine D.inj_B hy fun i => ?_
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have hil : i ≠ i + 2 := by fin_cases i <;> decide
  have hjl : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have sB := fun m {u : V} (hu : u ∈ D.U) => U_stable (D.comB m) hu
  have pz := fun {x y : V} (hx : x ∈ D.U) (hy : y ∈ D.U) => D.pair_zero hI i hx hy
  have eF := D.CC_B' hij hil
  have eG := D.CC_B' hil hij
  have cF := D.CC_comB hij hil hjl
  have cG := D.CC_comB hil hij hjl.symm
  have hF : CC (brk D.A) i (i + 1) (i + 2) (CC (brk D.A) i (i + 1) (i + 2) (brk D.A i y)) = 0 := by
    have e : CC (brk D.A) i (i + 1) (i + 2) (CC (brk D.A) i (i + 1) (i + 2) (brk D.A i y)) =
        brk D.A i (brk D.A (i + 1) (brk D.A (i + 2) (brk D.A i (brk D.A (i + 1) (brk D.A (i + 2)
          (brk D.A i y)))))) := by
      rw [eF y, eF]
    rw [e]
    refine D.nondeg_U (sB _ (sB _ (sB _ (sB _ (sB _ (sB _ (sB _ hy))))))) fun w hw => ?_
    have := pz hy hw
    rw [D.adj', D.adj', D.adj', neg_neg, neg_eq_zero] at this
    exact this
  have hG : CC (brk D.A) i (i + 2) (i + 1) (CC (brk D.A) i (i + 2) (i + 1) (brk D.A i y)) = 0 := by
    have e : CC (brk D.A) i (i + 2) (i + 1) (CC (brk D.A) i (i + 2) (i + 1) (brk D.A i y)) =
        brk D.A i (brk D.A (i + 2) (brk D.A (i + 1) (brk D.A i (brk D.A (i + 2) (brk D.A (i + 1)
          (brk D.A i y)))))) := by
      rw [eG y, eG]
    rw [e]
    refine D.nondeg_U (sB _ (sB _ (sB _ (sB _ (sB _ (sB _ (sB _ hy))))))) fun w hw => ?_
    have := pz hw hy
    rw [D.adj, D.adj, D.adj, D.adj, neg_neg, neg_neg] at this
    rw [D.skew, this, neg_zero]
  have FG : ∀ z, CC (brk D.A) i (i + 1) (i + 2) (CC (brk D.A) i (i + 2) (i + 1) (brk D.A i z)) = 0 := fun z => by
    rw [eG, eF, D.w3' hil.symm, map_zero, map_zero]
  have GF : ∀ z, CC (brk D.A) i (i + 2) (i + 1) (CC (brk D.A) i (i + 1) (i + 2) (brk D.A i z)) = 0 := fun z => by
    rw [eF, eG, D.w3' hij.symm, map_zero, map_zero]
  have hb : brk D.A i y ∈ D.U := sB i hy
  refine D.inj hb (D.inj (U_stable (Commute.refl _) hb) ?_)
  rw [D.cc_FG i]
  simp only [LinearMap.add_apply, map_add, hF, hG, FG, GF, add_zero]

theorem cc_nil (hI : D.IsoU) : IsNilpotent D.cc := by
  have h : D.V0 = ⊤ := by have := D.compl.sup_eq_top; rwa [D.U_eq_bot hI, sup_bot_eq] at this
  have hv : ∀ v, ∃ k : ℕ, (D.cc ^ k) v = 0 := fun v => D.mem_V0.1 (by rw [h]; trivial)
  exact Module.End.isNilpotent_iff_of_finite.2 hv

/-- **`TriData.nilpotent`**: the Lie algebra generated by the `A_i` and `Z` is nilpotent, in any universe -/
theorem nilpotent (hI : D.IsoU) : LieRing.IsNilpotent (lieGen (Set.range D.A ∪ D.Z)) := by
  obtain ⟨N, hN⟩ := words_vanish D.rel D.nilB (D.cc_eq ▸ D.cc_nil hI)
  exact nilp_of_words D.rel.serre (fun z hz => (D.Z_comm z hz).1) (fun z hz => (D.Z_comm z hz).2) hN

end TriData

/-- **the algebraic core of `prop:w2-tri`** (B4.2), statement `TriAlgebra` of `Chart4Tri` verbatim -/
theorem triAlgebra_proof : TriAlgebra := fun _ _ _ _ D hI => D.nilpotent hI

end Circle.S45
