import P.S45.IsoActive
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.DirectSum.Module

/-!
# S45/IsoSpectral — the joint spaces of the commuting family `{A_a} ∪ Z` (spectral part of `ActiveAt`)

For a commuting family `f` of operators on a finite-dimensional complex space: finitely many joint generalized
eigenspaces `jsp f χ`, projections `π_l` onto them with sum `1` (`Iso.exists_spectral`), preserving every subspace
stable under the family (`Iso.proj_stable`), commuting with every operator commuting with the family
(`Iso.proj_comm`); for a form making the family self-adjoint, distinct joint spaces are orthogonal (`Iso.jsp_orth`).

For `TriData`: `TriData.JointSp D a μ ψ` is the joint generalized eigenspace of `A_a` (for `μ`) and `Z` (for `ψ`),
the `V_λ` of `prop:w2-tri` (iii) (`w2-a7.tex` l.212–222); `TriData.CanonActive D a` is the activity interface stated
on these canonical spaces (no existential data except the predicate), and `TriData.activeAt_of_canon` proves
`ActiveAt D a` from it. `TriData.isoU_of_canon`: `CanonActive` on a nonempty open set of `a` with `a₁a₂a₃ ≠ 0` gives
`D.IsoU`.
-/

open Module

noncomputable section

namespace Circle

namespace S45

namespace Iso

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- joint generalized eigenspace of a family -/
def jsp {κ : Type*} (f : κ → End ℂ V) (χ : κ → ℂ) : Submodule ℂ V := ⨅ i, (f i).maxGenEigenspace (χ i)

omit [FiniteDimensional ℂ V] in
theorem jsp_gen {κ : Type*} {f : κ → End ℂ V} {χ : κ → ℂ} {x : V} (hx : x ∈ jsp f χ) (i : κ) :
    ∃ k : ℕ, ((f i - χ i • (1 : End ℂ V)) ^ k) x = 0 :=
  (Module.End.mem_maxGenEigenspace _ _ _).1 ((Submodule.mem_iInf _).1 hx i)

theorem exists_proj {n : ℕ} (W : Fin n → Submodule ℂ V) (hind : iSupIndep W) (htop : ⨆ l, W l = ⊤) :
    ∃ π : Fin n → End ℂ V, (∀ l u, π l u ∈ W l) ∧ (∀ l, ∀ x ∈ W l, π l x = x) ∧
      (∀ l l', l ≠ l' → ∀ x ∈ W l, π l' x = 0) ∧ ∀ u, ∑ l, π l u = u := by
  classical
  have hint : DirectSum.IsInternal W :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let E := (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hint).symm
  let π : Fin n → End ℂ V := fun l =>
    (W l).subtype ∘ₗ DirectSum.component ℂ (Fin n) (fun i => W i) l ∘ₗ E.toLinearMap
  have h1 : ∀ l, ∀ x ∈ W l, π l x = x := fun l x hx => by
    show ((E x) l : V) = x
    rw [hint.ofBijective_coeLinearMap_of_mem hx]
  have h2 : ∀ l l', l ≠ l' → ∀ x ∈ W l, π l' x = 0 := fun l l' hll x hx => by
    show ((E x) l' : V) = 0
    rw [hint.ofBijective_coeLinearMap_of_mem_ne hll hx]; rfl
  refine ⟨π, fun l u => Submodule.coe_mem _, h1, h2, fun u => ?_⟩
  have hu : u ∈ ⨆ l, W l := by rw [htop]; trivial
  refine Submodule.iSup_induction W (motive := fun u => ∑ l, π l u = u) hu (fun i x hx => ?_) (by simp)
    (fun x y hx hy => by simp only [map_add, Finset.sum_add_distrib, hx, hy])
  rw [Finset.sum_eq_single i (fun l' _ hne => h2 i l' (Ne.symm hne) x hx)
    (fun h => absurd (Finset.mem_univ i) h), h1 i x hx]

/-- the finitely many joint spaces of a commuting family, with their projections -/
theorem exists_spectral {κ : Type*} (f : κ → End ℂ V) (hcom : ∀ i j, Commute (f i) (f j)) :
    ∃ (n : ℕ) (χ : Fin n → κ → ℂ) (π : Fin n → End ℂ V),
      Function.Injective χ ∧ (∀ χ0, jsp f χ0 ≠ ⊥ → ∃ l, χ l = χ0) ∧
      (∀ l u, π l u ∈ jsp f (χ l)) ∧ (∀ l, ∀ x ∈ jsp f (χ l), π l x = x) ∧
      (∀ l l', l ≠ l' → ∀ x ∈ jsp f (χ l), π l' x = 0) ∧ ∀ u, ∑ l, π l u = u := by
  have hmaps : ∀ i j φ, Set.MapsTo (f i) ((f j).maxGenEigenspace φ) ((f j).maxGenEigenspace φ) :=
    fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcom j i) φ
  have hind : iSupIndep fun χ : κ → ℂ => jsp f χ :=
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f hmaps
  have htop : ⨆ χ : κ → ℂ, jsp f χ = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f hmaps
      (fun i => Module.End.iSup_maxGenEigenspace_eq_top _)
  have hfin : Finite {χ : κ → ℂ // jsp f χ ≠ ⊥} := (Submodule.finite_ne_bot_of_iSupIndep hind).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {χ : κ → ℂ // jsp f χ ≠ ⊥}
  let χ : Fin n → κ → ℂ := fun l => (e.symm l).1
  have hχinj : Function.Injective χ := fun l l' h => e.symm.injective (Subtype.ext h)
  have hind' : iSupIndep fun l => jsp f (χ l) := hind.comp hχinj
  have htop' : ⨆ l, jsp f (χ l) = ⊤ := by
    rw [← htop, ← iSup_ne_bot_subtype (fun χ0 => jsp f χ0)]
    exact e.symm.iSup_comp (g := fun x : {χ : κ → ℂ // jsp f χ ≠ ⊥} => jsp f x.1)
  obtain ⟨π, p1, p2, p3, p4⟩ := exists_proj _ hind' htop'
  exact ⟨n, χ, π, hχinj, fun χ0 h0 => ⟨e ⟨χ0, h0⟩, by simp [χ]⟩, p1, p2, p3, p4⟩

omit [FiniteDimensional ℂ V] in
theorem orth_aux (ω : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (T : End ℂ V) (hsa : ∀ u w, ω (T u) w = ω u (T w)) {a b : ℂ}
    (hab : a ≠ b) : ∀ (k m : ℕ) (u w : V), ((T - a • (1 : End ℂ V)) ^ k) u = 0 →
      ((T - b • (1 : End ℂ V)) ^ m) w = 0 → ω u w = 0 := by
  intro k
  induction k with
  | zero => intro m u w hu _; simp at hu; rw [hu]; simp
  | succ k ihk =>
    intro m
    induction m with
    | zero => intro u w _ hw; simp at hw; rw [hw]; simp
    | succ m ihm =>
      intro u w hu hw
      have h1 : ω u ((T - b • (1 : End ℂ V)) w) = 0 :=
        ihm u _ hu (by have := hw; rwa [pow_succ, mul_apply_eq_comp] at this)
      have h2 : ω ((T - a • (1 : End ℂ V)) u) w = 0 :=
        ihk (m + 1) _ w (by have := hu; rwa [pow_succ, mul_apply_eq_comp] at this) hw
      have h3 : (a - b) * ω u w = ω u ((T - b • (1 : End ℂ V)) w) - ω ((T - a • (1 : End ℂ V)) u) w := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hsa,
          smul_eq_mul]
        ring
      rw [h1, h2, sub_zero] at h3
      exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hab)

omit [FiniteDimensional ℂ V] in
/-- distinct joint spaces of a self-adjoint family are orthogonal -/
theorem jsp_orth {κ : Type*} {f : κ → End ℂ V} (ω : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hsa : ∀ i u w, ω (f i u) w = ω u (f i w)) {χ χ' : κ → ℂ} (h : χ ≠ χ') {u w : V}
    (hu : u ∈ jsp f χ) (hw : w ∈ jsp f χ') : ω u w = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  obtain ⟨k, hk⟩ := jsp_gen hu i
  obtain ⟨m, hm⟩ := jsp_gen hw i
  exact orth_aux ω (f i) (hsa i) hi k m u w hk hm

omit [FiniteDimensional ℂ V] in
theorem restrict_pow {T : End ℂ V} {R : Submodule ℂ V} (hR : ∀ x ∈ R, T x ∈ R) (c : ℂ) (k : ℕ) (u : R) :
    ((((T.restrict hR) - c • (1 : End ℂ R)) ^ k) u : V) = ((T - c • (1 : End ℂ V)) ^ k) u.1 := by
  induction k generalizing u with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, mul_apply_eq_comp]; rfl

/-- the projections preserve every subspace stable under the family -/
theorem proj_stable {κ : Type*} (f : κ → End ℂ V) (hcom : ∀ i j, Commute (f i) (f j)) {n : ℕ}
    {χ : Fin n → κ → ℂ} {π : Fin n → End ℂ V} (hex : ∀ χ0, jsp f χ0 ≠ ⊥ → ∃ l, χ l = χ0)
    (p2 : ∀ l, ∀ x ∈ jsp f (χ l), π l x = x) (p3 : ∀ l l', l ≠ l' → ∀ x ∈ jsp f (χ l), π l' x = 0)
    {R : Submodule ℂ V} (hR : ∀ i, ∀ x ∈ R, f i x ∈ R) (l : Fin n) : ∀ u ∈ R, π l u ∈ R := by
  intro u hu
  let f' : κ → End ℂ R := fun i => (f i).restrict (hR i)
  have hcom' : ∀ i j, Commute (f' i) (f' j) := fun i j =>
    LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (hcom i j).eq x.1)
  have htop : ⨆ χ0 : κ → ℂ, jsp f' χ0 = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f'
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcom' j i) φ)
      (fun i => Module.End.iSup_maxGenEigenspace_eq_top _)
  have hu' : (⟨u, hu⟩ : R) ∈ ⨆ χ0 : κ → ℂ, jsp f' χ0 := by rw [htop]; trivial
  refine Submodule.iSup_induction _ (motive := fun y : R => π l y.1 ∈ R) hu' (fun χ0 y hy => ?_)
    (by simp) (fun x y hx hy => by simp only [Submodule.coe_add, map_add]; exact R.add_mem hx hy)
  have hy' : y.1 ∈ jsp f χ0 := by
    refine (Submodule.mem_iInf _).2 fun i => (Module.End.mem_maxGenEigenspace _ _ _).2 ?_
    obtain ⟨k, hk⟩ := jsp_gen hy i
    exact ⟨k, by rw [← restrict_pow (hR i) (χ0 i) k y, hk]; rfl⟩
  by_cases h0 : jsp f χ0 = ⊥
  · rw [h0, Submodule.mem_bot] at hy'; rw [hy', map_zero]; exact R.zero_mem
  · obtain ⟨l0, rfl⟩ := hex χ0 h0
    by_cases hl : l0 = l
    · subst hl; rw [p2 _ _ hy']; exact y.2
    · rw [p3 l0 l hl _ hy']; exact R.zero_mem

omit [FiniteDimensional ℂ V] in
/-- the projections commute with every operator commuting with the family -/
theorem proj_comm {κ : Type*} (f : κ → End ℂ V) {n : ℕ} {χ : Fin n → κ → ℂ} {π : Fin n → End ℂ V}
    (p1 : ∀ l u, π l u ∈ jsp f (χ l)) (p2 : ∀ l, ∀ x ∈ jsp f (χ l), π l x = x)
    (p3 : ∀ l l', l ≠ l' → ∀ x ∈ jsp f (χ l), π l' x = 0) (p4 : ∀ u, ∑ l, π l u = u)
    (g : End ℂ V) (hg : ∀ i, Commute (f i) g) (l : Fin n) (u : V) : π l (g u) = g (π l u) := by
  have hmap : ∀ l', g (π l' u) ∈ jsp f (χ l') := fun l' => (Submodule.mem_iInf _).2 fun i =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (hg i) _ ((Submodule.mem_iInf _).1 (p1 l' u) i)
  conv_lhs => rw [← p4 u, map_sum, map_sum]
  rw [Finset.sum_eq_single l (fun l' _ hne => p3 l' l hne _ (hmap l'))
    (fun h => absurd (Finset.mem_univ l) h), p2 l _ (hmap l)]

end Iso

namespace TriData

open Iso

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (D : TriData V)

/-- the commuting family `{A_a} ∪ Z` -/
def fam (a : Fin 3 → ℂ) : Option D.Z → End ℂ V := fun o => o.elim (D.Aa a) (fun z => z.1)

/-- `V_λ`: the joint generalized eigenspace of `A_a` (for `μ`) and of `Z` (for `ψ`) -/
def JointSp (a : Fin 3 → ℂ) (μ : ℂ) (ψ : End ℂ V → ℂ) : Submodule ℂ V :=
  (D.Aa a).maxGenEigenspace μ ⊓ ⨅ z : D.Z, (z.1).maxGenEigenspace (ψ z.1)

/-- **the activity interface on the canonical joint spaces** (block (III), to be supplied by the chart): a
predicate `Act` on pairs `(μ, ψ)` with
* plane: on an active `V_λ`, `A_a` is the scalar `μ`, and for each list there is a line containing the
  `V_λ`-component `x` of every `p ∈ L_i` (`x ∈ V_λ`, `p - x ⊥ V_λ`);
* two: two inactive pairs with the same `ψ` have the same `μ`;
* loop: activity is constant on the pairs occurring in one constituent of `U`. -/
def CanonActive (a : Fin 3 → ℂ) : Prop :=
  ∃ Act : ℂ → (End ℂ V → ℂ) → Prop,
    (∀ μ ψ, Act μ ψ → (∀ u ∈ D.JointSp a μ ψ, D.Aa a u = μ • u) ∧
      ∀ i, ∃ e : V, ∀ p ∈ D.L i, ∀ x ∈ D.JointSp a μ ψ,
        (∀ w ∈ D.JointSp a μ ψ, D.ω (p - x) w = 0) → ∃ c : ℂ, x = c • e) ∧
    (∀ μ μ' ψ ψ', ¬Act μ ψ → ¬Act μ' ψ' → (∀ z ∈ D.Z, ψ z = ψ' z) → μ = μ') ∧
    (∀ P Q, D.Constituent P Q → Q ≤ D.U → ∀ μ μ' ψ ψ',
      D.Occurs a P Q μ ψ → D.Occurs a P Q μ' ψ' → Act μ ψ → Act μ' ψ')

theorem comAz (a : Fin 3 → ℂ) {z : End ℂ V} (hz : z ∈ D.Z) : Commute (D.Aa a) z :=
  Commute.sum_left _ _ _ fun m _ => Commute.smul_left ((D.Z_comm z hz).1 m).symm _

theorem saA (a : Fin 3 → ℂ) (u w : V) : D.ω (D.Aa a u) w = D.ω u (D.Aa a w) := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, D.sa]

/-- the spectral data of `ActiveAt` exist; the interface on the canonical joint spaces suffices -/
theorem activeAt_of_canon {a : Fin 3 → ℂ} (h : D.CanonActive a) : D.ActiveAt a := by
  classical
  obtain ⟨Act, hplane, htwo, hloop⟩ := h
  set f := D.fam a with hf
  have hcom : ∀ i j, Commute (f i) (f j) := by
    rintro (_ | z) (_ | z')
    · exact Commute.refl _
    · exact D.comAz a z'.2
    · exact (D.comAz a z.2).symm
    · exact (D.Z_comm z.1 z.2).2 z'.1 z'.2
  have hsa : ∀ i u w, D.ω (f i u) w = D.ω u (f i w) := by
    rintro (_ | z) u w
    · exact D.saA a u w
    · exact D.Z_sa z.1 z.2 u w
  obtain ⟨n, χ, π, hinj, hex, p1, p2, p3, p4⟩ := exists_spectral f hcom
  let μ : Fin n → ℂ := fun l => χ l none
  let ψ : Fin n → End ℂ V → ℂ := fun l z => if hz : z ∈ D.Z then χ l (some ⟨z, hz⟩) else 0
  have hψ : ∀ l z (hz : z ∈ D.Z), ψ l z = χ l (some ⟨z, hz⟩) := fun l z hz => dif_pos hz
  have hJ : ∀ l, jsp f (χ l) = D.JointSp a (μ l) (ψ l) := fun l => by
    unfold jsp JointSp
    rw [iInf_option]
    refine congrArg₂ _ rfl (iInf_congr fun z => ?_)
    rw [hψ l z.1 z.2]; rfl
  refine ⟨Fin n, inferInstance, π, μ, ψ, fun l => Act (μ l) (ψ l), p4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun l l' hll u w => jsp_orth D.ω hsa (hinj.ne hll) (p1 l u) (p1 l' w)
  · intro l R hR
    refine proj_stable f hcom hex p2 p3 (R := R) ?_ l
    rintro (_ | z)
    · exact D.Aa_mem hR a
    · exact hR.2 z.1 z.2
  · intro l u
    refine proj_comm f p1 p2 p3 p4 (D.Aa a) ?_ l u
    rintro (_ | z)
    · exact Commute.refl _
    · exact (D.comAz a z.2).symm
  · exact fun l u => jsp_gen (p1 l u) none
  · intro l z hz u
    rw [hψ l z hz]
    exact jsp_gen (p1 l u) (some ⟨z, hz⟩)
  · intro l hA
    obtain ⟨hs, hline⟩ := hplane _ _ hA
    have hmem : ∀ u, π l u ∈ D.JointSp a (μ l) (ψ l) := fun u => by rw [← hJ l]; exact p1 l u
    refine ⟨fun u => hs _ (hmem u), fun i => ?_⟩
    obtain ⟨e, he⟩ := hline i
    refine ⟨e, fun p hp => he p hp (π l p) (hmem p) fun w hw => ?_⟩
    have hw' : w ∈ jsp f (χ l) := by rw [hJ]; exact hw
    have e1 : p - π l p = ∑ l' ∈ Finset.univ.erase l, π l' p := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ l), p4]
    rw [e1, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun l' hl' =>
      jsp_orth D.ω hsa (hinj.ne (Finset.ne_of_mem_erase hl')) (p1 l' p) hw'
  · exact fun l l' h1 h2 hψ' => htwo _ _ _ _ h1 h2 hψ'
  · exact fun P Q hc hQ l l' o1 o2 hA => hloop P Q hc hQ _ _ _ _ o1 o2 hA

/-- **`eq:w2-isoU` from the activity interface on the canonical joint spaces**, on a nonempty open set of `a`
with `a₁a₂a₃ ≠ 0` -/
theorem isoU_of_canon {Ω : Set (Fin 3 → ℂ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (h0 : ∀ a ∈ Ω, a 0 * a 1 * a 2 ≠ 0) (h : ∀ a ∈ Ω, D.CanonActive a) : D.IsoU :=
  D.isoU_of_active hΩ hne h0 fun a ha => D.activeAt_of_canon (h a ha)

end TriData

end S45

end Circle
