import P.S45.IsoSpectral

/-!
# S45/Iso3LoopA — the pairs occurring in a constituent of `U` (algebra for the `loop` clause)

Source: `w2-a7.tex` l.238–245 (`prop:w2-tri` (iii), "Every eigenform from `U` is active"). Pure `TriData`.

For a constituent `P < Q ≤ U` there are `χ`, `ψ₀`, `δ ≠ 0` (`δ = ± c` of `TriData.constituent_U`) such that the
pairs occurring in `Q/P` at `a` (`a₀a₁a₂ ≠ 0`) are exactly `(χ(a) + κ, ψ₀)` with `κ³ = δ a₀a₁a₂`
(`TriData.constituent_pairs`); a pair occurring in `Q/P` has a nonzero joint space (`TriData.occurs_jointSp`).
-/

open Module

noncomputable section

namespace Circle

namespace S45

namespace TriData

open Iso

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (D : TriData V)

theorem stdE_comb (c : ℂ) (a : Fin 3 → ℂ) :
    (fun r k => ∑ m, a m * Tri.stdE c m r k) = !![0, a 0, 0; 0, 0, a 1; c * a 2, 0, 0] := by
  ext r k; fin_cases r <;> fin_cases k <;> simp [Tri.stdE, Fin.sum_univ_three, mul_comm]

theorem dualE_comb (c : ℂ) (a : Fin 3 → ℂ) :
    (fun r k => ∑ m, a m * Tri.dualE c m r k) = !![0, 0, -(c * a 2); -a 0, 0, 0; 0, -a 1, 0] := by
  ext r k; fin_cases r <;> fin_cases k <;> simp [Tri.dualE, Tri.stdE, Fin.sum_univ_three, mul_comm]

omit [FiniteDimensional ℂ V] in
/-- `Occurs` depends on `ψ` only through its values on `Z` -/
theorem occurs_congr {a : Fin 3 → ℂ} {P Q : Submodule ℂ V} {μ : ℂ} {ψ ψ' : End ℂ V → ℂ}
    (h : ∀ z ∈ D.Z, ψ z = ψ' z) (ho : D.Occurs a P Q μ ψ) : D.Occurs a P Q μ ψ' := by
  obtain ⟨v, hvQ, hvP, hA, hZ⟩ := ho
  exact ⟨v, hvQ, hvP, hA, fun z hz => by rw [← h z hz]; exact hZ z hz⟩

omit [FiniteDimensional ℂ V] in
/-- `JointSp` depends on `ψ` only through its values on `Z` -/
theorem jointSp_congr (a : Fin 3 → ℂ) (μ : ℂ) {ψ ψ' : End ℂ V → ℂ} (h : ∀ z ∈ D.Z, ψ z = ψ' z) :
    D.JointSp a μ ψ = D.JointSp a μ ψ' := by
  unfold JointSp
  exact congrArg₂ _ rfl (iInf_congr fun z => by rw [h z.1 z.2])

/-- **the pairs occurring in a constituent of `U`** (`w2-a7.tex` l.238–241): they are `(χ(a) + κ, ψ₀)` with
`κ³ = δ a₀a₁a₂`, all of them -/
theorem constituent_pairs {P Q : Submodule ℂ V} (hc : D.Constituent P Q) (hQ : Q ≤ D.U) :
    ∃ (χ : Fin 3 → ℂ) (ψ₀ : End ℂ V → ℂ) (δ : ℂ), δ ≠ 0 ∧
      (∀ a : Fin 3 → ℂ, a 0 * a 1 * a 2 ≠ 0 → ∀ κ : ℂ, κ ^ 3 = δ * (a 0 * a 1 * a 2) →
        D.Occurs a P Q (∑ m, a m * χ m + κ) ψ₀) ∧
      ∀ (a : Fin 3 → ℂ) (μ : ℂ) (ψ : End ℂ V → ℂ), D.Occurs a P Q μ ψ →
        (μ - ∑ m, a m * χ m) ^ 3 = δ * (a 0 * a 1 * a 2) ∧ ∀ z ∈ D.Z, ψ z = ψ₀ z := by
  classical
  obtain ⟨χ, ψ', c, E, s, e, hc0, hE, heQ, -, hind, hAe, hZ, hcube⟩ := D.constituent_U hc hQ
  have hs0 : s ≠ 0 := by rcases hE with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  refine ⟨χ, ψ', s * c, mul_ne_zero hs0 hc0, ?_, ?_⟩
  · intro a ha κ hκ
    have hPA := D.Aa_mem hc.stP a
    set χa : ℂ := ∑ m, a m * χ m with hχa
    have hκ0 : κ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hκ
      exact mul_ne_zero (mul_ne_zero hs0 hc0) ha hκ.symm
    set M : Fin 3 → Fin 3 → ℂ := fun r k => ∑ m, a m * E m r k with hM
    have hcol : ∀ k, D.Aa a (e k) - (χa • e k + ∑ r, M r k • e r) ∈ P := by
      intro k
      have : D.Aa a (e k) - (χa • e k + ∑ r, M r k • e r) =
          ∑ m, a m • (D.A m (e k) - (χ m • e k + ∑ r, E m r k • e r)) := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_sub, smul_add, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, hχa, hM, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm (f := fun r m => (a m * E m r k) • e r)]
      rw [this]
      exact P.sum_mem fun m _ => P.smul_mem _ (hAe m k)
    -- the eigenvector, in both cases
    have main : ∀ g : Fin 3 → ℂ, g 0 ≠ 0 →
        (∑ k, g k • ∑ r, M r k • e r) - κ • ∑ k, g k • e k = 0 →
        D.Occurs a P Q (χa + κ) ψ' := by
      intro g hg0 hbr
      have hvQ : ∑ k, g k • e k ∈ Q := Q.sum_mem fun k _ => Q.smul_mem _ (heQ k)
      refine ⟨∑ k, g k • e k, hvQ, fun hvP => hg0 (congrFun (hind g hvP) 0), ?_, fun z hz => hZ z hz _ hvQ⟩
      have key : D.Aa a (∑ k, g k • e k) - (χa + κ) • ∑ k, g k • e k =
          ∑ k, g k • (D.Aa a (e k) - (χa • e k + ∑ r, M r k • e r)) +
            ((∑ k, g k • ∑ r, M r k • e r) - κ • ∑ k, g k • e k) := by
        simp only [Fin.sum_univ_three, map_add, map_smul]
        module
      rw [key, hbr, add_zero]
      exact P.sum_mem fun k _ => P.smul_mem _ (hcol k)
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine main ![κ ^ 2, c * a 1 * a 2, κ * c * a 2] (by simpa using hκ0) ?_
      have hM' : M = !![0, a 0, 0; 0, 0, a 1; c * a 2, 0, 0] := stdE_comb c a
      have : (∑ k, (![κ ^ 2, c * a 1 * a 2, κ * c * a 2] : Fin 3 → ℂ) k • ∑ r, M r k • e r) -
          κ • ∑ k, (![κ ^ 2, c * a 1 * a 2, κ * c * a 2] : Fin 3 → ℂ) k • e k =
          (1 * c * (a 0 * a 1 * a 2) - κ ^ 3) • e 0 := by
        rw [hM']
        simp only [Fin.sum_univ_three]
        simp
        module
      rw [this, hκ, sub_self, zero_smul]
    · refine main ![κ ^ 2, -(κ * a 0), a 0 * a 1] (by simpa using hκ0) ?_
      have hM' : M = !![0, 0, -(c * a 2); -a 0, 0, 0; 0, -a 1, 0] := dualE_comb c a
      have : (∑ k, (![κ ^ 2, -(κ * a 0), a 0 * a 1] : Fin 3 → ℂ) k • ∑ r, M r k • e r) -
          κ • ∑ k, (![κ ^ 2, -(κ * a 0), a 0 * a 1] : Fin 3 → ℂ) k • e k =
          (-1 * c * (a 0 * a 1 * a 2) - κ ^ 3) • e 0 := by
        rw [hM']
        simp only [Fin.sum_univ_three]
        simp
        module
      rw [this, hκ, sub_self, zero_smul]
  · rintro a μ ψ ⟨v, hvQ, hvP, hveig, hvZ⟩
    have hPA := D.Aa_mem hc.stP a
    refine ⟨?_, fun z hz => ?_⟩
    · by_contra hne
      have h1 := cong_pow hPA hveig (∑ m, a m * χ m) 3
      have h2 := hcube a v hvQ
      have h3 : (s * (c * a 0 * a 1 * a 2) - (μ - ∑ m, a m * χ m) ^ 3) • v ∈ P := by
        have : (s * (c * a 0 * a 1 * a 2) - (μ - ∑ m, a m * χ m) ^ 3) • v =
            (((D.Aa a - (∑ m, a m * χ m) • (1 : End ℂ V)) ^ 3) v - (μ - ∑ m, a m * χ m) ^ 3 • v) -
              (((D.Aa a - (∑ m, a m * χ m) • (1 : End ℂ V)) ^ 3) v - (s * (c * a 0 * a 1 * a 2)) • v) := by
          module
        rw [this]; exact P.sub_mem h1 h2
      have hne' : s * (c * a 0 * a 1 * a 2) - (μ - ∑ m, a m * χ m) ^ 3 ≠ 0 := by
        intro h0; apply hne; linear_combination -h0
      exact hvP ((P.smul_mem_iff hne').1 h3)
    · by_contra hne
      have h3 : (ψ' z - ψ z) • v ∈ P := by
        have : (ψ' z - ψ z) • v = (z v - ψ z • v) - (z v - ψ' z • v) := by module
        rw [this]; exact P.sub_mem (hvZ z hz) (hZ z hz v hvQ)
      exact hvP ((P.smul_mem_iff (sub_ne_zero.2 (Ne.symm hne))).1 h3)

/-- **a pair occurring in a subquotient has a nonzero joint space** -/
theorem occurs_jointSp {a : Fin 3 → ℂ} {P Q : Submodule ℂ V} (hP : Tri.Stab D.A D.Z P)
    (hQ : Tri.Stab D.A D.Z Q) {μ : ℂ} {ψ : End ℂ V → ℂ} (ho : D.Occurs a P Q μ ψ) :
    D.JointSp a μ ψ ≠ ⊥ := by
  classical
  obtain ⟨v, hvQ, hvP, hveig, hvZ⟩ := ho
  set f := D.fam a with hf
  have hcom : ∀ i j, Commute (f i) (f j) := by
    rintro (_ | z) (_ | z')
    · exact Commute.refl _
    · exact D.comAz a z'.2
    · exact (D.comAz a z.2).symm
    · exact (D.Z_comm z.1 z.2).2 z'.1 z'.2
  obtain ⟨n, χ, π, hinj, hex, p1, p2, p3, p4⟩ := exists_spectral f hcom
  have hstP : ∀ i, ∀ x ∈ P, f i x ∈ P := by
    rintro (_ | z)
    · exact D.Aa_mem hP a
    · exact hP.2 z.1 z.2
  have hstQ : ∀ i, ∀ x ∈ Q, f i x ∈ Q := by
    rintro (_ | z)
    · exact D.Aa_mem hQ a
    · exact hQ.2 z.1 z.2
  have hπP := fun l => proj_stable f hcom hex p2 p3 (R := P) hstP l
  have hπQ := fun l => proj_stable f hcom hex p2 p3 (R := Q) hstQ l
  have hex' : ∃ l, π l v ∉ P := by
    by_contra hall
    push Not at hall
    exact hvP (by rw [← p4 v]; exact P.sum_mem fun l _ => hall l)
  obtain ⟨l, hl⟩ := hex'
  -- the eigenvalues of the family on `v` modulo `P`
  let cv : Option D.Z → ℂ := fun o => o.elim μ (fun z => ψ z.1)
  have hcv : ∀ i, f i v - cv i • v ∈ P := by
    rintro (_ | z)
    · exact hveig
    · exact hvZ z.1 z.2
  have hχ : ∀ i, χ l i = cv i := by
    intro i
    obtain ⟨k, hk⟩ := jsp_gen (p1 l v) i
    refine eq_of_gen (hstP i) hl ?_ hk
    have hc' : π l (f i v) = f i (π l v) := proj_comm f p1 p2 p3 p4 (f i) (fun j => hcom j i) l v
    have : f i (π l v) - cv i • π l v = π l (f i v - cv i • v) := by
      rw [map_sub, map_smul, hc']
    rw [this]; exact hπP l _ (hcv i)
  have hmem : π l v ∈ D.JointSp a μ ψ := by
    have h1 := p1 l v
    unfold jsp at h1
    rw [iInf_option] at h1
    have h1a : π l v ∈ (D.Aa a).maxGenEigenspace μ := by
      have := h1.1; rw [hχ none] at this; exact this
    have h1b : ∀ z : D.Z, π l v ∈ (z.1).maxGenEigenspace (ψ z.1) := fun z => by
      have := (Submodule.mem_iInf _).1 h1.2 z; rw [hχ (some z)] at this; exact this
    exact Submodule.mem_inf.2 ⟨h1a, (Submodule.mem_iInf _).2 h1b⟩
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  exact hl (by rw [hmem]; exact P.zero_mem)

end TriData

end S45

end Circle
