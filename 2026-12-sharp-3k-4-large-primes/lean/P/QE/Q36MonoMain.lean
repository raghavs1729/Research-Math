import P.QE.Q36Mono

/-!
# QE/Q36MonoMain — **`q36Monodromy_of : Q36RootSimple → Q36Galois → Q36Monodromy`**

See `QE/Q36Mono.lean`.
-/

open Polynomial

noncomputable section

namespace Circle.QE

open Circle Circle.QB
open scoped Classical

variable {m₁ m₂ m₃ : ℕ}

/-- phase membership through the reduced phase -/
theorem mem_phSet_iff (T : Trio m₁ m₂ m₃) (Q d : ℕ) {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {nF : ℕ}
    (hF : ∀ c ∈ F.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = nF) (j : Fin d)
    (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ) {t : ℂ} (ht : t ≠ 0) :
    t ∈ phSet T Q d F j (fun a u => ξ (a, u + shiftN T Q)) ↔
      ((redPh T Q d F j).map (MvPolynomial.eval ξ)).IsRoot t := by
  rw [IsRoot, redPh, redPoly_map_eval _ _ ht, genRoot_map]
  change _ ↔ (phPoly T Q d F j _).eval t = 0
  rw [eval_phPoly T Q d hF j _ ht]
  simp only [phSet, Set.mem_setOf_eq, ht, ne_eq, not_false_eq_true, true_and, mul_eq_zero,
    pow_eq_zero_iff', false_and, false_or]

/-- **the field `q36mon` from `q36simple` and the Galois input** -/
theorem q36Monodromy_of (hs : Q36RootSimple) (hG : Q36Galois) : Q36Monodromy := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD
  obtain ⟨q₁, Q₁, hq₁, h1⟩ := phaseInputs_of_root hs hQU QM S3 l hW d F hCD
  obtain ⟨q₂, Q₂, hq₂, h2⟩ := hG hQU QM S3 l hW d F hCD
  obtain ⟨hd, -, hFirr, -, hFhom, h7, -⟩ := hCD
  obtain ⟨nF, hnF⟩ := hFhom
  obtain ⟨n, hn⟩ := (S3.hf l).2.2.2
  have hFs : F.support.Nonempty := MvPolynomial.support_nonempty.2 hFirr.ne_zero
  set Q₄ := ∑ v : Idx m₁ m₂ m₃, ⌈1 / (QM.T.endOf v - QM.T.startOf v)⌉₊
  refine ⟨q₁ * q₂, Q₁ + Q₂ + Q₄ + d, by positivity, fun Q hQ h4d hQ0 => ?_⟩
  obtain ⟨hQ1, hQ2⟩ := admissible_mul hQ
  have hdQ : d ∣ Q := dvd_trans (Dvd.intro_left 4 rfl) h4d
  have hQd : 0 < Q / d := Nat.div_pos (by omega) hd
  have hle : ∀ a, plN QM.T Q (shiftN QM.T Q) a ≤ puN QM.T Q (shiftN QM.T Q) a := by
    intro a
    have h3 : ⌈1 / (QM.T.endOf a - QM.T.startOf a)⌉₊ ≤ Q₄ :=
      Finset.single_le_sum (f := fun v => ⌈1 / (QM.T.endOf v - QM.T.startOf v)⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have h4 : (⌈1 / (QM.T.endOf a - QM.T.startOf a)⌉₊ : ℝ) ≤ Q := by exact_mod_cast (by omega : _ ≤ Q)
    have h5 := le_trans (Nat.le_ceil (1 / (QM.T.endOf a - QM.T.startOf a))) h4
    rw [div_le_iff₀ (arc_len_pos QM.T a)] at h5
    have hdig := exists_digit QM.T a (Q := Q) (by linarith)
    rw [fullDigits, Finset.mem_Icc] at hdig
    exact Int.toNat_le_toNat (by omega)
  obtain ⟨hG2, hGs⟩ := h2 Q hQ2 h4d (by omega)
  set P₀ := redPh QM.T Q d F with hP₀
  set gP : Fin d → (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ)[X] :=
    fun j => genRoot QM.T Q (Q / d) (rot (zetaD d j) F) with hgPdef
  set N := shiftN QM.T Q with hN
  have hgPmap : ∀ j ξ, (gP j).map (MvPolynomial.eval ξ) =
      phPoly QM.T Q d F j (fun a u => ξ (a, u + N)) :=
    fun j ξ => genRoot_map _ _ _ _ ξ
  have hsh : Function.Injective (fun p : Idx m₁ m₂ m₃ × ℤ => (p.1, p.2 + (N : ℤ))) := fun p q h => by
    simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
  have hsh' : Function.Injective (fun p : Idx m₁ m₂ m₃ × ℤ => (p.1, p.2 - (N : ℤ))) := fun p q h => by
    simp only [Prod.mk.injEq, sub_left_inj] at h; exact Prod.ext h.1 h.2
  have hgP : ∀ j, gP j ≠ 0 := by
    intro j h0
    obtain ⟨w, hw, hwP⟩ := phase_extremes QM.T hQd hle F hFs j
    obtain ⟨ξ, hξ⟩ := CirclePlan.Curve.exists_eval_ne_zero hw
    have := (hwP ξ hξ).1
    have hx : (fun a u => ξ (a, u)) =
        fun a u => (ξ ∘ fun p : Idx m₁ m₂ m₃ × ℤ => (p.1, p.2 - (N : ℤ))) (a, u + N) := by
      funext a u; simp
    rw [hx, ← hgPmap, h0, Polynomial.map_zero, coeff_zero] at this
    exact this rfl
  -- separability over `ℂ(ξ)`, from one generic point
  set c₀ : MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ := ∏ j, ((gP j).trailingCoeff * (gP j).leadingCoeff)
  have hc₀ : c₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ =>
    mul_ne_zero (mt trailingCoeff_eq_zero.1 (hgP j)) (leadingCoeff_ne_zero.2 (hgP j))
  obtain ⟨w₁, hw₁, hw₁P⟩ := (Generically.comap_inj hsh (h1 Q hQ1 h4d (by omega))).and
    (⟨c₀, hc₀, fun ξ h => h⟩ : Circle.Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ)
      fun ξ => MvPolynomial.eval ξ c₀ ≠ 0)
  obtain ⟨ξ₀, hξ₀⟩ := CirclePlan.Curve.exists_eval_ne_zero hw₁
  obtain ⟨⟨hsim, hdis⟩, hc₀ξ⟩ := hw₁P ξ₀ hξ₀
  rw [map_prod, Finset.prod_ne_zero_iff] at hc₀ξ
  have htr : ∀ j, MvPolynomial.eval ξ₀ (gP j).trailingCoeff ≠ 0 := fun j => by
    have := hc₀ξ j (Finset.mem_univ _); rw [map_mul] at this; exact left_ne_zero_of_mul this
  have hlcj : ∀ j, MvPolynomial.eval ξ₀ (gP j).leadingCoeff ≠ 0 := fun j => by
    have := hc₀ξ j (Finset.mem_univ _); rw [map_mul] at this; exact right_ne_zero_of_mul this
  have hP₀lc : ∀ j, (P₀ j).leadingCoeff = (gP j).leadingCoeff := fun j => redPoly_leadingCoeff _
  have hP₀c0 : ∀ j, (P₀ j).coeff 0 = (gP j).trailingCoeff := fun j => redPoly_coeff_zero _
  have hlcξ : MvPolynomial.eval ξ₀ (∏ j, P₀ j).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_prod, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => by rw [hP₀lc]; exact hlcj j
  have hneξ : ∀ j, (P₀ j).map (MvPolynomial.eval ξ₀) ≠ 0 := fun j h0 => by
    have := congrArg (fun p => p.coeff 0) h0
    simp only [coeff_map, coeff_zero, hP₀c0] at this
    exact htr j this
  have hne0 : ∀ j t, ((P₀ j).map (MvPolynomial.eval ξ₀)).IsRoot t → t ≠ 0 := by
    intro j t ht h0
    rw [h0, IsRoot, ← coeff_zero_eq_eval_zero, coeff_map, hP₀c0] at ht
    exact htr j ht
  have hsepξ : ((∏ j, P₀ j).map (MvPolynomial.eval ξ₀)).Separable := by
    have hne : (∏ j, P₀ j).map (MvPolynomial.eval ξ₀) ≠ 0 := by
      rw [Polynomial.map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => hneξ j
    rw [← nodup_roots_iff_of_splits hne (IsAlgClosed.splits _), Polynomial.map_prod,
      roots_prod _ _ (by rw [← Polynomial.map_prod]; exact hne), Multiset.nodup_bind]
    refine ⟨fun j _ => ?_, Multiset.Nodup.pairwise (fun j _ j' _ hjj' => ?_) Finset.univ.nodup⟩
    · rw [Multiset.nodup_iff_count_le_one]
      intro t
      rw [count_roots]
      by_cases ht : ((P₀ j).map (MvPolynomial.eval ξ₀)).IsRoot t
      · have ht0 := hne0 j t ht
        have hrm : ((P₀ j).map (MvPolynomial.eval ξ₀)).rootMultiplicity t =
            ((gP j).map (MvPolynomial.eval ξ₀)).rootMultiplicity t :=
          redPoly_rootMultiplicity _ (gP j) (hneξ j) ht0
        have hphne : (gP j).map (MvPolynomial.eval ξ₀) ≠ 0 := fun h0 => by
          have := congrArg leadingCoeff h0
          rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ (hlcj j), leadingCoeff_zero] at this
          exact hlcj j this
        have hr : t ∈ nzRoots (phPoly QM.T Q d F j (fun a u => ξ₀ (a, u + N))) := by
          rw [← hgPmap, nzRoots, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hphne]
          exact ⟨(redPoly_map_eval (MvPolynomial.eval ξ₀) (gP j) ht0).1 ht, ht0⟩
        rw [hrm, hgPmap]
        exact (hsim j t hr).le
      · rw [rootMultiplicity_eq_zero ht]; omega
    · rw [Function.onFun, Multiset.disjoint_left]
      intro t htj htj'
      have hj := (mem_roots (hneξ j)).1 htj
      have hj' := (mem_roots (hneξ j')).1 htj'
      have ht0 := hne0 j t hj
      exact hdis j j' t hjj' ((mem_phSet_iff QM.T Q d hnF j ξ₀ ht0).2 hj)
        ((mem_phSet_iff QM.T Q d hnF j' ξ₀ ht0).2 hj')
  have hsep : (pK P₀).Separable := sep_of_point _ ξ₀ hlcξ hsepξ
  have hbg := blockGalois_of hsep.ne_zero hG2 hGs
  have htrans := phase_transfer (E := rowE QM.T Q (S3.f l) l) hsep hbg
  have hfinal : Circle.Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
      ∀ S S' : Finset ℂ, (∀ t ∈ S, t ≠ 0 ∧ evalAt QM.T Q (fun a u => ξ (a, u + N)) t (S3.f l) = 0) →
        (∀ t ∈ S', t ≠ 0 ∧ evalAt QM.T Q (fun a u => ξ (a, u + N)) t (S3.f l) = 0) →
        (∀ j, (Finset.filter (fun t => t ∈ phSet QM.T Q d F j (fun a u => ξ (a, u + N))) S).card =
          (Finset.filter (fun t => t ∈ phSet QM.T Q d F j (fun a u => ξ (a, u + N))) S').card) →
        LinearIndepOn ℂ (rowAt QM.T Q (S3.f l) l (fun a u => ξ (a, u + N))) (S : Set ℂ) →
        LinearIndepOn ℂ (rowAt QM.T Q (S3.f l) l (fun a u => ξ (a, u + N))) (S' : Set ℂ) := by
    refine htrans.mono fun ξ hξ => ?_
    intro S S' hS hS' hcnt hind
    set x : Idx m₁ m₂ m₃ → ℤ → ℂ := fun a u => ξ (a, u + N) with hx
    have hmem : ∀ j t, t ≠ 0 → (t ∈ phSet QM.T Q d F j x ↔ ((P₀ j).map (MvPolynomial.eval ξ)).IsRoot t) :=
      fun j t ht => mem_phSet_iff QM.T Q d hnF j ξ ht
    have hroot : ∀ T' : Finset ℂ, (∀ t ∈ T', t ≠ 0 ∧ evalAt QM.T Q x t (S3.f l) = 0) →
        ∀ t ∈ T', ∃ j, ((P₀ j).map (MvPolynomial.eval ξ)).IsRoot t := by
      intro T' hT' t ht
      obtain ⟨ht0, hf0⟩ := hT' t ht
      obtain ⟨j, hj⟩ := (cover_root_iff QM.T hdQ h7 x ht0).1 hf0
      exact ⟨j, (hmem j t ht0).1 ⟨ht0, hj⟩⟩
    have hcnt' : ∀ j, (S.filter fun t => ((P₀ j).map (MvPolynomial.eval ξ)).IsRoot t).card =
        (S'.filter fun t => ((P₀ j).map (MvPolynomial.eval ξ)).IsRoot t).card := by
      intro j
      rw [Finset.filter_congr (fun t ht => (hmem j t (hS t ht).1).symm),
        Finset.filter_congr (fun t ht => (hmem j t (hS' t ht).1).symm)]
      exact hcnt j
    -- the rows
    have hrow : ∀ T' : Finset ℂ, (∀ t ∈ T', t ≠ 0) →
        (LinearIndepOn ℂ (rowAt QM.T Q (S3.f l) l x) (T' : Set ℂ) ↔
          LinearIndepOn ℂ (fun t => fun p => ((rowE QM.T Q (S3.f l) l p).map (MvPolynomial.eval ξ)).eval t)
            (T' : Set ℂ)) := by
      intro T' hT'
      set ent : ℂ → (digIdx QM.T Q l → ℂ) := fun t p =>
        evalAt QM.T Q x t (MvPolynomial.pderiv (some p.1.1) (S3.f l)) * t ^ p.1.2
      set cf : ℂ → ℂ := fun t => (t ^ shiftN QM.T Q) ^ (n - 1) * t ^ shiftN QM.T Q
      have hcf : ∀ t ∈ T', cf t ≠ 0 := fun t ht =>
        mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (hT' t ht))) (pow_ne_zero _ (hT' t ht))
      have e1 : ∀ t, rowAt QM.T Q (S3.f l) l x t = rowMap (ent t) := fun t => rfl
      have e2 : ∀ t ∈ T', (fun p => ((rowE QM.T Q (S3.f l) l p).map (MvPolynomial.eval ξ)).eval t) =
          cf t • ent t := by
        intro t ht
        funext p
        rw [rowE_eval QM.T Q hn l ξ (hT' t ht) p]
        rfl
      rw [LinearIndepOn, LinearIndepOn]
      have h3 : (fun s : (T' : Set ℂ) => rowAt QM.T Q (S3.f l) l x s) = rowMap ∘ fun s : (T' : Set ℂ) => ent s := by
        funext s; exact e1 s
      rw [h3, LinearMap.linearIndependent_iff _ rowMap_ker]
      have h4 : (fun s : (T' : Set ℂ) =>
          fun p => ((rowE QM.T Q (S3.f l) l p).map (MvPolynomial.eval ξ)).eval (s : ℂ)) =
          (fun s : (T' : Set ℂ) => Units.mk0 (cf s) (hcf s s.2)) • fun s : (T' : Set ℂ) => ent s := by
        funext s
        rw [e2 s s.2]
        rfl
      rw [h4, LinearIndependent.units_smul_iff]
    rw [hrow S (fun t ht => (hS t ht).1)] at hind
    rw [hrow S' (fun t ht => (hS' t ht).1)]
    exact hξ S S' (hroot S hS) (hroot S' hS') hcnt' hind

  refine (Generically.comap_inj hsh' hfinal).mono fun ξ h => ?_
  have hx : (fun a u => (ξ ∘ fun p : Idx m₁ m₂ m₃ × ℤ => (p.1, p.2 - (N : ℤ))) (a, u + N)) =
      fun a u => ξ (a, u) := by
    funext a u; simp
  rw [hx] at h
  exact h

end Circle.QE
