import P.Grid.OverlapFinal

/-!
# Grid/GridZero — the arc evaluations at the frequency `0` are onto (paper Lemma gridfacts (c),(d) at `0 ∈ Ω`)

The paper's proof of Lemma gridgeneric uses that at `T = 1` (frequency `0`, outside the run) the map from the inputs
`W_i` to the arc values `(Σ_{u ∈ 𝔇_v} c_u)_v ∈ ℂ^{I_i}` is onto. Here:

* `dual0`: a relation `Σ_k c_k ℓ_k^U + α_i = 0` on all digits `U` of all arcs `i` (`ℓ_k = ζ^{1+k}` the run
  frequencies) forces `c = 0` and `α = 0` (first difference along consecutive digits and the consecutive Vandermonde
  `vandermonde_consec`, as in `dual_core`);
* `surj0`: for one list, every `w : Fin m → ℂ` is `vData … a 0` for some `a` supported on the digits with vanishing
  transform on the run;
* `surj0_trio`: for the three lists of a matched minimum, every vector of `Idx` is `Vz (coefs x) 1` for an input
  `x ∈ W_0 × W_1 × W_2` (as `surj_run`, at the frequency `0`).
-/

open Finset

noncomputable section

namespace Circle.Grid

variable (Q : ℕ) [NeZero Q] {m : ℕ} (X : ArcList m) (closed : Bool)

theorem ell_zero : ell Q 0 = 1 := by simp [ell]

theorem sk_ne_zero {R : ℕ} (hRQ : R < Q) (k : Fin R) : sk Q k ≠ 0 := by
  intro h; have := congrArg ZMod.val h; rw [sk_val Q hRQ, ZMod.val_zero] at this; omega

/-- **the vanishing lemma at the frequency `0`** -/
theorem dual0 (R : ℕ) (hRQ : R < Q) (c : Fin R → ℂ) (α : Fin m → ℂ)
    (hG : ∀ i, ∀ U ∈ arcReps Q X closed i, (∑ k, c k * ell Q (sk Q k) ^ U) + α i = 0)
    (hrun : R ≤ (runDigits Q X closed 1).card) :
    (∀ k, c k = 0) ∧ ∀ i, (arcReps Q X closed i).Nonempty → α i = 0 := by
  have hc : ∀ k, c k = 0 := by
    have hsum : ∀ d ∈ runDigits Q X closed 1, ∑ n ∈ range R,
        (if h : n < R then c ⟨n, h⟩ * (ell Q (sk Q ⟨n, h⟩) - 1) else 0) * zeta Q ^ (n * d.val) = 0 := by
      intro d hd
      rw [runDigits, digitsOf, mem_biUnion] at hd
      obtain ⟨i, -, hi⟩ := hd
      obtain ⟨U, hU, rfl⟩ := mem_image.1 hi
      rw [mem_filter] at hU
      have h0 := hG i U hU.1
      have h1 := hG i (U + 1) (by exact_mod_cast hU.2)
      have hdiff : ∑ k, c k * (ell Q (sk Q k) - 1) * ell Q (sk Q k) ^ U = 0 := by
        have : ∑ k, c k * ell Q (sk Q k) ^ (U + 1) - ∑ k, c k * ell Q (sk Q k) ^ U = 0 := by
          linear_combination h1 - h0
        rw [← this, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [zpow_add_one₀ (ell_ne_zero Q _)]; ring
      have hU' : zeta Q ^ (U : ZMod Q).val ≠ 0 := pow_ne_zero _ (zeta_ne_zero Q)
      apply (mul_eq_zero.1 (?_ : zeta Q ^ (U : ZMod Q).val * _ = 0)).resolve_left hU'
      rw [Finset.mul_sum, ← hdiff, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [k.2, dite_true, Fin.eta]
      rw [← zeta_pow_val_intCast, sk_val Q hRQ, add_mul, one_mul, pow_add]; ring
    have hv := vandermonde_consec Q R _ _ hrun hsum
    intro k
    have := hv k.1 k.2
    simp only [k.2, dite_true, Fin.eta] at this
    refine (mul_eq_zero.1 this).resolve_right fun h => sk_ne_zero Q hRQ k (ell_inj Q ?_)
    rw [ell_zero Q]; exact sub_eq_zero.1 h
  refine ⟨hc, fun i ⟨U, hU⟩ => ?_⟩
  have := hG i U hU
  simpa [hc] using this

/-- the data at the frequency `0`: the run transforms and the arc sums -/
def dataMap0 (R : ℕ) : (ZMod Q → ℂ) →ₗ[ℂ] (Fin R ⊕ Fin m → ℂ) where
  toFun a := Sum.elim (fun k => transformOf Q a (sk Q k)) (vData Q (fun i => arcReps Q X closed i) a 0)
  map_add' a b := by
    funext j
    rcases j with k | i <;> simp [transformOf, vData, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext j
    rcases j with k | i <;> simp [transformOf, vData, Finset.mul_sum, mul_assoc]

theorem target0_mem_span (R : ℕ) (hRQ : R < Q) (hrun : R ≤ (runDigits Q X closed 1).card)
    (hne : ∀ i, (arcReps Q X closed i).Nonempty) (w : Fin m → ℂ) :
    (Sum.elim 0 w : Fin R ⊕ Fin m → ℂ) ∈ Submodule.span ℂ (Set.range fun d : listDigits Q X closed =>
      dataMap0 Q X closed R (Pi.single d.1 1)) := by
  by_contra ht
  obtain ⟨f, hft, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  have hfg : ∀ d : listDigits Q X closed, f (dataMap0 Q X closed R (Pi.single d.1 1)) = 0 :=
    fun d => by
      have : f (dataMap0 Q X closed R (Pi.single d.1 1)) ∈ Submodule.map f
          (Submodule.span ℂ (Set.range fun d : listDigits Q X closed =>
            dataMap0 Q X closed R (Pi.single d.1 1))) :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨d, rfl⟩)
      rw [hf] at this
      exact (Submodule.mem_bot ℂ).1 this
  set γ : Fin R ⊕ Fin m → ℂ := fun j => f (fun j' => if j = j' then 1 else 0)
  have hfrep : ∀ y, f y = (∑ k, y (Sum.inl k) * γ (Sum.inl k)) + ∑ i, y (Sum.inr i) * γ (Sum.inr i) := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y, Fintype.sum_sum_type]
    rfl
  have hG : ∀ i, ∀ U ∈ arcReps Q X closed i,
      (∑ k, γ (Sum.inl k) * ell Q (sk Q k) ^ U) + γ (Sum.inr i) = 0 := by
    intro i U hU
    have h := hfg ⟨(U : ZMod Q), mem_listDigits_of Q X closed hU⟩
    rw [hfrep] at h
    simp only [dataMap0, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, transformOf_single,
      vData_single Q X closed hU, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true, ell_zero,
      one_zpow, one_mul] at h
    rw [← h]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨h1, h2⟩ := dual0 Q X closed R hRQ _ _ hG hrun
  apply hft
  rw [hfrep]
  simp only [Sum.elim_inl, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr]
  exact Finset.sum_eq_zero fun i _ => by rw [h2 i (hne i), mul_zero]

/-- **the arc sums at the frequency `0` are onto** (one list) -/
theorem surj0 (R : ℕ) (hRQ : R < Q) (hrun : R ≤ (runDigits Q X closed 1).card)
    (hne : ∀ i, (arcReps Q X closed i).Nonempty) (w : Fin m → ℂ) :
    ∃ a : ZMod Q → ℂ, (∀ u ∉ listDigits Q X closed, a u = 0) ∧
      (∀ s ∈ Srun Q R, transformOf Q a s = 0) ∧ vData Q (fun i => arcReps Q X closed i) a 0 = w := by
  have hspan := target0_mem_span Q X closed R hRQ hrun hne w
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hspan
  set a : ZMod Q → ℂ := ∑ d : listDigits Q X closed, lam d • Pi.single d.1 (1 : ℂ)
  have hΦ : dataMap0 Q X closed R a = Sum.elim (0 : Fin R → ℂ) w := by
    simp only [a, map_sum, map_smul]; exact hlam
  refine ⟨a, ?_, ?_, ?_⟩
  · intro u hu'
    simp only [a, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun d _ => ?_
    have : d.1 ≠ u := fun h => hu' (h ▸ d.2)
    simp [Pi.single_apply, Ne.symm this]
  · intro s hs
    obtain ⟨h1, h2⟩ := hs
    have := congrFun hΦ (Sum.inl ⟨s.val - 1, by omega⟩)
    simp only [dataMap0, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.zero_apply] at this
    rwa [sk, show 1 + (s.val - 1) = s.val by omega, ZMod.natCast_zmod_val] at this
  · funext i
    have := congrFun hΦ (Sum.inr i)
    simpa [dataMap0] using this

variable {m₁ m₂ m₃ : ℕ}

/-- **the arc values at `T = 1` are onto** (three lists of a matched minimum) -/
theorem surj0_trio (MM : MatchedMinimum m₁ m₂ m₃) (R : ℕ) (hRQ : R < Q)
    (hA : R ≤ (runDigits Q MM.T.A true 1).card) (hB : R ≤ (runDigits Q MM.T.B true 1).card)
    (hC : R ≤ (runDigits Q MM.T.C false 1).card)
    (hnA : ∀ i, (arcReps Q MM.T.A true i).Nonempty) (hnB : ∀ i, (arcReps Q MM.T.B true i).Nonempty)
    (hnC : ∀ i, (arcReps Q MM.T.C false i).Nonempty) (t : Idx m₁ m₂ m₃ → ℂ) :
    ∃ x : Fin 3 → ZMod Q → ℂ, (∀ l, x l ∈ Wspace Q (digits MM Q l) R) ∧
      Vz MM.T Q (fun l u => coefL Q u (x l)) 1 = t := by
  obtain ⟨aA, sA, vA, dA⟩ := surj0 Q MM.T.A true R hRQ hA hnA (fun i => t (Sum.inl i))
  obtain ⟨aB, sB, vB, dB⟩ := surj0 Q MM.T.B true R hRQ hB hnB (fun j => t (Sum.inr (Sum.inl j)))
  obtain ⟨aC, sC, vC, dC⟩ := surj0 Q MM.T.C false R hRQ hC hnC (fun k => t (Sum.inr (Sum.inr k)))
  set af : Fin 3 → ZMod Q → ℂ := ![aA, aB, aC]
  have hsupp : ∀ l u, u ∉ digits MM Q l → af l u = 0 := by
    intro l u hu; fin_cases l
    · exact sA u hu
    · exact sB u hu
    · exact sC u hu
  have hvan : ∀ l, ∀ s' ∈ Srun Q R, transformOf Q (af l) s' = 0 := by
    intro l; fin_cases l
    · exact vA
    · exact vB
    · exact vC
  refine ⟨fun l => transformOf Q (af l), fun l => ⟨transformOf_mem_Vspace Q _ (hsupp l),
    fun s' hs' => hvan l s' hs'⟩, ?_⟩
  have hco : (fun l u => coefL Q u (transformOf Q (af l))) = af := by
    funext l u; exact coefL_transformOf Q (hsupp l) u
  rw [hco, ← ell_zero Q, ← gridV_eq]
  funext k
  rcases k with i | j | k
  · simp only [gridV, assemble, Sum.elim_inl]
    exact congrFun dA i
  · simp only [gridV, assemble, Sum.elim_inr, Sum.elim_inl]
    exact congrFun dB j
  · simp only [gridV, assemble, Sum.elim_inr]
    exact congrFun dC k

end Circle.Grid
