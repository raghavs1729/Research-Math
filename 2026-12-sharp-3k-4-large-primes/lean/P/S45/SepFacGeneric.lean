import P.S45.SepHFactor

/-!
# S45/SepFacGeneric — existence of the factors `F_i` from a generic point of `L_i ∩ ker n_i`

If, on every list `i`, the graph point is a generic point of `L_i ∩ ker n_i` over a subfield `𝔑 ∋ w`
(`GraphGenericAt`), then some irreducible factor of `f_i(w^{|Δ|}, x)` vanishes on all of `L_i ∩ ker n_i`
(`sepFactorExists_of_generic`): an irreducible factor vanishing at the generic point vanishes identically on
the span, by algebraic independence of the coordinates of the generic point over `𝔑`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}

/-- the graph point of list `i` as a generic point of `L_i ∩ ker n_i` over a subfield `𝔑 ∋ w` -/
def GraphGenericAt (S3 : S3Data MM.T) (AF : ActiveForm ED Δ Dx s₀) (w : 𝕂) (i : Fin 3) : Prop :=
  ∃ (𝔑 : Subfield 𝕂) (r : ℕ) (b : Fin r → Idx m₁ m₂ m₃ → 𝕂) (c : Fin r → 𝕂),
    w ∈ 𝔑 ∧ (∀ z : ℂ, algebraMap ℂ 𝕂 z ∈ 𝔑) ∧ (∀ k a, b k a ∈ 𝔑) ∧
    (∀ y ∈ potKer AF i, ∑ a, AF.nv i a * y a = 0 → ∃ t : Fin r → 𝕂, y = ∑ k, t k • b k) ∧
    AlgebraicIndependent 𝔑 c ∧
    aeval (ptY w i (∑ k, c k • b k)) (coverSubst Δ.card (S3.f i)) = 0

/-- for a polynomial in `(w, x_i)` the point `ptY w i (∑ t_k b_k)` may be replaced by the linear point -/
theorem aeval_ptY_onlyList {i : Fin 3} {p : Pwx m₁ m₂ m₃} (hp : OnlyList i p) (w : 𝕂) {r : ℕ}
    (b : Fin r → Idx m₁ m₂ m₃ → 𝕂) (t : Fin r → 𝕂) :
    aeval (ptY w i (∑ k, t k • b k)) p =
      aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o w fun a => ∑ k, t k * b k a) p := by
  rw [aeval_def, aeval_def]
  refine eval₂_congr (f := algebraMap ℂ (Kbar m₁ m₂ m₃)) _ _ ?_
  intro o c ho hc
  rcases o with _ | a
  · rfl
  · have hl : listOf a = i :=
      hp c (mem_support_iff.2 hc) a (Finsupp.mem_support_iff.1 ho)
    simp [ptY, hl, Finset.sum_apply]

/-- an `OnlyList` polynomial vanishing at a generic point of the span vanishes on the span -/
theorem aeval_ptY_span_of_generic {i : Fin 3} {p : Pwx m₁ m₂ m₃} (hp : OnlyList i p) {w : 𝕂}
    (𝔑 : Subfield 𝕂) (hw : w ∈ 𝔑) (hC : ∀ z : ℂ, algebraMap ℂ 𝕂 z ∈ 𝔑) {r : ℕ}
    (b : Fin r → Idx m₁ m₂ m₃ → 𝕂) (hb : ∀ k a, b k a ∈ 𝔑) (c : Fin r → 𝕂)
    (hc : AlgebraicIndependent 𝔑 c) (h0 : aeval (ptY w i (∑ k, c k • b k)) p = 0) (t : Fin r → 𝕂) :
    aeval (ptY w i (∑ k, t k • b k)) p = 0 := by
  let φ : ℂ →+* 𝔑 := (algebraMap ℂ 𝕂).codRestrict 𝔑 hC
  let Q : Pwx m₁ m₂ m₃ →+* MvPolynomial (Fin r) 𝔑 :=
    eval₂Hom ((C : 𝔑 →+* MvPolynomial (Fin r) 𝔑).comp φ)
      (fun o : ZX m₁ m₂ m₃ => Option.elim o (C (⟨w, hw⟩ : 𝔑))
        fun a => ∑ k, C (⟨b k a, hb k a⟩ : 𝔑) * X k)
  have key : ∀ s : Fin r → 𝕂,
      aeval s (Q p) =
        aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o w fun a => ∑ k, s k * b k a) p := by
    intro s
    have hh : ((aeval s : MvPolynomial (Fin r) 𝔑 →ₐ[𝔑] 𝕂) : MvPolynomial (Fin r) 𝔑 →+* 𝕂).comp Q =
        ((aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o w fun a => ∑ k, s k * b k a) :
          Pwx m₁ m₂ m₃ →ₐ[ℂ] 𝕂) : Pwx m₁ m₂ m₃ →+* 𝕂) := by
      refine MvPolynomial.ringHom_ext ?_ ?_
      · intro z
        simp only [RingHom.comp_apply, Q, coe_eval₂Hom, eval₂_C, RingHom.coe_coe, aeval_C]
        rfl
      · intro o
        rcases o with _ | a
        · simp only [RingHom.comp_apply, Q, coe_eval₂Hom, eval₂_X, RingHom.coe_coe, aeval_X,
            Option.elim, aeval_C]
          rfl
        · simp only [RingHom.comp_apply, Q, coe_eval₂Hom, eval₂_X, RingHom.coe_coe, aeval_X,
            Option.elim, map_sum, map_mul, aeval_C]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_comm]
          rfl
    exact congrArg (fun f : Pwx m₁ m₂ m₃ →+* 𝕂 => f p) hh
  have hq : Q p = 0 := by
    refine hc.eq_zero_of_aeval_eq_zero _ ?_
    rw [key c, ← aeval_ptY_onlyList hp]
    exact h0
  rw [aeval_ptY_onlyList hp, ← key t, hq, map_zero]

theorem sepFactorExists_of_generic (hs₀ : s₀ ∈ Δ) {AF : ActiveForm ED Δ Dx s₀} {w : 𝕂}
    (h : ∀ i, GraphGenericAt S3 AF w i) : SepFactorExists S3 AF w := by
  intro i
  obtain ⟨𝔑, r, b, c, hw, hC, hb, hspan, hc, h0⟩ := h i
  have hd : 0 < Δ.card := Finset.card_pos.2 ⟨s₀, hs₀⟩
  have hf0 : S3.f i ≠ 0 := (S3.hf i).2.1.ne_zero
  have hg0 : coverSubst Δ.card (S3.f i) ≠ 0 := coverSubst_ne_zero hd hf0
  obtain ⟨fs, hfs, u, hu⟩ := WfDvdMonoid.exists_factors _ hg0
  have hz : aeval (ptY w i (∑ k, c k • b k)) (fs.prod * (u : Pwx m₁ m₂ m₃)) = 0 := by
    have := hu.symm ▸ h0
    exact this
  rw [map_mul, mul_eq_zero] at hz
  have hu0 : aeval (ptY w i (∑ k, c k • b k)) (u : Pwx m₁ m₂ m₃) ≠ 0 :=
    (u.isUnit.map (aeval (ptY w i (∑ k, c k • b k)))).ne_zero
  have hprod := hz.resolve_right hu0
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
  obtain ⟨p, hpfs, hp0⟩ := hprod
  have hpdvd : p ∣ coverSubst Δ.card (S3.f i) := by
    rw [← hu]
    exact Dvd.dvd.mul_right (Multiset.dvd_prod hpfs) _
  have hpl : OnlyList i p := onlyList_of_dvd_cover hd hf0 (S3.hf i).1.1 hpdvd
  refine ⟨p, hfs p hpfs, hpdvd, ?_⟩
  intro y hy hny
  obtain ⟨t, rfl⟩ := hspan y hy hny
  exact aeval_ptY_span_of_generic hpl 𝔑 hw hC b hb c hc hp0 t

end Sep

end S45

end Circle
