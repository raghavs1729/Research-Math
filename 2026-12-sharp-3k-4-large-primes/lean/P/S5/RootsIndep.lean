import P.S5.JacGeneric
import P.S5.DigitsGlue
import P.S5.GenIrred
import P.S5.IrredMain

/-!
# S5/RootsIndep — **B5.5** `roots_independent` from the monodromy step

focalroots.md l.106–167. What is proved here: for generic coefficients, a field `Y` on the shortened
windows with `J_X(Y)` vanishing at **all** nonzero roots of `P = f(T^Q, X(T))` is zero
(`jac_vanish_generic` + exactly `U − L` simple nonzero roots, `generic_simple_roots`).

What is **not** proved (absent from mathlib): the passage from all roots to every `M` of them. The source
gets it from the symmetric permutation group of the roots under analytic continuation ("Permuting the
roots": double transitivity from the irreducible incidence of two ordered roots, a transposition at a
simple tangency) and the connectedness of the cover ordering all roots ("Choosing the rows"). It is
stated as the named hypothesis `MonodromyTransfer`, in the generality in which the source uses it (any
finite family of polynomials in `T` with coefficients polynomial in `ξ`), and `roots_independent` is
derived from it with the original statement otherwise unchanged.
-/

open Polynomial Finset

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- **The monodromy step** (named hypothesis; focalroots.md l.106–167). For every finite family `E`
of polynomials in `T` with coefficients polynomial in `ξ`: if for generic `ξ` the specialized family has
no linear relation holding at all nonzero roots of `P_ξ = f(T^Q, X_ξ(T))`, then for generic `ξ` it has
none holding at any `#ι` of these roots. -/
def MonodromyTransfer (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (lo hi : Idx m₁ m₂ m₃ → ℤ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (E : ι → (Rξ m₁ m₂ m₃)[X]),
    Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) (fun ξ => ∀ c : ι → ℂ,
      (∀ t ∈ nzRoots (rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u)))),
        ∑ i, c i * (genSpec ξ (E i)).eval t = 0) → c = 0) →
    Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) (fun ξ =>
      ∀ R ⊆ nzRoots (rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u)))),
        R.card = Fintype.card ι → ∀ c : ι → ℂ,
          (∀ t ∈ R, ∑ i, c i * (genSpec ξ (E i)).eval t = 0) → c = 0)

section copied

/-! Copies of `eq_zero_of_window_roots`, `win_digitFamily`, `jac_vanish_generic` (S5/JacRoots, same
proofs), so that this file need not import S5/JacRoots (Lake's trace logs double per import level). -/

theorem eq_zero_of_window_roots' (J : ℂ[X]) (L U : ℕ)
    (hJ : ∀ n, J.coeff n ≠ 0 → L ≤ n ∧ n + 1 ≤ U) (S : Finset ℂ) (hS0 : ∀ t ∈ S, t ≠ 0)
    (hcard : U - L ≤ S.card) (hev : ∀ t ∈ S, J.eval t = 0) : J = 0 := by
  have hdvd : X ^ L ∣ J := X_pow_dvd_iff.mpr fun d hd => by
    by_contra h; have := (hJ d h).1; omega
  obtain ⟨K, rfl⟩ := hdvd
  by_cases hK : K = 0
  · rw [hK, mul_zero]
  have hdeg : K.natDegree < S.card := by
    have h1 : (X ^ L * K).coeff (L + K.natDegree) ≠ 0 := by
      rw [coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left]
      exact mt leadingCoeff_eq_zero.mp hK
    have := (hJ _ h1).2
    omega
  have hK0 : K = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' K S (fun t ht => by
    have := hev t ht
    rw [eval_mul, eval_pow, eval_X] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (hS0 t ht))) hdeg
  exact absurd hK0 hK


theorem win_digitFamily' (lo hi : Idx m₁ m₂ m₃ → ℤ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ) (a : Idx m₁ m₂ m₃)
    (h0 : 0 ≤ lo a) : Win (lo a).toNat (hi a).toNat (digitFamily lo hi ξ a) := by
  refine win_sum _ _ (fun u hu => ⟨?_, ?_⟩)
  · obtain ⟨h1, -⟩ := Finset.mem_Icc.mp hu
    exact dvd_mul_of_dvd_right (pow_dvd_pow X (Int.toNat_le_toNat h1)) _
  · obtain ⟨-, h2⟩ := Finset.mem_Icc.mp hu
    exact (natDegree_C_mul_X_pow_le _ _).trans (Int.toNat_le_toNat h2)

variable {Q : ℕ} [hQ : Fact Q.Prime]

/-- **B5.5, first half, at the roots**: for generic coefficients, a field `Y` on the shortened windows
with `J_X(Y)` vanishing at `U − L` distinct nonzero points is zero (`L`, `U` the exponent window). -/
theorem jac_vanish_generic' (l : Fin 3) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (hwin : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a)
    (hres : Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q)) (digitSet l lo hi))
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : OnlyList l f) (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hB : atOne f = uPoly l * B) (huB : ¬ uPoly l ∣ B) (L U : ℕ)
    (hL : ∀ c ∈ f.support, L ≤ wt Q (fun a => (lo a).toNat) c)
    (hU : ∀ c ∈ f.support, wt Q (fun a => (hi a).toNat) c ≤ U) :
    Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
      ∀ S : Finset ℂ, (∀ t ∈ S, t ≠ 0) → U - L ≤ S.card →
      ∀ Y : Idx m₁ m₂ m₃ → ℂ[X], (∀ a, listOf a ≠ l → Y a = 0) →
        (∀ a (n : ℕ), (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) →
        (∀ t ∈ S, (jacPoly Q f l (digitFamily lo hi (fun a u => ξ (a, u))) Y).eval t = 0) →
        ∀ a, Y a = 0 := by
  refine (jac_injective_generic l lo hi hwin hres f hf B hB huB).mono ?_
  intro ξ hinj S hS0 hcard Y hYl hYw hev
  refine hinj Y hYl hYw ?_
  refine eq_zero_of_window_roots' _ L U ?_ S hS0 hcard hev
  refine jac_window Q f l _ Y (fun a => (lo a).toNat) (fun a => (hi a).toNat) ?_ ?_ L U hL hU
  · intro c hc a ha
    exact win_digitFamily' lo hi _ a (hwin a (hf c hc a ha)).1
  · intro a n hn
    by_cases ha : listOf a = l
    · obtain ⟨h1, h2⟩ := hYw a n hn
      have h0 := (hwin a ha).1
      refine ⟨Int.toNat_le.mpr h1, ?_⟩
      have := Int.toNat_of_nonneg (le_trans h0 (hwin a ha).2)
      omega
    · exact absurd (by rw [hYl a ha, coeff_zero]) hn

end copied

/-- the generic entries `T^n ∂_a f(T^Q, X(T))` indexed by the digits -/
def jacE (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (d : digitSet l lo hi) : (Rξ m₁ m₂ m₃)[X] :=
  X ^ d.1.2 * genRoot Q lo hi (MvPolynomial.pderiv (some d.1.1) f)

/-- `J_X(Y)(t)` through the generic entries -/
theorem jac_eval_eq (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ) (Y : Idx m₁ m₂ m₃ → ℂ[X])
    (hYw : ∀ a n, (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) (t : ℂ) :
    (jacPoly Q f l (digitFamily lo hi (fun a u => ξ (a, u))) Y).eval t =
      ∑ d : digitSet l lo hi, (Y d.1.1).coeff d.1.2 * (genSpec ξ (jacE Q f l lo hi d)).eval t := by
  rw [jac_expand Q f l lo hi _ Y hYw, eval_finsetSum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_mul, eval_C, jacE, map_mul, map_pow, genSpec_genRoot]
  simp [genSpec_apply]

/-- the number of digits -/
theorem card_digitSet (l : Fin 3) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (hwin : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a) :
    ((digitSet l lo hi).card : ℤ) =
      ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (hi a - lo a) := by
  rw [digitSet, card_biUnion]
  · push_cast
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2), Nat.card_Ico]
    obtain ⟨h0, h1⟩ := hwin a (mem_filter.mp ha).2
    have e1 := Int.toNat_of_nonneg h0
    have e2 := Int.toNat_of_nonneg (le_trans h0 h1)
    omega
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    obtain ⟨_, _, rfl⟩ := mem_image.mp hxa
    obtain ⟨_, _, h⟩ := mem_image.mp hxb
    exact hab (Prod.mk.inj h).1.symm

/-- the field with prescribed digit coefficients -/
def fieldOf (l : Fin 3) (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : digitSet l lo hi → ℂ) (a : Idx m₁ m₂ m₃) :
    ℂ[X] :=
  ∑ d : digitSet l lo hi, if d.1.1 = a then C (c d) * X ^ d.1.2 else 0

theorem coeff_fieldOf (l : Fin 3) (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : digitSet l lo hi → ℂ)
    (a : Idx m₁ m₂ m₃) (n : ℕ) :
    (fieldOf l lo hi c a).coeff n = if h : (a, n) ∈ digitSet l lo hi then c ⟨(a, n), h⟩ else 0 := by
  classical
  rw [fieldOf, finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(a, n), h⟩]
    · simp
    · intro d _ hd
      split_ifs with hda
      · rw [coeff_C_mul_X_pow, if_neg]
        intro hn
        apply hd
        exact Subtype.ext (Prod.ext hda hn.symm)
      · rw [coeff_zero]
    · intro h'; exact absurd (mem_univ _) h'
  · refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs with hda
    · rw [coeff_C_mul_X_pow, if_neg]
      intro hn
      apply h
      have : d.1 = (a, n) := Prod.ext hda hn.symm
      rw [← this]; exact d.2
    · rw [coeff_zero]

variable {Q : ℕ} [hQ : Fact Q.Prime]

/-- **generic injectivity at all nonzero roots** (the proved half of B5.5) -/
theorem jac_allRoots_generic (T : Trio m₁ m₂ m₃) (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hf : RootHyp T l f) (hQf : f.totalDegree < Q) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (hwin : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a)
    (hres : Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q)) (digitSet l lo hi)) :
    Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) (fun ξ => ∀ c : digitSet l lo hi → ℂ,
      (∀ t ∈ nzRoots (rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u)))),
        ∑ i, c i * (genSpec ξ (jacE Q f l lo hi i)).eval t = 0) → c = 0) := by
  classical
  obtain ⟨hOL, hLP, hirrf, hhom, -, B, hB, huB⟩ := id hf
  have hirr : Irreducible (substTQ Q f) := roots_count_irreducible hf hQf
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hirrf.ne_zero
  have hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a := fun c hc a ha =>
    hwin a (hOL c hc a ha)
  set L := f.support.inf' hne (wt Q (fun a => (lo a).toNat))
  set U := f.support.sup' hne (wt Q (fun a => (hi a).toNat))
  have G1 := jac_vanish_generic' (Q := Q) l lo hi hwin hres f hOL B hB huB L U
    (fun c hc => Finset.inf'_le _ hc) (fun c hc => Finset.le_sup' _ hc)
  have G2 := generic_simple_roots lo hi f hirr hLP.1 hhom hw L U
    (fun c hc => Finset.inf'_le _ hc) (Finset.exists_mem_eq_inf' hne _ |>.imp fun c h => ⟨h.1, h.2.symm⟩)
    (fun c hc => Finset.le_sup' _ hc) (Finset.exists_mem_eq_sup' hne _ |>.imp fun c h => ⟨h.1, h.2.symm⟩)
  refine (G1.and G2).mono fun ξ h c hc => ?_
  obtain ⟨h1, -, h2⟩ := h
  set Y := fieldOf l lo hi c
  have hYl : ∀ a, listOf a ≠ l → Y a = 0 := by
    intro a ha
    ext n
    rw [coeff_fieldOf, dif_neg, coeff_zero]
    intro hd
    exact ha (mem_digitSet.mp hd).1
  have hYw : ∀ a (n : ℕ), (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1 := by
    intro a n hn
    rw [coeff_fieldOf] at hn
    split_ifs at hn with hd
    · obtain ⟨hl, h1', h2'⟩ := mem_digitSet.mp hd
      obtain ⟨h0, h01⟩ := hwin a hl
      have e1 := Int.toNat_of_nonneg h0
      have e2 := Int.toNat_of_nonneg (le_trans h0 h01)
      simp only at h1' h2'
      omega
    · exact absurd rfl hn
  have hY0 := h1 (nzRoots (rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u)))))
    (fun t ht => (Finset.mem_filter.mp ht).2) (by rw [h2]) Y hYl hYw (fun t ht => by
      rw [jac_eval_eq Q f l lo hi ξ Y (fun a n h => hYw a n h) t]
      have := hc t ht
      rw [← this]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [coeff_fieldOf, dif_pos d.2])
  funext d
  have := congrArg (fun p => p.coeff d.1.2) (hY0 d.1.1)
  simp only [coeff_zero] at this
  rw [coeff_fieldOf, dif_pos d.2] at this
  exact this

/-- **B5.5** `roots_independent` (outline statement), from the monodromy step at all large primes -/
theorem roots_independent_of_monodromy_large (T : Trio m₁ m₂ m₃) (l : Fin 3)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : RootHyp T l f) (hwa : T.A.mass < width T 1 f) (c₀ : ℝ)
    (hmono : ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      MonodromyTransfer Q f lo hi) :
    ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
        let Xf := digitFamily lo hi (fun a u => ξ (a, u))
        let P := rootPoly Q f Xf
        let M := ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (hi a - lo a)
        ∀ R ⊆ nzRoots P, (R.card : ℤ) = M →
          ∀ Y : Idx m₁ m₂ m₃ → ℂ[X],
            (∀ a, listOf a ≠ l → Y a = 0) →
            (∀ a n, (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) →
            (∀ t ∈ R, (jacPoly Q f l Xf Y).eval t = 0) → ∀ a, Y a = 0 := by
  classical
  obtain ⟨Q₁, hQ₁⟩ := injOn_digitSet T l c₀
  obtain ⟨Q₂, hQ₂⟩ := hmono
  refine ⟨max (max Q₁ (f.totalDegree + 1)) Q₂, fun Q hQp hQ lo hi hW => ?_⟩
  have : Fact Q.Prime := ⟨hQp⟩
  have hwin : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a := fun a ha => ⟨(hW a ha).1, (hW a ha).2.1⟩
  have hres := hQ₁ Q (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ) lo hi hW
  have hQf : f.totalDegree < Q := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQ)
  have hall := jac_allRoots_generic T l f hf hQf lo hi hwin hres
  have htr := hQ₂ Q hQp (le_trans (le_max_right _ _) hQ) lo hi hW (digitSet l lo hi) (jacE Q f l lo hi) hall
  refine htr.mono fun ξ hξ => ?_
  intro _ _ _ R hR hRc Y hYl hYw hev a
  have hcard : R.card = Fintype.card (digitSet l lo hi) := by
    rw [Fintype.card_coe]
    have := card_digitSet l lo hi hwin
    omega
  have hc := hξ R hR hcard (fun d => (Y d.1.1).coeff d.1.2) (fun t ht => by
    rw [← jac_eval_eq Q f l lo hi ξ Y hYw t]
    exact hev t ht)
  by_cases ha : listOf a = l
  · ext n
    rw [coeff_zero]
    by_contra hn
    obtain ⟨h1, h2⟩ := hYw a n hn
    have hd : (a, n) ∈ digitSet l lo hi := by
      refine mem_digitSet.mpr ⟨ha, ?_, ?_⟩
      · simp only
        have e1 := Int.toNat_of_nonneg (hwin a ha).1
        omega
      · simp only
        have e1 := Int.toNat_of_nonneg (le_trans (hwin a ha).1 (hwin a ha).2)
        omega
    exact hn (congrFun hc ⟨(a, n), hd⟩)
  · exact hYl a ha

/-- **B5.5** `roots_independent` (outline statement), from the monodromy step -/
theorem roots_independent_of_monodromy (T : Trio m₁ m₂ m₃) (l : Fin 3)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : RootHyp T l f) (hwa : T.A.mass < width T 1 f) (c₀ : ℝ)
    (hmono : ∀ (Q : ℕ), Q.Prime → ∀ lo hi, WindowNear T Q l c₀ lo hi → MonodromyTransfer Q f lo hi) :
    ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
        let Xf := digitFamily lo hi (fun a u => ξ (a, u))
        let P := rootPoly Q f Xf
        let M := ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (hi a - lo a)
        ∀ R ⊆ nzRoots P, (R.card : ℤ) = M →
          ∀ Y : Idx m₁ m₂ m₃ → ℂ[X],
            (∀ a, listOf a ≠ l → Y a = 0) →
            (∀ a n, (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) →
            (∀ t ∈ R, (jacPoly Q f l Xf Y).eval t = 0) → ∀ a, Y a = 0 :=
  roots_independent_of_monodromy_large T l f hf hwa c₀ ⟨0, fun Q hQ _ => hmono Q hQ⟩

end Circle.S5
