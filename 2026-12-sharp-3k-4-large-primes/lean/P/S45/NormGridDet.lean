import P.S45.NormGridLead

/-!
# S45/NormGridDet — zeros of `det Ĝ_l` and the image of `p ↦ x(t, p)` (`lem:w2-inputs`(a), `lem:w2-norm`)

* `corank_one`: at a simple root `t` of `det M` (`M` a polynomial matrix), the kernel of `M(t)` is at most a line;
* `Mk h l`: the block `Ĝ_l` of list `l` (identity off `l`); `Δl = det Ĝ_l` has `Δl(0) ≠ 0` (first digits:
  Vandermonde), degree `≤ N_l − m_l`, and vanishes at `ζ^n`, `0 ≤ n < N_l − m_l` (Lagrange), so
  `Δl = c ∏_n (T − ζ^n)`: its zeros are `Q`-th roots of unity, all simple (`Δl_eq`);
* `attain`: for `t ≠ 0`, every `y` whose list sums vanish on the lists with `Δl(t) = 0` is `y = x(t, p)` for some `p`
  (at a simple root the image of `Ĝ_l(t)ᵀ` is the hyperplane orthogonal to the kernel vector `(t^{B_a})_a`);
* `lhat_zero`: for `t ≠ 0`, `Λ_p(t)` is a nonzero polynomial in `p` (Laurent-primitivity off the roots of unity,
  `L(1,·) ≢ 0` on `E` at them: "by primitivity at points where `G` is invertible, and by `lem:w2-tangdiv`(c) at
  the `T_n`, where the image of `Gᵀ` contains `E`").
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace NG

variable {m₁ m₂ m₃ : ℕ}

/-! ### Corank one at a simple root -/

theorem det_updateCol_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (j : ι) (c : ι → R) :
    ((1 : Matrix ι ι R).updateCol j c).det = c j := by
  have := Matrix.det_updateCol_sum (1 : Matrix ι ι R) j c
  have e : (fun k => ∑ i, c i • (1 : Matrix ι ι R) k i) = c := by
    funext k; simp [Matrix.one_apply]
  rw [e, Matrix.det_one, smul_eq_mul, mul_one] at this
  exact this

/-- **corank one at a simple root of the determinant** -/
theorem corank_one {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (Polynomial ℂ)) (t : ℂ)
    (hsq : ¬ (Polynomial.X - Polynomial.C t) ^ 2 ∣ M.det) {w v : ι → ℂ} (hw : w ≠ 0)
    (hMw : (M.map (Polynomial.eval t)).mulVec w = 0) (hMv : (M.map (Polynomial.eval t)).mulVec v = 0) :
    ∃ c : ℂ, v = c • w := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra hc; push Not at hc; exact hw (funext hc)
  set v'' := v - (v i / w i) • w with hv''
  have hv''i : v'' i = 0 := by simp [v'', hi]
  have hMv'' : (M.map (Polynomial.eval t)).mulVec v'' = 0 := by
    rw [hv'', Matrix.mulVec_sub, Matrix.mulVec_smul, hMw, hMv, smul_zero, sub_zero]
  by_cases h0 : v'' = 0
  · exact ⟨v i / w i, sub_eq_zero.1 h0⟩
  exfalso
  set P : Matrix ι ι (Polynomial ℂ) := (1 : Matrix ι ι _).updateCol i (fun k => Polynomial.C (w k))
  have hP : P.det = Polynomial.C (w i) := det_updateCol_one i _
  set N := M * P
  have hNcol : ∀ r k, k ≠ i → N r k = M r k := by
    intro r k hk
    simp [N, P, Matrix.mul_apply, Matrix.updateCol_apply, hk, Matrix.one_apply]
  have hNi : ∀ k, (N k i).eval t = 0 := by
    intro k
    have e : N k i = ∑ l, M k l * Polynomial.C (w l) := by
      simp [N, P, Matrix.mul_apply, Matrix.updateCol_apply]
    rw [e, Polynomial.eval_finsetSum]
    have := congrFun hMw k
    simpa [Matrix.mulVec, dotProduct, Polynomial.eval_mul] using this
  set q : ι → Polynomial ℂ := fun k => N k i /ₘ (Polynomial.X - Polynomial.C t)
  have hq : ∀ k, N k i = (Polynomial.X - Polynomial.C t) * q k := fun k =>
    ((Polynomial.mul_divByMonic_eq_iff_isRoot).2 (hNi k)).symm
  have hNeq : N = N.updateCol i ((Polynomial.X - Polynomial.C t) • q) := by
    ext k l
    by_cases hl : l = i
    · subst hl; simp [Matrix.updateCol_apply, hq]
    · simp [Matrix.updateCol_apply, hl]
  set N'' := N.updateCol i q
  have hdetN : N.det = (Polynomial.X - Polynomial.C t) * N''.det := by
    conv_lhs => rw [hNeq]
    exact Matrix.det_updateCol_smul _ _ _ _
  have hN''t : (N''.map (Polynomial.eval t)).mulVec v'' = 0 := by
    funext r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    calc ∑ k, (N'' r k).eval t * v'' k = ∑ k, (M r k).eval t * v'' k :=
          Finset.sum_congr rfl fun k _ => by
            by_cases hk : k = i
            · subst hk; rw [hv''i, mul_zero, mul_zero]
            · simp only [N'', Matrix.updateCol_apply, hk, if_false, hNcol r k hk]
      _ = 0 := by
          have := congrFun hMv'' r
          simpa [Matrix.mulVec, dotProduct] using this
  have hdetN''t : (N''.det).eval t = 0 := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    exact (Matrix.exists_mulVec_eq_zero_iff).1 ⟨v'', h0, by simpa using hN''t⟩
  have hdvd : (Polynomial.X - Polynomial.C t) ∣ N''.det := Polynomial.dvd_iff_isRoot.2 hdetN''t
  apply hsq
  have h2 : (Polynomial.X - Polynomial.C t) ^ 2 ∣ M.det * Polynomial.C (w i) := by
    rw [← hP, ← Matrix.det_mul, hdetN, pow_two]; exact mul_dvd_mul_left _ hdvd
  exact (IsUnit.dvd_mul_right (Polynomial.isUnit_C.2 (Ne.isUnit hi))).1 h2

/-! ### Polynomials with as many distinct roots as their degree -/

theorem poly_eq_prod {p : Polynomial ℂ} (S : Finset ℂ) (hp : p ≠ 0) (hdeg : p.natDegree ≤ S.card)
    (hS : ∀ s ∈ S, p.eval s = 0) : ∃ c : ℂ, c ≠ 0 ∧ p = Polynomial.C c * ∏ s ∈ S, (Polynomial.X - Polynomial.C s) := by
  classical
  have hdvd : (∏ s ∈ S, (Polynomial.X - Polynomial.C s)) ∣ p := by
    refine Finset.prod_dvd_of_coprime ?_ fun s hs => Polynomial.dvd_iff_isRoot.2 (hS s hs)
    intro s _ s' _ hne
    exact Polynomial.pairwise_coprime_X_sub_C (fun a b h => h) hne
  obtain ⟨r, hr⟩ := hdvd
  have hP0 : (∏ s ∈ S, (Polynomial.X - Polynomial.C s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun s _ => Polynomial.X_sub_C_ne_zero s
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hp hr
  have hdP : (∏ s ∈ S, (Polynomial.X - Polynomial.C s)).natDegree = S.card := by
    rw [Polynomial.natDegree_prod _ _ fun s _ => Polynomial.X_sub_C_ne_zero s]; simp
  have hrd : r.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hr
    rw [Polynomial.natDegree_mul hP0 hr0, hdP] at this
    omega
  have hrC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hrd
  refine ⟨r.coeff 0, fun h0 => hr0 ?_, ?_⟩
  · rw [hrC, h0, map_zero]
  · rw [hr, mul_comm]; exact congrArg (· * _) hrC

theorem roots_of_prod {S : Finset ℂ} {c : ℂ} (hc : c ≠ 0) {t : ℂ}
    (ht : (Polynomial.C c * ∏ s ∈ S, (Polynomial.X - Polynomial.C s)).eval t = 0) :
    t ∈ S ∧ ¬ (Polynomial.X - Polynomial.C t) ^ 2 ∣
      Polynomial.C c * ∏ s ∈ S, (Polynomial.X - Polynomial.C s) := by
  classical
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at ht
  have hmem : t ∈ S := by
    rcases mul_eq_zero.1 ht with h | h
    · exact absurd h hc
    · obtain ⟨s, hs, he⟩ := Finset.prod_eq_zero_iff.1 h
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at he
      rwa [he]
  refine ⟨hmem, fun hd => ?_⟩
  rw [← Finset.mul_prod_erase S _ hmem, pow_two, mul_left_comm] at hd
  have hd' := (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero t)).1 hd
  have hd'' := (IsUnit.dvd_mul_left (Polynomial.isUnit_C.2 hc.isUnit)).1 hd'
  have := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hd''
    (by simp : (Polynomial.X - Polynomial.C t : Polynomial ℂ).eval t = 0)
  rw [Polynomial.eval_prod] at this
  obtain ⟨s, hs, he⟩ := Finset.prod_eq_zero_iff.1 this
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at he
  exact (Finset.ne_of_mem_erase hs) he.symm

/-! ### Lagrange -/

/-- **Lagrange**: `Σ_i v_i^k / ∏_{j ≠ i} (v_i − v_j) = 0` for distinct nodes and `k + 1 < #s`
(`S3.lagrange_sum_zero`, restated) -/
theorem lagrange_sum_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℂ) (hv : Set.InjOn v s)
    (k : ℕ) (hk : k + 1 < s.card) : ∑ i ∈ s, v i ^ k / ∏ j ∈ s.erase i, (v i - v j) = 0 := by
  have hdeg : (Polynomial.X ^ k : Polynomial ℂ).degree < s.card := by
    rw [Polynomial.degree_X_pow]; exact_mod_cast (by omega : k < s.card)
  have := Lagrange.coeff_eq_sum hv hdeg
  rw [Polynomial.coeff_X_pow, if_neg (by omega)] at this
  simpa [Polynomial.eval_pow, Polynomial.eval_X] using this.symm

/-! ### The blocks `Ĝ_l` -/

section Blocks

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {cl : Fin 3 → Bool} (h : DigitsNE T Q cl)

/-- the arcs of list `l` -/
def arcs (l : Fin 3) : Finset (Idx m₁ m₂ m₃) := Finset.univ.filter fun a => listOf a = l

theorem mem_arcs {l : Fin 3} {a : Idx m₁ m₂ m₃} : a ∈ arcs l ↔ listOf a = l := by simp [arcs]

/-- the block of list `l` (identity off `l`) -/
def Mk (l : Fin 3) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Polynomial ℂ) :=
  fun a' a => if listOf a' = l ∧ listOf a = l then gh h a' a else if a' = a then 1 else 0

/-- `det Ĝ_l` -/
def Δl (l : Fin 3) : Polynomial ℂ := (Mk h l).det

/-- `Σ_{a ∈ l} (E_a − B_a) = N_l − m_l` -/
def Kl (l : Fin 3) : ℕ := ∑ a ∈ arcs l, δ h a

theorem gh_cross {a' a : Idx m₁ m₂ m₃} (hl : listOf a' ≠ listOf a) : gh h a' a = 0 := by
  simp [gh, hl]

theorem eval_gh_zero (a' a : Idx m₁ m₂ m₃) :
    (gh h a' a).eval 0 = if listOf a' = listOf a then cf T Q cl a' a (firstD h a) else 0 := by
  unfold gh; split_ifs with hl
  · rw [Polynomial.eval_finsetSum, Finset.sum_eq_single (firstD h a)]
    · simp
    · intro u hu hne
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zero_pow, mul_zero]
      have := firstD_le h hu; omega
    · intro hn; exact absurd (firstD_mem h a) hn
  · simp

theorem gh_eval_mul {a' a : Idx m₁ m₂ m₃} (hl : listOf a' = listOf a) {t : ℂ} (ht : t ≠ 0) :
    (gh h a' a).eval t * t ^ firstD h a = ∑ u ∈ T.digitsOfArc Q cl a, cf T Q cl a' a u * t ^ u := by
  simp only [gh, hl, if_true, Polynomial.eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc,
    ← zpow_natCast, ← zpow_add₀ ht]
  congr 2; have := firstD_le h hu; omega

theorem Δl_zero_ne (l : Fin 3) : (Δl h l).eval 0 ≠ 0 := by
  classical
  set A := (Mk h l).map (Polynomial.eval 0)
  have hsurj : Function.Surjective A.transpose.mulVec := by
    intro y
    obtain ⟨p, hp⟩ := surj_ℓg (T := T) (Q := Q) (cl := cl) (firstD h) (firstD_mem h) y
    refine ⟨fun a => if listOf a = l then p a else y a, funext fun a => ?_⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.map_apply, Mk]
    by_cases ha : listOf a = l
    · rw [← hp a]
      simp only [ℓg, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine Finset.sum_congr rfl fun a' _ => ?_
      by_cases ha' : listOf a' = l
      · simp [ha, ha', eval_gh_zero]
      · have : a' ≠ a := fun e => ha' (e ▸ ha)
        have hne' : listOf a' ≠ listOf a := fun e => ha' (e.trans ha)
        simp [ha, ha', this, hne']
    · rw [Finset.sum_eq_single a]
      · simp [ha]
      · intro a' _ hne; simp [ha, hne]
      · simp
  have hu := (Matrix.mulVec_surjective_iff_isUnit).1 hsurj
  have hdet : IsUnit A.det := by
    have := (Matrix.isUnit_iff_isUnit_det _).1 hu
    rwa [Matrix.det_transpose] at this
  rw [Δl, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  exact hdet.ne_zero

theorem natDegree_Δl (l : Fin 3) : (Δl h l).natDegree ≤ Kl h l := by
  classical
  rw [Δl, Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [Kl, arcs, Finset.sum_filter]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : listOf a = l
  · simp only [Mk, ha, and_true, if_true]
    split_ifs
    · exact natDegree_gh h _ _
    · simp
    · simp
  · simp only [Mk, ha, and_false, if_false]
    split_ifs <;> simp

/-- the kernel vector `(t^{B_a})_{a ∈ l}` -/
def wv (l : Fin 3) (t : ℂ) : Idx m₁ m₂ m₃ → ℂ := fun a => if listOf a = l then t ^ firstD h a else 0

theorem Mk_kernel (l : Fin 3) (n : ℕ)
    (hn : ∀ a' : Idx m₁ m₂ m₃, listOf a' = l → jIndex a' + n + 1 < (T.digitsOfList Q cl l).card) :
    ((Mk h l).map (Polynomial.eval (zeta Q ^ n))).mulVec (wv h l (zeta Q ^ n)) = 0 := by
  classical
  have ht : zeta Q ^ n ≠ 0 := pow_ne_zero _ (zeta_ne_zero Q)
  funext a'
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Mk, wv, Pi.zero_apply]
  by_cases ha' : listOf a' = l
  · have e : ∀ a, (Polynomial.eval (zeta Q ^ n) (if listOf a' = l ∧ listOf a = l then gh h a' a else
        if a' = a then 1 else 0)) * (if listOf a = l then (zeta Q ^ n) ^ firstD h a else 0) =
        if listOf a = l then ∑ u ∈ T.digitsOfArc Q cl a, cf T Q cl a' a u * (zeta Q ^ n) ^ u else 0 := by
      intro a
      by_cases ha : listOf a = l
      · simp only [ha', ha, and_self, if_true]; exact gh_eval_mul h (ha'.trans ha.symm) ht
      · simp [ha]
    rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_filter]
    have hS : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        ∑ u ∈ T.digitsOfArc Q cl a, cf T Q cl a' a u * (zeta Q ^ n) ^ u =
        ∑ u ∈ T.digitsOfList Q cl l, (zeta Q ^ u) ^ (jIndex a' + n) /
          ∏ u' ∈ (T.digitsOfList Q cl l).erase u, (zeta Q ^ u - zeta Q ^ u') := by
      unfold Trio.digitsOfList
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have hal : listOf a = l := (Finset.mem_filter.1 ha).2
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [cf, Trio.Dprime, hal]
        unfold Trio.digitsOfList
        have e1 : (zeta Q ^ n) ^ u = zeta Q ^ ((n : ℤ) * u) := by rw [← zpow_natCast, ← zpow_mul]
        have e2 : (zeta Q ^ u) ^ (jIndex a' + n) = zeta Q ^ (u * ((jIndex a' + n : ℕ) : ℤ)) := by
          rw [← zpow_natCast, ← zpow_mul]
        rw [e1, e2, div_mul_eq_mul_div, ← zpow_add₀ (zeta_ne_zero Q)]
        congr 2; push_cast; ring
      · intro a ha a₂ ha₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu hu₂
        exact digits_disjoint' T Q cl (((Finset.mem_filter.1 ha).2).trans ((Finset.mem_filter.1 ha₂).2).symm)
          hne hu hu₂
    rw [hS]
    exact lagrange_sum_zero _ (fun u : ℤ => zeta Q ^ u) (zeta_injOn T Q cl l) _ (hn a' ha')
  · refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : listOf a = l
    · have : a' ≠ a := fun e => ha' (e ▸ ha)
      simp [ha', this]
    · simp [ha]

theorem card_digitsOfArc (a : Idx m₁ m₂ m₃) : (T.digitsOfArc Q cl a).card = δ h a + 1 := by
  have he : T.digitsOfArc Q cl a = Finset.Icc (firstD h a) (lastD h a) := by
    ext u
    rw [Finset.mem_Icc]
    exact ⟨fun hu => ⟨firstD_le h hu, le_lastD h hu⟩,
      fun ⟨h1, h2⟩ => digits_convex T Q cl (firstD_mem h a) (lastD_mem h a) h1 h2⟩
  rw [he, Int.card_Icc, δ]; have := firstD_le_lastD h a; omega

theorem card_digitsOfList (l : Fin 3) :
    (T.digitsOfList Q cl l).card = Kl h l + (arcs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).card := by
  classical
  unfold Trio.digitsOfList
  rw [Finset.card_biUnion]
  · rw [Kl, arcs, Finset.card_eq_sum_ones (Finset.univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => card_digitsOfArc h a
  · intro a ha a₂ ha₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hu₂
    exact digits_disjoint' T Q cl (((Finset.mem_filter.1 ha).2).trans ((Finset.mem_filter.1 ha₂).2).symm)
      hne hu hu₂

theorem card_digitsOfList_le (l : Fin 3) : (T.digitsOfList Q cl l).card ≤ Q := by
  classical
  have : (T.digitsOfList Q cl l).card ≤ ((Finset.range Q).image fun k : ℕ => zeta Q ^ k).card := by
    refine Finset.card_le_card_of_injOn (fun u : ℤ => zeta Q ^ u) (fun u _ => ?_) (zeta_injOn T Q cl l)
    refine Finset.mem_image.2 ⟨(u % Q).toNat, Finset.mem_range.2 ?_, ?_⟩
    · have : u % Q < Q := Int.emod_lt_of_pos _ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q))
      have : 0 ≤ u % Q := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne Q)
      omega
    · have h0 : 0 ≤ u % Q := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne Q)
      have hQ1 : zeta Q ^ (Q : ℤ) = 1 := by rw [zpow_natCast]; exact (zeta_isPrim Q).pow_eq_one
      calc zeta Q ^ (u % Q).toNat = zeta Q ^ (u % Q) := by rw [← zpow_natCast, Int.toNat_of_nonneg h0]
        _ = zeta Q ^ u := by
          conv_rhs => rw [← Int.emod_add_mul_ediv u Q]
          rw [zpow_add₀ (zeta_ne_zero Q), zpow_mul, hQ1, one_zpow, mul_one]
  exact this.trans (Finset.card_image_le.trans (by simp))

theorem jIndex_lt (a : Idx m₁ m₂ m₃) : jIndex a < (arcs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (listOf a)).card := by
  rcases a with i | i | i
  · have hs : Finset.univ.map ⟨(Sum.inl : Fin m₁ → Idx m₁ m₂ m₃), Sum.inl_injective⟩ ⊆ arcs 0 := by
      intro a ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 ha
      exact mem_arcs.2 rfl
    have := Finset.card_le_card hs
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this
    exact lt_of_lt_of_le i.2 this
  · have hs : Finset.univ.map ⟨(fun j => Sum.inr (Sum.inl j) : Fin m₂ → Idx m₁ m₂ m₃),
        fun _ _ h => by simpa using h⟩ ⊆ arcs 1 := by
      intro a ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 ha
      exact mem_arcs.2 rfl
    have := Finset.card_le_card hs
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this
    exact lt_of_lt_of_le i.2 this
  · have hs : Finset.univ.map ⟨(fun j => Sum.inr (Sum.inr j) : Fin m₃ → Idx m₁ m₂ m₃),
        fun _ _ h => by simpa using h⟩ ⊆ arcs 2 := by
      intro a ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 ha
      exact mem_arcs.2 rfl
    have := Finset.card_le_card hs
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this
    exact lt_of_lt_of_le i.2 this

/-- the zeros of `det Ĝ_l`: `ζ^n`, `0 ≤ n < N_l − m_l` -/
def zerosl (l : Fin 3) : Finset ℂ := (Finset.range (Kl h l)).image fun n : ℕ => zeta Q ^ n

theorem card_zerosl (l : Fin 3) : (zerosl h l).card = Kl h l := by
  rw [zerosl, Finset.card_image_of_injOn, Finset.card_range]
  intro n hn n' hn' he
  have hK : Kl h l ≤ Q := by have := card_digitsOfList h l; have := card_digitsOfList_le (T := T) (Q := Q) (cl := cl) l; omega
  exact (zeta_isPrim Q).pow_inj (lt_of_lt_of_le (Finset.mem_range.1 hn) hK)
    (lt_of_lt_of_le (Finset.mem_range.1 hn') hK) he

/-- **`det Ĝ_l = c ∏_{n < N_l − m_l} (T − ζ^n)`** -/
theorem Δl_eq (l : Fin 3) : ∃ c : ℂ, c ≠ 0 ∧
    Δl h l = Polynomial.C c * ∏ t ∈ zerosl h l, (Polynomial.X - Polynomial.C t) := by
  classical
  have hΔ0 : Δl h l ≠ 0 := fun h0 => Δl_zero_ne h l (by rw [h0, Polynomial.eval_zero])
  refine poly_eq_prod _ hΔ0 (by rw [card_zerosl]; exact natDegree_Δl h l) fun t ht => ?_
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ht
  have hn' := Finset.mem_range.1 hn
  have hcard := card_digitsOfList h l
  obtain ⟨a₀, ha₀⟩ : (arcs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [Kl, hne, Finset.sum_empty] at hn'
    exact Nat.not_lt_zero _ hn'
  have hw : wv h l (zeta Q ^ n) ≠ 0 := fun h0 => by
    have := congrFun h0 a₀
    simp only [wv, mem_arcs.1 ha₀, if_true, Pi.zero_apply] at this
    exact zpow_ne_zero _ (pow_ne_zero _ (zeta_ne_zero Q)) this
  have hker := Mk_kernel h l n fun a' ha' => by
    have := jIndex_lt a'
    rw [ha'] at this
    omega
  have := (Matrix.exists_mulVec_eq_zero_iff).1 ⟨_, hw, hker⟩
  rw [← Polynomial.coe_evalRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
  exact this

end Blocks

/-! ### Attainable vectors -/

section Attain

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {cl : Fin 3 → Bool} (h : DigitsNE T Q cl)

theorem xh_add (p q : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) : xh h (p + q) a = xh h p a + xh h q a := by
  simp [xh, Finset.sum_add_distrib, mul_add]

theorem xh_off {l : Fin 3} {p : Idx m₁ m₂ m₃ → ℂ} (hp : ∀ a, listOf a ≠ l → p a = 0) {a : Idx m₁ m₂ m₃}
    (ha : listOf a ≠ l) : xh h p a = 0 := by
  refine Finset.sum_eq_zero fun a' _ => ?_
  by_cases hl : listOf a' = listOf a
  · rw [hp a' (hl ▸ ha), map_zero, mul_zero]
  · rw [gh_cross h hl, zero_mul]

theorem exists_preimage (l : Fin 3) {t : ℂ} (ht : t ≠ 0) (z : Idx m₁ m₂ m₃ → ℂ)
    (hz : (Δl h l).eval t = 0 → dotProduct z (wv h l t) = 0) :
    ∃ p, ((Mk h l).map (Polynomial.eval t)).transpose.mulVec p = z := by
  classical
  have hdetA : ((Mk h l).map (Polynomial.eval t)).det = (Δl h l).eval t := by
    rw [Δl, ← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
  by_cases hΔ : (Δl h l).eval t = 0
  · obtain ⟨c, hc, hΔeq⟩ := Δl_eq h l
    have h0 : (Polynomial.C c * ∏ s ∈ zerosl h l, (Polynomial.X - Polynomial.C s)).eval t = 0 := by
      rw [← hΔeq]; exact hΔ
    obtain ⟨hmem, hsq⟩ := roots_of_prod hc h0
    rw [← hΔeq] at hsq
    obtain ⟨n, hn, hnt⟩ := Finset.mem_image.1 hmem
    have hn' := Finset.mem_range.1 hn
    have hcard := card_digitsOfList h l
    obtain ⟨a₀, ha₀⟩ : (arcs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [Kl, hne, Finset.sum_empty] at hn'
      exact Nat.not_lt_zero _ hn'
    set A := (Mk h l).map (Polynomial.eval t)
    set w := wv h l t
    have hw0 : w ≠ 0 := fun h0 => by
      have := congrFun h0 a₀
      simp only [w, wv, mem_arcs.1 ha₀, if_true, Pi.zero_apply] at this
      exact zpow_ne_zero _ ht this
    have hker : A.mulVec w = 0 := by
      have := Mk_kernel h l n fun a' ha' => by
        have := jIndex_lt a'
        rw [ha'] at this
        omega
      rwa [hnt] at this
    have hk1 : Module.finrank ℂ (LinearMap.ker A.mulVecLin) ≤ 1 := by
      refine finrank_le_one ⟨w, by simpa using hker⟩ fun u => ?_
      have hu := LinearMap.mem_ker.1 u.2
      rw [Matrix.mulVecLin_apply] at hu
      obtain ⟨c', hc'⟩ := corank_one (Mk h l) t hsq hw0 hker (v := u.1) hu
      exact ⟨c', Subtype.ext (by simp [hc'])⟩
    have hrk : Fintype.card (Idx m₁ m₂ m₃) ≤ Module.finrank ℂ (LinearMap.range A.transpose.mulVecLin) + 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      have h2 : A.transpose.rank = A.rank := Matrix.rank_transpose A
      rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin] at h2
      rw [Module.finrank_fintype_fun_eq_card] at h1
      omega
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra hc'; push Not at hc'; exact hw0 (funext hc')
    let φ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun u => dotProduct u w
        map_add' := fun u v => add_dotProduct u v w
        map_smul' := fun c u => by simp [smul_dotProduct] }
    have hle : LinearMap.range A.transpose.mulVecLin ≤ LinearMap.ker φ := by
      rintro _ ⟨p, rfl⟩
      simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply,
        Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hker, dotProduct_zero]
    have hφ : Function.Surjective φ := fun c => ⟨Pi.single i (c / w i), by
      show dotProduct (Pi.single i (c / w i)) w = c
      rw [single_dotProduct]; field_simp⟩
    have hkerφ : Module.finrank ℂ (LinearMap.ker φ) + 1 = Fintype.card (Idx m₁ m₂ m₃) := by
      have := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.2 hφ, finrank_top, Module.finrank_self,
        Module.finrank_fintype_fun_eq_card] at this
      omega
    have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hzk : z ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker]; exact hz hΔ
    rw [← heq] at hzk
    obtain ⟨p, hp⟩ := hzk
    rw [Matrix.mulVecLin_apply] at hp
    exact ⟨p, hp⟩
  · have hu : IsUnit ((Mk h l).map (Polynomial.eval t)).transpose := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, hdetA]; exact Ne.isUnit hΔ
    exact (Matrix.mulVec_surjective_iff_isUnit.2 hu) z

theorem list_attain (l : Fin 3) {t : ℂ} (ht : t ≠ 0) (y : Idx m₁ m₂ m₃ → ℂ)
    (hy : (Δl h l).eval t = 0 → ∑ a ∈ arcs l, y a = 0) :
    ∃ p : Idx m₁ m₂ m₃ → ℂ, (∀ a, listOf a ≠ l → p a = 0) ∧
      ∀ a, listOf a = l → t ^ firstD h a * (xh h p a).eval t = y a := by
  classical
  set z : Idx m₁ m₂ m₃ → ℂ := fun a => if listOf a = l then (t ^ firstD h a)⁻¹ * y a else 0
  obtain ⟨p, hp⟩ := exists_preimage h l ht z fun hΔ => by
    rw [← hy hΔ, arcs, Finset.sum_filter]
    simp only [dotProduct, z, wv]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · field_simp
    · simp
  refine ⟨p, fun a ha => ?_, fun a ha => ?_⟩
  · have := congrFun hp a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, Mk, z, ha, and_false,
      if_false] at this
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)] at this
    simpa using this
  · have := congrFun hp a
    have e : (xh h p a).eval t = ((Mk h l).map (Polynomial.eval t)).transpose.mulVec p a := by
      simp only [xh, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, Matrix.map_apply, Mk]
      refine Finset.sum_congr rfl fun a' _ => ?_
      by_cases ha' : listOf a' = l
      · simp [ha', ha]
      · have hne : a' ≠ a := fun e => ha' (e ▸ ha)
        simp [ha', ha, hne, gh_cross h (fun e => ha' (e.trans ha))]
    rw [e, this]
    simp only [z, ha, if_true]
    field_simp

/-- **the image of `p ↦ x(t, p)`**: every `y` whose list sums vanish on the lists with `det Ĝ_l(t) = 0` -/
theorem attain {t : ℂ} (ht : t ≠ 0) (y : Idx m₁ m₂ m₃ → ℂ)
    (hy : ∀ l, (Δl h l).eval t = 0 → ∑ a ∈ arcs l, y a = 0) :
    ∃ p, ∀ a, t ^ firstD h a * (xh h p a).eval t = y a := by
  obtain ⟨p₀, hp₀, hy₀⟩ := list_attain h 0 ht y (hy 0)
  obtain ⟨p₁, hp₁, hy₁⟩ := list_attain h 1 ht y (hy 1)
  obtain ⟨p₂, hp₂, hy₂⟩ := list_attain h 2 ht y (hy 2)
  refine ⟨p₀ + p₁ + p₂, fun a => ?_⟩
  rw [xh_add, xh_add]
  rcases a with i | i | i
  · rw [xh_off h hp₁ (by simp [listOf]), xh_off h hp₂ (by simp [listOf]), add_zero, add_zero]
    exact hy₀ _ rfl
  · rw [xh_off h hp₀ (by simp [listOf]), xh_off h hp₂ (by simp [listOf]), zero_add, add_zero]
    exact hy₁ _ rfl
  · rw [xh_off h hp₀ (by simp [listOf]), xh_off h hp₁ (by simp [listOf]), zero_add, zero_add]
    exact hy₂ _ rfl

theorem Δl_root_pow {l : Fin 3} {t : ℂ} (hΔ : (Δl h l).eval t = 0) : t ^ Q = 1 := by
  obtain ⟨c, hc, hΔeq⟩ := Δl_eq h l
  have h0 : (Polynomial.C c * ∏ s ∈ zerosl h l, (Polynomial.X - Polynomial.C s)).eval t = 0 := by
    rw [← hΔeq]; exact hΔ
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 (roots_of_prod hc h0).1
  rw [← pow_mul, mul_comm, pow_mul, (zeta_isPrim Q).pow_eq_one, one_pow]

end Attain

/-! ### `Λ_p(t)` is a nonzero polynomial in `p` -/

section Zero

theorem prod_zpow {ι : Type*} (s : Finset ι) {x : ℂ} (hx : x ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hx]

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {cl : Fin 3 → Bool} (h : DigitsNE T Q cl)
  (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ)

/-- `L(t^Q, x(t,p)) = t^{lo} Λ_p(t)` -/
theorem evalL_eq (hL : L ≠ 0) {t : ℂ} (ht : t ≠ 0) (p : Idx m₁ m₂ m₃ → ℂ) :
    MvPolynomial.eval (fun o => Option.elim o (t ^ Q) (fun a => t ^ firstD h a * (xh h p a).eval t)) L =
      t ^ (loL h L hL) * (Λp h L hL p).eval t := by
  conv_lhs => rw [MvPolynomial.as_sum L]
  rw [map_sum, Λp_eq, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
  simp only [Option.elim, mul_pow, Finset.prod_mul_distrib, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_X]
  have e1 : (t ^ Q) ^ m none = t ^ ((Q : ℤ) * m none) := by
    rw [← pow_mul, ← zpow_natCast]; push_cast; rfl
  have e2 : ∏ a, (t ^ firstD h a) ^ m (some a) = t ^ (∑ a, (m (some a) : ℤ) * firstD h a) := by
    rw [← prod_zpow _ ht]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  have e3 : t ^ (loL h L hL) * t ^ eS h L hL m = t ^ (wlo h m) := by
    rw [eS, ← zpow_natCast, ← zpow_add₀ ht]; congr 1; have := loL_le h L hL hm; omega
  rw [e1, e2]
  rw [show t ^ (loL h L hL) * (L.coeff m * (∏ a, Polynomial.eval t (xh h p a) ^ m (some a)) *
      t ^ eS h L hL m) = L.coeff m * (∏ a, Polynomial.eval t (xh h p a) ^ m (some a)) *
        (t ^ (loL h L hL) * t ^ eS h L hL m) by ring, e3, wlo, zpow_add₀ ht]
  ring

/-- `L(c, ·) ≡ 0` gives `(z − c) ∣ L` -/
theorem dvd_of_eval_zero (c : ℂ)
    (hz : ∀ y : Idx m₁ m₂ m₃ → ℂ, MvPolynomial.eval (fun o => Option.elim o c y) L = 0) :
    (MvPolynomial.X none - MvPolynomial.C c) ∣ L := by
  set e := MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃)
  have hroot : (e L).eval (MvPolynomial.C c) = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_zero]
    have := hz y
    rw [MvPolynomial.optionEquivLeft_elim_eval, Polynomial.eval_map] at this
    rw [Polynomial.eval, Polynomial.hom_eval₂]
    simpa using this
  have hdvd : (Polynomial.X - Polynomial.C (MvPolynomial.C c)) ∣ e L := Polynomial.dvd_iff_isRoot.2 hroot
  have := map_dvd e.symm hdvd
  rwa [AlgEquiv.symm_apply_apply, map_sub, MvPolynomial.optionEquivLeft_symm_X,
    MvPolynomial.optionEquivLeft_symm_C_C] at this

theorem eval_aeval' {σ τ : Type*} (ℓ : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) (p : τ → ℂ) :
    MvPolynomial.eval p (MvPolynomial.aeval ℓ P) =
      MvPolynomial.eval (fun a => MvPolynomial.eval p (ℓ a)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f a hf => simp [hf]

theorem eval_atOne (z : Idx m₁ m₂ m₃ → ℂ) :
    MvPolynomial.eval z (atOne L) = MvPolynomial.eval (fun o => Option.elim o 1 z) L := by
  rw [atOne, eval_aeval']
  have e : (fun a : ZX m₁ m₂ m₃ => MvPolynomial.eval z (Option.elim a 1 MvPolynomial.X)) =
      fun o => Option.elim o 1 z := by
    funext o; cases o <;> simp
  rw [e]

/-- `L(1, ·) ≡ 0` on `E` gives `aeval genE (atOne L) = 0` -/
theorem genE_zero
    (hz : ∀ y : Idx m₁ m₂ m₃ → ℂ, (∀ l, ∑ a ∈ arcs l, y a = 0) →
      MvPolynomial.eval (fun o => Option.elim o 1 y) L = 0) :
    MvPolynomial.aeval genE (atOne L) = 0 := by
  classical
  set n : Idx m₁ m₂ m₃ → ℕ := fun v => (Finset.univ.filter fun w : Idx m₁ m₂ m₃ => listOf w = listOf v).card
  set πE : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun v =>
    MvPolynomial.X v - MvPolynomial.C ((n v : ℂ)⁻¹) *
      ∑ w ∈ Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v), MvPolynomial.X w
  have hgen : (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃) =
      fun v => algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃) (πE v) := by
    funext v
    simp only [genE, πE, map_sub, map_mul, map_sum, genPt, n]
    rw [div_eq_inv_mul]
    congr 2
    rw [show MvPolynomial.C ((n v : ℂ)⁻¹) = algebraMap ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) ((n v : ℂ)⁻¹)
      from rfl, ← IsScalarTower.algebraMap_apply, map_inv₀, map_natCast]
  rw [hgen]
  have hcomp := MvPolynomial.comp_aeval (R := ℂ) (σ := Idx m₁ m₂ m₃) πE
    (IsScalarTower.toAlgHom ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃))
  have e := congrArg (fun F => F (atOne L)) hcomp
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at e
  rw [← e]
  suffices h0 : MvPolynomial.aeval πE (atOne L) = 0 by rw [h0, map_zero]
  apply MvPolynomial.funext
  intro y
  rw [map_zero, eval_aeval', eval_atOne]
  apply hz
  intro l
  simp only [πE, map_sub, map_mul, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [Finset.sum_sub_distrib]
  by_cases hne : (arcs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).Nonempty
  · have e2 : ∀ a ∈ arcs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l,
        (n a : ℂ)⁻¹ * ∑ w ∈ Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf a), y w =
          ((arcs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).card : ℂ)⁻¹ * ∑ w ∈ arcs l, y w := by
      intro a ha
      rw [mem_arcs] at ha
      simp only [n, ha, arcs]
    rw [Finset.sum_congr rfl e2, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast hne.card_pos.ne'), one_mul, sub_self]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- **`Λ_p(t)` is a nonzero polynomial in `p` for every `t ≠ 0`** -/
theorem lhat_zero (hL : L ≠ 0) (hLP : LaurentPrimitive L) (hLE : MvPolynomial.aeval genE (atOne L) ≠ 0)
    {t : ℂ} (ht : t ≠ 0) : MvPolynomial.map (Polynomial.evalRingHom t) (Λt h L hL) ≠ 0 := by
  intro h0
  have hz : ∀ p, MvPolynomial.eval
      (fun o => Option.elim o (t ^ Q) (fun a => t ^ firstD h a * (xh h p a).eval t)) L = 0 := by
    intro p
    rw [evalL_eq h L hL ht p, Λp, eval_eval_C, h0, map_zero, mul_zero]
  by_cases hall : ∀ l, (Δl h l).eval t ≠ 0
  · apply hLP.2 (t ^ Q) (pow_ne_zero _ ht)
    apply dvd_of_eval_zero
    intro y
    obtain ⟨p, hp⟩ := attain h ht y fun l hl => absurd hl (hall l)
    have := hz p
    have e : (fun a => t ^ firstD h a * (xh h p a).eval t) = y := funext hp
    rwa [e] at this
  · push Not at hall
    obtain ⟨l, hl⟩ := hall
    have htQ := Δl_root_pow h hl
    apply hLE
    apply genE_zero
    intro y hy
    obtain ⟨p, hp⟩ := attain h ht y fun l' _ => hy l'
    have := hz p
    have e : (fun a => t ^ firstD h a * (xh h p a).eval t) = y := funext hp
    rwa [e, htQ] at this

end Zero

/-- **`LhatGood` at every large order** (`lem:w2-inputs`(a), Laurent-primitivity, `L(1,·) ≢ 0` on `E`) -/
theorem lhatGood_of_large (T : Trio m₁ m₂ m₃) :
    ∃ Q₃ : ℕ, ∀ (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Q : ℕ) [NeZero Q], Q₃ ≤ Q → LaurentPrimitive L →
      MvPolynomial.aeval genE (atOne L) ≠ 0 → LhatGood T Q L (2 * L.totalDegree) := by
  obtain ⟨Q₃, hQ₃⟩ := exists_digitsNE T (![true, true, false] : Fin 3 → Bool)
  refine ⟨Q₃, fun L Q _ hQ hLP hLE => ?_⟩
  have h := hQ₃ Q hQ
  have hL : L ≠ 0 := fun h0 => hLP.1 (h0 ▸ dvd_zero _)
  obtain ⟨hh, hh0, hgen⟩ := lhat_lead h L hL
  exact ⟨loL h L hL, Λt h L hL, hh, hh0, subst_eq_Λ h L hL, hgen, fun t ht => lhat_zero h L hL hLP hLE ht⟩

end NG

end S45

end Circle
