import P.S3.InKernel

/-!
# S3/PolarIIVdm — a nonzero section has nonzero list sums at some point of `𝒮`

Source: w2-a6.tex, proof of Lemma `lem:w2-polar`(a), l.868–876 (the map `Ŷ = G^{-T} Y` to a trivial bundle of
bounded twist vanishes for large `Q`). Here the same content in the encoded objects: a section `c ∈ GammaSet k`
has, on each list, at most `#digits − k` nonzero coefficients (exponents `≤ E_a − k`), while its list sums at the
`|𝒮| = ⌊aQ⌋ − L` points `ζ^n`, `n ∈ 𝒮`, are Vandermonde combinations of them at distinct nodes `ζ^u`. If all of
them vanish and `k ≥ L + |Idx| + 1`, the section is zero (`section_zero_of_sums`).
-/

open MvPolynomial Circle Finset

noncomputable section

namespace S3.PII

variable {m₁ m₂ m₃ : ℕ}

/-- **Vandermonde**: `Σ_{i∈s} C_i v_i^{n+1} = 0` for `n < |s|`, distinct nonzero nodes, forces `C = 0` -/
theorem vdm_zero {ι R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R] (s : Finset ι) (v : ι → ℂ)
    (hv : Set.InjOn v s) (hv0 : ∀ i ∈ s, v i ≠ 0) (C : ι → R)
    (h : ∀ n : ℕ, n < s.card → ∑ i ∈ s, C i * algebraMap ℂ R (v i ^ (n + 1)) = 0) :
    ∀ i ∈ s, C i = 0 := by
  classical
  set N := s.card
  let e : Fin N ≃ s := s.equivFin.symm
  let w : Fin N → ℂ := fun j => v (e j)
  let M : Matrix (Fin N) (Fin N) ℂ := fun n j => w j ^ (n.val + 1)
  have hM : M = (Matrix.vandermonde w).transpose * Matrix.diagonal w := by
    ext n j
    simp [M, Matrix.vandermonde, Matrix.mul_apply, Matrix.diagonal, pow_succ]
  have hdet : M.det ≠ 0 := by
    rw [hM, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    refine mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.2 ?_)
      (prod_ne_zero_iff.2 fun j _ => hv0 _ (e j).2)
    intro i j hij
    exact e.injective (Subtype.ext (hv (e i).2 (e j).2 hij))
  have hdetR : (M.map (algebraMap ℂ R)).det ≠ 0 := by
    rw [show M.map (algebraMap ℂ R) = (algebraMap ℂ R).mapMatrix M from rfl, ← RingHom.map_det]
    exact (map_ne_zero _).2 hdet
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdetR (v := fun j => C (e j)) (by
    funext n
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [← h n.val n.isLt, ← Finset.sum_coe_sort s]
    exact Fintype.sum_equiv e _ _ (fun j => by simp [M, w, mul_comm]))
  intro i hi
  have := congrFun hz (e.symm ⟨i, hi⟩)
  simpa using this

theorem card_filter_Icc (lo hi : ℤ) (k : ℕ) :
    ((Icc lo hi).filter fun u => ∃ u' ∈ Icc lo hi, u + k ≤ u') = ∅ ∨
      ((Icc lo hi).filter fun u => ∃ u' ∈ Icc lo hi, u + k ≤ u').card + k ≤ (Icc lo hi).card := by
  by_cases h : lo + k ≤ hi
  · right
    have e : ((Icc lo hi).filter fun u => ∃ u' ∈ Icc lo hi, u + k ≤ u') = Icc lo (hi - k) := by
      ext u
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, u', ⟨_, h3⟩, h4⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, hi, ⟨by omega, le_refl _⟩, by omega⟩
    rw [e, Int.card_Icc, Int.card_Icc]
    omega
  · left
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    simp only [mem_filter, mem_Icc] at hu
    obtain ⟨⟨h1, _⟩, u', ⟨_, h3⟩, h4⟩ := hu
    omega

theorem Ioo_eq_Icc' (lo hi : ℤ) : Ioo lo hi = Icc (lo + 1) (hi - 1) := by
  ext u; simp only [mem_Ioo, mem_Icc]; omega

/-- the supported digits of an arc at twist `k` -/
def supp (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool) (k : ℕ) (a : Idx m₁ m₂ m₃) : Finset ℤ :=
  (T.digitsOfArc Q closed a).filter fun u => ∃ u' ∈ T.digitsOfArc Q closed a, u + k ≤ u'

theorem supp_card (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool) (k : ℕ) (a : Idx m₁ m₂ m₃) :
    supp T Q closed k a = ∅ ∨ (supp T Q closed k a).card + k ≤ (T.digitsOfArc Q closed a).card := by
  unfold supp Trio.digitsOfArc
  split_ifs
  · exact card_filter_Icc _ _ k
  · rw [Ioo_eq_Icc']; exact card_filter_Icc _ _ k

theorem supp_card_le (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool) (k : ℕ) (a : Idx m₁ m₂ m₃) :
    (supp T Q closed k a).card ≤ (T.digitsOfArc Q closed a).card :=
  card_le_card (filter_subset _ _)

/-- the number of digits of a list is at most `aQ + |Idx|` -/
theorem card_digitsOfList_le (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hQ : IK.QInt T Q) (hbal : T.Balanced)
    (l : Fin 3) :
    ((T.digitsOfList Q IK.cl l).card : ℝ) ≤ T.A.mass * Q + Fintype.card (Idx m₁ m₂ m₃) := by
  have hcard := IK.card_digitsOfList T Q hQ l
  obtain ⟨s0, s1, s2⟩ := IK.sum_filter_list (M := ℝ) (fun a : Idx m₁ m₂ m₃ =>
    Q * (T.endOf a - T.startOf a) + (if IK.cl l then 1 else -1))
  obtain ⟨hab, hbc⟩ := hbal
  have hD : (Fintype.card (Idx m₁ m₂ m₃) : ℝ) = m₁ + m₂ + m₃ := by
    simp [Fintype.card_sum]; ring
  rw [hcard, hD]
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
  rcases hl with rfl | rfl | rfl
  · rw [s0]
    simp only [Trio.endOf, Trio.startOf, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ x : Fin m₁, (T.A.e x - T.A.b x) = T.A.mass := rfl
    rw [this]; split_ifs <;> nlinarith [(Nat.cast_nonneg m₁ : (0 : ℝ) ≤ m₁), (Nat.cast_nonneg m₂ : (0 : ℝ) ≤ m₂),
      (Nat.cast_nonneg m₃ : (0 : ℝ) ≤ m₃)]
  · rw [s1]
    simp only [Trio.endOf, Trio.startOf, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ x : Fin m₂, (T.B.e x - T.B.b x) = T.B.mass := rfl
    rw [this, ← hab]; split_ifs <;> nlinarith [(Nat.cast_nonneg m₁ : (0 : ℝ) ≤ m₁),
      (Nat.cast_nonneg m₂ : (0 : ℝ) ≤ m₂), (Nat.cast_nonneg m₃ : (0 : ℝ) ≤ m₃)]
  · rw [s2]
    simp only [Trio.endOf, Trio.startOf, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ x : Fin m₃, (T.C.e x - T.C.b x) = T.C.mass := rfl
    rw [this, ← hbc, ← hab]; split_ifs <;> nlinarith [(Nat.cast_nonneg m₁ : (0 : ℝ) ≤ m₁),
      (Nat.cast_nonneg m₂ : (0 : ℝ) ≤ m₂), (Nat.cast_nonneg m₃ : (0 : ℝ) ≤ m₃)]

theorem mem_digitsOfList_of {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {closed : Fin 3 → Bool} {a : Idx m₁ m₂ m₃}
    {u : ℤ} (hu : u ∈ T.digitsOfArc Q closed a) : u ∈ T.digitsOfList Q closed (listOf a) := by
  unfold Trio.digitsOfList
  exact mem_biUnion.2 ⟨a, mem_filter.2 ⟨mem_univ _, rfl⟩, hu⟩

/-- **a section with vanishing list sums on `𝒮` is zero** (twist `k ≥ L + |Idx| + 1`) -/
theorem section_zero_of_sums (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q]
    (L dF k : ℕ) (hQ : IK.QInt T Q) (hbal : T.Balanced) (hk : L + Fintype.card (Idx m₁ m₂ m₃) + 1 ≤ k)
    {c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hc : c ∈ T.GammaSet Rsp Q IK.cl L dF k)
    (hy : ∀ n ∈ Icc 1 (⌊T.A.mass * Q⌋₊ - L), ∀ l, T.yAt Q IK.cl c n l = 0) : ∀ a u, c a u = 0 := by
  classical
  intro a₀ u₀
  by_contra hne
  set l := listOf a₀ with hl
  set F := univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l
  set s : Finset (Σ _ : Idx m₁ m₂ m₃, ℤ) := F.sigma fun a => supp T Q IK.cl k a
  have hsupp : ∀ a u, c a u ≠ 0 → u ∈ supp T Q IK.cl k a := by
    intro a u h
    obtain ⟨h1, h2⟩ := hc.1 a u h
    exact mem_filter.2 ⟨h1, h2⟩
  have hmem : (⟨a₀, u₀⟩ : Σ _ : Idx m₁ m₂ m₃, ℤ) ∈ s :=
    mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, rfl⟩, hsupp a₀ u₀ hne⟩
  -- the count
  have hcard : s.card ≤ ⌊T.A.mass * Q⌋₊ - L := by
    have h1 : s.card + k ≤ (T.digitsOfList Q IK.cl l).card := by
      rw [card_sigma]
      have hdig : (T.digitsOfList Q IK.cl l).card = ∑ a ∈ F, (T.digitsOfArc Q IK.cl a).card := by
        unfold Trio.digitsOfList
        exact card_biUnion (IK.digits_disjoint T Q IK.cl l)
      rw [hdig]
      have ha₀ : a₀ ∈ F := mem_filter.2 ⟨mem_univ _, rfl⟩
      rw [← add_sum_erase _ _ ha₀, ← add_sum_erase _ _ ha₀]
      have h0 : (supp T Q IK.cl k a₀).card + k ≤ (T.digitsOfArc Q IK.cl a₀).card := by
        rcases supp_card T Q IK.cl k a₀ with h | h
        · exact absurd (hsupp a₀ u₀ hne) (by rw [h]; simp)
        · exact h
      have h2 := sum_le_sum fun a (_ : a ∈ F.erase a₀) => supp_card_le T Q IK.cl k a
      omega
    have h2 := card_digitsOfList_le T Q hQ hbal l
    have h3 : T.A.mass * Q < ⌊T.A.mass * Q⌋₊ + 1 := Nat.lt_floor_add_one _
    have h4 : ((s.card + k : ℕ) : ℝ) < ⌊T.A.mass * Q⌋₊ + 1 + Fintype.card (Idx m₁ m₂ m₃) := by
      have : ((s.card + k : ℕ) : ℝ) ≤ (T.digitsOfList Q IK.cl l).card := by exact_mod_cast h1
      linarith
    have h5 : s.card + k < ⌊T.A.mass * Q⌋₊ + 1 + Fintype.card (Idx m₁ m₂ m₃) := by exact_mod_cast h4
    omega
  -- the equations
  have heq : ∀ n : ℕ, n < s.card →
      ∑ i ∈ s, c i.1 i.2 * algebraMap ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) ((zeta Q ^ i.2) ^ (n + 1)) = 0 := by
    intro n hn
    have hy' := hy (n + 1) (mem_Icc.2 ⟨by omega, by omega⟩) l
    rw [Trio.yAt] at hy'
    rw [← hy', sum_sigma]
    refine sum_congr rfl fun a _ => ?_
    symm
    refine (sum_subset (show supp T Q IK.cl k a ⊆ T.digitsOfArc Q IK.cl a from filter_subset _ _) (fun u _ hu => ?_)).symm.trans ?_
    · have : c a u = 0 := by
        by_contra h; exact hu (hsupp a u h)
      rw [this, zero_mul]
    · refine sum_congr rfl fun u _ => ?_
      rw [MvPolynomial.algebraMap_eq]
      congr 2
      show (zeta Q ^ ((n + 1 : ℕ) : ℤ)) ^ u = (zeta Q ^ u) ^ (n + 1)
      rw [← zpow_natCast (zeta Q ^ u), ← zpow_mul, ← zpow_mul, mul_comm]
  have hinj : Set.InjOn (fun i : Σ _ : Idx m₁ m₂ m₃, ℤ => zeta Q ^ i.2) s := by
    intro i hi j hj hij
    obtain ⟨hi1, hi2⟩ := mem_sigma.1 hi
    obtain ⟨hj1, hj2⟩ := mem_sigma.1 hj
    have hiF := (mem_filter.1 hi1).2
    have hjF := (mem_filter.1 hj1).2
    have hdi : i.2 ∈ T.digitsOfArc Q IK.cl i.1 := (mem_filter.1 hi2).1
    have hdj : j.2 ∈ T.digitsOfArc Q IK.cl j.1 := (mem_filter.1 hj2).1
    have hu : i.2 = j.2 := IK.zeta_injOn T Q IK.cl l
      (by rw [← hiF]; exact mem_digitsOfList_of hdi) (by rw [← hjF]; exact mem_digitsOfList_of hdj) hij
    have ha : i.1 = j.1 := by
      by_contra hne'
      have hd := IK.digits_disjoint T Q IK.cl l (by simpa [F] using hiF) (by simpa [F] using hjF) hne'
      exact Finset.disjoint_left.1 hd hdi (hu ▸ hdj)
    exact Sigma.ext ha (heq_of_eq hu)
  have := vdm_zero s (fun i => zeta Q ^ i.2) hinj (fun i _ => zpow_ne_zero _ zeta_ne_zero')
    (fun i => c i.1 i.2) heq ⟨a₀, u₀⟩ hmem
  exact hne this

end S3.PII
