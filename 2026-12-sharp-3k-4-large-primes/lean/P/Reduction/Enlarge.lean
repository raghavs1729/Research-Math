import P.Reduction.SumStructure
import P.Reduction.Complement
import P.Reduction.Limit

/-!
# B1.2: the enlargement of a counterexample is a strict trio (PROOF.md l.17–31; trios.md l.38)

`enlargement_strict_proof` has the statement of `Circle.enlargement_strict`
(`P/Circle/B1Statements.lean`). Proof: `sum_structure` writes `A + B` and all small right enlargements
as unions of separated arcs `[x.1, x.2 + δ]`, `x ∈ R`, in one window; `natCard_connectedComponents`
gives `l = #R`; the third list is `exists_complement` of the sorted enlarged arcs; avoidance follows
because `C°` is the complement of `−(A_ε + B_ε)` and `a + B°` is open inside `A_ε + B_ε`.
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Reduction

open Circle

/-- sorting a separated family of intervals by left ends -/
lemma exists_sorted (R : Finset (ℝ × ℝ)) (hne : R.Nonempty) (δ₁ : ℝ) (hle : ∀ x ∈ R, x.1 ≤ x.2)
    (hsep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → x.2 + δ₁ < y.1 ∨ y.2 + δ₁ < x.1) (hδ₁ : 0 < δ₁) :
    ∃ (l : ℕ) (E : Fin (l + 1) ≃ R), ∀ k k', k < k' → (E k).1.2 + δ₁ < (E k').1.1 := by
  classical
  set F := R.image Prod.fst
  have hinj : Set.InjOn Prod.fst (R : Set (ℝ × ℝ)) := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := hle x hx
    have h2 := hle y hy
    rcases hsep x hx y hy hne with h | h
    · rw [← hxy] at h; linarith
    · rw [hxy] at h; linarith
  have hcard : F.card = R.card := Finset.card_image_of_injOn hinj
  obtain ⟨l, hl⟩ : ∃ l, R.card = l + 1 := ⟨R.card - 1, by have := hne.card_pos; omega⟩
  set σ := F.orderEmbOfFin (hcard.trans hl)
  have hex : ∀ k, ∃ x ∈ R, x.1 = σ k := fun k => by
    obtain ⟨x, hx, h⟩ := Finset.mem_image.1 (F.orderEmbOfFin_mem (hcard.trans hl) k)
    exact ⟨x, hx, h⟩
  choose φ hφR hφ using hex
  let f : Fin (l + 1) → R := fun k => ⟨φ k, hφR k⟩
  have hfinj : Function.Injective f := by
    intro k k' h
    have h' : φ k = φ k' := congrArg Subtype.val h
    have : σ k = σ k' := by rw [← hφ, ← hφ, h']
    exact σ.injective this
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp [hl]⟩
  refine ⟨l, Equiv.ofBijective f hbij, fun k k' hkk' => ?_⟩
  simp only [Equiv.ofBijective_apply, f]
  have hlt : σ k < σ k' := σ.strictMono hkk'
  have hne' : φ k ≠ φ k' := fun h => hlt.ne (by rw [← hφ, ← hφ, h])
  rcases hsep _ (hφR k) _ (hφR k') hne' with h | h
  · exact h
  · exfalso
    have := hle _ (hφR k')
    rw [hφ k] at h
    rw [hφ k'] at this
    linarith

theorem enlargement_strict_proof {m n l : ℕ} (N : ℝ) (hN : 4 < N) (A : WArcList m) (B : WArcList n)
    (hA : A.mass = 1 / N) (hB : B.mass = 1 / N)
    (hAB : volume (A.toSet + B.toSet) = ENNReal.ofReal (3 / N))
    (hl : Nat.card (ConnectedComponents (A.toSet + B.toSet : Set 𝕋)) = l)
    (hratio : (l : ℝ) / m + (l : ℝ) / n < 3) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ∃ (k : ℕ) (T : Trio m n k), T.Strict ∧
        (∀ i, T.A.b i = A.b i ∧ T.A.e i = A.e i + ε / (m * N)) ∧
        (∀ j, T.B.b j = B.b j ∧ T.B.e j = B.e j + ε / (n * N)) ∧
        T.C.toSet = closure (-(T.A.toSet + T.B.toSet))ᶜ ∧
        T.A.mass = (1 + ε) / N ∧ T.B.mass = (1 + ε) / N ∧
        T.C.mass = (N - 3 - ε * ((l : ℝ) / m + (l : ℝ) / n)) / N := by
  classical
  have hN0 : 0 < N := by linarith
  have hpos : ∀ {k : ℕ} (X : WArcList k), X.mass = 1 / N → 0 < k := by
    intro k X hX
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      have : X.mass = 0 := by simp [WArcList.mass]
      rw [this] at hX
      have : 0 < 1 / N := by positivity
      linarith
    · exact h
  have hm := hpos A hA
  have hn := hpos B hB
  have hAB1 : volume (A.toSet + B.toSet) < 1 := by
    rw [hAB, ENNReal.ofReal_lt_one, div_lt_one hN0]; linarith
  obtain ⟨x₀, δ₁, R, hδ₁, hRne, hRle, hRwin, hRsep, hRsum⟩ := sum_structure A B hm hn hAB1
  obtain ⟨l', E, hE⟩ := exists_sorted R hRne δ₁ hRle hRsep hδ₁
  have hsep0 : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → x.2 < y.1 ∨ y.2 < x.1 := fun x hx y hy hxy =>
    (hRsep x hx y hy hxy).imp (fun h => by linarith) (fun h => by linarith)
  have hwin0 : ∀ x ∈ R, x₀ < x.1 ∧ x.2 < x₀ + 1 := fun x hx =>
    ⟨(hRwin x hx).1, by linarith [(hRwin x hx).2]⟩
  have hS0 : A.toSet + B.toSet = ⋃ x ∈ R, ((↑) : ℝ → 𝕋) '' Icc x.1 x.2 := by
    have := hRsum 0 0 le_rfl le_rfl (by linarith)
    simp only [add_zero] at this
    exact this
  -- the count of components
  have hRcard : R.card = l' + 1 := by
    rw [← Fintype.card_coe, ← Fintype.card_congr E, Fintype.card_fin]
  have hlR : l = l' + 1 := by
    rw [← hl, ← hRcard, ← Fintype.card_coe]
    refine natCard_connectedComponents _ (fun x : R => ((↑) : ℝ → 𝕋) '' Icc x.1.1 x.1.2) ?_
      (fun x => (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed)
      (fun x => (isConnected_Icc (hRle x.1 x.2)).image _ (AddCircle.continuous_mk' 1).continuousOn)
      (fun x y hxy => disjoint_image_of_sep (hwin0 x.1 x.2) (hwin0 y.1 y.2)
        (hsep0 x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h))))
    rw [hS0]
    ext w
    simp only [mem_iUnion, exists_prop, Subtype.exists, Finset.mem_coe]
  -- the mass of `A + B`
  have hvol : ∑ x ∈ R, (x.2 - x.1) = 3 / N := by
    have := volume_biUnion_image R hRle hwin0 hsep0
    rw [← hS0, hAB] at this
    exact ((ENNReal.ofReal_eq_ofReal_iff (by positivity)
      (Finset.sum_nonneg fun x hx => sub_nonneg.2 (hRle x hx))).1 this).symm
  -- margins of the gaps of `A` and `B`
  obtain ⟨γ₁, hγ₁, hγ₁'⟩ := exists_pos_le (ι := Fin m × Fin m) (fun z => A.b z.2 - A.e z.1)
    (fun z => z.1 < z.2) (fun z hz => sub_pos.2 (A.ordered _ _ hz))
  obtain ⟨γ₂, hγ₂, hγ₂'⟩ := exists_pos_le (ι := Fin m × Fin m) (fun z => A.b z.1 + 1 - A.e z.2)
    (fun _ => True) (fun z _ => by linarith [A.wrap z.1 z.2])
  obtain ⟨γ₃, hγ₃, hγ₃'⟩ := exists_pos_le (ι := Fin n × Fin n) (fun z => B.b z.2 - B.e z.1)
    (fun z => z.1 < z.2) (fun z hz => sub_pos.2 (B.ordered _ _ hz))
  obtain ⟨γ₄, hγ₄, hγ₄'⟩ := exists_pos_le (ι := Fin n × Fin n) (fun z => B.b z.1 + 1 - B.e z.2)
    (fun _ => True) (fun z _ => by linarith [B.wrap z.1 z.2])
  set γ := min (min (min γ₁ γ₂) (min γ₃ γ₄)) (δ₁ / 2)
  have hγ : 0 < γ := lt_min (lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄)) (by linarith)
  have hγ1 : γ ≤ γ₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ2 : γ ≤ γ₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ3 : γ ≤ γ₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ4 : γ ≤ γ₄ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ5 : γ ≤ δ₁ / 2 := min_le_right _ _
  set ρ := (l : ℝ) / m + (l : ℝ) / n
  refine ⟨min (N * γ) ((N - 4) / (2 * |ρ| + 2)), lt_min (by positivity)
    (div_pos (by linarith) (by positivity)), fun ε hε hεε => ?_⟩
  have hε1 : ε < N * γ := hεε.trans_le (min_le_left _ _)
  have hε2 : ε < (N - 4) / (2 * |ρ| + 2) := hεε.trans_le (min_le_right _ _)
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set δA := ε / (m * N)
  set δB := ε / (n * N)
  have hδA0 : 0 < δA := by positivity
  have hδB0 : 0 < δB := by positivity
  have hδAγ : δA < γ := by
    have : δA ≤ ε / N := div_le_div_of_nonneg_left hε.le hN0 (by nlinarith)
    have : ε / N < γ := by rw [div_lt_iff₀ hN0]; linarith
    linarith
  have hδBγ : δB < γ := by
    have : δB ≤ ε / N := div_le_div_of_nonneg_left hε.le hN0 (by nlinarith)
    have : ε / N < γ := by rw [div_lt_iff₀ hN0]; linarith
    linarith
  -- the enlarged lists
  let TA : ArcList m :=
    { b := A.b, e := fun i => A.e i + δA
      pos := fun i => by linarith [A.le i]
      ordered := fun i j h => by have := hγ₁' (i, j) h; simp only at this; linarith
      wrap := fun i j => by have := hγ₂' (i, j) trivial; simp only at this; linarith }
  let TB : ArcList n :=
    { b := B.b, e := fun j => B.e j + δB
      pos := fun j => by linarith [B.le j]
      ordered := fun i j h => by have := hγ₃' (i, j) h; simp only at this; linarith
      wrap := fun i j => by have := hγ₄' (i, j) trivial; simp only at this; linarith }
  set δ := δA + δB
  have hδ0 : 0 < δ := add_pos hδA0 hδB0
  have hδ₁' : δ < δ₁ := by linarith
  have hSε : TA.toSet + TB.toSet = ⋃ x ∈ R, ((↑) : ℝ → 𝕋) '' Icc x.1 (x.2 + δ) :=
    hRsum δA δB hδA0.le hδB0.le hδ₁'
  -- the third list
  set P : Fin (l' + 1) → ℝ := fun k => (E k).1.1
  set Q : Fin (l' + 1) → ℝ := fun k => (E k).1.2 + δ
  have hPQ : ∀ k, P k < Q k := fun k => by
    simp only [P, Q]; linarith [hRle _ (E k).2]
  have hord : ∀ k k', k < k' → Q k < P k' := fun k k' h => by
    simp only [P, Q]; linarith [hE k k' h]
  have hwrap : ∀ k, Q k < P 0 + 1 := fun k => by
    simp only [P, Q]; linarith [(hRwin _ (E k).2).2, (hRwin _ (E 0).2).1]
  obtain ⟨C, hCset, hCint, hCmass⟩ := exists_complement P Q hPQ hord hwrap
  have hU : (⋃ k, ((↑) : ℝ → 𝕋) '' Icc (P k) (Q k)) = TA.toSet + TB.toSet := by
    rw [hSε]
    rw [E.surjective.iUnion_comp (fun x : R => ((↑) : ℝ → 𝕋) '' Icc x.1.1 (x.1.2 + δ))]
    ext w
    simp only [mem_iUnion, exists_prop, Subtype.exists, Finset.mem_coe]
  have hQP : ∑ k, (Q k - P k) = 3 / N + (l' + 1) * δ := by
    rw [Fintype.sum_equiv E (fun k => Q k - P k) (fun x : R => (x.1.2 - x.1.1) + δ)
      (fun k => by simp only [P, Q]; ring), Finset.sum_coe_sort R (fun x => (x.2 - x.1) + δ),
      Finset.sum_add_distrib, hvol, Finset.sum_const, hRcard, nsmul_eq_mul]
    push_cast; ring
  rw [hU] at hCset hCint
  have hmA : TA.mass = (1 + ε) / N := by
    rw [A.mass_enlarge TA N ε hm hN0 (fun i => ⟨rfl, rfl⟩), hA]; ring
  have hmB : TB.mass = (1 + ε) / N := by
    rw [B.mass_enlarge TB N ε hn hN0 (fun i => ⟨rfl, rfl⟩), hB]; ring
  have hmC : C.mass = (N - 3 - ε * ρ) / N := by
    rw [hCmass, hQP]
    simp only [δ, δA, δB, ρ]
    rw [hlR]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  -- avoidance
  have hint : ∀ {k : ℕ} (X : ArcList k), IsOpen X.interiorSet ∧ X.interiorSet ⊆ X.toSet :=
    fun X => ⟨isOpen_iUnion fun i => QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo,
      iUnion_mono fun i => image_mono Ioo_subset_Icc_self⟩
  have hclos : ∀ (O : Set 𝕋) (c : 𝕋), IsOpen O → c ∈ O → O ⊆ -(TA.toSet + TB.toSet) →
      c ∉ C.toSet := by
    intro O c hO hc hOS hcC
    rw [hCset] at hcC
    obtain ⟨w, hwO, hw⟩ := mem_closure_iff.1 hcC O hO hc
    exact hw (hOS hwO)
  set T : Trio m n (l' + 1) := ⟨TA, TB, C⟩
  have hdef : T.deficit = (1 + ε * ρ - 2 * ε) / N := by
    show 1 - TA.mass - TB.mass - C.mass = _
    rw [hmA, hmB, hmC]; field_simp; ring
  have hstrict : T.Strict := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, hsum⟩
      change c ∈ C.interiorSet at hc
      rw [hCint] at hc
      apply hc
      show -c ∈ TA.toSet + TB.toSet
      rw [show -c = a + b from (eq_neg_of_add_eq_zero_left (show a + b + c = 0 from hsum)).symm]
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, hsum⟩
      refine hclos ((fun w => -w - a) ⁻¹' TB.interiorSet) c
        ((hint TB).1.preimage (by fun_prop)) ?_ ?_ hc
      · show -c - a ∈ TB.interiorSet
        rw [show -c - a = b by
          rw [(eq_neg_of_add_eq_zero_left (show a + b + c = 0 from hsum)).symm]; abel]
        exact hb
      · intro w hw
        show -w ∈ TA.toSet + TB.toSet
        exact ⟨a, ha, -w - a, (hint TB).2 hw, by abel⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, hsum⟩
      refine hclos ((fun w => -w - b) ⁻¹' TA.interiorSet) c
        ((hint TA).1.preimage (by fun_prop)) ?_ ?_ hc
      · show -c - b ∈ TA.interiorSet
        rw [show -c - b = a by
          rw [(eq_neg_of_add_eq_zero_left (show a + b + c = 0 from hsum)).symm]; abel]
        exact ha
      · intro w hw
        show -w ∈ TA.toSet + TB.toSet
        exact ⟨-w - b, (hint TA).2 hw, b, hb, by abel⟩
    · show T.deficit < TA.mass
      rw [hdef, hmA]
      apply div_lt_div_of_pos_right _ hN0
      nlinarith
    · show T.deficit < TB.mass
      rw [hdef, hmB]
      apply div_lt_div_of_pos_right _ hN0
      nlinarith
    · show T.deficit < C.mass
      rw [hdef, hmC]
      apply div_lt_div_of_pos_right _ hN0
      have h1 : ε * (2 * |ρ| + 2) < N - 4 := by rwa [lt_div_iff₀ (by positivity)] at hε2
      have h2 : ε * ρ ≤ ε * |ρ| := mul_le_mul_of_nonneg_left (le_abs_self ρ) hε.le
      nlinarith
  exact ⟨l' + 1, T, hstrict, fun i => ⟨rfl, rfl⟩, fun j => ⟨rfl, rfl⟩, hCset, hmA, hmB, hmC⟩

end Reduction
