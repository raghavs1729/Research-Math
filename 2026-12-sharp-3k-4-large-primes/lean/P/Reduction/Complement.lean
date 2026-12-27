import P.Reduction.Window

/-!
# The complementary arc list (B1.2: `C = closure (−(A+B))ᶜ`)

For sorted separated arcs `[P k, Q k]`, `k : Fin (l+1)`, of one turn of the circle
(`Q k < P k'` for `k < k'`, `Q k < P 0 + 1`), the closure of the complement of the negative union is
an arc list `C` with `l + 1` arcs, whose open arcs form that complement, of mass
`1 − Σ (Q k − P k)` (`exists_complement`).
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Reduction

open Circle

lemma coe_injOn_Ico (a : ℝ) : InjOn ((↑) : ℝ → 𝕋) (Ico a (a + 1)) := by
  intro s hs t ht hst
  obtain ⟨k, hk⟩ := coe_eq_coe_iff_int.1 hst
  have h1 : (k : ℝ) < 1 := by rw [← hk]; linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < k := by rw [← hk]; linarith [hs.1, ht.2]
  have : k = 0 := by
    have : k < 1 := by exact_mod_cast h1
    have : -1 < k := by exact_mod_cast h2
    omega
  rw [this, Int.cast_zero] at hk
  linarith

lemma exists_rep_Ico (a : ℝ) (w : 𝕋) : ∃ t ∈ Ico a (a + 1), ((t : ℝ) : 𝕋) = w := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective w
  refine ⟨toIcoMod one_pos a s, toIcoMod_mem_Ico one_pos a s, ?_⟩
  rw [coe_eq_coe_iff_int]
  exact ⟨-toIcoDiv one_pos a s, by rw [toIcoMod]; simp⟩

lemma neg_image_Ioo (a b : ℝ) :
    -(((↑) : ℝ → 𝕋) '' Ioo a b) = ((↑) : ℝ → 𝕋) '' Ioo (-b) (-a) := by
  ext w
  simp only [Set.mem_neg, mem_image, mem_Ioo]
  constructor
  · rintro ⟨t, ht, htw⟩
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by
      rw [AddCircle.coe_neg, htw, neg_neg]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [AddCircle.coe_neg]⟩

lemma closure_image_Ioo {a b : ℝ} (hab : a < b) :
    closure (((↑) : ℝ → 𝕋) '' Ioo a b) = ((↑) : ℝ → 𝕋) '' Icc a b := by
  apply Subset.antisymm
  · exact closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
  · rw [← closure_Ioo hab.ne]
    exact image_closure_subset_closure_image (AddCircle.continuous_mk' 1)

theorem exists_complement {l : ℕ} (P Q : Fin (l + 1) → ℝ) (hPQ : ∀ k, P k < Q k)
    (hord : ∀ k k', k < k' → Q k < P k') (hwrap : ∀ k, Q k < P 0 + 1) :
    let S := ⋃ k, ((↑) : ℝ → 𝕋) '' Icc (P k) (Q k)
    ∃ C : ArcList (l + 1), C.toSet = closure (-S)ᶜ ∧ C.interiorSet = (-S)ᶜ ∧
      C.mass = 1 - ∑ k, (Q k - P k) := by
  intro S
  have hPmono : ∀ k k', k ≤ k' → P k ≤ P k' := by
    intro k k' h
    rcases h.eq_or_lt with h | h
    · rw [h]
    · exact ((hPQ k).trans (hord k k' h)).le
  have hQmono : ∀ k k', k ≤ k' → Q k ≤ Q k' := by
    intro k k' h
    rcases h.eq_or_lt with h | h
    · rw [h]
    · exact ((hord k k' h).trans (hPQ k')).le
  have hP0 : ∀ k, P 0 ≤ P k := fun k => hPmono 0 k (Fin.zero_le k)
  -- the right end of the gap after `k`
  set G : Fin (l + 1) → ℝ := fun k => if h : k.val + 1 < l + 1 then P ⟨k.val + 1, h⟩ else P 0 + 1
    with hGdef
  have hQG : ∀ k, Q k < G k := by
    intro k
    simp only [G]
    split_ifs with h
    · exact hord k ⟨k.val + 1, h⟩ (by rw [Fin.lt_def]; simp)
    · exact hwrap k
  have hGle : ∀ k, G k ≤ P 0 + 1 := by
    intro k
    simp only [G]
    split_ifs with h
    · exact ((hPQ _).trans (hwrap _)).le
    · exact le_rfl
  have hGP : ∀ k k', k < k' → G k ≤ P k' := by
    intro k k' h
    simp only [G]
    split_ifs with h'
    · exact hPmono _ _ (by rw [Fin.le_def]; rw [Fin.lt_def] at h; simp only; omega)
    · exfalso; have := k'.isLt; rw [Fin.lt_def] at h; omega
  -- one turn is the union of the arcs and the gaps
  have hpart : ∀ t, P 0 ≤ t → t < P 0 + 1 →
      (∃ k, t ∈ Icc (P k) (Q k)) ∨ ∃ k, t ∈ Ioo (Q k) (G k) := by
    intro t h1 h2
    classical
    set F := Finset.univ.filter (fun k : Fin (l + 1) => P k ≤ t)
    have hF : F.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩
    set k := F.max' hF
    have hk : P k ≤ t := (Finset.mem_filter.1 (F.max'_mem hF)).2
    by_cases hkt : t ≤ Q k
    · exact Or.inl ⟨k, hk, hkt⟩
    · refine Or.inr ⟨k, not_le.1 hkt, ?_⟩
      simp only [G]
      split_ifs with h
      · by_contra hc
        push Not at hc
        have hmem : (⟨k.val + 1, h⟩ : Fin (l + 1)) ∈ F :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩
        have := F.le_max' _ hmem
        rw [Fin.le_def] at this
        simp only at this
        omega
      · exact h2
  have hcompl : Sᶜ = ⋃ k, ((↑) : ℝ → 𝕋) '' Ioo (Q k) (G k) := by
    ext w
    constructor
    · intro hw
      obtain ⟨t, ht, rfl⟩ := exists_rep_Ico (P 0) w
      rcases hpart t ht.1 ht.2 with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact absurd (show ((t : ℝ) : 𝕋) ∈ ⋃ k, ((↑) : ℝ → 𝕋) '' Icc (P k) (Q k) from
          mem_iUnion.2 ⟨k, t, hk, rfl⟩) hw
      · exact mem_iUnion.2 ⟨k, t, hk, rfl⟩
    · intro hw hS
      obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨k', s, hs, hst⟩ := mem_iUnion.1 (show _ ∈ ⋃ k, ((↑) : ℝ → 𝕋) '' Icc (P k) (Q k) from hS)
      have hst' : s = t := coe_injOn_Ico (P 0)
        ⟨(hP0 k').trans hs.1, hs.2.trans_lt (hwrap k')⟩
        ⟨(((hP0 k).trans (hPQ k).le).trans ht.1.le), ht.2.trans_le (hGle k)⟩ hst
      subst hst'
      rcases le_or_gt k' k with h | h
      · linarith [hQmono k' k h, hs.2, ht.1]
      · linarith [hGP k k' h, hs.1, ht.2]
  have hnegS : (-S)ᶜ = ⋃ k, ((↑) : ℝ → 𝕋) '' Ioo (-G k) (-Q k) := by
    rw [← Set.compl_neg, hcompl, Set.iUnion_neg]
    exact iUnion_congr fun k => neg_image_Ioo _ _
  -- the arc list
  let C : ArcList (l + 1) :=
    { b := fun j => -G (Fin.rev j)
      e := fun j => -Q (Fin.rev j)
      pos := fun j => by have := hQG (Fin.rev j); linarith
      ordered := fun i j hij => by
        have h1 : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.2 hij
        have := hGP _ _ h1
        have := hPQ (Fin.rev i)
        linarith
      wrap := fun i j => by
        have := hGle (Fin.rev i)
        have := hP0 (Fin.rev j)
        have := hPQ (Fin.rev j)
        linarith }
  have hint : C.interiorSet = ⋃ k, ((↑) : ℝ → 𝕋) '' Ioo (-G k) (-Q k) :=
    Fin.revPerm.surjective.iUnion_comp (fun k => ((↑) : ℝ → 𝕋) '' Ioo (-G k) (-Q k))
  have hset : C.toSet = ⋃ k, ((↑) : ℝ → 𝕋) '' Icc (-G k) (-Q k) :=
    Fin.revPerm.surjective.iUnion_comp (fun k => ((↑) : ℝ → 𝕋) '' Icc (-G k) (-Q k))
  refine ⟨C, ?_, hint.trans hnegS.symm, ?_⟩
  · rw [hset, hnegS, closure_iUnion_of_finite]
    exact (iUnion_congr fun k => closure_image_Ioo (by linarith [hQG k])).symm
  · have hm : C.mass = ∑ k, (G k - Q k) := by
      unfold ArcList.mass
      exact (Fintype.sum_equiv Fin.revPerm (fun j => -Q (Fin.rev j) - -G (Fin.rev j))
        (fun k => G k - Q k) (fun j => by simp only [Fin.revPerm_apply]; ring))
    have hG : ∑ k, G k = ∑ k, P k + 1 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      have h1 : ∀ k : Fin l, G (Fin.castSucc k) = P k.succ := by
        intro k
        simp only [G, Fin.val_castSucc]
        rw [dif_pos (by omega)]
        rfl
      have h2 : G (Fin.last l) = P 0 + 1 := by
        simp only [G, Fin.val_last]
        rw [dif_neg (by omega)]
      simp only [h1, h2]
      ring
    rw [hm, Finset.sum_sub_distrib, hG, Finset.sum_sub_distrib]
    ring

end Reduction
