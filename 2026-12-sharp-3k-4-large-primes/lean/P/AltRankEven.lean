import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Leaf (h): the rank of an alternating form is even

Used implicitly everywhere in PROOF.md §2–§3 and QUARTER.md §1 ("write 2r for the generic rank",
"2k", "rank 2|Ω|", kernelvariation.md l.60 "r is even", commuting.md l.61 "every final space is
nondegenerate and has even dimension"). Absent from mathlib at this commit (grep `Even.*finrank`,
`symplectic`: nothing in `LinearAlgebra`). Statement: for an alternating bilinear form `B` on a
finite-dimensional space `V`, `finrank V − finrank (ker B)` is even. Proof: split off a hyperbolic
plane and induct, working with submodules of `V` to avoid subtypes.
-/

open Module LinearMap LinearMap.BilinForm Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- rank of `B` restricted to `W`, as `dim W − dim (radical of B|_W)` -/
noncomputable def rankOn (B : LinearMap.BilinForm K V) (W : Submodule K V) : ℕ :=
  finrank K W - finrank K (W ⊓ B.orthogonal W : Submodule K V)

theorem even_rankOn (B : LinearMap.BilinForm K V) (hB : B.IsAlt) :
    ∀ n, ∀ W : Submodule K V, finrank K W = n → Even (rankOn B W) := by
  have hrefl : B.IsRefl := hB.isRefl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hW
  by_cases h0 : ∀ u ∈ W, ∀ v ∈ W, B u v = 0
  · -- `B` vanishes on `W`: the radical is all of `W`
    have : (W ⊓ B.orthogonal W : Submodule K V) = W :=
      inf_eq_left.2 fun v hv => (mem_orthogonal_iff).2 fun u hu => h0 u hu v hv
    show Even (finrank K W - finrank K (W ⊓ B.orthogonal W : Submodule K V))
    rw [this, Nat.sub_self]; exact ⟨0, rfl⟩
  simp only [not_forall] at h0
  obtain ⟨u, hu, v, hv, huv⟩ := h0
  change B u v ≠ 0 at huv
  set P : Submodule K V := span K {u, v}
  have hvu : B v u = -B u v := by
    have := hB (u + v)
    simp only [map_add, LinearMap.add_apply, hB u, hB v, zero_add, add_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  -- `P` meets its orthogonal trivially
  have hdisj : P ⊓ B.orthogonal P = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxP, hxo⟩
    obtain ⟨a, b, rfl⟩ := mem_span_pair.1 hxP
    have h1 := (mem_orthogonal_iff.1 hxo) u (subset_span (by simp))
    have h2 := (mem_orthogonal_iff.1 hxo) v (subset_span (by simp))
    simp only [map_add, map_smul, smul_eq_mul, hB u, hB v, mul_zero, zero_add, add_zero,
      hvu] at h1 h2
    have hb : b = 0 := by
      by_contra hb0; apply huv; simpa [hb0] using h1
    have ha : a = 0 := by
      by_contra ha0; apply huv; simpa [ha0] using h2
    simp [ha, hb]
  have hPW : P ≤ W := span_le.2 (by
    intro x hx; rcases hx with rfl | rfl <;> assumption)
  have hPdim : finrank K P = 2 := by
    have hli : LinearIndependent K ![u, v] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have hx : s • u + t • v ∈ P ⊓ B.orthogonal P := by
        refine ⟨by rw [hst]; exact zero_mem _, ?_⟩
        rw [hst]; exact zero_mem _
      have hmem : s • u + t • v ∈ P := add_mem (smul_mem _ _ (subset_span (by simp)))
        (smul_mem _ _ (subset_span (by simp)))
      have h1 : B (s • u + t • v) u = 0 := by rw [hst]; simp
      have h2 : B (s • u + t • v) v = 0 := by rw [hst]; simp
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hB u, hB v, mul_zero, zero_add, add_zero, hvu] at h1 h2
      constructor
      · rcases mul_eq_zero.1 h2 with h | h
        · exact h
        · exact absurd h huv
      · rcases mul_eq_zero.1 h1 with h | h
        · simpa using h
        · exact absurd (neg_eq_zero.1 h) huv
    have hr : Set.range ![u, v] = {u, v} := by
      ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have := finrank_span_eq_card hli
    rw [hr] at this
    simpa using this
  -- dimension of `(W ⊓ B.orthogonal P)`
  have hW'le : (W ⊓ B.orthogonal P) ≤ W := inf_le_left
  have hdisj' : P ⊓ (W ⊓ B.orthogonal P) = ⊥ := eq_bot_iff.2 fun x ⟨hxP, hxW'⟩ => by
    rw [← hdisj]; exact ⟨hxP, hxW'.2⟩
  have hsum : P ⊔ (W ⊓ B.orthogonal P) ≤ W := sup_le hPW hW'le
  have hcod : finrank K W ≤ finrank K (W ⊓ B.orthogonal P : Submodule K V) + 2 := by
    -- `(W ⊓ B.orthogonal P) = W ⊓ orth P` has codimension at most `dim P` in `W`
    have h1 := finrank_add_finrank_orthogonal' (B := B) P
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq W (B.orthogonal P)
    have h3 : finrank K (W ⊔ B.orthogonal P : Submodule K V) ≤ finrank K V :=
      Submodule.finrank_le _
    have h4 : finrank K (P ⊓ B.ker : Submodule K V) ≤ finrank K P :=
      Submodule.finrank_mono inf_le_left
    omega
  have hge : finrank K (W ⊓ B.orthogonal P : Submodule K V) + 2 ≤ finrank K W := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq P (W ⊓ B.orthogonal P)
    rw [hdisj', finrank_bot] at h1
    have := Submodule.finrank_mono hsum
    omega
  -- the radicals agree
  have hrad : (W ⊓ B.orthogonal W : Submodule K V) = (W ⊓ B.orthogonal P) ⊓ B.orthogonal (W ⊓ B.orthogonal P) := by
    apply le_antisymm
    · intro x ⟨hxW, hxo⟩
      refine ⟨⟨hxW, (mem_orthogonal_iff).2 fun y hy => (mem_orthogonal_iff.1 hxo) y (hPW hy)⟩,
        (mem_orthogonal_iff).2 fun y hy => (mem_orthogonal_iff.1 hxo) y (hW'le hy)⟩
    · intro x ⟨hxW', hxo⟩
      refine ⟨hW'le hxW', (mem_orthogonal_iff).2 fun y hy => ?_⟩
      have hyPW : y ∈ P ⊔ (W ⊓ B.orthogonal P) := by
        -- `P ⊔ (W ⊓ B.orthogonal P) = W` by dimension
        have heq : P ⊔ (W ⊓ B.orthogonal P) = W := by
          apply Submodule.eq_of_le_of_finrank_le hsum
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq P (W ⊓ B.orthogonal P)
          rw [hdisj', finrank_bot] at h1
          omega
        rw [heq]; exact hy
      obtain ⟨p, hp, w, hw, rfl⟩ := mem_sup.1 hyPW
      have hxp : B p x = 0 := (mem_orthogonal_iff.1 hxW'.2) p hp
      rw [map_add, LinearMap.add_apply, hxp, (mem_orthogonal_iff.1 hxo) w hw, add_zero]
  have hlt : finrank K (W ⊓ B.orthogonal P : Submodule K V) < n := by omega
  have := ih _ hlt (W ⊓ B.orthogonal P) rfl
  have hrk : rankOn B W = rankOn B (W ⊓ B.orthogonal P) + 2 := by
    have hle : finrank K ((W ⊓ B.orthogonal P) ⊓ B.orthogonal (W ⊓ B.orthogonal P) : Submodule K V) ≤ finrank K (W ⊓ B.orthogonal P : Submodule K V) :=
      Submodule.finrank_mono inf_le_left
    have hradf : finrank K (W ⊓ B.orthogonal W : Submodule K V) =
        finrank K ((W ⊓ B.orthogonal P) ⊓ B.orthogonal (W ⊓ B.orthogonal P) : Submodule K V) := by
      rw [hrad]
    show finrank K W - finrank K (W ⊓ B.orthogonal W : Submodule K V) =
      (finrank K (W ⊓ B.orthogonal P : Submodule K V) -
        finrank K ((W ⊓ B.orthogonal P) ⊓ B.orthogonal (W ⊓ B.orthogonal P) : Submodule K V)) + 2
    omega
  rw [hrk]
  exact this.add even_two

/-- **Leaf (h).** -/
theorem even_finrank_sub_finrank_ker (B : LinearMap.BilinForm K V) (hB : B.IsAlt) :
    Even (finrank K V - finrank K (LinearMap.ker B)) := by
  have := even_rankOn B hB _ ⊤ rfl
  rw [rankOn, orthogonal_top_eq_ker hB.isRefl, top_inf_eq, finrank_top] at this
  exact this
