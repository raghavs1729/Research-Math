import P.S3.PolarIIReg
import P.Linalg.Minors

/-!
# S3/PolarIISat — saturated bases over `ℂ[s,v,t]_{(s)}`

Source: w2-a6.tex, proof of Lemma `lem:w2-polar`(a), l.863–867 ("the lattice of `𝓕` … consists of the regular
fields in the generic fibre … saturated"), here for the `s`-adic lattice of a subspace `V ⊆ ℂ(s,v,t)^D` spanned by
regular vectors.

`exists_satBasis`: every `ℂ(s,v,t)`-subspace `V` spanned by vectors with regular entries has a spanning family of
vectors of `V` with regular entries whose reductions are linearly independent over `ℂ(v,t)`.
Proof: column reduction. While the reductions are dependent, `Σ ā_j b̄_j = 0` with `ā_{j₀} = 1` gives
`(Σ a_j b_j)/s` regular; it replaces `b_{j₀}` and divides every maximal minor by `s`; the `s`-order of one fixed
nonzero minor decreases (`SOrd`), so this stops.
-/

open MvPolynomial Circle

noncomputable section

namespace S3.PII

open PV

variable {m₁ m₂ m₃ : ℕ}

local notation "Ks" => Kst m₁ m₂ m₃
local notation "Kv" => Kvt m₁ m₂ m₃

/-- the ring of regular elements -/
def Oreg : Subring Ks where
  carrier := {f | ∃ g, RegRed f g}
  mul_mem' := fun ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨_, regRed_mul hg hg'⟩
  one_mem' := ⟨1, regRed_one⟩
  add_mem' := fun ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨_, PI.regRed_add hg hg'⟩
  zero_mem' := ⟨0, PI.regRed_zero⟩
  neg_mem' := fun ⟨g, hg⟩ => ⟨_, regRed_neg hg⟩

/-- the reduction map -/
def redO (x : Oreg (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) : Kv := x.2.choose

theorem redO_spec (x : Oreg (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) : RegRed (x : Ks) (redO x) := x.2.choose_spec

theorem redO_eq {x : Oreg (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)} {g : Kv} (h : RegRed (x : Ks) g) : redO x = g :=
  regRed_unique (redO_spec x) h

/-- the reduction homomorphism -/
def redHom : Oreg (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) →+* Kv where
  toFun := redO
  map_one' := redO_eq regRed_one
  map_mul' x y := redO_eq (regRed_mul (redO_spec x) (redO_spec y))
  map_zero' := redO_eq PI.regRed_zero
  map_add' x y := redO_eq (PI.regRed_add (redO_spec x) (redO_spec y))

theorem regRed_det {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n Ks) (G : Matrix n n Kv)
    (h : ∀ p q, RegRed (M p q) (G p q)) : RegRed M.det G.det := by
  let M' : Matrix n n (Oreg (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := fun p q => ⟨M p q, G p q, h p q⟩
  have e1 : M.det = ((Oreg (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).subtype M'.det) := by
    rw [RingHom.map_det]; rfl
  have e2 : G = redHom.mapMatrix M' := by
    ext p q; exact (redO_eq (h p q)).symm
  rw [e1, e2, ← RingHom.map_det]
  exact redO_spec _

theorem sOrd_ne_zero {f : Ks} {e : ℕ} (h : SOrd f e) : f ≠ 0 := by
  obtain ⟨u, g, hu, hg, rfl⟩ := h
  refine mul_ne_zero (pow_ne_zero _ (algs_ne (X_ne_zero _))) ?_
  rintro rfl
  exact hg (regRed_unique hu PI.regRed_zero)

/-- **the column reduction**, by strong induction on the `s`-order of a fixed maximal minor -/
theorem satBasis_aux (V : Submodule Ks (Idx m₁ m₂ m₃ → Ks)) :
    ∀ (e r : ℕ) (b : Fin r → Idx m₁ m₂ m₃ → Ks) (I : Fin r → Idx m₁ m₂ m₃),
      (∀ j a, ∃ g, RegRed (b j a) g) → (∀ j, b j ∈ V) → SOrd (Matrix.of fun p q => b q (I p)).det e →
      ∃ (b' : Fin r → Idx m₁ m₂ m₃ → Ks) (bb : Fin r → Idx m₁ m₂ m₃ → Kv), (∀ j, b' j ∈ V) ∧
        (∀ j a, RegRed (b' j a) (bb j a)) ∧ LinearIndependent Kv bb ∧
        Submodule.span Ks (Set.range b) ≤ Submodule.span Ks (Set.range b') := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro r b I hreg hV hord
  classical
  choose bb hbb using hreg
  by_cases hli : LinearIndependent Kv bb
  · exact ⟨b, bb, hV, hbb, hli, le_rfl⟩
  obtain ⟨ā, hsum, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.1 hli
  set c : Fin r → Ks := fun j => emb (ā j / ā j₀)
  set f : Idx m₁ m₂ m₃ → Ks := ∑ j, c j • b j
  have hf0 : ∀ a, RegRed (f a) 0 := by
    intro a
    have h1 : RegRed (f a) (∑ j, ā j / ā j₀ * bb j a) := by
      simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact PI.regRed_sum _ _ _ fun j _ => regRed_mul (regRed_emb _) (hbb j a)
    have h2 : ∑ j, ā j / ā j₀ * bb j a = 0 := by
      have := congrFun hsum a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, this, zero_div]
    rwa [h2] at h1
  have hs : (svE : Ks) ≠ 0 := algs_ne (X_ne_zero _)
  choose g' hg' using fun a => regRed_div_s (hf0 a)
  set b' : Fin r → Idx m₁ m₂ m₃ → Ks := Function.update b j₀ ((svE : Ks)⁻¹ • f)
  have hc₀ : c j₀ = 1 := by simp only [c, div_self hj₀, map_one]
  -- the new minor is the old one divided by `s`
  set M := Matrix.of fun p q => b q (I p)
  have hdet : (Matrix.of fun p q => b' q (I p)).det = (svE : Ks)⁻¹ * M.det := by
    have : (Matrix.of fun p q => b' q (I p)) = M.updateCol j₀ ((svE : Ks)⁻¹ • fun p => ∑ i, c i • M p i) := by
      ext p q
      by_cases hq : q = j₀
      · subst hq
        simp [b', M, f, Matrix.updateCol_self, Finset.sum_apply]
      · simp [b', M, Matrix.updateCol_ne hq, Function.update_of_ne hq]
    rw [this, Matrix.det_updateCol_smul, Matrix.det_updateCol_sum, hc₀, one_smul]
  have hreg' : ∀ j a, ∃ g, RegRed (b' j a) g := by
    intro j a
    by_cases hj : j = j₀
    · subst hj
      refine ⟨g' a, ?_⟩
      simp only [b', Function.update_self, Pi.smul_apply, smul_eq_mul]
      rw [inv_mul_eq_div]; exact hg' a
    · simp only [b', Function.update_of_ne hj]; exact ⟨_, hbb j a⟩
  have hV' : ∀ j, b' j ∈ V := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [b', Function.update_self]
      exact V.smul_mem _ (V.sum_mem fun j _ => V.smul_mem _ (hV j))
    · simp only [b', Function.update_of_ne hj]; exact hV j
  -- the order drops
  have hregdet : ∃ G, RegRed (Matrix.of fun p q => b' q (I p)).det G := by
    choose G hG using hreg'
    exact ⟨_, regRed_det _ (Matrix.of fun p q => G q (I p)) fun p q => hG q (I p)⟩
  obtain ⟨G, hG⟩ := hregdet
  have hne : (Matrix.of fun p q => b' q (I p)).det ≠ 0 := by
    rw [hdet]; exact mul_ne_zero (inv_ne_zero hs) (sOrd_ne_zero hord)
  obtain ⟨e', he'⟩ := exists_sOrd hG hne
  have hlt : e' < e := by
    have h2 : SOrd M.det (e' + 1) := by
      obtain ⟨u, gu, hu, hgu, heq⟩ := he'
      refine ⟨u, gu, hu, hgu, ?_⟩
      have : M.det = svE * (Matrix.of fun p q => b' q (I p)).det := by
        rw [hdet, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
      rw [this, heq, pow_succ]; ring
    have := sOrd_unique hord h2
    omega
  obtain ⟨b'', bb'', h1, h2, h3, h4⟩ := ih e' hlt r b' I hreg' hV' he'
  refine ⟨b'', bb'', h1, h2, h3, le_trans ?_ h4⟩
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  by_cases hj : j = j₀
  · subst hj
    -- `b j₀ = s b'_{j₀} − Σ_{j ≠ j₀} c_j b'_j`
    have hb : b j = (svE : Ks) • b' j - ∑ i ∈ Finset.univ.erase j, c i • b' i := by
      have e1 : (svE : Ks) • b' j = f := by
        simp only [b', Function.update_self, smul_smul, mul_inv_cancel₀ hs, one_smul]
      rw [e1]
      have e2 : ∀ i ∈ Finset.univ.erase j, b' i = b i := fun i hi =>
        Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      rw [Finset.sum_congr rfl fun i hi => by rw [e2 i hi]]
      simp only [f]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hc₀, one_smul, add_sub_cancel_right]
    rw [hb]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · have : b j = b' j := (Function.update_of_ne hj _ _).symm
    rw [this]; exact Submodule.subset_span ⟨j, rfl⟩

/-- **saturated basis** of the span of a set of regular vectors -/
theorem exists_satBasis (S : Set (Idx m₁ m₂ m₃ → Ks)) (hS : ∀ y ∈ S, ∀ a, ∃ g, RegRed (y a) g) :
    ∃ (r : ℕ) (b : Fin r → Idx m₁ m₂ m₃ → Ks) (bb : Fin r → Idx m₁ m₂ m₃ → Kv),
      (∀ j, b j ∈ Submodule.span Ks S) ∧ (∀ j a, RegRed (b j a) (bb j a)) ∧ LinearIndependent Kv bb ∧
        Submodule.span Ks S ≤ Submodule.span Ks (Set.range b) := by
  classical
  obtain ⟨t, htS, hspan, hli⟩ := exists_linearIndependent Ks S
  have ht : t.Finite := LinearIndependent.setFinite hli
  haveI := ht.fintype
  set r := Fintype.card t
  let e := Fintype.equivFin t
  let b0 : Fin r → Idx m₁ m₂ m₃ → Ks := fun j => (e.symm j).1
  have hli0 : LinearIndependent Ks b0 := hli.comp _ e.symm.injective
  have hrange0 : Set.range b0 = t := by
    ext y; constructor
    · rintro ⟨j, rfl⟩; exact (e.symm j).2
    · intro hy; exact ⟨e ⟨y, hy⟩, by simp [b0]⟩
  let A : Matrix (Idx m₁ m₂ m₃) (Fin r) Ks := Matrix.of fun a j => b0 j a
  have hrank : A.rank = r := by
    rw [← Matrix.finrank_span_range_col]
    have : Set.range A.col = Set.range b0 := rfl
    rw [this, finrank_span_eq_card hli0, Fintype.card_fin]
  obtain ⟨ρ, κ, hdet⟩ := Matrix.exists_submatrix_det_ne_zero A
  have hκ : Function.Injective κ := by
    intro i i' h
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne (by intro p; simp [Matrix.submatrix, h]))
  have hκs : Function.Surjective κ := by
    rw [← Finite.injective_iff_surjective_of_equiv (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin, hrank]))]
    · exact hκ
  let b1 : Fin A.rank → Idx m₁ m₂ m₃ → Ks := fun j => b0 (κ j)
  have hrange1 : Set.range b1 = t := by
    rw [← hrange0]; ext y; constructor
    · rintro ⟨j, rfl⟩; exact ⟨κ j, rfl⟩
    · rintro ⟨j, rfl⟩; obtain ⟨i, rfl⟩ := hκs j; exact ⟨i, rfl⟩
  have hreg1 : ∀ j a, ∃ g, RegRed (b1 j a) g := fun j a => hS _ (htS (by rw [← hrange1]; exact ⟨j, rfl⟩)) a
  have hV1 : ∀ j, b1 j ∈ Submodule.span Ks S := fun j =>
    Submodule.subset_span (htS (by rw [← hrange1]; exact ⟨j, rfl⟩))
  have hM : (Matrix.of fun p q => b1 q (ρ p)) = A.submatrix ρ κ := rfl
  choose G hG using hreg1
  have hregdet := regRed_det (Matrix.of fun p q => b1 q (ρ p)) (Matrix.of fun p q => G q (ρ p))
    fun p q => hG q (ρ p)
  obtain ⟨e', he'⟩ := exists_sOrd hregdet (by rw [hM]; exact hdet)
  obtain ⟨b', bb, h1, h2, h3, h4⟩ := satBasis_aux _ e' A.rank b1 ρ (fun j a => ⟨_, hG j a⟩) hV1 he'
  refine ⟨A.rank, b', bb, h1, h2, h3, ?_⟩
  rw [← hspan, ← hrange1]; exact h4

end S3.PII
