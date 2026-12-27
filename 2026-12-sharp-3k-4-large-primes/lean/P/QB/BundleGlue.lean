import P.QB.BundleCore
import P.QB.Q38Laurent

/-!
# QB/BundleGlue — the library fact `BundleSections` (non-empty windows) from `core_sections`

From the pointwise data of `BundleSections` (a Laurent matrix `A(t)`, generic kernel dimension `p`, a window
Plücker section `Σ` of `ker A(t)`) build the `ℂ[X]`-module `𝒦` of polynomial tuples `z` with
`A(t) (t^{lo_i} z_i(t))_i = 0` for all `t ≠ 0` (saturated), the polynomial Plücker family `π_r` (from `Σ`, signs
from the orderings), check the proportionality with the minors of every family of `𝒦` at generic points, and take
the initial family of contractions `z^{(k)}_i = π(o with row k replaced by i)`. Then `core_sections` applies.
-/

open Polynomial Module Matrix

noncomputable section

namespace Circle.QB.Bundle

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- a Laurent polynomial on a non-empty window as `t^a P(t)` -/
lemma laurentOn_poly {g : ℂ → ℂ} {a b : ℤ} (h : LaurentOn g a b) :
    ∃ P : ℂ[X], P.natDegree ≤ (b - a).toNat ∧ ∀ t : ℂ, t ≠ 0 → g t = t ^ a * P.eval t := by
  obtain ⟨c, hc⟩ := h
  refine ⟨∑ k ∈ Finset.Icc a b, C (c k) * X ^ (k - a).toNat, ?_, fun t ht => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]; omega
  · rw [hc t ht, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_left_comm, ← zpow_add₀ ht]
    congr 2; ring

/-- a Laurent function vanishing off a finite set vanishes on `ℂ^×` -/
lemma _root_.Circle.QB.LaurentFn.eq_zero_of_cofinite {g : ℂ → ℂ} (hg : LaurentFn g) {S : Finset ℂ}
    (h : ∀ t, t ≠ 0 → t ∉ S → g t = 0) : ∀ t, t ≠ 0 → g t = 0 := by
  classical
  intro t₀ ht₀
  by_contra hne
  obtain ⟨S', hS'⟩ := hg.finite_zeros ht₀ hne
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert 0 (S ∪ S'))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at ht
  exact hS' t ht.1 ht.2.2 (h t ht.1 ht.2.1)

/-- the sign relating the rows `r` to the ordering of their image -/
lemma exists_sign (ord : ∀ I : Finset ι, I.card = p → Fin p ≃ I) {r : Fin p → ι}
    (hr : Function.Injective r) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ M : Matrix ι (Fin p) ℂ,
      (Matrix.of fun a b => M (r a) b).det =
        s * (Matrix.of fun a b => M (ord (Finset.univ.image r)
          (by rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]) a) b).det := by
  classical
  set I := Finset.univ.image r
  have hI : I.card = p := by rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ a, r a ∈ I := fun a => Finset.mem_image_of_mem r (Finset.mem_univ a)
  set f : Fin p → Fin p := fun a => (ord I hI).symm ⟨r a, hmem a⟩
  have hf : Function.Injective f := by
    intro a a' h
    have := congrArg (fun x => ((ord I hI) x : ι)) h
    simp only [f, Equiv.apply_symm_apply] at this
    exact hr this
  set σ := Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.1 hf⟩
  refine ⟨(Equiv.Perm.sign σ : ℂ), by simp [Units.ne_zero], fun M => ?_⟩
  have : (Matrix.of fun a b => M (r a) b) =
      (Matrix.of fun a b => M (ord I hI a) b).submatrix σ id := by
    ext a b
    change M (r a) b = M ((ord I hI) (f a)) b
    simp only [f, Equiv.apply_symm_apply]
  rw [this, Matrix.det_permute]

lemma zpow_sum' {κ : Type*} (s : Finset κ) {t : ℂ} (ht : t ≠ 0) (f : κ → ℤ) :
    ∏ a ∈ s, t ^ f a = t ^ (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ ht]

/-- polynomial tuples `z` with `A(t) (t^{lo_i} z_i(t))_i = 0` on `ℂ^×` -/
def kerMod (A : ℂ → Matrix ι ι ℂ) (lo : ι → ℤ) : Submodule ℂ[X] (ι → ℂ[X]) where
  carrier := {z | ∀ t : ℂ, t ≠ 0 → A t *ᵥ (fun i => t ^ lo i * (z i).eval t) = 0}
  zero_mem' := fun t _ => by
    have : (fun i => t ^ lo i * ((0 : ι → ℂ[X]) i).eval t) = 0 := by funext i; simp
    rw [this, mulVec_zero]
  add_mem' := fun {z z'} hz hz' t ht => by
    have : (fun i => t ^ lo i * ((z + z') i).eval t) =
        (fun i => t ^ lo i * (z i).eval t) + fun i => t ^ lo i * (z' i).eval t := by
      funext i; simp [mul_add]
    rw [this, mulVec_add, hz t ht, hz' t ht, add_zero]
  smul_mem' := fun c z hz t ht => by
    have : (fun i => t ^ lo i * ((c • z) i).eval t) = c.eval t • fun i => t ^ lo i * (z i).eval t := by
      funext i; simp [mul_left_comm]
    rw [this, mulVec_smul, hz t ht, smul_zero]

lemma laurentFn_of_laurentOn {g : ℂ → ℂ} {a b : ℤ} (h : LaurentOn g a b) : LaurentFn g := by
  obtain ⟨P, -, hP⟩ := laurentOn_poly h
  exact ⟨a, P, hP⟩

lemma laurentFn_coord {A : ℂ → Matrix ι ι ℂ} {a b : ℤ} (hA : ∀ i j, LaurentOn (fun t => A t i j) a b)
    (lo : ι → ℤ) (z : ι → ℂ[X]) (k : ι) :
    LaurentFn fun t => (A t *ᵥ fun i => t ^ lo i * (z i).eval t) k := by
  simp only [mulVec, dotProduct]
  exact LaurentFn.sum _ fun i _ => (laurentFn_of_laurentOn (hA k i)).mul
    ((LaurentFn.zpow (lo i)).mul ⟨0, z i, fun t _ => by simp⟩)

lemma mem_kerMod_of_cofinite {A : ℂ → Matrix ι ι ℂ} {a b : ℤ}
    (hA : ∀ i j, LaurentOn (fun t => A t i j) a b) (lo : ι → ℤ) (z : ι → ℂ[X]) (S : Finset ℂ)
    (h : ∀ t, t ≠ 0 → t ∉ S → A t *ᵥ (fun i => t ^ lo i * (z i).eval t) = 0) : z ∈ kerMod A lo :=
  fun t ht => funext fun k =>
    (laurentFn_coord hA lo z k).eq_zero_of_cofinite (fun t' ht' hS => congrFun (h t' ht' hS) k) t ht

lemma kerMod_sat {A : ℂ → Matrix ι ι ℂ} {a b : ℤ} (hA : ∀ i j, LaurentOn (fun t => A t i j) a b)
    (lo : ι → ℤ) (a₀ : ℂ) (z : ι → ℂ[X]) (hz : (fun i => (X - C a₀) * z i) ∈ kerMod A lo) :
    z ∈ kerMod A lo := by
  refine mem_kerMod_of_cofinite hA lo z {a₀} fun t ht htS => ?_
  have h := hz t ht
  have hta : t - a₀ ≠ 0 := sub_ne_zero.2 fun h' => htS (by rw [h']; exact Finset.mem_singleton_self _)
  have : (fun i => t ^ lo i * ((X - C a₀) * z i).eval t) = (t - a₀) • fun i => t ^ lo i * (z i).eval t := by
    funext i; simp [mul_left_comm]
  rw [this, mulVec_smul] at h
  exact (smul_eq_zero.1 h).resolve_left hta

lemma card_image_inj {r : Fin p → ι} (hr : Function.Injective r) : (Finset.univ.image r).card = p := by
  rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]

/-- the sign of `exists_sign` -/
def sgn (ord : ∀ I : Finset ι, I.card = p → Fin p ≃ I) {r : Fin p → ι} (hr : Function.Injective r) : ℂ :=
  Classical.choose (exists_sign ord hr)

/-- the polynomial Plücker family -/
def piR (ord : ∀ I : Finset ι, I.card = p → Fin p ≃ I) (PI : ∀ I : Finset ι, I.card = p → ℂ[X])
    (r : Fin p → ι) : ℂ[X] :=
  if hr : Function.Injective r then C (sgn ord hr) * PI (Finset.univ.image r) (card_image_inj hr) else 0

lemma sum_image_inj (f : ι → ℤ) {r : Fin p → ι} (hr : Function.Injective r) :
    ∑ i ∈ Finset.univ.image r, f i = ∑ a, f (r a) := by
  rw [Finset.sum_image fun a _ a' _ h => hr h]

/-- minors on any rows of a pointwise basis with Plücker vector `Σ` -/
lemma det_rows_eq (ord : ∀ I : Finset ι, I.card = p → Fin p ≃ I) (Sig : Finset ι → ℂ → ℂ)
    (lo : ι → ℤ) (PI : ∀ I : Finset ι, I.card = p → ℂ[X])
    (hPI : ∀ I (hI : I.card = p) (t : ℂ), t ≠ 0 → Sig I t = t ^ (∑ i ∈ I, lo i) * (PI I hI).eval t)
    {t : ℂ} (ht : t ≠ 0) (M : Matrix ι (Fin p) ℂ)
    (hM : ∀ I (hI : I.card = p), Sig I t = (Matrix.of fun a b => M (ord I hI a) b).det) (r : Fin p → ι) :
    (Matrix.of fun a b => M (r a) b).det = t ^ (∑ a, lo (r a)) * (piR ord PI r).eval t := by
  classical
  by_cases hr : Function.Injective r
  · rw [(Classical.choose_spec (exists_sign ord hr)).2 M, ← hM _ (card_image_inj hr), hPI _ (card_image_inj hr) t ht, piR, dif_pos hr, eval_mul,
      eval_C, sum_image_inj lo hr, sgn]
    ring
  · rw [piR, dif_neg hr, eval_zero, mul_zero]
    simp only [Function.Injective, not_forall] at hr
    obtain ⟨a, a', hrr, hne⟩ := hr
    exact Matrix.det_zero_of_row_eq hne (funext fun b => by simp [hrr])

/-- Laplace along row `k`: the minors with row `k` replaced by row `i` are `M (row i) · cof` -/
lemma exists_cof {q : ℕ} (M : Matrix ι (Fin (q + 1)) ℂ) (o : Fin (q + 1) → ι) (k : Fin (q + 1)) :
    ∃ cof : Fin (q + 1) → ℂ, ∀ i,
      (Matrix.of fun a b => M (Function.update o k i a) b).det = ∑ j, M i j * cof j := by
  refine ⟨fun j => (-1) ^ (k + j : ℕ) * ((Matrix.of fun a b => M (o a) b).submatrix k.succAbove
    j.succAbove).det, fun i => ?_⟩
  rw [Matrix.det_succ_row _ k]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : (Matrix.of fun a b => M (Function.update o k i a) b).submatrix k.succAbove j.succAbove =
      (Matrix.of fun a b => M (o a) b).submatrix k.succAbove j.succAbove := by
    ext a b
    simp [Function.update_of_ne (Fin.succAbove_ne k a)]
  rw [hsub]
  simp only [Matrix.of_apply, Function.update_self]
  ring

lemma winEval_coeff (lo hi : ι → ℤ) (hlh : ∀ i, lo i ≤ hi i) (z : ι → ℂ[X])
    (hz : ∀ i, (z i).natDegree ≤ (hi i - lo i).toNat) {t : ℂ} (ht : t ≠ 0) :
    winEval (lo := lo) (hi := hi) (fun q => (z q.1.1).coeff (q.1.2 - lo q.1.1).toNat) t =
      fun i => t ^ lo i * (z i).eval t := by
  funext i
  simp only [winEval]
  rw [Finset.sum_attach (Finset.Icc (lo i) (hi i)) (fun u => (z i).coeff (u - lo i).toNat * t ^ u),
    eval_eq_sum_range' (n := (hi i - lo i).toNat + 1) (Nat.lt_succ_of_le (hz i)), Finset.mul_sum]
  refine Finset.sum_nbij' (fun u => (u - lo i).toNat) (fun k => (k : ℤ) + lo i) ?_ ?_ ?_ ?_ ?_
  · intro u hu; rw [Finset.mem_Icc] at hu; rw [Finset.mem_range]; omega
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; have := hlh i; omega
  · intro u hu; rw [Finset.mem_Icc] at hu; show (((u - lo i).toNat : ℕ) : ℤ) + lo i = u; omega
  · intro k _; show ((k : ℤ) + lo i - lo i).toNat = k; simp
  · intro u hu
    rw [Finset.mem_Icc] at hu
    rw [← zpow_natCast t (u - lo i).toNat, Int.toNat_of_nonneg (by omega), mul_left_comm,
      ← zpow_add₀ ht]
    congr 2; ring

/-- the window part of `kerMod` injects into the window kernel -/
lemma finrank_winSp_le (A : ℂ → Matrix ι ι ℂ) (lo hi : ι → ℤ) (hlh : ∀ i, lo i ≤ hi i) :
    finrank ℂ (winSp (fun i => (hi i - lo i).toNat) (kerMod A lo)) ≤ finrank ℂ (winKer A lo hi) := by
  classical
  let Φ : winSp (fun i => (hi i - lo i).toNat) (kerMod A lo) →ₗ[ℂ] (winIdx lo hi → ℂ) :=
    { toFun := fun z q => ((z : ι → ℂ[X]) q.1.1).coeff (q.1.2 - lo q.1.1).toNat
      map_add' := fun z z' => by funext q; simp
      map_smul' := fun c z => by funext q; simp }
  have hrange : ∀ z, Φ z ∈ winKer A lo hi := by
    intro z t ht
    have hz := mem_winSp.1 z.2
    show A t *ᵥ winEval (fun q => ((z : ι → ℂ[X]) q.1.1).coeff (q.1.2 - lo q.1.1).toNat) t = 0
    rw [winEval_coeff lo hi hlh _ hz.2 ht]
    exact hz.1 t ht
  let Ψ := LinearMap.codRestrict _ Φ hrange
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz0
    have hz := mem_winSp.1 z.2
    have h0 : ∀ q : winIdx lo hi, ((z : ι → ℂ[X]) q.1.1).coeff (q.1.2 - lo q.1.1).toNat = 0 :=
      fun q => congrFun (congrArg Subtype.val hz0) q
    refine Subtype.ext (funext fun i => Polynomial.ext fun k => ?_)
    simp only [Submodule.coe_zero, Pi.zero_apply, coeff_zero]
    by_cases hk : k ≤ (hi i - lo i).toNat
    · have hmem : (⟨i, (k : ℤ) + lo i⟩ : Σ _ : ι, ℤ) ∈ winIdx lo hi := by
        simp only [winIdx, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Icc, true_and]
        have := hlh i; omega
      have := h0 ⟨_, hmem⟩
      simpa using this
    · exact coeff_eq_zero_of_natDegree_lt (by have := hz.2 i; omega)
  exact LinearMap.finrank_le_finrank_of_injective hΨ

/-- **the library fact for non-empty windows** -/
def BundleSectionsNE : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : ℂ → Matrix ι ι ℂ) (lo hi : ι → ℤ),
    (∀ i, lo i ≤ hi i) → ∀ (p : ℕ) (ord : ∀ I : Finset ι, I.card = p → Fin p ≃ I)
    (Sig : Finset ι → ℂ → ℂ),
    (∃ a b : ℤ, ∀ i j, LaurentOn (fun t => A t i j) a b) →
    (∃ S : Finset ℂ, ∀ t, t ≠ 0 → t ∉ S → finrank ℂ (LinearMap.ker (A t).mulVecLin) = p) →
    (∀ I, I.card = p → LaurentOn (Sig I) (∑ i ∈ I, lo i) (∑ i ∈ I, hi i)) →
    (∃ I t, I.card = p ∧ t ≠ 0 ∧ Sig I t ≠ 0) →
    (∃ S : Finset ℂ, ∀ t, t ≠ 0 → t ∉ S → ∃ B : Matrix ι (Fin p) ℂ,
      (∀ k, A t *ᵥ (fun i => B i k) = 0) ∧
      ∀ I (hI : I.card = p), Sig I t = (Matrix.of fun a b => B (ord I hI a) b).det) →
    p ≤ finrank ℂ (winKer A lo hi)

lemma sum_toNat_sub {I : Finset ι} (lo hi : ι → ℤ) (hlh : ∀ i, lo i ≤ hi i) :
    (∑ i ∈ I, hi i - ∑ i ∈ I, lo i).toNat = ∑ i ∈ I, (hi i - lo i).toNat := by
  have h : (((∑ i ∈ I, (hi i - lo i).toNat : ℕ)) : ℤ) = ∑ i ∈ I, hi i - ∑ i ∈ I, lo i := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (by have := hlh i; omega)
  rw [← h, Int.toNat_natCast]

/-- **`BundleSectionsNE` is proved** (elementary: `core_sections`) -/
theorem bundleSectionsNE : BundleSectionsNE := by
  intro ι _ _ A lo hi hlh p ord Sig hA hK hS hne hP
  classical
  rcases Nat.eq_zero_or_pos p with hp0 | hp0
  · rw [hp0]; exact Nat.zero_le _
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨a, b, hAL⟩ := hA
  obtain ⟨SK, hSK⟩ := hK
  obtain ⟨SP, hSP⟩ := hP
  obtain ⟨I₁, t₁, hI₁, ht₁, hSig₁⟩ := hne
  set e : ι → ℕ := fun i => (hi i - lo i).toNat with he
  -- the polynomials of `Σ`
  have hpoly : ∀ I (hI : I.card = q + 1), ∃ P : ℂ[X], P.natDegree ≤ ∑ i ∈ I, e i ∧
      ∀ t : ℂ, t ≠ 0 → Sig I t = t ^ (∑ i ∈ I, lo i) * P.eval t := by
    intro I hI
    obtain ⟨P, hPd, hP⟩ := laurentOn_poly (hS I hI)
    exact ⟨P, by rw [sum_toNat_sub lo hi hlh] at hPd; exact hPd, hP⟩
  choose PI hPIdeg hPI using hpoly
  set π := piR ord PI
  set 𝒦 := kerMod A lo
  -- generic points
  obtain ⟨S₀, hS₀⟩ := (laurentFn_of_laurentOn (hS I₁ hI₁)).finite_zeros ht₁ hSig₁
  set Sg := SK ∪ SP ∪ S₀
  have hgen : ∀ t, t ≠ 0 → t ∉ Sg → ∃ Bh : Matrix ι (Fin (q + 1)) ℂ,
      (∀ k, A t *ᵥ (fun i => Bh i k) = 0) ∧
      (∀ I (hI : I.card = q + 1), Sig I t = (Matrix.of fun a b => Bh (ord I hI a) b).det) ∧
      ∀ v, A t *ᵥ v = 0 → ∃ g : Fin (q + 1) → ℂ, v = Bh *ᵥ g := by
    intro t ht htS
    simp only [Sg, Finset.mem_union, not_or] at htS
    obtain ⟨⟨hK', hP'⟩, h0'⟩ := htS
    obtain ⟨Bh, hBk, hBs⟩ := hSP t ht hP'
    refine ⟨Bh, hBk, hBs, fun v hv => ?_⟩
    -- the columns of `Bh` span the kernel
    have hli : LinearIndependent ℂ (fun k i => Bh i k) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsig := hS₀ t ht h0'
      rw [hBs I₁ hI₁] at hsig
      have hmv : (Matrix.of fun a b => Bh (ord I₁ hI₁ a) b) *ᵥ g = 0 := by
        funext a
        have := congrFun hg (ord I₁ hI₁ a)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
        rw [← this]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hsig hmv)
    have hle : Submodule.span ℂ (Set.range fun k i => Bh i k) ≤ LinearMap.ker (A t).mulVecLin :=
      Submodule.span_le.2 fun _ ⟨k, hk⟩ => by rw [← hk]; exact hBk k
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by
      rw [finrank_span_eq_card hli, Fintype.card_fin, hSK t ht hK'])
    have hv' : v ∈ Submodule.span ℂ (Set.range fun k i => Bh i k) := by rw [heq]; exact hv
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv'
    refine ⟨g, ?_⟩
    rw [← hg]; funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hinf : {t : ℂ | t ≠ 0 ∧ t ∉ Sg}.Infinite := by
    refine Set.Infinite.mono ?_ (Set.Finite.infinite_compl
      ((Set.finite_singleton (0 : ℂ)).union Sg.finite_toSet))
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, not_or] at ht
    exact ht
  -- minors of families of `𝒦` at generic points
  have hminor : ∀ B : Fin (q + 1) → ι → ℂ[X], (∀ j, B j ∈ 𝒦) → ∀ t, t ≠ 0 → t ∉ Sg →
      ∃ dG : ℂ, ∀ r, (minorR B r).eval t = (π r).eval t * dG := by
    intro B hB t ht htS
    obtain ⟨Bh, hBk, hBs, hspan⟩ := hgen t ht htS
    have hv : ∀ j, ∃ g : Fin (q + 1) → ℂ, (fun i => t ^ lo i * (B j i).eval t) = Bh *ᵥ g :=
      fun j => hspan _ (hB j t ht)
    choose g hg using hv
    set G : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ := fun b j => g j b
    refine ⟨G.det, fun r => ?_⟩
    have hV : (Matrix.of fun a j => t ^ lo (r a) * (B j (r a)).eval t) =
        (Matrix.of fun a b => Bh (r a) b) * G := by
      ext a j
      have := congrFun (hg j) (r a)
      simp only [Matrix.of_apply] at this ⊢
      rw [this, Matrix.mul_apply]
      simp [mulVec, dotProduct, G]
    have h1 := congrArg Matrix.det hV
    have h2 := Matrix.det_mul_column (fun a => t ^ lo (r a)) (Matrix.of fun a j => (B j (r a)).eval t)
    simp only [Matrix.of_apply] at h2
    rw [h2, zpow_sum' _ ht, Matrix.det_mul, det_rows_eq ord Sig lo PI hPI ht Bh hBs r] at h1
    rw [eval_minorR]
    have hX : t ^ (∑ a, lo (r a)) ≠ 0 := zpow_ne_zero _ ht
    have := mul_left_cancel₀ hX (h1.trans (mul_assoc _ _ _))
    exact this
  have hpl : ∀ B : Fin (q + 1) → ι → ℂ[X], (∀ j, B j ∈ 𝒦) →
      ∀ r r', minorR B r * π r' = minorR B r' * π r := by
    intro B hB r r'
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono fun t htt => ?_)
    obtain ⟨ht, htS⟩ := htt
    obtain ⟨dG, hdG⟩ := hminor B hB t ht htS
    simp only [Set.mem_setOf_eq, eval_mul, hdG]; ring
  -- the initial family of contractions
  set o' : Fin (q + 1) → ι := fun a => (ord I₁ hI₁ a : ι)
  have ho'inj : Function.Injective o' := fun a a' h => (ord I₁ hI₁).injective (Subtype.ext h)
  set B₀ : Fin (q + 1) → ι → ℂ[X] := fun k i => π (Function.update o' k i)
  have hAB : ∀ t (Bh : Matrix ι (Fin (q + 1)) ℂ), (∀ k, A t *ᵥ (fun i => Bh i k) = 0) → A t * Bh = 0 := by
    intro t Bh hBk
    ext i k
    have := congrFun (hBk k) i
    simpa [mulVec, dotProduct, Matrix.mul_apply] using this
  have hB₀ : ∀ k, B₀ k ∈ 𝒦 := by
    intro k
    refine mem_kerMod_of_cofinite hAL lo _ Sg fun t ht htS => ?_
    obtain ⟨Bh, hBk, hBs, -⟩ := hgen t ht htS
    obtain ⟨cof, hcof⟩ := exists_cof Bh o' k
    set L := ∑ a ∈ Finset.univ.erase k, lo (o' a)
    have hvec : (fun i => t ^ lo i * (B₀ k i).eval t) = t ^ (-L) • (Bh *ᵥ cof) := by
      funext i
      have h1 := det_rows_eq ord Sig lo PI hPI ht Bh hBs (Function.update o' k i)
      rw [hcof i] at h1
      have hsum : ∑ a, lo (Function.update o' k i a) = lo i + L := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun a ha => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
      simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
      rw [h1, hsum, zpow_add₀ ht, _root_.zpow_neg]
      have hL : t ^ L ≠ 0 := zpow_ne_zero _ ht
      field_simp
      rfl
    rw [hvec, mulVec_smul, Matrix.mulVec_mulVec, hAB t Bh hBk, Matrix.zero_mulVec, smul_zero]
  have himg : Finset.univ.image o' = I₁ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, o']
    constructor
    · rintro ⟨a, rfl⟩; exact (ord I₁ hI₁ a).2
    · intro hx; exact ⟨(ord I₁ hI₁).symm ⟨x, hx⟩, by simp⟩
  have hπo' : π o' ≠ 0 := by
    simp only [π, piR, dif_pos ho'inj]
    refine mul_ne_zero (C_ne_zero.2 (Classical.choose_spec (exists_sign ord ho'inj)).1) ?_
    intro h0
    have h1 := hPI (Finset.univ.image o') (card_image_inj ho'inj) t₁ ht₁
    rw [h0, eval_zero, mul_zero] at h1
    exact hSig₁ (by rw [← congrArg (fun I => Sig I t₁) himg]; exact h1)
  have hB₀m : minorR B₀ o' ≠ 0 := by
    have hdiag : (Matrix.of fun a b : Fin (q + 1) => B₀ b (o' a)) = Matrix.diagonal fun _ => π o' := by
      ext a k
      by_cases h : a = k
      · subst h; simp [B₀, Function.update_eq_self]
      · rw [Matrix.diagonal_apply_ne _ h]
        simp only [Matrix.of_apply, B₀, π, piR]
        rw [dif_neg]
        intro hinj
        have : Function.update o' k (o' a) a = Function.update o' k (o' a) k := by
          rw [Function.update_of_ne h, Function.update_self]
        exact h (hinj this)
    rw [minorR, hdiag, Matrix.det_diagonal, Finset.prod_const]
    exact pow_ne_zero _ hπo'
  have hπdeg : ∀ r : Fin (q + 1) → ι, (π r).natDegree ≤ ∑ a, e (r a) := by
    intro r
    by_cases hr : Function.Injective r
    · simp only [π, piR, dif_pos hr]
      refine (natDegree_C_mul_le _ _).trans ((hPIdeg _ _).trans ?_)
      rw [Finset.sum_image fun a _ a' _ h => hr h]
    · simp [π, piR, dif_neg hr]
  calc q + 1 ≤ finrank ℂ (winSp e 𝒦) :=
        core_sections e 𝒦 (kerMod_sat hAL lo) π hπdeg ⟨o', hπo'⟩ hpl B₀ hB₀ o' hB₀m
    _ ≤ finrank ℂ (winKer A lo hi) := finrank_winSp_le A lo hi hlh

end Circle.QB.Bundle
