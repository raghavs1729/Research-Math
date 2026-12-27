import Mathlib

/-!
# S45/PtCJoint — joint spaces against a decomposition into weight blocks (abstract linear algebra)

Setting (`BlockData`): a finite-dimensional space `E`, subspaces `H ≤ K ≤ E`, operators `B i` preserving `H`, acting
on `K/H` by the scalars `β i`, and subspaces `W χ ⊇ K` (independent modulo `K`, spanning `E`), each preserved by
every `B i`, on which `B i` has modulo `K` the single eigenvalue `lam χ i`.

`jointAt H B N μ = {d | ∀ i, (B i − μ i)^N d ∈ H}` (the joint space of `μ`).

* `BlockData.jointAt_le`: `jointAt μ ≤ K ⊔ ⨆_{χ : lam χ = μ} W χ`;
* `BlockData.jointAt_inf`: if `μ i ≠ β i` for some `i`, then `jointAt μ ⊓ K = H`;
* `BlockData.le_jointAt`: if `μ = β` and `N ≥ 1`, then `K ≤ jointAt μ`.

This is `lem:w2-leaves`, "Nearby points of `K_y`", in abstract form: `E = D`, `H = H_{x'}`, `K = K_y`,
`W χ` the preimages of the weight spaces `V^χ ⊆ D/K`, `B i` the operators representing the elements of `H_{x'}`.
-/

open Module

set_option linter.deprecated false

noncomputable section

namespace Circle

namespace S45

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- the joint space of `μ` for the operators `B i` modulo `H` -/
def jointAt (H : Submodule ℂ E) {ι : Type*} (B : ι → Module.End ℂ E) (N : ℕ) (μ : ι → ℂ) : Submodule ℂ E :=
  ⨅ i, H.comap ((B i - μ i • (1 : Module.End ℂ E)) ^ N)

theorem mem_jointAt {H : Submodule ℂ E} {ι : Type*} {B : ι → Module.End ℂ E} {N : ℕ} {μ : ι → ℂ} {d : E} :
    d ∈ jointAt H B N μ ↔ ∀ i, ((B i - μ i • (1 : Module.End ℂ E)) ^ N) d ∈ H := by
  simp [jointAt, Submodule.mem_iInf]

/-- the block structure at one point -/
structure BlockData (H K : Submodule ℂ E) {ι : Type*} (B : ι → Module.End ℂ E) (β : ι → ℂ) {X : Type*}
    (W : X → Submodule ℂ E) (lam : X → ι → ℂ) : Prop where
  hHK : H ≤ K
  BH : ∀ i, ∀ h ∈ H, B i h ∈ H
  BK : ∀ i, ∀ k ∈ K, B i k - β i • k ∈ H
  KW : ∀ χ, K ≤ W χ
  ind : iSupIndep fun χ => (W χ).map K.mkQ
  top : K ⊔ ⨆ χ, W χ = ⊤
  BW : ∀ i χ, ∀ d ∈ W χ, B i d ∈ W χ
  nil : ∀ i χ, ∃ n, ∀ d ∈ W χ, ((B i - lam χ i • (1 : Module.End ℂ E)) ^ n) d ∈ K

/-- components of a sum in independent subspaces vanish -/
theorem indep_sum_zero {V : Type*} [AddCommGroup V] [Module ℂ V] {X : Type*} [Fintype X]
    {U : X → Submodule ℂ V} (h : iSupIndep U) (w : X → V) (hw : ∀ χ, w χ ∈ U χ) (hs : ∑ χ, w χ = 0) :
    ∀ χ, w χ = 0 := by
  classical
  intro χ
  have h1 : w χ = -(∑ j ∈ Finset.univ.erase χ, w j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ χ)] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have h2 : w χ ∈ ⨆ j, ⨆ _ : j ≠ χ, U j := by
    rw [h1]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj =>
      Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hj) (hw j)))
  exact Submodule.disjoint_def.1 (h χ) _ (hw χ) h2

namespace BlockData

variable {H K : Submodule ℂ E} {ι : Type*} {B : ι → Module.End ℂ E} {β : ι → ℂ} {X : Type*}
  {W : X → Submodule ℂ E} {lam : X → ι → ℂ} (BD : BlockData H K B β W lam)

include BD

theorem BKmem (i : ι) {k : E} (hk : k ∈ K) : B i k ∈ K := by
  have := K.add_mem (BD.hHK (BD.BK i k hk)) (K.smul_mem (β i) hk)
  simpa using this

theorem subK (i : ι) (c : ℂ) {k : E} (hk : k ∈ K) : (B i - c • (1 : Module.End ℂ E)) k ∈ K := by
  simpa using K.sub_mem (BD.BKmem i hk) (K.smul_mem c hk)

theorem subH (i : ι) (c : ℂ) {h : E} (hh : h ∈ H) : (B i - c • (1 : Module.End ℂ E)) h ∈ H := by
  simpa using H.sub_mem (BD.BH i h hh) (H.smul_mem c hh)

theorem subW (i : ι) (c : ℂ) (χ : X) {d : E} (hd : d ∈ W χ) : (B i - c • (1 : Module.End ℂ E)) d ∈ W χ := by
  simpa using (W χ).sub_mem (BD.BW i χ d hd) ((W χ).smul_mem c hd)

theorem powH (i : ι) (c : ℂ) (n : ℕ) {h : E} (hh : h ∈ H) : ((B i - c • (1 : Module.End ℂ E)) ^ n) h ∈ H := by
  induction n generalizing h with
  | zero => simpa using hh
  | succ n ih => rw [pow_succ, Module.End.mul_apply]; exact ih (BD.subH i c hh)

theorem powW (i : ι) (c : ℂ) (χ : X) (n : ℕ) {d : E} (hd : d ∈ W χ) :
    ((B i - c • (1 : Module.End ℂ E)) ^ n) d ∈ W χ := by
  induction n generalizing d with
  | zero => simpa using hd
  | succ n ih => rw [pow_succ, Module.End.mul_apply]; exact ih (BD.subW i c χ hd)

/-- on `K`, `(B − c)^n ≡ (β − c)^n` modulo `H` -/
theorem pow_K (i : ι) (c : ℂ) (n : ℕ) {k : E} (hk : k ∈ K) :
    ((B i - c • (1 : Module.End ℂ E)) ^ n) k - (β i - c) ^ n • k ∈ H := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    have e : (B i - c • (1 : Module.End ℂ E)) k = (B i k - β i • k) + (β i - c) • k := by
      simp [sub_smul]
    rw [e, map_add, map_smul]
    have h1 := BD.powH i c n (BD.BK i k hk)
    have h2 := H.smul_mem (β i - c) (ih hk)
    have : ((B i - c • (1 : Module.End ℂ E)) ^ n) (B i k - β i • k) +
        (β i - c) • ((B i - c • (1 : Module.End ℂ E)) ^ n) k - (β i - c) ^ (n + 1) • k =
        ((B i - c • (1 : Module.End ℂ E)) ^ n) (B i k - β i • k) +
        (β i - c) • (((B i - c • (1 : Module.End ℂ E)) ^ n) k - (β i - c) ^ n • k) := by
      rw [pow_succ]; module
    rw [this]
    exact H.add_mem h1 h2

/-- if `μ i ≠ β i` for some `i`, the joint space of `μ` meets `K` in `H` -/
theorem jointAt_inf {N : ℕ} {μ : ι → ℂ} {i : ι} (hi : μ i ≠ β i) : jointAt H B N μ ⊓ K = H := by
  apply le_antisymm
  · rintro k ⟨hkJ, hkK⟩
    have h1 := mem_jointAt.1 hkJ i
    have h2 := BD.pow_K i (μ i) N hkK
    have h3 : (β i - μ i) ^ N • k ∈ H := by
      have := H.sub_mem h1 h2
      simpa using this
    have hne : (β i - μ i) ^ N ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hi))
    have := H.smul_mem ((β i - μ i) ^ N)⁻¹ h3
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
  · exact le_inf (fun h hh => mem_jointAt.2 fun j => BD.powH j (μ j) N hh) BD.hHK

/-- the joint space of `β` contains `K` -/
theorem le_jointAt {N : ℕ} (hN : 1 ≤ N) {μ : ι → ℂ} (hμ : ∀ i, μ i = β i) : K ≤ jointAt H B N μ := by
  intro k hk
  refine mem_jointAt.2 fun i => ?_
  have h2 := BD.pow_K i (μ i) N hk
  rw [hμ i, sub_self, zero_pow (by omega), zero_smul, sub_zero] at h2
  rw [hμ i]; exact h2

/-- on `W χ`: `(B − μ)^N w ∈ K` and `μ ≠ lam χ` force `w ∈ K` -/
theorem mem_K_of_pow (i : ι) (χ : X) {c : ℂ} (hc : c ≠ lam χ i) (N : ℕ) {w : E} (hw : w ∈ W χ)
    (h : ((B i - c • (1 : Module.End ℂ E)) ^ N) w ∈ K) : w ∈ K := by
  -- one step
  have step : ∀ w ∈ W χ, (B i - c • (1 : Module.End ℂ E)) w ∈ K → w ∈ K := by
    intro w hw h1
    obtain ⟨n, hn⟩ := BD.nil i χ
    have key : ∀ m : ℕ, ((B i - lam χ i • (1 : Module.End ℂ E)) ^ m) w - (c - lam χ i) ^ m • w ∈ K := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply]
        have e : (B i - lam χ i • (1 : Module.End ℂ E)) (((B i - lam χ i • (1 : Module.End ℂ E)) ^ m) w) -
            (c - lam χ i) ^ (m + 1) • w =
            (B i - lam χ i • (1 : Module.End ℂ E))
              (((B i - lam χ i • (1 : Module.End ℂ E)) ^ m) w - (c - lam χ i) ^ m • w) +
            (c - lam χ i) ^ m • ((B i - c • (1 : Module.End ℂ E)) w) := by
          simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
            smul_sub, smul_smul, pow_succ]
          module
        rw [e]
        exact K.add_mem (BD.subK i _ ih) (K.smul_mem _ h1)
    have h2 : (c - lam χ i) ^ n • w ∈ K := by
      have := K.sub_mem (hn w hw) (key n)
      simpa using this
    have hne : (c - lam χ i) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hc)
    have := K.smul_mem ((c - lam χ i) ^ n)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
  induction N generalizing w with
  | zero => simpa using h
  | succ N ih =>
    rw [pow_succ, Module.End.mul_apply] at h
    exact step w hw (ih (BD.subW i c χ hw) h)

/-- **the joint space of `μ` lies in `K` plus the blocks with `lam χ = μ`** -/
theorem jointAt_le [Fintype X] (N : ℕ) (μ : ι → ℂ) :
    jointAt H B N μ ≤ K ⊔ ⨆ χ ∈ {χ | ∀ i, lam χ i = μ i}, W χ := by
  classical
  intro d hd
  have hdtop : d ∈ K ⊔ ⨆ χ ∈ (Finset.univ : Finset X), W χ := by simp [BD.top]
  obtain ⟨k₀, hk₀, d', hd', rfl⟩ := Submodule.mem_sup.1 hdtop
  obtain ⟨w, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hd'
  -- every component outside `S` lies in `K`
  have hout : ∀ χ, (¬∀ i, lam χ i = μ i) → (w χ : E) ∈ K := by
    intro χ hχ
    push Not at hχ
    obtain ⟨i, hi⟩ := hχ
    refine BD.mem_K_of_pow i χ (Ne.symm hi) N (w χ).2 ?_
    have h0 := BD.hHK (mem_jointAt.1 hd i)
    rw [map_add] at h0
    have h1 : ((B i - μ i • (1 : Module.End ℂ E)) ^ N) (∑ χ, (w χ : E)) ∈ K := by
      have hk : ((B i - μ i • (1 : Module.End ℂ E)) ^ N) k₀ ∈ K := by
        have := BD.pow_K i (μ i) N hk₀
        have h' := K.add_mem (BD.hHK this) (K.smul_mem ((β i - μ i) ^ N) hk₀)
        simpa using h'
      have := K.sub_mem h0 hk
      simpa using this
    rw [map_sum] at h1
    have h2 : ∑ χ, K.mkQ (((B i - μ i • (1 : Module.End ℂ E)) ^ N) (w χ)) = 0 := by
      rw [← map_sum]; exact (Submodule.Quotient.mk_eq_zero K).2 h1
    have h3 := indep_sum_zero BD.ind _ (fun χ => Submodule.mem_map_of_mem (BD.powW i (μ i) χ N (w χ).2)) h2 χ
    exact (Submodule.Quotient.mk_eq_zero K).1 h3
  refine Submodule.add_mem _ (Submodule.mem_sup_left hk₀) (Submodule.sum_mem _ fun χ _ => ?_)
  by_cases hχ : ∀ i, lam χ i = μ i
  · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hχ (w χ).2))
  · exact Submodule.mem_sup_left (hout χ hχ)

end BlockData

/-- rank–nullity for the image of a subspace in a quotient -/
theorem finrank_map_mkQ_add {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (p K : Submodule ℂ E) : finrank ℂ (p.map K.mkQ) + finrank ℂ ↥(p ⊓ K) = finrank ℂ p := by
  have h := LinearMap.finrank_range_add_finrank_ker (K.mkQ.domRestrict p)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  have e1 : Submodule.comap p.subtype K = Submodule.comap p.subtype (p ⊓ K) := by
    ext x; simp
  rw [e1, (Submodule.comapSubtypeEquivOfLe (inf_le_left : p ⊓ K ≤ p)).finrank_eq] at h
  exact h

/-- the dimension of a finite supremum is at most the sum of the dimensions -/
theorem finrank_biSup_le {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {X : Type*}
    (U : X → Submodule ℂ V) (s : Finset X) : finrank ℂ ↥(⨆ χ ∈ s, U χ) ≤ ∑ χ ∈ s, finrank ℂ (U χ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

/-- the dimensions of independent subspaces add up to at most the dimension of the space -/
theorem sum_finrank_le_of_indep {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {X : Type*}
    [Fintype X] {U : X → Submodule ℂ V} (h : iSupIndep U) : ∑ χ, finrank ℂ (U χ) ≤ finrank ℂ V := by
  classical
  let f : (∀ χ, U χ) →ₗ[ℂ] V := ∑ χ, (U χ).subtype ∘ₗ LinearMap.proj χ
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hw' : ∑ χ, ((w χ : U χ) : V) = 0 := by simpa [f, LinearMap.sum_apply] using hw
    funext χ
    exact Subtype.ext (indep_sum_zero h (fun χ => (w χ : V)) (fun χ => (w χ).2) hw' χ)
  have := LinearMap.finrank_le_finrank_of_injective hf
  rwa [Module.finrank_pi_fintype] at this

namespace BlockData

variable [FiniteDimensional ℂ E] {H K : Submodule ℂ E} {ι : Type*} {B : ι → Module.End ℂ E} {β : ι → ℂ}
  {X : Type*} {W : X → Submodule ℂ E} {lam : X → ι → ℂ} (BD : BlockData H K B β W lam)

include BD

set_option maxHeartbeats 1000000 in
/-- **the types of the joint spaces of a complete family of distinct functionals**: exactly one contains `K`,
the others meet `K` in `H`, and each is, modulo `K`, a sum of blocks -/
theorem types [Fintype X] {τ : Type*} [Fintype τ] {N : ℕ} (hN : 1 ≤ N) (μ : τ → ι → ℂ)
    (hμ : ∀ t t', (∀ i, μ t i = μ t' i) → t = t') (hlt : finrank ℂ H < finrank ℂ K)
    (hsum : ∑ t, finrank ℂ (jointAt H B N (μ t)) + finrank ℂ H = finrank ℂ E + Fintype.card τ * finrank ℂ H) :
    (∃ t, K ≤ jointAt H B N (μ t)) ∧
    (∀ t t', K ≤ jointAt H B N (μ t) → K ≤ jointAt H B N (μ t') → t = t') ∧
    (∀ t, K ≤ jointAt H B N (μ t) ∨ finrank ℂ ↥(jointAt H B N (μ t) ⊓ K) = finrank ℂ H) ∧
    ∀ t, jointAt H B N (μ t) ⊔ K = K ⊔ ⨆ χ ∈ {χ | ∀ i, lam χ i = μ t i}, W χ := by
  classical
  set M : τ → Submodule ℂ E := fun t => jointAt H B N (μ t) with hM
  have hsum' : ∑ t, finrank ℂ (M t) + finrank ℂ H = finrank ℂ E + Fintype.card τ * finrank ℂ H := hsum
  have hA : ∀ t, (∀ i, μ t i = β i) → K ≤ M t := fun t ht => BD.le_jointAt hN ht
  have hB : ∀ t, (¬∀ i, μ t i = β i) → M t ⊓ K = H := fun t ht => by
    push Not at ht
    obtain ⟨i, hi⟩ := ht
    exact BD.jointAt_inf hi
  have hA' : ∀ t, K ≤ M t → ∀ i, μ t i = β i := fun t ht => by
    by_contra hcon
    have h1 := hB t hcon
    rw [inf_eq_right.2 ht] at h1
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  have huniq : ∀ t t', K ≤ M t → K ≤ M t' → t = t' := fun t t' ht ht' =>
    hμ t t' fun i => (hA' t ht i).trans (hA' t' ht' i).symm
  -- the quotient
  set Sf : τ → Finset X := fun t => Finset.univ.filter fun χ => ∀ i, lam χ i = μ t i with hSf
  set Vq : X → Submodule ℂ (E ⧸ K) := fun χ => (W χ).map K.mkQ with hVq
  set I : τ → Submodule ℂ (E ⧸ K) := fun t => (M t).map K.mkQ with hI
  set U : τ → Submodule ℂ (E ⧸ K) := fun t => ⨆ χ ∈ Sf t, Vq χ with hU
  have hset : ∀ t, (⨆ χ ∈ {χ | ∀ i, lam χ i = μ t i}, W χ) = ⨆ χ ∈ Sf t, W χ := fun t => by
    simp [hSf]
  have hmapU : ∀ t, (K ⊔ ⨆ χ ∈ Sf t, W χ).map K.mkQ = U t := fun t => by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_iSup]
    simp only [Submodule.map_iSup, hU, hVq]
  have hIU : ∀ t, I t ≤ U t := fun t => by
    rw [← hmapU t, ← hset t]
    exact Submodule.map_mono (BD.jointAt_le N (μ t))
  have hdisj : ∀ t ∈ (Finset.univ : Finset τ), ∀ t' ∈ (Finset.univ : Finset τ), t ≠ t' →
      Disjoint (Sf t) (Sf t') := fun t _ t' _ hne => by
    rw [Finset.disjoint_left]
    intro χ h1 h2
    simp only [hSf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (hμ t t' fun i => (h1 i).symm.trans (h2 i))
  have hUsum : ∑ t, finrank ℂ (U t) ≤ finrank ℂ (E ⧸ K) := by
    calc ∑ t, finrank ℂ (U t) ≤ ∑ t, ∑ χ ∈ Sf t, finrank ℂ (Vq χ) :=
          Finset.sum_le_sum fun t _ => finrank_biSup_le Vq (Sf t)
      _ = ∑ χ ∈ Finset.univ.biUnion Sf, finrank ℂ (Vq χ) := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ χ, finrank ℂ (Vq χ) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ finrank ℂ (E ⧸ K) := sum_finrank_le_of_indep BD.ind
  have hq := Submodule.finrank_quotient_add_finrank K
  have hrn : ∀ t, finrank ℂ (I t) + finrank ℂ ↥(M t ⊓ K) = finrank ℂ (M t) := fun t =>
    finrank_map_mkQ_add (M t) K
  have hIle : ∀ t, finrank ℂ (I t) ≤ finrank ℂ (U t) := fun t => Submodule.finrank_mono (hIU t)
  have hinfle : ∀ t, finrank ℂ ↥(M t ⊓ K) ≤ finrank ℂ K := fun t => Submodule.finrank_mono inf_le_right
  have hsplit : ∑ t, finrank ℂ (M t) = ∑ t, finrank ℂ (I t) + ∑ t, finrank ℂ ↥(M t ⊓ K) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => (hrn t).symm
  have hIsum : ∑ t, finrank ℂ (I t) ≤ ∑ t, finrank ℂ (U t) := Finset.sum_le_sum fun t _ => hIle t
  -- existence of the first kind
  have hex : ∃ t, ∀ i, μ t i = β i := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ t, finrank ℂ ↥(M t ⊓ K) = Fintype.card τ * finrank ℂ H := by
      rw [Finset.sum_congr rfl fun t _ => by rw [hB t (by push Not; exact hcon t)], Finset.sum_const,
        Finset.card_univ, smul_eq_mul]
    omega
  obtain ⟨t₀, ht₀⟩ := hex
  have hinf0 : finrank ℂ ↥(M t₀ ⊓ K) = finrank ℂ K := by rw [inf_eq_right.2 (hA t₀ ht₀)]
  have h1 : ∑ t, finrank ℂ ↥(M t ⊓ K) + finrank ℂ H = finrank ℂ K + Fintype.card τ * finrank ℂ H := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀), hinf0,
      Finset.sum_congr rfl fun t ht => by
        rw [hB t fun hc => (Finset.ne_of_mem_erase ht) (hμ t t₀ fun i => (hc i).trans (ht₀ i).symm)],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ, smul_eq_mul]
    have hc : 1 ≤ Fintype.card τ := Fintype.card_pos_iff.2 ⟨t₀⟩
    have : (Fintype.card τ - 1) * finrank ℂ H + finrank ℂ H = Fintype.card τ * finrank ℂ H := by
      conv_rhs => rw [← Nat.sub_add_cancel hc, Nat.add_mul, one_mul]
    omega
  have hIeq : ∀ t, finrank ℂ (I t) = finrank ℂ (U t) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht⟩ := hcon
    have hlt' : ∑ t, finrank ℂ (I t) < ∑ t, finrank ℂ (U t) :=
      Finset.sum_lt_sum (fun t _ => hIle t) ⟨t, Finset.mem_univ t, lt_of_le_of_ne (hIle t) ht⟩
    omega
  refine ⟨⟨t₀, hA t₀ ht₀⟩, huniq, fun t => ?_, fun t => ?_⟩
  · by_cases ht : ∀ i, μ t i = β i
    · exact Or.inl (hA t ht)
    · exact Or.inr (by rw [hB t ht])
  · have e1 : I t = U t := Submodule.eq_of_le_of_finrank_le (hIU t) (hIeq t).ge
    have e2 := congrArg (Submodule.comap K.mkQ) e1
    rw [hI, Submodule.comap_map_mkQ, ← hmapU t, Submodule.comap_map_mkQ, ← sup_assoc, sup_idem] at e2
    rw [hset t, sup_comm]; exact e2

end BlockData

/-- **transport of a block structure** along a linear isomorphism and a map of index types -/
theorem BlockData.transport {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
    {H K : Submodule ℂ E} {ι : Type*} {B : ι → Module.End ℂ E} {β : ι → ℂ} {X : Type*}
    {W : X → Submodule ℂ E} {lam : X → ι → ℂ} (BD : BlockData H K B β W lam) (e : E ≃ₗ[ℂ] E')
    {ι' : Type*} (f : ι' → ι) (B' : ι' → Module.End ℂ E') (hB' : ∀ i d, B' i (e d) = e (B (f i) d)) :
    BlockData (H.map (e : E →ₗ[ℂ] E')) (K.map (e : E →ₗ[ℂ] E')) B' (fun i => β (f i))
      (fun χ => (W χ).map (e : E →ₗ[ℂ] E')) (fun χ i => lam χ (f i)) := by
  have hpow : ∀ (i : ι') (c : ℂ) (n : ℕ) (d : E), ((B' i - c • (1 : Module.End ℂ E')) ^ n) (e d) =
      e (((B (f i) - c • (1 : Module.End ℂ E)) ^ n) d) := by
    intro i c n
    induction n with
    | zero => intro d; simp
    | succ n ih =>
      intro d
      rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ← ih]
      congr 1
      simp [hB']
  refine ⟨Submodule.map_mono BD.hHK, ?_, ?_, fun χ => Submodule.map_mono (BD.KW χ), ?_, ?_, ?_, ?_⟩
  · rintro i _ ⟨h, hh, rfl⟩
    exact ⟨_, BD.BH _ h hh, (hB' i h).symm⟩
  · rintro i _ ⟨k, hk, rfl⟩
    exact ⟨B (f i) k - β (f i) • k, BD.BK (f i) k hk, by simp [hB']⟩
  · let qe : (E ⧸ K) ≃ₗ[ℂ] (E' ⧸ K.map (e : E →ₗ[ℂ] E')) := Submodule.Quotient.equiv K _ e rfl
    have hq : ∀ χ, ((W χ).map (e : E →ₗ[ℂ] E')).map (K.map (e : E →ₗ[ℂ] E')).mkQ =
        Submodule.orderIsoMapComap qe ((W χ).map K.mkQ) := by
      intro χ
      ext u
      simp only [Submodule.orderIsoMapComap_apply', Submodule.mem_map, Submodule.mem_comap]
      constructor
      · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        exact ⟨d, hd, by simp [qe, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]⟩
      · rintro ⟨d, hd, hu⟩
        exact ⟨e d, ⟨d, hd, rfl⟩, by
          have h1 : qe (K.mkQ d) = u := by rw [hu]; exact qe.apply_symm_apply u
          rw [← h1]
          simp [qe, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]⟩
    have := BD.ind.map_orderIso (Submodule.orderIsoMapComap qe)
    convert this using 1
    funext χ
    exact hq χ
  · rw [← Submodule.map_iSup, ← Submodule.map_sup, BD.top, Submodule.map_top, LinearEquiv.range]
  · rintro i χ _ ⟨d, hd, rfl⟩
    exact ⟨_, BD.BW _ χ d hd, (hB' i d).symm⟩
  · intro i χ
    obtain ⟨n, hn⟩ := BD.nil (f i) χ
    refine ⟨n, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨_, hn d hd, (hpow i _ n d).symm⟩

end S45

end Circle
