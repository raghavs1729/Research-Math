import P.S3.Pencil
import Mathlib.Topology.Instances.Matrix

/-!
# The pole of the second form along the pencil (B3.3, focalpole.md l.47–91)

`NormalData.exists_pencil` (statement in the header of `Pencil.lean`).
-/

open Matrix Module Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

section Block

variable {n : ℕ} (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (b : Fin n → V)

/-- Gram matrix on the block -/
def gramB : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => B (b i) (b j)

/-- block coordinates of the response to `f` -/
def cW (f : V →ₗ[ℂ] ℂ) : Fin n → ℂ := (fun j => f (b j)) ᵥ* (gramB B b)⁻¹

/-- the response to `f` inside the block -/
def resW (f : V →ₗ[ℂ] ℂ) : V := ∑ i, cW B b f i • b i

variable {B b}

theorem resW_spec (hdet : (gramB B b).det ≠ 0) (f : V →ₗ[ℂ] ℂ) (j : Fin n) :
    B (resW B b f) (b j) = f (b j) := by
  have h : cW B b f ᵥ* gramB B b = fun j => f (b j) := by
    rw [cW, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.vecMul_one]
  have := congrFun h j
  rw [resW, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact this

theorem resW_pair (hdet : (gramB B b).det ≠ 0) (f f' : V →ₗ[ℂ] ℂ) :
    B (resW B b f) (resW B b f') = ∑ j, cW B b f' j * f (b j) := by
  conv_lhs => rw [show resW B b f' = ∑ j, cW B b f' j • b j from rfl]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, resW_spec hdet, smul_eq_mul]

end Block

theorem continuousAt_cW {n : ℕ} {b : Fin n → V} (B₀ B₁ : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hdet : (gramB B₀ b).det ≠ 0) (f : V →ₗ[ℂ] ℂ) (i : Fin n) :
    ContinuousAt (fun s : ℂ => cW (B₀ + s • B₁) b f i) 0 := by
  have hinv : ∀ k l, ContinuousAt (fun s : ℂ => (gramB (B₀ + s • B₁) b)⁻¹ k l) 0 := fun k l =>
    (contDiffAt_inv_apply (n := 0) (f := fun s : ℂ => gramB (B₀ + s • B₁) b) (x := 0) (fun i j => by
      have : (fun s : ℂ => gramB (B₀ + s • B₁) b i j) = fun s => B₀ (b i) (b j) + s * B₁ (b i) (b j) := by
        funext s; simp [gramB]
      rw [this]; exact contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const))
      (by simpa using hdet) k l).continuousAt
  simp only [cW, Matrix.vecMul, dotProduct]
  exact tendsto_finsetSum _ fun j _ => continuousAt_const.mul (hinv j i)

theorem continuousAt_gramB_det {n : ℕ} {b : Fin n → V} (B₀ B₁ : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) :
    Continuous (fun s : ℂ => (gramB (B₀ + s • B₁) b).det) := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have : (fun s : ℂ => gramB (B₀ + s • B₁) b i j) = fun s => B₀ (b i) (b j) + s * B₁ (b i) (b j) := by
    funext s; simp [gramB]
  rw [this]; fun_prop

namespace NormalData

variable {τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ} {y : V} {u : Fin 3 → V} (D : NormalData τ y u)
include D

/-- agreement of functionals on the three pieces -/
theorem ext_split {n : ℕ} {b : Fin n → V}
    (hdec : ∀ v, ∃ (c : Fin n → ℂ) (h : V) (a : Fin 3 → ℂ), τ y h = 0 ∧ nrm τ u h = 0 ∧
      v = ∑ i, c i • b i + h + uComb u a) {f f' : V →ₗ[ℂ] ℂ} (h1 : ∀ i, f (b i) = f' (b i))
    (h2 : ∀ h, τ y h = 0 → nrm τ u h = 0 → f h = f' h) (h3 : ∀ a, f (uComb u a) = f' (uComb u a)) :
    f = f' := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨c, h, a, hh, hN, rfl⟩ := hdec v
  simp only [map_add, map_sum, map_smul, h1, h2 h hh hN, h3]

/-- **core of the pole lemma**: with nonzero total residue and a nonzero minor of the limit form on `H₀` -/
theorem pencil_core {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι] (P Q : m → V) (coef : m → ℂ)
    (g g' : ι → V) (hg : ∀ i, τ y (g i) = 0 ∧ nrm τ u (g i) = 0)
    (hg' : ∀ i, τ y (g' i) = 0 ∧ nrm τ u (g' i) = 0) (ρ ρ' : m → ι → V)
    (hρ : ∀ a i, τ y (ρ a i) = τ (P a) (g i)) (hρ' : ∀ a i, τ y (ρ' a i) = τ (Q a) (g' i))
    (hdet : (Matrix.of fun i j => ∑ a, coef a * τ y (ρ a i) (ρ' a j)).det ≠ 0) (a₀ : Fin 3 → ℂ)
    (hres : ∑ a, coef a * τ (uComb u a₀) (D.nu (P a)) (D.nu (Q a)) ≠ 0) :
    ∃ (x : V) (h h' : ι ⊕ Unit → V) (σ σ' : m → ι ⊕ Unit → V),
      finrank ℂ (LinearMap.ker (τ x)) + 2 = finrank ℂ (LinearMap.ker (τ y)) ∧
      (∀ i, τ x (h i) = 0) ∧ (∀ i, τ x (h' i) = 0) ∧
      (∀ a i, τ x (σ a i) = τ (P a) (h i)) ∧ (∀ a i, τ x (σ' a i) = τ (Q a) (h' i)) ∧
      (Matrix.of fun i j => ∑ a, coef a * τ x (σ a i) (σ' a j)).det ≠ 0 := by
  classical
  have hA := D.alt
  obtain ⟨n, b, hbN, hb0, hdec⟩ := D.exists_split
  set w := uComb u a₀
  have hw : τ y w = 0 := D.ker_uComb a₀
  have ha₀ : a₀ ≠ 0 := by
    rintro rfl
    apply hres
    have : w = 0 := by simp [w, uComb]
    simp [this]
  set C := ∑ a, coef a * τ w (D.nu (P a)) (D.nu (Q a))
  set B : ℂ → V →ₗ[ℂ] V →ₗ[ℂ] ℂ := fun s => τ y + s • τ w
  have hB : ∀ s, τ (y + s • w) = B s := fun s => by rw [map_add, map_smul]
  have hBv : ∀ s v v', B s v v' = τ y v v' + s * τ w v v' := fun s v v' => by simp [B]
  have hB0 : B 0 = τ y := by simp [B]
  have hbK : ∀ i k', τ y k' = 0 → τ w (b i) k' = 0 := fun i k' hk' => by
    rw [hA.h12, D.tan _ (hbN i) w k' hw hk', neg_zero]
  have hyK : ∀ v k', τ y k' = 0 → τ y v k' = 0 := fun v k' hk' => by rw [hA.h23, hk']; simp
  -- the block response is orthogonal to `K`
  have hrK : ∀ s f k', τ y k' = 0 → B s (resW (B s) b f) k' = 0 := fun s f k' hk' => by
    rw [hBv, hyK _ _ hk', zero_add, resW, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero, mul_zero]
    intro i _
    rw [map_smul, LinearMap.smul_apply, hbK i k' hk', smul_zero]
  -- responses for `H₀`
  have hresp : ∀ s, (gramB (B s) b).det ≠ 0 → ∀ (p k : V), τ y k = 0 → nrm τ u k = 0 →
      B s (resW (B s) b (τ p k)) = τ p k := by
    intro s hs p k hk hkN
    have hkill : ∀ k', τ y k' = 0 → τ p k k' = 0 := fun k' hk' => by
      rw [← hA.cyc, D.kill hk hkN hk']
    refine D.ext_split hdec (fun i => resW_spec hs _ i) (fun h hh _ => ?_) (fun a => ?_)
    · rw [hrK s _ _ hh, hkill _ hh]
    · rw [hrK s _ _ (D.ker_uComb a), hkill _ (D.ker_uComb a)]
  -- responses for `w`
  have hrespw : ∀ s, s ≠ 0 → (gramB (B s) b).det ≠ 0 → ∀ p : V,
      B s (resW (B s) b (τ p w) - s⁻¹ • D.nu p) = τ p w := by
    intro s hs0 hs p
    have hν : ∀ k', τ (D.nu p) w k' = -τ w (D.nu p) k' := fun k' => hA.h12 _ _ _
    have hpν : ∀ k', τ y k' = 0 → τ p w k' = -τ w (D.nu p) k' := fun k' hk' => by
      have := D.tan _ (D.nrm_sub_nu p) w k' hw hk'
      rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero, hν] at this
      exact this
    have hsν : ∀ v, B s (s⁻¹ • D.nu p) v = τ w (D.nu p) v := fun v => by
      rw [map_smul, LinearMap.smul_apply, hBv, D.ker_nu, LinearMap.zero_apply, zero_add, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
    refine D.ext_split hdec (fun i => ?_) (fun h hh hN => ?_) (fun a => ?_)
    · rw [map_sub, LinearMap.sub_apply, resW_spec hs, hsν, hA.h23 w (b i), hbK i _ (D.ker_nu p), neg_zero, sub_zero]
    · rw [map_sub, LinearMap.sub_apply, hrK s _ _ hh, hsν, hpν h hh, zero_sub]
    · rw [map_sub, LinearMap.sub_apply, hrK s _ _ (D.ker_uComb a), hsν, hpν _ (D.ker_uComb a), zero_sub]
  -- the kernel vectors
  set h : ι ⊕ Unit → V := Sum.elim g fun _ => w
  set h' : ι ⊕ Unit → V := Sum.elim g' fun _ => w
  -- the regular part of the Gram matrix
  set Wp : ℂ → ι ⊕ Unit → ι ⊕ Unit → ℂ := fun s i j =>
    ∑ a, coef a * ∑ k, cW (B s) b (τ (Q a) (h' j)) k * τ (P a) (h i) (b k)
  have hWpc : ∀ i j, ContinuousAt (fun s => Wp s i j) 0 := fun i j =>
    tendsto_finsetSum _ fun a _ => continuousAt_const.mul (tendsto_finsetSum _ fun k _ =>
      (continuousAt_cW (τ y) (τ w) (by simpa [gramB] using hb0) _ k).mul continuousAt_const)
  set M' : ℂ → Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ := fun s => Matrix.of fun i j =>
    Sum.elim (fun _ => (1 : ℂ)) (fun _ => s) i * Wp s i j +
      Sum.elim (fun _ => (0 : ℂ)) (fun _ => Sum.elim (fun _ => (0 : ℂ)) (fun _ => C) j) i
  have hM'0 : (M' 0).det ≠ 0 := by
    have e : M' 0 = fromBlocks (Matrix.of fun i j => ∑ a, coef a * τ y (ρ a i) (ρ' a j))
        (Matrix.of fun i _ => Wp 0 (Sum.inl i) (Sum.inr ())) 0 (Matrix.of fun _ _ => C) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · simp only [M', Matrix.of_apply, Sum.elim_inl, one_mul, add_zero, fromBlocks_apply₁₁, Wp]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        have hd : (gramB (B 0) b).det ≠ 0 := by rw [hB0]; exact hb0
        have h1 := hresp 0 hd (P a) (g i) (hg i).1 (hg i).2
        have h2 := hresp 0 hd (Q a) (g' j) (hg' j).1 (hg' j).2
        have h3 := resW_pair hd (τ (P a) (g i)) (τ (Q a) (g' j))
        show ∑ k, cW (B 0) b (τ (Q a) (g' j)) k * τ (P a) (g i) (b k) = _
        rw [← h3, h1, ← hρ, hA.h23, ← hB0, h2, ← hρ', hB0, ← hA.h23]
      · simp [M']
      · simp [M']
      · simp [M']
    rw [e, det_fromBlocks_zero₂₁]
    refine mul_ne_zero hdet ?_
    rw [Matrix.det_unique (n := Unit)]; exact hres
  have hM'c : ContinuousAt (fun s => (M' s).det) 0 := by
    have hent : ContinuousAt M' 0 := by
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      have h1 : ContinuousAt (fun s : ℂ => Sum.elim (fun _ : ι => (1 : ℂ)) (fun _ : Unit => s) i) 0 := by
        rcases i with i | i
        · exact continuousAt_const
        · exact continuousAt_id
      exact (h1.mul (hWpc i j)).add continuousAt_const
    exact (Continuous.matrix_det continuous_id).continuousAt.comp hent
  -- choose `s`
  have hdc : ∀ᶠ s in 𝓝 (0 : ℂ), (gramB (B s) b).det ≠ 0 :=
    (continuousAt_gramB_det (b := b) (τ y) (τ w)).continuousAt.eventually_ne
      (by simpa [gramB] using hb0)
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ :=
    (((hdc.and (hM'c.eventually_ne hM'0)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ({0}ᶜ : Set ℂ))).exists
  have hs0' : s ≠ 0 := hs0
  have hkerW : B s w = 0 := by
    show τ y w + s • τ w w = 0
    rw [hw, show τ w w = 0 from LinearMap.ext fun v => hA.self12 w v, smul_zero, add_zero]
  have hkerH : ∀ k, τ y k = 0 → nrm τ u k = 0 → B s k = 0 := fun k hk hN => by
    refine LinearMap.ext fun v => ?_
    rw [hBv, hk, hA.h12, D.kill hk hN hw]; simp
  refine ⟨y + s • w, h, h',
    fun a i => Sum.elim (fun i => resW (B s) b (τ (P a) (g i)))
      (fun _ => resW (B s) b (τ (P a) w) - s⁻¹ • D.nu (P a)) i,
    fun a i => Sum.elim (fun i => resW (B s) b (τ (Q a) (g' i)))
      (fun _ => resW (B s) b (τ (Q a) w) - s⁻¹ • D.nu (Q a)) i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine D.finrank_ker_pencil hbN hdec ha₀ hs0' ?_
    show (Matrix.of fun i j => τ (y + s • w) (b i) (b j)).det ≠ 0
    rw [hB]; exact hs1
  · rintro (i | i) <;> rw [hB]
    · exact hkerH _ (hg i).1 (hg i).2
    · exact hkerW
  · rintro (i | i) <;> rw [hB]
    · exact hkerH _ (hg' i).1 (hg' i).2
    · exact hkerW
  · rintro a (i | i) <;> rw [hB]
    · exact hresp s hs1 _ _ (hg i).1 (hg i).2
    · exact hrespw s hs0' hs1 _
  · rintro a (i | i) <;> rw [hB]
    · exact hresp s hs1 _ _ (hg' i).1 (hg' i).2
    · exact hrespw s hs0' hs1 _
  · rw [hB]
    intro h0
    apply hs2
    -- `M' s = diag(1, s) · Gram`
    have hUr : ∀ f k, τ y k = 0 → B s k (resW (B s) b f) = 0 := fun f k hk => by
      have h1 := hrK s f k hk
      rw [hBv, hyK _ _ hk, zero_add] at h1
      rw [hBv, hk, LinearMap.zero_apply, zero_add, hA.h23, mul_neg, h1, neg_zero]
    have hGram : ∀ (i j : ι ⊕ Unit) (a : m),
        B s (Sum.elim (fun i => resW (B s) b (τ (P a) (g i)))
          (fun _ => resW (B s) b (τ (P a) w) - s⁻¹ • D.nu (P a)) i)
          (Sum.elim (fun i => resW (B s) b (τ (Q a) (g' i)))
          (fun _ => resW (B s) b (τ (Q a) w) - s⁻¹ • D.nu (Q a)) j) =
        ∑ k, cW (B s) b (τ (Q a) (h' j)) k * τ (P a) (h i) (b k) +
          Sum.elim (fun _ => (0 : ℂ)) (fun _ => Sum.elim (fun _ => (0 : ℂ))
            (fun _ => s⁻¹ * τ w (D.nu (P a)) (D.nu (Q a))) j) i := by
      intro i j a
      rcases i with i | i <;> rcases j with j | j
      · simp only [Sum.elim_inl, add_zero]
        exact resW_pair hs1 _ _
      · simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
        rw [map_sub, map_smul, hrK s _ _ (D.ker_nu _), smul_zero, sub_zero]
        exact resW_pair hs1 _ _
      · simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hUr _ _ (D.ker_nu _), smul_zero,
          sub_zero]
        exact resW_pair hs1 _ _
      · simp only [Sum.elim_inr]
        have e1 : B s (D.nu (P a)) (D.nu (Q a)) = s * τ w (D.nu (P a)) (D.nu (Q a)) := by
          rw [hBv, D.ker_nu, LinearMap.zero_apply, zero_add]
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hrK s _ _ (D.ker_nu _),
          hUr _ _ (D.ker_nu _), resW_pair hs1, e1, smul_eq_mul]
        have e2 : s⁻¹ * (s⁻¹ * (s * τ w (D.nu (P a)) (D.nu (Q a)))) =
            s⁻¹ * τ w (D.nu (P a)) (D.nu (Q a)) := by field_simp
        rw [← e2]
        show _ = ∑ k, cW (B s) b (τ (Q a) w) k * τ (P a) w (b k) + _
        ring
    have hfac : M' s = diagonal (Sum.elim (fun _ => (1 : ℂ)) (fun _ => s)) *
        Matrix.of fun i j => ∑ a, coef a * B s (Sum.elim (fun i => resW (B s) b (τ (P a) (g i)))
          (fun _ => resW (B s) b (τ (P a) w) - s⁻¹ • D.nu (P a)) i)
          (Sum.elim (fun i => resW (B s) b (τ (Q a) (g' i)))
          (fun _ => resW (B s) b (τ (Q a) w) - s⁻¹ • D.nu (Q a)) j) := by
      ext i j
      rw [diagonal_mul]
      simp only [M', Matrix.of_apply, hGram, mul_add, Finset.sum_add_distrib]
      congr 1
      rcases i with i | i <;> rcases j with j | j
      · simp
      · simp
      · simp
      · simp only [Sum.elim_inr, C, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        field_simp
    rw [hfac, det_mul, h0, mul_zero]

end NormalData

end S3
