import P.S45.Iso3PtGen
import P.S45.Iso3Two
import Mathlib.GroupTheory.CosetCover

/-!
# S45/Iso3PtComplete — `Iso3.PtCompleteInput`: every joint eigenform at the point is the value of an eigenform

Source: `w2-a7.tex` l.198–221, l.233–234. At a chart point with `GoodPt` (`H_x = ker L_t(y + w) = H₀ ⊕ ℂ w`),
off `{cZ = 0}` with `cZ = det (z^D ω)_{JJ} · ∏_b q_b` (`exists_J`, `exists_fields`):

* a pair `(μ, ψ)` with `JointSp ≠ ⊥` has a joint eigenvector `u = [z₁]`, `z₁ ∈ T ∖ K`
  (`exists_joint_eigenvector`); by `PtFacts.block_T`, `τ(g, z₁, ·) = (ψ(A_{g₀}) + β μ) t ω(z₁, ·)` for
  `g = g₀ + β w ∈ H_x` and `τ(x, z₁, ·) = (1 + μ) t ω(z₁, ·)`, and `1 + μ ≠ 0`;
* the values of the fields `W_b` span `H_x`, and every vector is congruent modulo `H_x` to a vector supported
  on `J`; so for `g ∈ H_x` and `c = (ψ + β μ)/(1 + μ)` the block `(τ(g − c x, ·, ·))_{JJ}` is singular;
* `det_rel` (`EigenData.factor` at the point) gives `s` with `Λ_s(g) = c`, for each `g`;
* a vector space over `ℂ` is not a finite union of proper subspaces, so one `s` serves all `g ∈ H_x`.
-/

open Module MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

namespace Iso3

open S3.G16

/-- a nonzero joint generalized eigenspace of a commuting family contains a joint eigenvector -/
theorem exists_joint_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {κ : Type*} (f : κ → End ℂ V) (hc : ∀ i j, Commute (f i) (f j)) (χ : κ → ℂ)
    (h : (⨅ i, (f i).maxGenEigenspace (χ i)) ≠ ⊥) : ∃ u : V, u ≠ 0 ∧ ∀ i, f i u = χ i • u := by
  classical
  let P : ℕ → Prop := fun n => ∃ S : Submodule ℂ V, S ≠ ⊥ ∧ S ≤ ⨅ i, (f i).maxGenEigenspace (χ i) ∧
    (∀ i, ∀ x ∈ S, f i x ∈ S) ∧ finrank ℂ S = n
  have hP : ∃ n, P n := ⟨_, ⨅ i, (f i).maxGenEigenspace (χ i), h, le_rfl, fun i x hx =>
    (Submodule.mem_iInf _).2 fun j => Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i) _
      ((Submodule.mem_iInf _).1 hx j), rfl⟩
  obtain ⟨S, hS0, hSle, hSinv, hSn⟩ := Nat.find_spec hP
  have hscal : ∀ i, ∀ x ∈ S, f i x = χ i • x := by
    intro i
    set N : End ℂ V := f i - χ i • 1 with hN
    have hNapp : ∀ y, N y = f i y - χ i • y := fun y => rfl
    let S' : Submodule ℂ V := S ⊓ LinearMap.ker N
    have hS'inv : ∀ j, ∀ x ∈ S', f j x ∈ S' := by
      intro j x hx
      refine ⟨hSinv j x hx.1, ?_⟩
      have hx2 : N x = 0 := hx.2
      show N (f j x) = 0
      have hcomm : N (f j x) = f j (N x) := by
        rw [hNapp, hNapp, map_sub, map_smul]
        have := congrArg (fun g : End ℂ V => g x) (hc i j).eq
        simp only [Module.End.mul_apply] at this
        rw [this]
      rw [hcomm, hx2, map_zero]
    have hS'0 : S' ≠ ⊥ := by
      obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
      have hgen : ∃ k, (N ^ k) x = 0 := by
        have := (Submodule.mem_iInf _).1 (hSle hxS) i
        rw [Module.End.mem_maxGenEigenspace] at this
        exact this
      have hpow : ∀ k, (N ^ k) x ∈ S := by
        intro k
        induction k with
        | zero => simpa using hxS
        | succ k ih =>
          rw [pow_succ', Module.End.mul_apply, hNapp]
          exact S.sub_mem (hSinv i _ ih) (S.smul_mem _ ih)
      have hk : (N ^ Nat.find hgen) x = 0 := Nat.find_spec hgen
      have hk0 : Nat.find hgen ≠ 0 := fun h0 => hx0 (by rw [h0, pow_zero] at hk; exact hk)
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hmin : (N ^ k') x ≠ 0 := Nat.find_min hgen (by omega : k' < Nat.find hgen)
      intro hbot
      have hmem : (N ^ k') x ∈ S' := ⟨hpow k', by
        show N ((N ^ k') x) = 0
        rw [← Module.End.mul_apply, ← pow_succ', ← Nat.succ_eq_add_one, ← hk']; exact hk⟩
      rw [hbot] at hmem
      exact hmin ((Submodule.mem_bot ℂ).1 hmem)
    have hle : S' ≤ S := inf_le_left
    have hfin : finrank ℂ S' = finrank ℂ S := by
      have h1 := Submodule.finrank_mono hle
      have h2 : finrank ℂ S ≤ finrank ℂ S' := by
        rw [hSn]; exact Nat.find_min' hP ⟨S', hS'0, hle.trans hSle, hS'inv, rfl⟩
      omega
    have heq : S' = S := Submodule.eq_of_le_of_finrank_eq hle hfin
    intro x hx
    rw [← heq] at hx
    have h3 : N x = 0 := hx.2
    rw [hNapp, sub_eq_zero] at h3
    exact h3
  obtain ⟨u, huS, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
  exact ⟨u, hu0, fun i => hscal i u huS⟩

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
  {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- entries of `L_t(y)` in full coordinates -/
theorem lt_entry (T : Trio m₁ m₂ m₃) (t : ℂ) (y : Idx m₁ m₂ m₃ → ℂ) (j k : Idx m₁ m₂ m₃) :
    T.Lt t y j k = Complex.exp (t * (T.startOf j : ℂ)) * Complex.exp (t * (T.startOf k : ℂ)) *
      contract (T.tauZ (Complex.exp t)) (Zt T t y) j k := by
  simp only [Trio.Lt, contract, Zt, tauExp_entry, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- a kernel vector of `L_t(y)` in full coordinates -/
theorem mulVec_Zt {y k : Idx m₁ m₂ m₃ → ℂ} (h : T.Lt t y *ᵥ k = 0) :
    contract (T.tauZ (Complex.exp t)) (Zt T t y) *ᵥ Zt T t k = 0 := by
  funext j
  have hj := congrFun h j
  simp only [mulVec, dotProduct, lt_entry, Pi.zero_apply] at hj ⊢
  apply mul_left_cancel₀ (Complex.exp_ne_zero (t * (T.startOf j : ℂ)))
  rw [mul_zero, ← hj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Zt]; ring

/-- the form `formAt` as a linear map -/
def formAtL (T : Trio m₁ m₂ m₃) (t : ℂ) (lam : Idx m₁ m₂ m₃ → ℂ) : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i, (lam i * Complex.exp (t * (T.startOf i : ℂ))) • LinearMap.proj i

theorem formAtL_apply (T : Trio m₁ m₂ m₃) (t : ℂ) (lam h : Idx m₁ m₂ m₃ → ℂ) :
    formAtL T t lam h = formAt T t lam h := by
  simp only [formAtL, formAt, Zt, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- finitely many linear forms, one of which vanishes at each point: one of them is zero -/
theorem exists_eq_zero_of_forall {E ι : Type*} [AddCommGroup E] [Module ℂ E] [Fintype ι]
    (f : ι → E →ₗ[ℂ] ℂ) (h : ∀ x, ∃ s, f s x = 0) : ∃ s, f s = 0 := by
  classical
  by_contra hne
  push Not at hne
  have hs : (⊤ : Subspace ℂ E) ∉ Finset.univ.image fun s => LinearMap.ker (f s) := by
    intro hmem
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hmem
    exact hne s (LinearMap.ker_eq_top.1 hs)
  refine Subspace.biUnion_ne_univ_of_top_notMem hs (Set.eq_univ_of_forall fun x => ?_)
  obtain ⟨s, hs⟩ := h x
  exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ s))) (LinearMap.mem_ker.2 hs)

/-- **the pair has the form of an eigenform**, at a point where the block `J` is nonsingular and the fields
`W_b` are normalized -/
theorem pairForm_of_fields {ED : EigenData T} (F : ChartTriFacts G T t v ρ vs A) (PF : PtFacts G T t v ρ)
    (a : Fin 3 → ℂ) (hGP : GoodPt G T t v (wOf vs a))
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    (q : Idx m₁ m₂ m₃ → R) (W : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (hW : ∀ b, PolyKernelField T (W b))
    (hWq : ∀ b, b ∉ J → ∀ b', b' ∉ J → W b b' = if b = b' then q b else 0)
    (hδp : (Matrix.of fun a' b : J => eval (chartPt G T t v vs a) (S3.omegaP T a'.1 b.1)).det ≠ 0)
    (hqp : ∀ b, eval (chartPt G T t v vs a) (q b) ≠ 0)
    (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) (hLam : BranchVal ED (chartPt G T t v vs a) Lam)
    (μ : ℂ) (ψ : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) → ℂ)
    (hJS : F.chartTri.JointSp a μ ψ ≠ ⊥) : ∃ s, PairForm F a μ ψ (Lam s) := by
  classical
  set w := wOf vs a with hw_def
  set x₀ := G.y t v + w with hx₀
  set p := chartPt G T t v vs a with hp_def
  have hp : p = fun o => Option.elim o (Complex.exp t) (Zt T t x₀) := rfl
  set τ := T.tauExp t with hτ
  have hG4 := hGP.2.2.2
  have hwK : w ∈ Ksub G T t v := wOf_mem F a
  -- exponential coordinates of the values of polynomial vectors
  let hv : (Idx m₁ m₂ m₃ → R) → Idx m₁ m₂ m₃ → ℂ := fun g i =>
    Complex.exp (-(t * (T.startOf i : ℂ))) * eval p (g i)
  have hZt : ∀ g : Idx m₁ m₂ m₃ → R, Zt T t (hv g) = fun i => eval p (g i) := by
    intro g; funext i
    show Complex.exp (t * (T.startOf i : ℂ)) * (Complex.exp (-(t * (T.startOf i : ℂ))) * _) = _
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hZt0 : ∀ k : Idx m₁ m₂ m₃ → ℂ, Zt T t k = 0 → k = 0 := by
    intro k hk; funext i
    have := congrFun hk i
    exact (mul_eq_zero.1 this).resolve_left (Complex.exp_ne_zero _)
  have hker : ∀ g : Idx m₁ m₂ m₃ → R, PolyKernelField T g → T.Lt t x₀ *ᵥ hv g = 0 :=
    fun g hg => kerField_at T t x₀ hg
  have hvx : hv (fun u => X (some u)) = x₀ := by
    funext i
    show Complex.exp (-(t * (T.startOf i : ℂ))) * eval p (X (some i)) = x₀ i
    rw [eval_X, hp]
    show Complex.exp (-(t * (T.startOf i : ℂ))) * (Complex.exp (t * (T.startOf i : ℂ)) * x₀ i) = x₀ i
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have heval : ∀ (g : Idx m₁ m₂ m₃ → R), (Matrix.of fun a' b => eval p (LP T g a' b)) =
      Complex.exp t ^ S3.Dexp T • contract (T.tauZ (Complex.exp t)) (Zt T t (hv g)) := by
    intro g; ext a' b
    rw [hZt g]
    exact eval_LP T g (Complex.exp_ne_zero t) (Zt T t x₀) a' b
  have hHxK : ∀ h, T.Lt t x₀ *ᵥ h = 0 → h ∈ Ksub G T t v := by
    intro h hh
    obtain ⟨h₀, h₀H, c, rfl⟩ := (hG4 h).1 hh
    exact (Ksub G T t v).add_mem h₀H.1 ((Ksub G T t v).smul_mem c hwK)
  -- the joint eigenvector
  obtain ⟨u, hu0, hu⟩ := exists_joint_eigenvector (F.chartTri.fam a)
    (fun i j => by
      rcases i with _ | z <;> rcases j with _ | z'
      · exact Commute.refl _
      · exact F.chartTri.comAz a z'.2
      · exact (F.chartTri.comAz a z.2).symm
      · exact (F.chartTri.Z_comm z.1 z.2).2 z'.1 z'.2)
    (fun o => o.elim μ (fun z => ψ z.1))
    (by rw [iInf_option]; exact hJS)
  have huA : F.chartTri.Aa a u = μ • u := hu none
  have huZ : ∀ Q ∈ F.Zq, Q u = ψ Q • u := fun Q hQ => hu (some ⟨Q, hQ⟩)
  obtain ⟨z₀, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨h, hhK, hz₁T⟩ := F.exists_T z₀
  set z₁ := z₀ - h with hz₁
  have hmk : (Submodule.Quotient.mk z₀ : (Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) = Submodule.Quotient.mk z₁ := by
    rw [F.mk_eq_iff, hz₁, sub_sub_cancel]; exact hhK
  rw [hmk] at hu0 huA huZ
  have hz₁K : z₁ ∉ Ksub G T t v := fun hK => hu0 ((Submodule.Quotient.mk_eq_zero _).2 hK)
  -- `ω` modulo `K`
  have hωK : ∀ z z' r, z - z' ∈ G.Kker T t v → G.ωth T t v ρ z r = G.ωth T t v ρ z' r := by
    intro z z' r hz
    have := F.ωth_sub z z' r
    rw [F.ωth_K_left hz] at this
    linear_combination -this
  have hωs : ∀ (c : ℂ) z r, G.ωth T t v ρ (c • z) r = c * G.ωth T t v ρ z r := by
    intro c z r
    rw [← ωL_apply, map_smul, LinearMap.smul_apply, ωL_apply, smul_eq_mul]
  set Aw : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ) := ∑ m, a m • A m with hAw_def
  have hAw : G.Represents T t v ρ w Aw := represents_wOf F a
  have hAz : Aw z₁ - μ • z₁ ∈ G.Kker T t v := by
    have := huA
    rw [Aa_mk F a z₁, ← Submodule.Quotient.mk_smul, F.mk_eq_iff] at this
    exact this
  have hx : ∀ r, tri τ x₀ z₁ r = t * (1 + μ) * G.ωth T t v ρ z₁ r := by
    intro r
    rw [PF.block_T hAw hz₁T r, hωK (z₁ + Aw z₁) ((1 + μ) • z₁) r (by
      have e : z₁ + Aw z₁ - (1 + μ) • z₁ = Aw z₁ - μ • z₁ := by rw [add_smul, one_smul]; abel
      rw [e]; exact hAz), hωs]
    ring
  have hw : ∀ r, tri τ w z₁ r = t * μ * G.ωth T t v ρ z₁ r := by
    intro r
    rw [PF.block_T' hAw hz₁T r, hωK (Aw z₁) (μ • z₁) r hAz, hωs]
    ring
  have hg0 : ∀ (g₀ : Idx m₁ m₂ m₃ → ℂ) (hg : g₀ ∈ G.H0 T t v) (B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))
      (hB : G.Represents T t v ρ g₀ B) (r : Idx m₁ m₂ m₃ → ℂ),
      tri τ g₀ z₁ r = t * ψ (F.opq hg.1 hB) * G.ωth T t v ρ z₁ r := by
    intro g₀ hg B hB r
    have hBz : B z₁ - ψ (F.opq hg.1 hB) • z₁ ∈ G.Kker T t v := by
      have := huZ (F.opq hg.1 hB) ⟨g₀, hg.1, hg.2, B, hB, rfl⟩
      rw [F.opq_mk hg.1 hB z₁, ← Submodule.Quotient.mk_smul, F.mk_eq_iff] at this
      exact this
    rw [PF.block_T' hB hz₁T r, hωK (B z₁) (ψ (F.opq hg.1 hB) • z₁) r hBz, hωs]
    ring
  -- `1 + μ ≠ 0`
  have h1μ : 1 + μ ≠ 0 := by
    intro h0
    apply hz₁K
    refine hHxK z₁ ?_
    have : z₁ ∈ LinearMap.ker (T.Lt t x₀).mulVecLin := by
      rw [S3.mem_ker_iff]
      refine LinearMap.ext fun r => ?_
      rw [hx r, h0]; simp
    exact this
  -- a vector pairing with `z₁`
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, G.ωth T t v ρ z₁ q₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz₁K ((F.hrad z₁).1 hall)
  set κ := t * G.ωth T t v ρ z₁ q₀ with hκ
  have hκ0 : κ ≠ 0 := mul_ne_zero PF.ht hq₀
  let θ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ := ((tri τ).flip z₁).flip q₀
  have hθ : ∀ g, θ g = tri τ g z₁ q₀ := fun g => rfl
  have hθg : ∀ (g₀ : Idx m₁ m₂ m₃ → ℂ) (hg : g₀ ∈ G.H0 T t v) (B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))
      (hB : G.Represents T t v ρ g₀ B) (β : ℂ), θ (g₀ + β • w) = κ * (ψ (F.opq hg.1 hB) + β * μ) := by
    intro g₀ hg B hB β
    rw [hθ, map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hg0 g₀ hg B hB, hw, smul_eq_mul, hκ]
    ring
  -- the values of the fields
  let gγ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) := Fintype.linearCombination ℂ (fun b => hv (W b))
  have hgγ : ∀ γ i, gγ γ i = ∑ b, γ b * hv (W b) i := by
    intro γ i
    show (Fintype.linearCombination ℂ (fun b => hv (W b)) γ) i = _
    rw [Fintype.linearCombination_apply, Finset.sum_apply]
    rfl
  let Wγ : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → R := fun γ i => ∑ b, C (γ b) * W b i
  have hWγ : ∀ γ, PolyKernelField T (Wγ γ) := fun γ => polyKernelField_comb T γ W hW
  have hvWγ : ∀ γ, hv (Wγ γ) = gγ γ := by
    intro γ; funext i
    rw [hgγ]
    show Complex.exp (-(t * (T.startOf i : ℂ))) * eval p (∑ b, C (γ b) * W b i) = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, eval_C]
    show _ = γ b * (Complex.exp (-(t * (T.startOf i : ℂ))) * eval p (W b i))
    ring
  have hgker : ∀ γ, T.Lt t x₀ *ᵥ gγ γ = 0 := fun γ => by rw [← hvWγ]; exact hker _ (hWγ γ)
  -- reduction to vectors supported on `J`
  have hred : ∀ k : Idx m₁ m₂ m₃ → ℂ, ∃ γ, ∀ b', b' ∉ J → Zt T t (k - gγ γ) b' = 0 := by
    intro k
    refine ⟨fun b => if b ∈ J then 0 else Complex.exp (t * (T.startOf b : ℂ)) * k b / eval p (q b),
      fun b' hb' => ?_⟩
    show Complex.exp (t * (T.startOf b' : ℂ)) * ((k - gγ _) b') = 0
    rw [Pi.sub_apply, hgγ, mul_sub, sub_eq_zero, Finset.mul_sum]
    rw [Finset.sum_eq_single b']
    · rw [if_neg hb']
      have e : Complex.exp (t * (T.startOf b' : ℂ)) * hv (W b') b' = eval p (q b') := by
        have := congrFun (hZt (W b')) b'
        rw [hWq b' hb' b' hb', if_pos rfl] at this
        exact this
      rw [mul_left_comm, e]
      field_simp [hqp b']
    · intro b _ hbb
      by_cases hbJ : b ∈ J
      · rw [if_pos hbJ]; ring
      · have e : Complex.exp (t * (T.startOf b' : ℂ)) * hv (W b) b' = 0 := by
          have := congrFun (hZt (W b)) b'
          rw [hWq b hbJ b' hb', if_neg hbb, map_zero] at this
          exact this
        rw [mul_left_comm, e, mul_zero]
    · intro hni; exact absurd (Finset.mem_univ b') hni
  -- vectors supported on `J` in the kernel
  have hsup : ∀ (g : Idx m₁ m₂ m₃ → R) (k : Idx m₁ m₂ m₃ → ℂ), (∀ b', b' ∉ J → Zt T t k b' = 0) →
      T.Lt t (hv g) *ᵥ k = 0 →
      (Matrix.of fun a' b : J => eval p (LP T g a'.1 b.1)) *ᵥ (fun b : J => Zt T t k b.1) = 0 := by
    intro g k hk hLk
    funext a'
    have h1 := mulVec_blk (Matrix.of fun a' b => eval p (LP T g a' b)) J (Zt T t k) hk a'
    have h2 : (Matrix.of fun a' b => eval p (LP T g a' b)) *ᵥ Zt T t k = 0 := by
      rw [heval g, smul_mulVec, mulVec_Zt hLk, smul_zero]
    exact h1.trans (congrFun h2 a'.1)
  have hzero : ∀ k : Idx m₁ m₂ m₃ → ℂ, (∀ b', b' ∉ J → Zt T t k b' = 0) →
      (fun b : J => Zt T t k b.1) = 0 → k = 0 := by
    intro k hk hJ0
    refine hZt0 k (funext fun b => ?_)
    by_cases hb : b ∈ J
    · exact congrFun hJ0 ⟨b, hb⟩
    · exact hk b hb
  -- the values of the fields span `H_x`
  have hspan : ∀ k, T.Lt t x₀ *ᵥ k = 0 → ∃ γ, k = gγ γ := by
    intro k hk
    obtain ⟨γ, hγ⟩ := hred k
    refine ⟨γ, sub_eq_zero.1 (hzero _ hγ ?_)⟩
    have hk' : T.Lt t (hv fun u => X (some u)) *ᵥ (k - gγ γ) = 0 := by
      rw [hvx, mulVec_sub, hk, hgker, sub_zero]
    exact Matrix.eq_zero_of_mulVec_eq_zero hδp (hsup _ _ hγ hk')
  -- the main claim, for each `γ`
  have hmain : ∀ γ, ∃ s, κ * (1 + μ) * formAt T t (Lam s) (gγ γ) = θ (gγ γ) := by
    intro γ
    obtain ⟨g₀, hg₀, β, hgeq⟩ := (hG4 (gγ γ)).1 (hgker γ)
    obtain ⟨B, hB⟩ := F.hrep g₀ hg₀.1
    set c := (ψ (F.opq hg₀.1 hB) + β * μ) / (1 + μ) with hc
    have hc' : c * (1 + μ) = ψ (F.opq hg₀.1 hB) + β * μ := div_mul_cancel₀ _ h1μ
    set ξ := gγ γ - c • x₀ with hξ
    have hξz : T.Lt t ξ *ᵥ z₁ = 0 := by
      have : z₁ ∈ LinearMap.ker (T.Lt t ξ).mulVecLin := by
        rw [S3.mem_ker_iff]
        refine LinearMap.ext fun r => ?_
        rw [hξ, hgeq]
        simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, LinearMap.zero_apply]
        rw [hg0 g₀ hg₀ B hB, hw, hx]
        linear_combination (-(t * G.ωth T t v ρ z₁ r)) * hc'
      exact this
    have hξH : ∀ k, T.Lt t x₀ *ᵥ k = 0 → T.Lt t ξ *ᵥ k = 0 := by
      intro k hk
      have hkK : k ∈ G.Kker T t v := hHxK k hk
      have hk0 : tri τ x₀ k = 0 := (S3.mem_ker_iff T t x₀ k).1 hk
      have : k ∈ LinearMap.ker (T.Lt t ξ).mulVecLin := by
        rw [S3.mem_ker_iff]
        refine LinearMap.ext fun r => ?_
        rw [hξ, hgeq]
        have h1 := PF.eigen_K (w := w) hg₀ hkK β r
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.zero_apply]
        rw [h1, hk0]; simp
      exact this
    obtain ⟨γ', hγ'⟩ := hred z₁
    have hk' : T.Lt t ξ *ᵥ (z₁ - gγ γ') = 0 := by
      rw [mulVec_sub, hξz, hξH _ (hgker γ'), sub_zero]
    have hvξ : hv (fun u => Wγ γ u - C c * X (some u)) = ξ := by
      rw [hξ, ← hvWγ γ, ← hvx]
      funext i
      show Complex.exp (-(t * (T.startOf i : ℂ))) * eval p (Wγ γ i - C c * X (some i)) =
        Complex.exp (-(t * (T.startOf i : ℂ))) * eval p (Wγ γ i) -
          c * (Complex.exp (-(t * (T.startOf i : ℂ))) * eval p (X (some i)))
      rw [map_sub, map_mul, eval_C]; ring
    have hne : (fun b : J => Zt T t (z₁ - gγ γ') b.1) ≠ 0 := by
      intro h0
      have := hzero _ hγ' h0
      apply hz₁K
      rw [sub_eq_zero.1 this]
      exact hHxK _ (hgker γ')
    have hdet0 : (Matrix.of fun a' b : J => eval p (LP T (fun u => Wγ γ u - C c * X (some u)) a'.1 b.1)).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hne, hsup _ _ hγ' (by rw [hvξ]; exact hk')⟩
    have hrel := det_rel ED J hJ (hWγ γ) c hLam
    rw [hdet0] at hrel
    have hprod := (mul_eq_zero.1 hrel.symm).resolve_left hδp
    obtain ⟨s, -, hs⟩ := Finset.prod_eq_zero_iff.1 hprod
    have hs' : fieldAt (Lam s) p (Wγ γ) = c := sub_eq_zero.1 (pow_eq_zero_iff'.1 hs).1
    refine ⟨s, ?_⟩
    have hfa : fieldAt (Lam s) p (Wγ γ) = formAt T t (Lam s) (gγ γ) := by
      rw [← hvWγ γ]
      show ∑ i, Lam s i * eval p (Wγ γ i) = ∑ i, Lam s i * Zt T t (hv (Wγ γ)) i
      rw [hZt]
    rw [← hfa, hs', hgeq, hθg g₀ hg₀ B hB β]
    linear_combination κ * hc'
  -- one index for all `γ`
  obtain ⟨s, hs⟩ := exists_eq_zero_of_forall
    (fun s => (κ * (1 + μ)) • (formAtL T t (Lam s)).comp gγ - θ.comp gγ) (fun γ => by
      obtain ⟨s, hs⟩ := hmain γ
      refine ⟨s, ?_⟩
      show (κ * (1 + μ)) • formAtL T t (Lam s) (gγ γ) - θ (gγ γ) = 0
      rw [formAtL_apply, smul_eq_mul, hs, sub_self])
  refine ⟨s, fun g₀ hg B hB β => ?_⟩
  obtain ⟨γ, hγ⟩ := hspan (g₀ + β • w) ((hG4 _).2 ⟨g₀, hg, β, rfl⟩)
  have h1 := LinearMap.congr_fun hs γ
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    formAtL_apply, smul_eq_mul] at h1
  rw [← hγ, hθg g₀ hg B hB β] at h1
  apply mul_left_cancel₀ hκ0
  linear_combination h1

/-- **`PtComplete`** -/
theorem ptComplete {T : Trio m₁ m₂ m₃} (ED : EigenData T) (G : FocalChart m₁ m₂ m₃) : PtComplete ED G := by
  obtain ⟨J, hJ, hdet⟩ := exists_J T
  obtain ⟨q, W, hq, hW, hWq⟩ := exists_fields T J hJ hdet
  refine ⟨(Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det * ∏ b, q b,
    mul_ne_zero (detJ_ne_zero T J hdet) (Finset.prod_ne_zero_iff.2 fun b _ => hq b), ?_⟩
  intro t v ρ vs A F PF a hGP hcZ Lam hLam μ ψ hJS
  rw [map_mul, map_prod, RingHom.map_det] at hcZ
  exact pairForm_of_fields F PF a hGP J hJ q W hW hWq (left_ne_zero_of_mul hcZ)
    (fun b => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hcZ) b (Finset.mem_univ b)) Lam hLam μ ψ hJS

/-- `Iso3.PtCompleteInput` -/
theorem ptCompleteInput : PtCompleteInput := fun _ ED G => ptComplete ED G

end Iso3

end S45

end Circle
