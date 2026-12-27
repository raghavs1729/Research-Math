import P.S45.TanGraphSpec
import P.S45.TanGraphPt
import P.S45.TanGraphZero

/-!
# S45/TanGraphChart — **`ChartGInput` from `ChartBase` and `GraphEigenAll`**

See `TanGraphChartStmt.lean` for the named inputs. Outline of `chartGData_of`:
1. chart (`ChartBase`) inside the open set of `GraphEigenAll`, shrunk so that `‖w‖ < δ` for `w = Σ c_j h_j`;
2. `U₀ = {c_i ≠ 0, cZ(Ψ) ≠ 0}`; branches (`exists_branches`) of a finite list of elements of `K̄` on an open
   `V ⊆ Ψ(U₀)`;
3. at a point `x = Ψ(b, c) ∈ V`: the graph point `g₀ = e^{tb}y` lies in `H_x`, `Ω_{g₀}W_j = 0`; Cramer gives
   `g₀ = Σ cpt_k Y_k(x)`; `A = Σ cpt_k Mat_k(x)` represents `g₀`; the joint-space identity of each basis vector `u_a`
   (with `h_C = Σ cpt_k Y_k`) specializes; `pt_core` and the uniqueness clause give `W_j ∈ span P(x)`;
4. the Cramer condition `SG` is polynomial in `c`, so it holds for all `c`; `gpt_of_sg` where `μ ≠ 0`.
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-! ## pointwise chart facts -/

section ChartPt

theorem projL_add (i : Fin 3) (z z' : Idx m₁ m₂ m₃ → ℂ) :
    FocalChart.projL i (z + z') = FocalChart.projL i z + FocalChart.projL i z' := by
  funext a; simp only [FocalChart.projL, Pi.add_apply, map_add]; split_ifs <;> ring

theorem projL_smul (i : Fin 3) (c : ℂ) (z : Idx m₁ m₂ m₃ → ℂ) :
    FocalChart.projL i (c • z) = c • FocalChart.projL i z := by
  funext a; simp only [FocalChart.projL, Pi.smul_apply, smul_eq_mul, map_smul]; split_ifs <;> ring

theorem nu_add (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v z z' : Idx m₁ m₂ m₃ → ℂ) :
    G.nu t v (z + z') = G.nu t v z + G.nu t v z' := by
  funext i; simp only [FocalChart.nu, Pi.add_apply, map_add, projL_add]; ring

theorem nu_smul (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (c : ℂ) (z : Idx m₁ m₂ m₃ → ℂ) :
    G.nu t v (c • z) = c • G.nu t v z := by
  funext i; simp only [FocalChart.nu, Pi.smul_apply, smul_eq_mul, map_smul, projL_smul]; ring

theorem nu_sum (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (c : Fin 3 → ℂ)
    (h : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (hν : ∀ j, G.nu t v (h j) = Pi.single j 1) :
    G.nu t v (∑ j, c j • h j) = c := by
  have : ∀ (s : Finset (Fin 3)), G.nu t v (∑ j ∈ s, c j • h j) = ∑ j ∈ s, c j • Pi.single j 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := nu_smul G t v 0 0; simpa using this
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, nu_add, nu_smul, ih, hν]
  rw [this]
  funext i; simp [Finset.sum_apply, Pi.single_apply]

theorem kker_sum (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ)
    (c : Fin 3 → ℂ) (h : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (hK : ∀ j, h j ∈ G.Kker T t v) :
    ∑ j, c j • h j ∈ G.Kker T t v := by
  show T.Lt t (G.y t v) *ᵥ _ = 0
  rw [mulVec_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [mulVec_smul, show T.Lt t (G.y t v) *ᵥ h j = 0 from hK j, smul_zero]

theorem contract_alt_self (g : Fin m₁ → Fin m₂ → Fin m₃ → ℂ)
    (y : Idx m₁ m₂ m₃ → ℂ) : contract (altExtend g) y *ᵥ y = 0 := by
  funext a
  have h : ∑ b, (∑ u, y u * altExtend g u a b) * y b = -∑ b, (∑ u, y u * altExtend g u a b) * y b := by
    simp only [Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [altExtend_swap13 g u a b]; ring
  have h2 : (2 : ℂ) * ∑ b, (∑ u, y u * altExtend g u a b) * y b = 0 := by linear_combination h
  have := (mul_eq_zero.1 h2).resolve_left two_ne_zero
  simpa [mulVec, dotProduct, contract] using this

theorem contract_alt_swap {F : Type*} [Field F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F)
    (y w : Idx m₁ m₂ m₃ → F) : contract (altExtend g) w *ᵥ y = -(contract (altExtend g) y *ᵥ w) := by
  funext a
  simp only [mulVec, dotProduct, contract, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun b _ => ?_
  rw [altExtend_swap13 g b a u]; ring

/-- the graph point lies in the kernel at `x = e^{tb}(y + w)`, and `Ω_{e^{tb}y}` kills `e^{tb}h` for `h ∈ K` -/
theorem chart_pt (T : Trio m₁ m₂ m₃) (t : ℂ) (y w h : Idx m₁ m₂ m₃ → ℂ) (hw : T.Lt t y *ᵥ w = 0)
    (hh : T.Lt t y *ᵥ h = 0) :
    contract (T.tauZ (Complex.exp t)) (zt T t (y + w)) *ᵥ zt T t y = 0 ∧
      contract (T.tauZ (Complex.exp t)) (zt T t y) *ᵥ zt T t h = 0 := by
  have hne : ∀ a : Idx m₁ m₂ m₃, Complex.exp (t * (T.startOf a : ℂ)) ≠ 0 := fun a => Complex.exp_ne_zero _
  constructor
  · funext a
    have h1 := mulVec_zt T t (y + w) y a
    have h2 : (T.Lt t (y + w) *ᵥ y) a = 0 := by
      have e : T.Lt t (y + w) = T.Lt t y + T.Lt t w := by
        simp only [Trio.Lt]; ext u v; simp [contract, add_mul, Finset.sum_add_distrib]
      rw [e, add_mulVec, Trio.Lt, Trio.Lt, Trio.tauExp, contract_alt_self, contract_alt_swap]
      rw [Trio.Lt, Trio.tauExp] at hw
      rw [hw]; simp
    rw [h2] at h1
    exact (mul_eq_zero.1 h1).resolve_right (hne a)
  · funext a
    have h1 := mulVec_zt T t y h a
    rw [hh] at h1
    exact (mul_eq_zero.1 h1).resolve_right (hne a)

theorem zt_add (T : Trio m₁ m₂ m₃) (t : ℂ) (a b : Idx m₁ m₂ m₃ → ℂ) : zt T t (a + b) = zt T t a + zt T t b := by
  funext i; simp [zt, mul_add]

theorem zt_smul (T : Trio m₁ m₂ m₃) (t : ℂ) (c : ℂ) (a : Idx m₁ m₂ m₃ → ℂ) : zt T t (c • a) = c • zt T t a := by
  funext i; simp [zt]; ring

theorem zt_sum (T : Trio m₁ m₂ m₃) (t : ℂ) (c : Fin 3 → ℂ) (h : Fin 3 → Idx m₁ m₂ m₃ → ℂ) :
    zt T t (∑ j, c j • h j) = ∑ j, c j • zt T t (h j) := by
  funext i; simp [zt, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

/-- the chart in the form `(e^t, e^{tb}(y + w))` -/
theorem chartMap_eq {p : ℕ} (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (tf : (Fin p → ℂ) → ℂ)
    (vf : (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ) (hf : Fin 3 → (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ)
    (b : Fin p → ℂ) (c : Fin 3 → ℂ) :
    chartMap (Xc G T tf vf) (Wc T tf hf) (b, c) =
      ptZX (Complex.exp (tf b), zt T (tf b) (G.y (tf b) (vf b) + ∑ j, c j • hf j b)) := by
  funext o
  rcases o with _ | a
  · simp [chartMap, Xc, ptZX, vecZX, Finset.sum_apply]
  · simp [chartMap, Xc, Wc, ptZX, vecZX, Finset.sum_apply, zt_add, zt_sum]

end ChartPt

/-! ## ring maps and matrix expressions -/

theorem map_expr {R F : Type*} [CommRing R] [CommRing F] (φ : R →+* F) {n : Type*} [Fintype n]
    [DecidableEq n] (M N : Matrix n n R) (c : R) (k : ℕ) (u : n → R) :
    φ ∘ (M *ᵥ ((N - c • 1) ^ k *ᵥ u)) = M.map φ *ᵥ ((N.map φ - φ c • 1) ^ k *ᵥ (φ ∘ u)) := by
  have h : ((N - c • 1) ^ k).map φ = (N.map φ - φ c • 1) ^ k := by
    rw [← RingHom.mapMatrix_apply, map_pow, map_sub, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    congr 2
    ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  funext i
  rw [Function.comp_apply, RingHom.map_mulVec, ← h]
  congr 1
  funext j
  rw [Function.comp_apply, RingHom.map_mulVec]

/-! ## the Cramer condition is polynomial in `c` -/

/-- `P(Ψ(b, c))` as a polynomial in `c` -/
def polyC {p : ℕ} (X : (Fin p → ℂ) → ZX m₁ m₂ m₃ → ℂ) (W : Fin 3 → (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ)
    (b : Fin p → ℂ) (P : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval (fun o => MvPolynomial.C (X b o) +
    ∑ j, MvPolynomial.X j * MvPolynomial.C (vecZX (W j b) o)) P

theorem eval_polyC {p : ℕ} (X : (Fin p → ℂ) → ZX m₁ m₂ m₃ → ℂ)
    (W : Fin 3 → (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ) (b : Fin p → ℂ) (P : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (c : Fin 3 → ℂ) : MvPolynomial.eval c (polyC X W b P) = MvPolynomial.eval (chartMap X W (b, c)) P := by
  unfold polyC
  have : (MvPolynomial.eval c).comp (MvPolynomial.aeval (fun o => MvPolynomial.C (X b o) +
      ∑ j, MvPolynomial.X j * MvPolynomial.C (vecZX (W j b) o)) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] _).toRingHom =
      MvPolynomial.eval (chartMap X W (b, c)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro o
      simp [chartMap, Finset.sum_apply, mul_comm]
  exact congrArg (fun f : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* ℂ => f P) this

/-- **the Cramer condition along `c`**: if it holds for `c` in a nonempty open set, it holds for all `c` -/
theorem sg_all {p m : ℕ} (P : Fin m → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (J : Fin m → Idx m₁ m₂ m₃)
    (X : (Fin p → ℂ) → ZX m₁ m₂ m₃ → ℂ) (W : Fin 3 → (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ) (b : Fin p → ℂ)
    (w : Idx m₁ m₂ m₃ → ℂ) {C : Set (Fin 3 → ℂ)} (hCo : IsOpen C) (hCne : C.Nonempty)
    (hC : ∀ c ∈ C, SG P J (chartMap X W (b, c)) w) (c : Fin 3 → ℂ) : SG P J (chartMap X W (b, c)) w := by
  classical
  set Nc : Matrix (Fin m) (Fin m) (MvPolynomial (Fin 3) ℂ) := of fun j k => polyC X W b (P k (J j))
  have hN : ∀ c', Nc.map (MvPolynomial.eval c') = of fun j k => MvPolynomial.eval (chartMap X W (b, c')) (P k (J j)) := by
    intro c'; ext j k; simp [Nc, eval_polyC]
  intro a
  set Q : MvPolynomial (Fin 3) ℂ := Nc.det * MvPolynomial.C (w a) -
    ∑ k, (adjugate Nc *ᵥ fun j => MvPolynomial.C (w (J j))) k * polyC X W b (P k a)
  have hQ : ∀ c', MvPolynomial.eval c' Q = (of fun j k => MvPolynomial.eval (chartMap X W (b, c')) (P k (J j))).det * w a -
      ∑ k, (adjugate (of fun j k => MvPolynomial.eval (chartMap X W (b, c')) (P k (J j))) *ᵥ fun j => w (J j)) k *
        MvPolynomial.eval (chartMap X W (b, c')) (P k a) := by
    intro c'
    simp only [Q, map_sub, map_mul, map_sum, MvPolynomial.eval_C, eval_polyC]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hN]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [RingHom.map_mulVec, show Nc.adjugate.map (MvPolynomial.eval c') = (Nc.map (MvPolynomial.eval c')).adjugate
      from RingHom.map_adjugate (MvPolynomial.eval c') Nc, hN]
    congr 1
    funext j; simp
  have hQ0 : Q = 0 := ZD.eq_zero_of_open' hCo hCne fun c' hc' => by
    rw [hQ c', sub_eq_zero]; exact hC c' hc' a
  have := hQ c
  rw [hQ0, map_zero] at this
  exact (sub_eq_zero.1 this.symm)

/-! ## the data over `K̄` -/

section Data

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T}

/-- `ω̄ = ι_x τ_z` over `K̄` -/
abbrev omB (T : Trio m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) 𝕂 :=
  contract (T.tauZ (zF 𝕂 T)) (xF 𝕂 T)

/-- the vector `e_c` of `eigVals` -/
def evec (c : Idx m₁ m₂ m₃) : Idx m₁ m₂ m₃ → 𝕂 := fun b => if c = b then 1 else 0

theorem lam_expand (l : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂) (v : Idx m₁ m₂ m₃ → 𝕂) :
    l v = ∑ c, v c * l (evec c) := by
  have : v = ∑ c, v c • evec c := by
    funext b; simp [evec, Finset.sum_apply]
  conv_lhs => rw [this]
  simp [map_sum, map_smul]

/-- a matrix solution gives a representing operator -/
theorem rep_of_matrix {h : Idx m₁ m₂ m₃ → 𝕂} {M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) 𝕂}
    (hM : Mᵀ * omB T = contract (T.tauZ (zF 𝕂 T)) h) : RepresentsF 𝕂 T h (Matrix.toLin' M) := by
  intro z q
  rw [← T3_eq_tauF, ← T3_eq_tauF, T3_apply, T3_apply, Matrix.toLin'_apply, ← hM, ← mulVec_mulVec,
    dotProduct_mulVec z Mᵀ, vecMul_transpose]

/-- **the data over `K̄` used at the points** -/
structure SpecData (T : Trio m₁ m₂ m₃) (ED : EigenData T) (Δ : Finset (Fin ED.n)) (m : ℕ)
    (P : Fin m → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) where
  r : ℕ
  a : Fin r → Idx m₁ m₂ m₃
  ha : Function.Injective a
  hdet : ((omB T).submatrix a a).det ≠ 0
  hrank : (omB T).rank ≤ r
  U : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) 𝕂
  Uinv : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) 𝕂
  hU : U * Uinv = 1
  sidx : Idx m₁ m₂ m₃ → Fin ED.n
  hsidx : ∀ b, 1 ≤ ED.d (sidx b) ∧ (fun c => U c b) ∈ jointSpace 𝕂 T (ED.lam (sidx b))
  Mt : Idx m₁ m₂ m₃ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) 𝕂
  hMt : ∀ k, k ∉ Set.range a → (Mt k)ᵀ * omB T = contract (T.tauZ (zF 𝕂 T)) (TA.cramerVec (omB T) a k)
  cA : Idx m₁ m₂ m₃ → Fin m → 𝕂
  hcA : ∀ b, sidx b ∈ Δ → (fun c => U c b) = ∑ k, cA b k • toBar fun c => algebraMap _ (Kzx m₁ m₂ m₃) (P k c)
  cY : Idx m₁ m₂ m₃ → Fin m → 𝕂
  hcY : ∀ k, k ∉ Set.range a → TA.cramerVec (omB T) a k =
    ∑ k', cY k k' • toBar fun c => algebraMap _ (Kzx m₁ m₂ m₃) (P k' c)

/-- **the data exist** -/
theorem exists_specData (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) {Δ : Finset (Fin ED.n)} (hΔne : Δ.Nonempty)
    {m : ℕ} (P : Fin m → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hG : Gsp ED Δ = Submodule.span 𝕂 (Set.range fun k => toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (P k a))) :
    Nonempty (SpecData T ED Δ m P) := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))
  have hT := T3_isAlt3 T 𝕂
  have hspan : Submodule.span 𝕂 (Set.range fun i : Idx m₁ m₂ m₃ =>
      (Pi.single i 1 : Idx m₁ m₂ m₃ → 𝕂)) = ⊤ := by
    have h0 := (Pi.basisFun 𝕂 (Idx m₁ m₂ m₃)).span_eq
    rwa [show (⇑(Pi.basisFun 𝕂 (Idx m₁ m₂ m₃)) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → 𝕂) =
      fun i => Pi.single i 1 from funext fun i => Pi.basisFun_apply 𝕂 _ i] at h0
  obtain ⟨κ, hκ, hκd, a₀, ha₀, hcard, hdet00, -⟩ := CommutingOps.exists_minor hT (T3_maximal T 𝕂) hC _ hspan
  simp only [T3_single] at hdet00
  rw [finrank_range_T3] at hcard
  let e := Fintype.equivFin κ
  set a : Fin (Fintype.card κ) → Idx m₁ m₂ m₃ := a₀ ∘ e.symm with hadef
  have ha : Function.Injective a := ha₀.comp e.symm.injective
  have hdet0 : ((omB T).submatrix a a).det ≠ 0 := by
    have : (omB T).submatrix a a = ((of fun i j => contract (T.tauZ (zF 𝕂 T)) (xF 𝕂 T) (a₀ i) (a₀ j))).submatrix
        e.symm e.symm := by ext i j; rfl
    rw [this, det_submatrix_equiv_self]; exact hdet00
  obtain ⟨U, Uinv, sidx, hU, hsidx⟩ := exists_pos_basis h₁ h₂ h₃ ED
  -- Cramer fields are kernel vectors
  have hker : ∀ k, k ∉ Set.range a → TA.cramerVec (omB T) a k ∈ kerF 𝕂 T := by
    intro k hk
    have := TA.mulVec_cramer (omB T) ha hdet0 (by rw [Fintype.card_fin]; exact le_of_eq hcard.symm) hk
    exact this
  have hrep : ∀ k, ∃ M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) 𝕂, k ∉ Set.range a →
      Mᵀ * omB T = contract (T.tauZ (zF 𝕂 T)) (TA.cramerVec (omB T) a k) := by
    intro k
    by_cases hk : k ∈ Set.range a
    · exact ⟨0, fun h => absurd hk h⟩
    · obtain ⟨A, hA⟩ := exists_rep (hker k hk)
      exact ⟨LinearMap.toMatrix' A, fun _ => rep_matrix hA⟩
  choose Mt hMt using hrep
  obtain ⟨s, hs⟩ := hΔne
  have hGmem : ∀ v, v ∈ Gsp ED Δ → ∃ c : Fin m → 𝕂,
      v = ∑ k, c k • toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (P k a) := by
    intro v hv
    rw [hG] at hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕂).1 hv
    exact ⟨c, hc.symm⟩
  have hcA' : ∀ b, ∃ c : Fin m → 𝕂, sidx b ∈ Δ →
      (fun i => U i b) = ∑ k, c k • toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (P k a) := by
    intro b
    by_cases hb : sidx b ∈ Δ
    · obtain ⟨c, hc⟩ := hGmem _ (Submodule.mem_iSup_of_mem (sidx b)
        (Submodule.mem_iSup_of_mem hb (hsidx b).2))
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose cA hcA using hcA'
  have hcY' : ∀ k, ∃ c : Fin m → 𝕂, k ∉ Set.range a →
      TA.cramerVec (omB T) a k = ∑ k', c k' • toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (P k' a) := by
    intro k
    by_cases hk : k ∈ Set.range a
    · exact ⟨0, fun h => absurd hk h⟩
    · obtain ⟨c, hc⟩ := hGmem _ (Submodule.mem_iSup_of_mem s
        (Submodule.mem_iSup_of_mem hs (ker_le_joint ED s (hker k hk))))
      exact ⟨c, fun _ => hc⟩
  choose cY hcY using hcY'
  exact ⟨⟨Fintype.card κ, a, ha, hdet0, le_of_eq hcard.symm, U, Uinv, hU, sidx, hsidx, Mt, hMt, cA, hcA, cY, hcY⟩⟩

end Data

/-! ## the specialization at one point -/

section Point

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)} {m : ℕ}
  {P : Fin m → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ}

/-- the index type of the list of elements of `K̄` -/
abbrev Ix (σ : Type) (n m : ℕ) :=
  Unit ⊕ Unit ⊕ (σ × σ) ⊕ (σ × σ) ⊕ (Fin n × σ) ⊕ (σ × σ × σ) ⊕ (σ × Fin m) ⊕ (σ × Fin m)

/-- the list -/
def fval (SD : SpecData T ED Δ m P) : Ix (Idx m₁ m₂ m₃) ED.n m → 𝕂
  | .inl _ => (zF 𝕂 T)⁻¹
  | .inr (.inl _) => ((omB T).submatrix SD.a SD.a).det⁻¹
  | .inr (.inr (.inl (c, b))) => SD.U c b
  | .inr (.inr (.inr (.inl (c, b)))) => SD.Uinv c b
  | .inr (.inr (.inr (.inr (.inl (s, c))))) => ED.lam s (evec c)
  | .inr (.inr (.inr (.inr (.inr (.inl (k, c, b)))))) => SD.Mt k c b
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (b, k))))))) => SD.cA b k
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (k, k'))))))) => SD.cY k k'

variable (σ : Type) (n m' : ℕ)

def iz : Ix σ n m' := .inl ()
def idt : Ix σ n m' := .inr (.inl ())
def iU (c b : σ) : Ix σ n m' := .inr (.inr (.inl (c, b)))
def iUi (c b : σ) : Ix σ n m' := .inr (.inr (.inr (.inl (c, b))))
def il (s : Fin n) (c : σ) : Ix σ n m' := .inr (.inr (.inr (.inr (.inl (s, c)))))
def iM (k c b : σ) : Ix σ n m' := .inr (.inr (.inr (.inr (.inr (.inl (k, c, b))))))
def icA (b : σ) (k : Fin m') : Ix σ n m' := .inr (.inr (.inr (.inr (.inr (.inr (.inl (b, k)))))))
def icY (k : σ) (k' : Fin m') : Ix σ n m' := .inr (.inr (.inr (.inr (.inr (.inr (.inr (k, k')))))))

variable {σ n m'}

/-- the generic point in `K̄` -/
def gen (o : ZX m₁ m₂ m₃) : 𝕂 := algebraMap (Kzx m₁ m₂ m₃) 𝕂 (genPt o)

theorem toLin'_pow_sub' {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K)
    (μ : K) (N : ℕ) (v : ι → K) :
    ((A - μ • 1) ^ N) *ᵥ v = ((Matrix.toLin' A - μ • LinearMap.id : Module.End K (ι → K)) ^ N) v := by
  have : Matrix.toLin' ((A - μ • 1) ^ N) = (Matrix.toLin' A - μ • LinearMap.id : Module.End K (ι → K)) ^ N := by
    rw [show (Matrix.toLin' : Matrix ι ι K → _) = Matrix.toLinAlgEquiv' from rfl, map_pow, map_sub,
      map_smul, map_one]; rfl
  rw [← Matrix.toLin'_apply, this]

theorem contract_sum {F : Type*} [Field F] {ι : Type*} (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F)
    (s : Finset ι) (c : ι → F) (v : ι → Idx m₁ m₂ m₃ → F) :
    contract τ (∑ k ∈ s, c k • v k) = ∑ k ∈ s, c k • contract τ (v k) := by
  ext i j
  simp only [contract, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => by ring

theorem aeval_gen (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    aeval gen p = algebraMap (Kzx m₁ m₂ m₃) 𝕂 (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) _ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C, ← IsScalarTower.algebraMap_apply, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [map_mul, hp, aeval_X, map_mul, map_mul]; rfl

/-- **the specialization at one point**: `W` lies in the span of the `P_k(x)` -/
theorem spec_point (SD : SpecData T ED Δ m P) (F : Ix (Idx m₁ m₂ m₃) ED.n m → (ZX m₁ m₂ m₃ → ℂ) → ℂ)
    (x : ZX m₁ m₂ m₃ → ℂ)
    (htr : ∀ Q : (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ),
      aeval (Sum.elim gen (fval SD)) Q = 0 → eval (Sum.elim x fun i => F i x) Q = 0)
    (g₀ W : Idx m₁ m₂ m₃ → ℂ)
    (hg₀ : contract (T.tauZ (x none)) (fun a => x (some a)) *ᵥ g₀ = 0)
    (hW : contract (T.tauZ (x none)) g₀ *ᵥ W = 0)
    (heig : ∀ Lam, BranchVal ED x Lam → ∃ s₀ ∈ Δ, ∑ a, Lam s₀ a * g₀ a = 0 ∧
      ∀ s, 1 ≤ ED.d s → ∑ a, Lam s a * g₀ a = 0 → s = s₀) :
    W ∈ Submodule.span ℂ (Set.range fun k => fun a => eval x (P k a)) := by
  classical
  set α : (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ) →+* 𝕂 := (aeval (Sum.elim gen (fval SD))).toRingHom with hα
  set β : (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ) →+* ℂ := eval (Sum.elim x fun i => F i x) with hβ
  have tr : ∀ Q, α Q = 0 → β Q = 0 := htr
  set vR : Ix (Idx m₁ m₂ m₃) ED.n m → (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ) := fun i => X (Sum.inr i)
  set zR : (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ) := X (Sum.inl none)
  set xR : Idx m₁ m₂ m₃ → (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ) := fun a => X (Sum.inl (some a))
  have αv : ∀ i, α (vR i) = fval SD i := fun i => by
    simp only [α, vR, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inr]
  have βv : ∀ i, β (vR i) = F i x := fun i => by simp only [β, vR, eval_X, Sum.elim_inr]
  have αz : α zR = zF 𝕂 T := by
    simp only [α, zR, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inl]; rfl
  have βz : β zR = x none := by simp only [β, zR, eval_X, Sum.elim_inl]
  have αx : α ∘ xR = xF 𝕂 T := by
    funext a; simp only [Function.comp_apply, α, xR, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
      Sum.elim_inl]; rfl
  have βx : β ∘ xR = fun a => x (some a) := by
    funext a; simp only [Function.comp_apply, β, xR, eval_X, Sum.elim_inl]
  have hz : α zR * α (vR (iz _ _ _)) = 1 := by
    rw [αz, αv]; exact mul_inv_cancel₀ (zF_ne_zero T 𝕂)
  have hzβ : β zR * β (vR (iz _ _ _)) = 1 := by
    have := tr (zR * vR (iz _ _ _) - 1) (by rw [map_sub, map_mul, hz, map_one, sub_self])
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
  set τR := tauR T zR (vR (iz (Idx m₁ m₂ m₃) ED.n m))
  set ωR := contractR τR xR
  set ω := contract (T.tauZ (x none)) (fun a => x (some a))
  have hωα : ωR.map α = omB T := by rw [map_contractR T α hz, αx, αz]
  have hωβ : ωR.map β = ω := by rw [map_contractR T β hzβ, βx, βz]
  have trM : ∀ {ι ι' : Type} (M : Matrix ι ι' (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ)), M.map α = 0 → M.map β = 0 := by
    intro ι ι' M hM; ext i j; exact tr _ (congrFun (congrFun hM i) j)
  have trV : ∀ {ι : Type} (v : ι → (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ)), α ∘ v = 0 → β ∘ v = 0 := by
    intro ι v hv; funext i; exact tr _ (congrFun hv i)
  -- (T2) the minor
  have hdetx : (ω.submatrix SD.a SD.a).det ≠ 0 := by
    have e1 : α (ωR.submatrix SD.a SD.a).det = ((omB T).submatrix SD.a SD.a).det := by
      rw [RingHom.map_det]; congr 1; rw [RingHom.mapMatrix_apply, ← submatrix_map, hωα]
    have e2 : β (ωR.submatrix SD.a SD.a).det = (ω.submatrix SD.a SD.a).det := by
      rw [RingHom.map_det]; congr 1; rw [RingHom.mapMatrix_apply, ← submatrix_map, hωβ]
    have := tr ((ωR.submatrix SD.a SD.a).det * vR (idt _ _ _) - 1) (by
      rw [map_sub, map_mul, e1, αv, map_one]; simp [fval, idt, mul_inv_cancel₀ SD.hdet])
    rw [map_sub, map_mul, e2, map_one, sub_eq_zero] at this
    exact left_ne_zero_of_mul_eq_one this
  -- Cramer fields
  set YR : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ) := fun k => TA.cramerVec ωR SD.a k
  set Ycr : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ := fun k => TA.cramerVec ω SD.a k
  have hYα : ∀ k, α ∘ YR k = TA.cramerVec (omB T) SD.a k := by
    intro k; funext c; rw [Function.comp_apply, ← cramerVec_map, hωα]
  have hYβ : ∀ k, β ∘ YR k = Ycr k := by
    intro k; funext c; rw [Function.comp_apply, ← cramerVec_map, hωβ]
  -- representing matrices
  set MtR : Idx m₁ m₂ m₃ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ) := fun k => of fun c b => vR (iM _ _ _ k c b)
  set Mtx : Idx m₁ m₂ m₃ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun k => of fun c b => F (iM _ _ _ k c b) x
  have hMα : ∀ k, (MtR k).map α = SD.Mt k := fun k => by ext c b; simp [MtR, αv, fval, iM]
  have hMβ : ∀ k, (MtR k).map β = Mtx k := fun k => by ext c b; simp [MtR, βv, Mtx]
  have hrepx : ∀ k, k ∉ Set.range SD.a → (Mtx k)ᵀ * ω = contract (T.tauZ (x none)) (Ycr k) := by
    intro k hk
    have h0 := trM ((MtR k)ᵀ * ωR - contractR τR (YR k)) (by
      rw [← RingHom.mapMatrix_apply, map_sub, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, transpose_map, hMα, hωα, map_contractR T α hz, hYα, αz, SD.hMt k hk, sub_self])
    rw [← RingHom.mapMatrix_apply, map_sub, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, transpose_map, hMβ, hωβ, map_contractR T β hzβ, hYβ, βz, sub_eq_zero] at h0
    exact h0
  -- the Cramer coefficients of `g₀`
  have hcr := TA.det_smul_eq_sum_cramer ω SD.ha g₀ (fun i => by rw [hg₀]; rfl)
  set dx := (ω.submatrix SD.a SD.a).det
  set cpt : Idx m₁ m₂ m₃ → ℂ := fun k => if k ∈ TA.freeIdx SD.a then g₀ k / dx else 0 with hcpt
  have hfree : ∀ k, k ∈ TA.freeIdx SD.a ↔ k ∉ Set.range SD.a := fun k => by simp [TA.freeIdx]
  have hg₀sum : g₀ = ∑ k, cpt k • Ycr k := by
    have : g₀ = dx⁻¹ • (dx • g₀) := by rw [smul_smul, inv_mul_cancel₀ hdetx, one_smul]
    rw [this, hcr, Finset.smul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k => k ∈ TA.freeIdx SD.a)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun k => k ∉ TA.freeIdx SD.a)
      (fun k hk => by simp [cpt, (Finset.mem_filter.1 hk).2]), add_zero]
    rw [show Finset.univ.filter (fun k => k ∈ TA.freeIdx SD.a) = TA.freeIdx SD.a by
      ext k; simp]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [smul_smul]; simp only [cpt, if_pos hk]; congr 1; field_simp
  -- the representing operator of `g₀` at `x`
  set A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := ∑ k, cpt k • Mtx k
  have hArep : Aᵀ * ω = contract (T.tauZ (x none)) g₀ := by
    rw [hg₀sum, contract_sum, transpose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [transpose_smul, smul_mul]
    by_cases hk : k ∈ TA.freeIdx SD.a
    · rw [hrepx k ((hfree k).1 hk)]
    · simp [cpt, hk]
  have hωt : ωᵀ = -ω := contract_tauZ_transpose T (x none) _
  have hΩt : (contract (T.tauZ (x none)) g₀)ᵀ = -contract (T.tauZ (x none)) g₀ :=
    contract_tauZ_transpose T (x none) g₀
  have hωA : ω * A = contract (T.tauZ (x none)) g₀ := by
    have h1 := congrArg transpose hArep
    rw [transpose_mul, transpose_transpose, hωt, hΩt, neg_mul] at h1
    exact neg_inj.1 h1
  have hAH : ∀ v, ω *ᵥ v = 0 → ω *ᵥ (A *ᵥ v) = 0 := by
    intro v hv
    rw [mulVec_mulVec, hωA, ← hArep, ← mulVec_mulVec, hv, mulVec_zero]
  have hWA : ω *ᵥ (A *ᵥ W) = 0 := by rw [mulVec_mulVec, hωA]; exact hW
  -- (T4) the joint-space identities
  set N := Fintype.card (Idx m₁ m₂ m₃)
  set Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ := fun s c => F (il _ _ _ s c) x
  set Ux : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := of fun c b => F (iU _ _ _ c b) x
  set μ : Idx m₁ m₂ m₃ → ℂ := fun b => ∑ c, Lam (SD.sidx b) c * g₀ c
  have hcol : ∀ b, ω *ᵥ (((A - μ b • 1) ^ N) *ᵥ fun c => Ux c b) = 0 := by
    intro b
    set lamR : (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ) := ∑ k, (C (cpt k) : MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ) * ∑ c, YR k c * vR (il _ _ _ (SD.sidx b) c)
    set MCR : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ) := ∑ k, (C (cpt k) : MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ) • MtR k
    set uR : Idx m₁ m₂ m₃ → (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ) := fun c => vR (iU _ _ _ c b)
    set hC : Idx m₁ m₂ m₃ → 𝕂 := ∑ k, algebraMap ℂ 𝕂 (cpt k) • TA.cramerVec (omB T) SD.a k
    set MC : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) 𝕂 := ∑ k, algebraMap ℂ 𝕂 (cpt k) • SD.Mt k
    have hαC : ∀ c : ℂ, α (C c) = algebraMap ℂ 𝕂 c := fun c => by simp [α]
    have hβC : ∀ c : ℂ, β (C c) = c := fun c => by simp [β]
    have hMCα : MCR.map α = MC := by
      ext i j
      simp only [MCR, MC, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum, smul_eq_mul,
        map_mul, hαC]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hMα k]; rfl
    have hMCβ : MCR.map β = A := by
      ext i j; simp [MCR, A, Matrix.sum_apply, map_sum, hβC, ← hMβ, Matrix.map_apply]
    have hkerC : hC ∈ kerF 𝕂 T := by
      refine Submodule.sum_mem _ fun k _ => ?_
      by_cases hk : k ∈ TA.freeIdx SD.a
      · exact Submodule.smul_mem _ _ (TA.mulVec_cramer (omB T) SD.ha SD.hdet
          (by rw [Fintype.card_fin]; exact SD.hrank) ((hfree k).1 hk))
      · simp [cpt, hk]
    have hrepC : MCᵀ * omB T = contract (T.tauZ (zF 𝕂 T)) hC := by
      rw [contract_sum, transpose_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [transpose_smul, smul_mul]
      by_cases hk : k ∈ TA.freeIdx SD.a
      · rw [SD.hMt k ((hfree k).1 hk)]
      · simp [cpt, hk]
    have hlamα : α lamR = ED.lam (SD.sidx b) hC := by
      rw [lam_expand (ED.lam (SD.sidx b)) hC]
      simp only [lamR, map_sum, map_mul, hαC, αv, fval, il]
      simp only [hC, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have := congrFun (hYα k) c
      simp only [Function.comp_apply] at this
      rw [this]; ring
    have hlamβ : β lamR = μ b := by
      simp only [lamR, map_sum, map_mul, hβC, βv, μ]
      rw [hg₀sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
      rw [show β (YR _ _) = _ from congrFun (hYβ _) _]; simp only [Lam]; ring
    have huα : α ∘ uR = fun c => SD.U c b := by funext c; simp [uR, αv, fval, iU]
    have huβ : β ∘ uR = fun c => Ux c b := by funext c; simp [uR, βv, Ux]
    have hjoint := (SD.hsidx b).2 hC hkerC (Matrix.toLin' MC) (rep_of_matrix hrepC)
    have hα0 : α ∘ (ωR *ᵥ ((MCR - lamR • 1) ^ N *ᵥ uR)) = 0 := by
      rw [map_expr α ωR MCR lamR N uR, hωα, hMCα, hlamα, huα, toLin'_pow_sub']
      have := hjoint
      rw [kerF, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
      exact this
    have h0 := trV _ hα0
    rw [map_expr β ωR MCR lamR N uR, hωβ, hMCβ, hlamβ, huβ] at h0
    exact h0
  -- (T1) the basis at `x`
  have hUx : Ux * (of fun c b => F (iUi _ _ _ c b) x) = 1 := by
    set UR : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ) := of fun c b => vR (iU _ _ _ c b)
    set UiR : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Ix (Idx m₁ m₂ m₃) ED.n m) ℂ) := of fun c b => vR (iUi _ _ _ c b)
    have h0 := trM (UR * UiR - 1) (by
      rw [← RingHom.mapMatrix_apply, map_sub, map_mul, map_one]
      have e1 : RingHom.mapMatrix α UR = SD.U := by ext c b; simp [UR, αv, fval, iU]
      have e2 : RingHom.mapMatrix α UiR = SD.Uinv := by ext c b; simp [UiR, αv, fval, iUi]
      rw [e1, e2, SD.hU, sub_self])
    rw [← RingHom.mapMatrix_apply, map_sub, map_mul, map_one, sub_eq_zero] at h0
    have e1 : RingHom.mapMatrix β UR = Ux := by ext c b; simp [UR, βv, Ux]
    have e2 : RingHom.mapMatrix β UiR = of fun c b => F (iUi _ _ _ c b) x := by ext c b; simp [UiR, βv]
    rw [e1, e2] at h0; exact h0
  obtain ⟨κ', h, hh, hWeq⟩ := pt_core ω A Ux _ hUx μ N hAH hcol W hWA
  -- the eigenform of the graph point
  have hBV : BranchVal ED x Lam := by
    intro Q hQ
    have h1 := tr (rename (Sum.map id (fun sc : Fin ED.n × Idx m₁ m₂ m₃ => il _ _ m sc.1 sc.2)) Q) (by
      show aeval _ (rename _ Q) = 0
      rw [aeval_rename]
      convert hQ using 2
      congr 1
      funext o; rcases o with o | ⟨s, c⟩
      · simp [eigVals, gen]
      · simp [eigVals, fval, il]; rfl)
    rw [eval_rename] at h1
    convert h1 using 2
    congr 1
    funext o; rcases o with o | ⟨s, c⟩ <;> simp [Lam, il]
  obtain ⟨s₀, hs₀Δ, -, huniq⟩ := heig Lam hBV
  -- the span
  set Sp := Submodule.span ℂ (Set.range fun k => fun a => eval x (P k a))
  have hUmem : ∀ b, μ b = 0 → (fun c => Ux c b) ∈ Sp := by
    intro b hb
    have hsb : SD.sidx b = s₀ := huniq _ (SD.hsidx b).1 hb
    have hΔb : SD.sidx b ∈ Δ := hsb ▸ hs₀Δ
    have hid : ∀ c, Ux c b = ∑ k, F (icA _ _ _ b k) x * eval x (P k c) := by
      intro c
      have h0 := tr (vR (iU _ _ _ c b) - ∑ k, vR (icA _ _ _ b k) * rename Sum.inl (P k c)) (by
        rw [map_sub, map_sum, αv, sub_eq_zero]
        have := congrFun (SD.hcA b hΔb) c
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toBar] at this
        simp only [fval, iU, this, map_mul, αv, icA]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        symm
        show aeval _ (rename _ _) = _
        rw [aeval_rename]
        exact aeval_gen _)
      rw [map_sub, map_sum, βv, sub_eq_zero] at h0
      simp only [map_mul, βv] at h0
      refine h0.trans (Finset.sum_congr rfl fun k _ => ?_)
      congr 1
      simp [β, eval_rename]
      try rfl
    have : (fun c => Ux c b) = ∑ k, F (icA _ _ _ b k) x • fun a => eval x (P k a) := by
      funext c; rw [hid c]; simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hYmem : ∀ k, k ∉ Set.range SD.a → Ycr k ∈ Sp := by
    intro k hk
    have hid : ∀ c, Ycr k c = ∑ k', F (icY _ _ _ k k') x * eval x (P k' c) := by
      intro c
      have h0 := tr (YR k c - ∑ k', vR (icY _ _ _ k k') * rename Sum.inl (P k' c)) (by
        rw [map_sub, map_sum, sub_eq_zero]
        have h1 := congrFun (hYα k) c
        simp only [Function.comp_apply] at h1
        rw [h1]
        have := congrFun (SD.hcY k hk) c
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toBar] at this
        rw [this]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [map_mul, αv]
        simp only [fval, icY]
        congr 1
        symm
        show aeval _ (rename _ _) = _
        rw [aeval_rename]
        exact aeval_gen _)
      rw [map_sub, map_sum, sub_eq_zero] at h0
      have h1 := congrFun (hYβ k) c
      simp only [Function.comp_apply] at h1
      rw [h1] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [map_mul, βv]
      congr 1
      simp [β, eval_rename]
      try rfl
    have : Ycr k = ∑ k', F (icY _ _ _ k k') x • fun a => eval x (P k' a) := by
      funext c; rw [hid c]; simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun k' _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k', rfl⟩)
  have hhmem : h ∈ Sp := by
    have hcrh := TA.det_smul_eq_sum_cramer ω SD.ha h (fun i => by rw [hh]; rfl)
    have : h = dx⁻¹ • (dx • h) := by rw [smul_smul, inv_mul_cancel₀ hdetx, one_smul]
    rw [this, hcrh]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_)
    exact hYmem k ((hfree k).1 hk)
  rw [hWeq]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_) hhmem
  exact hUmem b (Finset.mem_filter.1 hb).2

end Point

end TG

end S45

end Circle
