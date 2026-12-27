import P.QA.CovB
import P.QA.Weights

/-!
# QA/WeightC — the weights of the constant (`lem:w3-weights`, invariance part; w3-second.tex l.349–380)

Functional form. `C k = Ev p (F_u(i)) k` is the constant of a covariant (`Fuchs.covariant_const`), `q` its degree in
the form. For a partition of the three lists into blocks (`rep j` the block of list `j`, equal counts in a block) such
that the torus elements `g^b_θ` (`h_θ = e^{−iθ}(1 + (e^{imθ} − 1) w w*)` on the lists of block `b`, `1` elsewhere) lie
in the monodromy closure `G`:

* `C_sc3`: scalars `(c₁, c₂, c₃)` act on `C` by `(c₁c₂c₃)^q` (tripartite forms);
* `norm_C_Dsel`: `‖C(D^b_λ k)‖ = ‖λ‖^{q n_b / m_b} ‖C k‖` with `D^b_λ = 1 + (λ − 1) w w*` on the lists of block `b`
  (identity theorem from the unit circle, then roots of `λ`);
* `dvd_of_C_ne_zero`: `m_b ∣ q n_b` if `C k ≠ 0`;
* `norm_C_Dall`: `‖C(D_λ k)‖ = ‖λ‖^{q Σ 1/m_i} ‖C k‖`, `D_λ` on all lists.
-/

open Matrix Metric Circle Filter Topology Set Complex
open CirclePlan.Poly (closureUV)

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

local notation "Blk" => Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ

/-- scalars on the three lists -/
def sc3 (c₁ c₂ c₃ : ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := blk3 (c₁ • 1) (c₂ • 1) (c₃ • 1)

theorem sc3_eq (c₁ c₂ c₃ : ℂ) :
    (sc3 c₁ c₂ c₃ : Blk) = diagonal (Sum.elim (fun _ => c₁) (Sum.elim (fun _ => c₂) fun _ => c₃)) := by
  ext a b
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp only [sc3, blk3, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, smul_eq_mul] <;>
    split_ifs <;> simp

theorem transform_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ι → ι → ι → ℂ) (d : ι → ℂ) :
    transform τ (diagonal d) = fun a b c => τ a b c * d a * d b * d c := by
  funext a b c
  simp only [transform, diagonal_apply]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, mul_ite, ite_mul]

theorem transform_smul {ι : Type*} [Fintype ι] (c : ℂ) (τ : ι → ι → ι → ℂ) (G : Matrix ι ι ℂ) :
    transform (c • τ) G = c • transform τ G := by
  funext a b d
  simp only [transform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem transform_altExtend_sc3 (g : Fin m₁ → Fin m₂ → Fin m₃ → ℂ) (c₁ c₂ c₃ : ℂ) :
    transform (altExtend g) (sc3 c₁ c₂ c₃) = (c₁ * c₂ * c₃) • altExtend g := by
  rw [sc3_eq, transform_diagonal]
  funext a b d
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases d with d | d | d <;>
    simp [altExtend] <;> ring

theorem sc3_comm (GA : Matrix (Fin m₁) (Fin m₁) ℂ) (GB : Matrix (Fin m₂) (Fin m₂) ℂ)
    (GC : Matrix (Fin m₃) (Fin m₃) ℂ) (c₁ c₂ c₃ : ℂ) :
    blk3 GA GB GC * sc3 c₁ c₂ c₃ = sc3 c₁ c₂ c₃ * blk3 GA GB GC := by
  simp only [sc3, blk3_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

theorem sig_sc3 (z c₁ c₂ c₃ : ℂ) : transform (sig T z) (sc3 c₁ c₂ c₃) = (c₁ * c₂ * c₃) • sig T z := by
  rw [sig, transform_smul, Trio.tauZ, transform_altExtend_sc3, smul_comm]

theorem Fp_sc3 (FA : MonoFrame T.A.b T.A.e) (FB : MonoFrame T.B.b T.B.e) (FC : MonoFrame T.C.b T.C.e)
    (z c₁ c₂ c₃ : ℂ) : transform (Fp FA FB FC z) (sc3 c₁ c₂ c₃) = (c₁ * c₂ * c₃) • Fp FA FB FC z := by
  rw [Fp, transform_transform, sc3_comm, ← transform_transform, sig_sc3, transform_smul]

variable {κ : Type} [Fintype κ] {p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ}

/-- homogeneity of degree `q` in the form -/
def IsHom (p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ) (q : ℕ) : Prop :=
  ∀ (c : ℂ) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (k : κ → Idx m₁ m₂ m₃ → ℂ),
    Ev p (c • τ) k = c ^ q * Ev p τ k

theorem C_sc3 (hp : IsCovB p) {q : ℕ} (hq : IsHom p q) (FA : MonoFrame T.A.b T.A.e)
    (FB : MonoFrame T.B.b T.B.e) (FC : MonoFrame T.C.b T.C.e) (z c₁ c₂ c₃ : ℂ) (k : κ → Idx m₁ m₂ m₃ → ℂ) :
    Ev p (Fp FA FB FC z) (actK (sc3 c₁ c₂ c₃) k) = (c₁ * c₂ * c₃) ^ q * Ev p (Fp FA FB FC z) k := by
  rw [sc3, ← hp, ← sc3, Fp_sc3, hq]

/-! ### the torus -/

/-- `1 + (λ − 1) w w*` -/
def Dq {m : ℕ} (w : Fin m → ℂ) (lam : ℂ) : Matrix (Fin m) (Fin m) ℂ := 1 + (lam - 1) • QA.outer w w

theorem hθ_eq {m : ℕ} (θ : ℝ) (w : Fin m → ℂ) :
    QA.hθ m θ w = exp (-(θ * I)) • Dq w (exp (m * θ * I)) := rfl

/-- the counts -/
def cnt3 (m₁ m₂ m₃ : ℕ) : Fin 3 → ℕ := ![m₁, m₂, m₃]

/-- the selected unit vectors -/
abbrev wA (T : Trio m₁ m₂ m₃) := sv T.A.b T.A.e
abbrev wB (T : Trio m₁ m₂ m₃) := sv T.B.b T.B.e
abbrev wC (T : Trio m₁ m₂ m₃) := sv T.C.b T.C.e

/-- `D^b_λ`: `Dq` on the lists of block `b` -/
def Dsel (T : Trio m₁ m₂ m₃) (rep : Fin 3 → Fin 3) (b : Fin 3) (lam : ℂ) : Blk :=
  blk3 (if rep 0 = b then Dq (wA T) lam else 1) (if rep 1 = b then Dq (wB T) lam else 1)
    (if rep 2 = b then Dq (wC T) lam else 1)

/-- `g^b_θ` -/
def gTor (T : Trio m₁ m₂ m₃) (rep : Fin 3 → Fin 3) (b : Fin 3) (θ : ℝ) : Blk :=
  blk3 (if rep 0 = b then QA.hθ m₁ θ (wA T) else 1) (if rep 1 = b then QA.hθ m₂ θ (wB T) else 1)
    (if rep 2 = b then QA.hθ m₃ θ (wC T) else 1)

/-- block data with torus elements in the closure -/
structure Torus (T : Trio m₁ m₂ m₃) where
  rep : Fin 3 → Fin 3
  cnt_eq : ∀ j, cnt3 m₁ m₂ m₃ j = cnt3 m₁ m₂ m₃ (rep j)
  mem : ∀ b θ, gTor T rep b θ ∈ closureUV (gU T) (gV T)

/-- number of lists in block `b` -/
def nb (rep : Fin 3 → Fin 3) (b : Fin 3) : ℕ :=
  (if rep 0 = b then 1 else 0) + (if rep 1 = b then 1 else 0) + (if rep 2 = b then 1 else 0)

theorem ite_smul_one {m : ℕ} (P : Prop) [Decidable P] (c : ℂ) (X : Matrix (Fin m) (Fin m) ℂ) :
    (if P then X else 1) = (if P then c else 1) • (if P then c⁻¹ • X else 1) ∨ c = 0 := by
  by_cases hc : c = 0
  · exact Or.inr hc
  · left; split_ifs <;> simp [smul_smul, mul_inv_cancel₀ hc]

theorem Dsel_eq (tor : Torus T) (b : Fin 3) (θ : ℝ) :
    Dsel T tor.rep b (exp (cnt3 m₁ m₂ m₃ b * θ * I)) =
      sc3 (if tor.rep 0 = b then exp (θ * I) else 1) (if tor.rep 1 = b then exp (θ * I) else 1)
        (if tor.rep 2 = b then exp (θ * I) else 1) * gTor T tor.rep b θ := by
  have e1 := tor.cnt_eq 0
  have e2 := tor.cnt_eq 1
  have e3 := tor.cnt_eq 2
  have key : ∀ {m : ℕ} (w : Fin m → ℂ), m = cnt3 m₁ m₂ m₃ b →
      Dq w (exp (cnt3 m₁ m₂ m₃ b * θ * I)) = exp (θ * I) • QA.hθ m θ w := by
    intro m w hm
    rw [hθ_eq, smul_smul, ← Complex.exp_add, ← hm]
    simp
  simp only [Dsel, gTor, sc3, blk3_mul, Matrix.smul_mul, Matrix.one_mul]
  congr 1
  · split_ifs with h
    · exact key _ (by rw [← h]; exact e1)
    · simp
  · split_ifs with h
    · exact key _ (by rw [← h]; exact e2)
    · simp
  · split_ifs with h
    · exact key _ (by rw [← h]; exact e3)
    · simp

/-- `D^b_λ = 1 + (λ − 1) P_b` -/
def Psel (T : Trio m₁ m₂ m₃) (rep : Fin 3 → Fin 3) (b : Fin 3) : Blk :=
  blk3 (if rep 0 = b then QA.outer (wA T) (wA T) else 0) (if rep 1 = b then QA.outer (wB T) (wB T) else 0)
    (if rep 2 = b then QA.outer (wC T) (wC T) else 0)

theorem Dsel_eq_P (rep : Fin 3 → Fin 3) (b : Fin 3) (lam : ℂ) :
    Dsel T rep b lam = 1 + (lam - 1) • Psel T rep b := by
  simp only [Dsel, Psel, Dq, blk3, fromBlocks_smul, smul_zero, ← fromBlocks_one, fromBlocks_add, add_zero]
  congr 2 <;> split_ifs <;> simp

theorem Dsel_one (rep : Fin 3 → Fin 3) (b : Fin 3) : Dsel T rep b 1 = 1 := by
  rw [Dsel_eq_P, sub_self, zero_smul, add_zero]

variable (FA : MonoFrame T.A.b T.A.e) (FB : MonoFrame T.B.b T.B.e) (FC : MonoFrame T.C.b T.C.e)

/-- the constant -/
abbrev Cv (p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ) (FA : MonoFrame T.A.b T.A.e)
    (FB : MonoFrame T.B.b T.B.e) (FC : MonoFrame T.C.b T.C.e) (k : κ → Idx m₁ m₂ m₃ → ℂ) : ℂ :=
  Ev p (Fp FA FB FC I) k

variable {FA FB FC}

theorem C_torus (hp : IsCovB p) {q : ℕ} (hq : IsHom p q) (tor : Torus T)
    (hG : ∀ g ∈ closureUV (gU T) (gV T), ∀ k, Cv p FA FB FC (actK g k) = Cv p FA FB FC k)
    (b : Fin 3) (θ : ℝ) (k : κ → Idx m₁ m₂ m₃ → ℂ) :
    Cv p FA FB FC (actK (Dsel T tor.rep b (exp (cnt3 m₁ m₂ m₃ b * θ * I))) k) =
      exp (θ * I) ^ (q * nb tor.rep b) * Cv p FA FB FC k := by
  rw [Dsel_eq, actK_mul]
  show Ev p (Fp FA FB FC I) _ = _
  rw [C_sc3 hp hq]
  change _ * Cv p FA FB FC _ = _
  rw [hG _ (tor.mem b θ)]
  congr 1
  rw [pow_mul']
  congr 1
  simp only [nb]
  split_ifs <;> simp [pow_add] <;> ring

theorem differentiable_C_Dsel (rep : Fin 3 → Fin 3) (b : Fin 3) (m : ℕ) (k : κ → Idx m₁ m₂ m₃ → ℂ) :
    Differentiable ℂ fun μ : ℂ => Cv p FA FB FC (actK (Dsel T rep b (μ ^ m)) k) := by
  intro μ
  refine differentiableAt_aeval p fun i => ?_
  rcases i with t | c
  · exact differentiableAt_const _
  · simp only [Sum.elim_inr, actK, Dsel_eq_P, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    fun_prop

theorem tendsto_exp_I : Tendsto (fun θ : ℝ => exp (θ * I)) (𝓝[≠] 0) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Continuous fun θ : ℝ => exp (θ * I) := by fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    simpa using this
  · have hpi := Real.pi_pos
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show -(2 * Real.pi) < 0 by linarith)
      (show (0 : ℝ) < 2 * Real.pi by linarith)), self_mem_nhdsWithin] with θ hθ hθ0
    intro h
    obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
    have h1 : (θ : ℝ) = n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simpa using this
    have hθ0' : θ ≠ 0 := hθ0
    rcases lt_trichotomy n 0 with hn0 | rfl | hn0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr hn0
      nlinarith [hθ.1]
    · simp at h1; exact hθ0' h1
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      nlinarith [hθ.2]

/-- **the identity on all of `ℂ`** -/
theorem C_Dsel_pow (hp : IsCovB p) {q : ℕ} (hq : IsHom p q) (tor : Torus T)
    (hG : ∀ g ∈ closureUV (gU T) (gV T), ∀ k, Cv p FA FB FC (actK g k) = Cv p FA FB FC k)
    (b : Fin 3) (k : κ → Idx m₁ m₂ m₃ → ℂ) (μ : ℂ) :
    Cv p FA FB FC (actK (Dsel T tor.rep b (μ ^ cnt3 m₁ m₂ m₃ b)) k) =
      μ ^ (q * nb tor.rep b) * Cv p FA FB FC k := by
  set f : ℂ → ℂ := fun μ => Cv p FA FB FC (actK (Dsel T tor.rep b (μ ^ cnt3 m₁ m₂ m₃ b)) k) -
    μ ^ (q * nb tor.rep b) * Cv p FA FB FC k
  have hf : AnalyticOnNhd ℂ f univ := by
    refine (DifferentiableOn.analyticOnNhd ?_ isOpen_univ)
    exact ((differentiable_C_Dsel tor.rep b _ k).sub (by fun_prop)).differentiableOn
  have hz : ∀ θ : ℝ, f (exp (θ * I)) = 0 := by
    intro θ
    simp only [f]
    rw [← Complex.exp_nat_mul, show (cnt3 m₁ m₂ m₃ b : ℂ) * (θ * I) = cnt3 m₁ m₂ m₃ b * θ * I by ring,
      C_torus hp hq tor hG, sub_self]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = 0 :=
    tendsto_exp_I.frequently (Eventually.of_forall hz).frequently
  have := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 1) hfreq
    (mem_univ μ)
  exact sub_eq_zero.mp this

theorem cnt3_pos (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (b : Fin 3) : 0 < cnt3 m₁ m₂ m₃ b := by
  fin_cases b <;> simpa [cnt3]

/-- **the norm identity for one block** -/
theorem norm_C_Dsel (hp : IsCovB p) {q : ℕ} (hq : IsHom p q) (tor : Torus T)
    (hG : ∀ g ∈ closureUV (gU T) (gV T), ∀ k, Cv p FA FB FC (actK g k) = Cv p FA FB FC k)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (b : Fin 3) (k : κ → Idx m₁ m₂ m₃ → ℂ) (lam : ℂ) :
    ‖Cv p FA FB FC (actK (Dsel T tor.rep b lam) k)‖ =
      ‖lam‖ ^ ((q * nb tor.rep b : ℕ) / (cnt3 m₁ m₂ m₃ b : ℝ)) * ‖Cv p FA FB FC k‖ := by
  have hm := cnt3_pos h₁ h₂ h₃ b
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq lam hm
  rw [← hμ, C_Dsel_pow hp hq tor hG, norm_mul, norm_pow, norm_pow]
  congr 1
  rw [← Real.rpow_natCast ‖μ‖ (cnt3 m₁ m₂ m₃ b), ← Real.rpow_mul (norm_nonneg _),
    ← Real.rpow_natCast ‖μ‖ (q * nb tor.rep b)]
  congr 1
  have : (cnt3 m₁ m₂ m₃ b : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

/-- **integrality** -/
theorem dvd_of_C_ne_zero (hp : IsCovB p) {q : ℕ} (hq : IsHom p q) (tor : Torus T)
    (hG : ∀ g ∈ closureUV (gU T) (gV T), ∀ k, Cv p FA FB FC (actK g k) = Cv p FA FB FC k)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (b : Fin 3) {k : κ → Idx m₁ m₂ m₃ → ℂ}
    (hk : Cv p FA FB FC k ≠ 0) : cnt3 m₁ m₂ m₃ b ∣ q * nb tor.rep b := by
  have hm := cnt3_pos h₁ h₂ h₃ b
  have hprim := Complex.isPrimitiveRoot_exp (cnt3 m₁ m₂ m₃ b) hm.ne'
  have h := C_Dsel_pow hp hq tor hG b k (exp (2 * Real.pi * I / cnt3 m₁ m₂ m₃ b))
  rw [hprim.pow_eq_one, Dsel_one, actK_one] at h
  have h2 : exp (2 * Real.pi * I / cnt3 m₁ m₂ m₃ b) ^ (q * nb tor.rep b) = 1 := by
    have := mul_right_cancel₀ hk (h.symm.trans (one_mul _).symm)
    exact this
  exact (hprim.pow_eq_one_iff_dvd _).mp h2

/-- `D_λ` on all lists -/
def Dall (T : Trio m₁ m₂ m₃) (lam : ℂ) : Blk := blk3 (Dq (wA T) lam) (Dq (wB T) lam) (Dq (wC T) lam)

theorem Dall_eq (rep : Fin 3 → Fin 3) (lam : ℂ) :
    Dall T lam = Dsel T rep 0 lam * Dsel T rep 1 lam * Dsel T rep 2 lam := by
  simp only [Dall, Dsel, blk3_mul]
  congr 1
  · rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) (rep 0) with h | h | h <;> simp [h]
  · rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) (rep 1) with h | h | h <;> simp [h]
  · rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) (rep 2) with h | h | h <;> simp [h]

theorem sum_nb (tor : Torus T) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    ∑ b : Fin 3, (nb tor.rep b : ℝ) / cnt3 m₁ m₂ m₃ b = 1 / m₁ + 1 / m₂ + 1 / m₃ := by
  have e := tor.cnt_eq
  simp only [Fin.sum_univ_three, nb]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp only [cnt3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at e0 e1 e2
  rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) (tor.rep 0) with h0 | h0 | h0 <;>
  rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) (tor.rep 1) with h1 | h1 | h1 <;>
  rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) (tor.rep 2) with h2 | h2 | h2 <;>
  simp only [h0, h1, h2] at e0 e1 e2 ⊢ <;>
  simp [cnt3] at e0 e1 e2 ⊢ <;> subst_vars <;> ring

/-- **the norm identity for all lists** -/
theorem norm_C_Dall (hp : IsCovB p) {q : ℕ} (hq : IsHom p q) (tor : Torus T)
    (hG : ∀ g ∈ closureUV (gU T) (gV T), ∀ k, Cv p FA FB FC (actK g k) = Cv p FA FB FC k)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (k : κ → Idx m₁ m₂ m₃ → ℂ) (lam : ℂ) (hlam : lam ≠ 0) :
    ‖Cv p FA FB FC (actK (Dall T lam) k)‖ =
      ‖lam‖ ^ ((q : ℝ) * (1 / m₁ + 1 / m₂ + 1 / m₃)) * ‖Cv p FA FB FC k‖ := by
  have hn : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  rw [Dall_eq tor.rep, actK_mul, actK_mul, norm_C_Dsel hp hq tor hG h₁ h₂ h₃,
    norm_C_Dsel hp hq tor hG h₁ h₂ h₃, norm_C_Dsel hp hq tor hG h₁ h₂ h₃, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add hn, ← Real.rpow_add hn, ← sum_nb tor h₁ h₂ h₃, Fin.sum_univ_three]
  congr 2
  push_cast
  ring

end Fuchs
