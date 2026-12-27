import P.S45.TriMain
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# S45/TriConst — the constituents of `U` and of `V₀` (`prop:w2-tri`, part (ii), `eq:w2-std`)

`w2-a7.tex` l.133–195. For `the specialization argument`'s proof of `eq:w2-isoU` (part (iii)): `IsoU` is NOT used here, nor are
(Q1)–(Q3). The core is `cycle_vec`: explicit vectors `v → w → u → v` in any nonzero space on which `C` is
injective and the `A_i` are nilpotent.
-/

namespace Circle.S45.Tri

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

set_option linter.unusedSectionVars false

section Vec

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] {N : Fin 3 → End ℂ M}

/-- a nonzero stable subspace contains a nonzero vector killed by a (pointwise on it) nilpotent operator -/
theorem exists_ker (P : Submodule ℂ M) (T : End ℂ M) (hP : ∀ x ∈ P, T x ∈ P)
    (hT : ∀ x ∈ P, ∃ n : ℕ, (T ^ n) x = 0) {x : M} (hx : x ∈ P) (h0 : x ≠ 0) :
    ∃ y ∈ P, y ≠ 0 ∧ T y = 0 := by
  classical
  have hs := Nat.find_spec (hT x hx)
  set n := Nat.find (hT x hx) with hn
  have hpos : n ≠ 0 := fun h => h0 (by rw [h] at hs; simpa using hs)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hst : ∀ k : ℕ, (T ^ k) x ∈ P := fun k => by
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hP _ ih
  refine ⟨(T ^ m) x, hst m, fun h => Nat.find_min (hT x hx) (m := m) (by omega) h, ?_⟩
  rw [← mul_apply_eq_comp, ← pow_succ', ← Nat.succ_eq_add_one, ← hm]; exact hs

theorem oth : ∀ i j l m : Fin 3, i ≠ j → i ≠ l → j ≠ l → m ≠ i → m = j ∨ m = l := by decide
theorem ne1 : ∀ i : Fin 3, i + 1 ≠ i := by decide
theorem ne2 : ∀ i : Fin 3, i + 2 ≠ i := by decide

/-- `[N_i,X_i] = 2[B_{i+1},B_{i+2}]` -/
theorem N_XX (h : Rel N) (i : Fin 3) :
    N i * XX N i - XX N i * N i = (2 : ℂ) • (brk N (i + 1) * brk N (i + 2) - brk N (i + 2) * brk N (i + 1)) := by
  have h1 := A0_hh (K := ℂ) (A := N) (x := N) i
  have h2 := B_yy (K := ℂ) h.serre (lev_A h.serre) (i + 1)
  rw [f11, f12] at h2
  have h3 : nx ℂ N N i = -⁅yy N N (i + 1), yy N N (i + 2)⁆ := by rw [h2, neg_neg]
  rw [h3, smul_neg, neg_smul, neg_neg] at h1
  exact h1

/-- **the three vectors of a cycle** -/
theorem cycle_vec (h : Rel N) (hn : ∀ i, IsNilpotent (N i)) {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) {ε : ℂ} (hε : ε * ε = 1)
    (ei : ∀ x, brk N i x = ε • (N j (N l x) - N l (N j x))) (ej : ∀ x, brk N j x = ε • (N l (N i x) - N i (N l x)))
    (el : ∀ x, brk N l x = ε • (N i (N j x) - N j (N i x)))
    (hF : ∀ x, CC (brk N) i j l x = 0 → x = 0) {x₀ : M} (hx₀ : x₀ ≠ 0) :
    ∃ v w u : M, ∃ μ : ℂ, μ ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ u ≠ 0 ∧
      N j v = w ∧ N l v = 0 ∧ N i v = 0 ∧ N l w = -ε • u ∧ N j w = 0 ∧ N i w = 0 ∧
      N i u = μ • v ∧ N j u = 0 ∧ N l u = 0 := by
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  set F := CC (brk N) i j l with hFd
  have hFs : Function.Surjective F := LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero F).2 hF)
  -- commutations and words, applied
  have c : ∀ a b, a ≠ b → ∀ x, N a (brk N b x) = brk N b (N a x) := fun a b hab x =>
    LinearMap.congr_fun (h.comm a b hab) x
  have w1 : ∀ a b, a ≠ b → ∀ x, brk N a (brk N a (brk N b x)) = 0 := fun a b hab x =>
    LinearMap.congr_fun (h.w1 a b hab) x
  have w3 : ∀ a b, a ≠ b → ∀ x, brk N a (brk N b (brk N a x)) = 0 := fun a b hab x =>
    LinearMap.congr_fun (h.w3 a b hab) x
  have FN : ∀ m x, F (N m x) = N m (F x) := fun m x => by
    have : ∀ m, N m * F = F * N m := by
      rcases CC_cases (A := N) hij hil hjl with h' | h' <;> rw [hFd, h']
      exacts [Cp_A h, Cm_A h]
    exact (LinearMap.congr_fun (this m) x).symm
  have FB : ∀ m x, F (brk N m x) = brk N m (F x) := fun m x => by
    have := comm_brk (T := F) (fun m => LinearMap.ext fun x => (FN m x).symm) m
    exact (LinearMap.congr_fun this x).symm
  have Fi : ∀ x, F (brk N i x) = brk N i (brk N j (brk N l (brk N i x))) := fun x =>
    LinearMap.congr_fun (CC_B h hij hil) x
  have Fj : ∀ x, F (brk N j x) = brk N j (brk N l (brk N i (brk N j x))) := fun x => by
    have := LinearMap.congr_fun (CC_B h hjl hij.symm) x; rw [CC_rot] at this; exact this
  have Fl : ∀ x, F (brk N l x) = brk N l (brk N i (brk N j (brk N l x))) := fun x => by
    have := LinearMap.congr_fun (CC_B h hil.symm hjl.symm) x; rw [CC_rot, CC_rot] at this; exact this
  have sur : ∀ T : End ℂ M, (∀ x, T (F x) = 0) → ∀ x, T x = 0 := fun T hT x => by
    obtain ⟨y, rfl⟩ := hFs x; exact hT y
  have il0 : ∀ x, brk N i (brk N l x) = 0 := sur (brk N i * brk N l) fun x => by
    rw [mul_apply_eq_comp, ← FB, Fl, w3 i l hil]
  have lj0 : ∀ x, brk N l (brk N j x) = 0 := sur (brk N l * brk N j) fun x => by
    rw [mul_apply_eq_comp, ← FB, Fj, w3 l j hjl.symm]
  have ji0 : ∀ x, brk N j (brk N i x) = 0 := sur (brk N j * brk N i) fun x => by
    rw [mul_apply_eq_comp, ← FB, Fi, w3 j i hij.symm]
  have ii0 : ∀ x, brk N i (brk N i x) = 0 := sur (brk N i * brk N i) fun x => by
    rw [mul_apply_eq_comp, ← FB, Fi, w1 i j hij]
  have jj0 : ∀ x, brk N j (brk N j x) = 0 := sur (brk N j * brk N j) fun x => by
    rw [mul_apply_eq_comp, ← FB, Fj, w1 j l hjl]
  have Fdef : ∀ x, F x = brk N i (brk N j (brk N l x)) + brk N j (brk N l (brk N i x))
      + brk N l (brk N i (brk N j x)) := fun x => rfl
  have inj3 : ∀ x, brk N i x = 0 → brk N j x = 0 → brk N l x = 0 → x = 0 := fun x hi hj hl => by
    refine hF x ?_; rw [Fdef, hi, hj, hl]; simp
  have npt : ∀ m x, ∃ n : ℕ, (N m ^ n) x = 0 := fun m x => by
    obtain ⟨n, hn⟩ := hn m; exact ⟨n, by rw [hn]; rfl⟩
  -- `K₀ = ker B_j ∩ ker B_l = im B_j`
  let K0 : Submodule ℂ M := LinearMap.ker (brk N j) ⊓ LinearMap.ker (brk N l)
  have mK0 : ∀ x, x ∈ K0 ↔ brk N j x = 0 ∧ brk N l x = 0 := fun x => Iff.rfl
  have hK0N : ∀ x ∈ K0, N l x ∈ K0 := fun x hx => by
    obtain ⟨h1, h2⟩ := (mK0 x).1 hx
    obtain ⟨y, rfl⟩ := hFs x
    have h2' : brk N l y = 0 := hF _ (by rw [FB, h2])
    have h1' : brk N j y = 0 := hF _ (by rw [FB, h1])
    have : F y = brk N j (brk N l (brk N i y)) := by rw [Fdef, h1', h2']; simp
    rw [this, c l j hjl.symm]
    exact (mK0 _).2 ⟨jj0 _, lj0 _⟩
  have hK0i : ∀ x ∈ K0, N i x ∈ K0 := fun x hx => by
    obtain ⟨h1, h2⟩ := (mK0 x).1 hx
    exact (mK0 _).2 ⟨by rw [← c i j hij, h1, map_zero], by rw [← c i l hil, h2, map_zero]⟩
  have hex0 : ∃ x ∈ K0, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hj : ∀ x, brk N j x = 0 := fun x => hcon _ ((mK0 _).2 ⟨jj0 x, lj0 x⟩)
    exact hx₀ (hF _ (by rw [Fdef]; simp [hj]))
  obtain ⟨x0, hx0, hx0'⟩ := hex0
  obtain ⟨x1, hx1, hx1', hx1l⟩ := exists_ker K0 (N l) hK0N (fun x _ => npt l x) hx0 hx0'
  let K1 : Submodule ℂ M := K0 ⊓ LinearMap.ker (N l)
  have comm_li : ∀ x, brk N j x = 0 → N l (N i x) = N i (N l x) := fun x hx => by
    have := ej x
    rw [hx, eq_comm, smul_eq_zero, sub_eq_zero] at this
    exact this.resolve_left hε0
  obtain ⟨x2, hx2, hx2', hx2i⟩ := exists_ker K1 (N i) (fun x hx => ⟨hK0i x hx.1, by
    change N l (N i x) = 0
    rw [comm_li x hx.1.1, (LinearMap.mem_ker.1 hx.2), map_zero]⟩) (fun x _ => npt i x)
    (x := x1) ⟨hx1, hx1l⟩ hx1'
  let K2 : Submodule ℂ M := K1 ⊓ LinearMap.ker (N i)
  have mK2 : ∀ x, x ∈ K2 ↔ brk N j x = 0 ∧ brk N l x = 0 ∧ N l x = 0 ∧ N i x = 0 := fun x =>
    ⟨fun hx => ⟨hx.1.1.1, hx.1.1.2, hx.1.2, hx.2⟩, fun hx => ⟨⟨⟨hx.1, hx.2.1⟩, hx.2.2.1⟩, hx.2.2.2⟩⟩
  -- `B_l N_i B_i v = 0`
  have key1 : ∀ x ∈ K2, brk N l (N i (brk N i x)) = 0 := fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := (mK2 x).1 hx
    have e := LinearMap.congr_fun (K_rel h hij hil hjl) x
    simp only [XX, LinearMap.sub_apply, mul_apply_eq_comp, map_sub, h1, h2, h4, map_zero, lj0, sub_zero] at e
    exact e
  have swap_jl : ∀ x, N l (N j x) = N j (N l x) - ε • brk N i x := fun x => by
    rw [ei, smul_smul, hε, one_smul]; abel
  have swap_ij : ∀ x, N i (N j x) = N j (N i x) + ε • brk N l x := fun x => by
    rw [el, smul_smul, hε, one_smul]; abel
  let P : End ℂ M := brk N j * brk N l * N j * brk N i
  have Pdef : ∀ x, P x = brk N j (brk N l (N j (brk N i x))) := fun x => rfl
  have BP : ∀ x, brk N i (P x) = F (N j (brk N i x)) := fun x => by
    rw [Pdef, c j i hij.symm, ← Fi]
  have injK0 : ∀ x ∈ K0, brk N i x = 0 → x = 0 := fun x hx hi => inj3 x hi hx.1 hx.2
  have hP0 : ∀ x, P x ∈ K0 := fun x => (mK0 _).2 ⟨jj0 _, lj0 _⟩
  have hP2 : ∀ x ∈ K2, P x ∈ K2 := fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := (mK2 x).1 hx
    refine (mK2 _).2 ⟨(hP0 x).1, (hP0 x).2, injK0 _ (hK0N _ (hP0 x)) ?_, ?_⟩
    · rw [← c l i hil.symm, BP, ← FN, swap_jl, c l i hil.symm, h3, ii0]; simp
    · rw [Pdef, c i j hij, c i l hil, swap_ij, map_add, ← c j l hjl, key1 x hx, map_smul, w1 l i hil.symm]
      simp
  have hPn : ∀ x ∈ K2, ∃ n : ℕ, (P ^ n) x = 0 := fun x hx => by
    obtain ⟨n, hn⟩ := npt j (brk N i x)
    have e : ∀ k : ℕ, brk N i ((P ^ k) x) = (F ^ k) ((N j ^ k) (brk N i x)) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have hc : ∀ k y, N j ((F ^ k) y) = (F ^ k) (N j y) := fun k y => by
          have : Commute (N j) F := LinearMap.ext fun x => (FN j x).symm
          exact LinearMap.congr_fun (this.pow_right k).eq y
        rw [pow_succ', mul_apply_eq_comp, BP, ih, hc, pow_succ' F, pow_succ' (N j)]; rfl
    have hst : ∀ k : ℕ, (P ^ k) x ∈ K2 := fun k => by
      induction k with
      | zero => simpa using hx
      | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hP2 _ ih
    exact ⟨n, injK0 _ (hst n).1.1 (by rw [e, hn, map_zero])⟩
  obtain ⟨x3, hx3, hx3', hx3P⟩ := exists_ker K2 P hP2 hPn (x := x2) ⟨hx2, hx2i⟩ hx2'
  let K3 : Submodule ℂ M := K2 ⊓ LinearMap.ker (brk N i * N j)
  have hx3m : x3 ∈ K3 := ⟨hx3, by
    change brk N i (N j x3) = 0
    rw [← c j i hij.symm]
    exact hF _ (by rw [← BP, hx3P, map_zero])⟩
  have hθ : ∀ x ∈ K3, (N i * brk N i) x ∈ K3 := fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := (mK2 x).1 hx.1
    have h5 : N j (brk N i x) = 0 := by rw [c j i hij.symm]; exact hx.2
    refine ⟨(mK2 _).2 ⟨?_, key1 x hx.1, ?_, ?_⟩, ?_⟩
    · rw [mul_apply_eq_comp, ← c i j hij, ji0, map_zero]
    · rw [mul_apply_eq_comp, comm_li _ (ji0 x), c l i hil.symm, h3, map_zero, map_zero]
    · have e := LinearMap.congr_fun (N_XX h i) x
      have hz : (brk N (i + 1) * brk N (i + 2) - brk N (i + 2) * brk N (i + 1)) x = 0 := by
        have : ∀ m, m ≠ i → brk N m x = 0 := fun m hm => by
          have : m = j ∨ m = l := oth i j l m hij hil hjl hm
          rcases this with rfl | rfl <;> assumption
        rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, this _ (ne1 i),
          this _ (ne2 i), map_zero, map_zero, sub_zero]
      rw [LinearMap.smul_apply, hz, smul_zero] at e
      simp only [XX, LinearMap.sub_apply, mul_apply_eq_comp, h4, map_zero, sub_zero] at e
      exact e
    · have e := swap_ij (brk N i x)
      rw [h5, map_zero] at e
      change brk N i (N j (N i (brk N i x))) = 0
      rw [eq_neg_of_add_eq_zero_left e.symm, map_neg,
        map_smul, il0, smul_zero, neg_zero]
  have : Nontrivial K3 := ⟨⟨x3, hx3m⟩, 0, fun e => hx3' (congrArg Subtype.val e)⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((N i * brk N i).restrict hθ)
  obtain ⟨⟨v, hv⟩, hvμ, hv0⟩ := hμ.exists_hasEigenvector
  have hv0 : v ≠ 0 := fun e => hv0 (Subtype.ext e)
  have hvμ : N i (brk N i v) = μ • v := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hvμ)
  obtain ⟨h1, h2, h3, h4⟩ := (mK2 v).1 hv.1
  have h5 : N j (brk N i v) = 0 := by rw [c j i hij.symm]; exact hv.2
  have hu0 : brk N i v ≠ 0 := fun e => hv0 (inj3 v e h1 h2)
  have hl0 : brk N l (brk N i v) ≠ 0 := fun e => hu0 (inj3 _ (ii0 v) (ji0 v) e)
  have hlu : brk N l (brk N i v) = -(ε * μ) • N j v := by
    rw [el, h5, hvμ, map_zero, zero_sub, map_smul, smul_neg, smul_smul, neg_smul]
  have hμ0 : μ ≠ 0 := fun e => hl0 (by rw [hlu, e]; simp)
  have hw0 : N j v ≠ 0 := fun e => hl0 (by rw [hlu, e, smul_zero])
  refine ⟨v, N j v, brk N i v, μ, hμ0, hv0, hw0, hu0, rfl, h3, h4, ?_, ?_, ?_, hvμ, h5, ?_⟩
  · rw [swap_jl, h3, map_zero, zero_sub, neg_smul]
  · have e : N j (brk N l (brk N i v)) = 0 := by rw [c j l hjl, h5, map_zero]
    rw [hlu, map_smul] at e
    exact (smul_eq_zero.1 e).resolve_left (neg_ne_zero.2 (mul_ne_zero hε0 hμ0))
  · rw [swap_ij, h4, h2]; simp
  · rw [c l i hil.symm, h3, map_zero]

/-! ### the two models -/

/-- the matrices `E₁₂, E₂₃, cE₃₁` of `eq:w2-std` -/
def stdE (c : ℂ) : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0], !![0, 0, 0; 0, 0, 0; c, 0, 0]]

/-- the dual case: `-X^T` -/
def dualE (c : ℂ) (m : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := -(stdE c m).transpose

theorem stdE_cube (c : ℂ) (a : Fin 3 → ℂ) : (∑ m, a m • stdE c m) ^ 3 = (c * a 0 * a 1 * a 2) • 1 := by
  rw [pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stdE, Fin.sum_univ_three, Matrix.mul_apply] <;> ring

theorem dualE_cube (c : ℂ) (a : Fin 3 → ℂ) : (∑ m, a m • dualE c m) ^ 3 = (-(c * a 0 * a 1 * a 2)) • 1 := by
  have : ∑ m, a m • dualE c m = -(∑ m, a m • stdE c m).transpose := by
    simp only [dualE, smul_neg, Finset.sum_neg_distrib, Matrix.transpose_sum, Matrix.transpose_smul]
  rw [this, Odd.neg_pow (by decide), ← Matrix.transpose_pow, stdE_cube, Matrix.transpose_smul,
    Matrix.transpose_one, neg_smul]

/-- `A_m = χ_m + E_m` in the basis `b` -/
def Model (A : Fin 3 → End ℂ M) (χ : Fin 3 → ℂ) (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (b : Basis (Fin 3) ℂ M) : Prop :=
  ∀ m k, A m (b k) = χ m • b k + ∑ r, E m r k • b r

theorem Model.cube {A : Fin 3 → End ℂ M} {χ : Fin 3 → ℂ} {E : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    {b : Basis (Fin 3) ℂ M} (h : Model A χ E b) (a : Fin 3 → ℂ) {γ : ℂ}
    (hE : (∑ m, a m • E m) ^ 3 = γ • 1) :
    (∑ m, a m • A m - (∑ m, a m * χ m) • (1 : End ℂ M)) ^ 3 = γ • (1 : End ℂ M) := by
  have e : ∀ m, A m - χ m • (1 : End ℂ M) = Matrix.toLinAlgEquiv b (E m) := fun m => b.ext fun k => by
    rw [LinearMap.sub_apply, h m k, Matrix.toLinAlgEquiv_self]; simp
  have e2 : ∑ m, a m • A m - (∑ m, a m * χ m) • (1 : End ℂ M) = Matrix.toLinAlgEquiv b (∑ m, a m • E m) := by
    simp only [map_sum, map_smul, ← e, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul]
  rw [e2, ← map_pow, hE, map_smul, map_one]

/-! ### simple modules -/

/-- stable under all operators -/
def Stab (A : Fin 3 → End ℂ M) (Z : Set (End ℂ M)) (P : Submodule ℂ M) : Prop :=
  (∀ i, ∀ x ∈ P, A i x ∈ P) ∧ ∀ z ∈ Z, ∀ x ∈ P, z x ∈ P

variable {A : Fin 3 → End ℂ M} {Z : Set (End ℂ M)}

theorem brk_shift (χ : Fin 3 → ℂ) (i : Fin 3) :
    brk (fun i => A i - χ i • (1 : End ℂ M)) i = brk A i := by
  simp only [brk, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub, smul_smul,
    mul_comm (χ (i + 1))]
  abel

theorem Rel.shift (h : Rel A) (χ : Fin 3 → ℂ) : Rel (fun i => A i - χ i • (1 : End ℂ M)) := by
  have hl : ∀ i (y : End ℂ M), ⁅A i - χ i • (1 : End ℂ M), y⁆ = ⁅A i, y⁆ := fun i y => by
    simp [Ring.lie_def, sub_mul, mul_sub]
  have hr : ∀ i (y : End ℂ M), ⁅y, A i - χ i • (1 : End ℂ M)⁆ = ⁅y, A i⁆ := fun i y => by
    simp [Ring.lie_def, sub_mul, mul_sub]
  refine ⟨fun i j => ?_, fun i j hij => ?_, ?_, ?_, ?_⟩
  · simp only [hl, hr]; exact h.serre i j
  · rw [brk_shift]; simp only [sub_mul, mul_sub, h.comm i j hij, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  all_goals intro i j hij; simp only [brk_shift]
  exacts [h.w1 i j hij, h.w2 i j hij, h.w3 i j hij]

theorem CC_shift (χ : Fin 3 → ℂ) (i j l : Fin 3) :
    CC (brk fun i => A i - χ i • (1 : End ℂ M)) i j l = CC (brk A) i j l := by
  simp only [CC, brk_shift]

/-- if `[N,[N,T]] = 0`, `T` preserves the generalized kernel of `N` -/
theorem genker {S T : End ℂ M} (h : ⁅S, ⁅S, T⁆⁆ = 0) {x : M} (hx : ∃ n : ℕ, (S ^ n) x = 0) :
    ∃ n : ℕ, (S ^ n) (T x) = 0 := by
  obtain ⟨n, hn⟩ := hx
  have hc : ∀ k : ℕ, ⁅S, T⁆ * S ^ k = S ^ k * ⁅S, T⁆ := fun k => by
    rw [Ring.lie_def S ⁅S, T⁆, sub_eq_zero] at h
    exact ((show Commute S ⁅S, T⁆ from h).pow_left k).eq.symm
  have e : ∀ k : ℕ, S ^ (k + 1) * T = T * S ^ (k + 1) + ((k + 1 : ℕ) : ℂ) • (⁅S, T⁆ * S ^ k) := fun k => by
    induction k with
    | zero => simp [Ring.lie_def]
    | succ k ih =>
      have h1 : S * T = T * S + ⁅S, T⁆ := by rw [Ring.lie_def]; abel
      rw [pow_succ' S (k + 1), mul_assoc, ih, mul_add, ← mul_assoc, h1, add_mul, mul_smul_comm, hc k, ← mul_assoc,
        ← pow_succ', ← hc (k + 1), mul_assoc T, ← pow_succ', Nat.cast_succ (k + 1), add_smul, one_smul]
      abel
  refine ⟨n + 1, ?_⟩
  have := LinearMap.congr_fun (e n) x
  rw [mul_apply_eq_comp] at this
  rw [this, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, pow_succ',
    mul_apply_eq_comp, hn]
  simp

variable (h : Rel A) (hZA : ∀ z ∈ Z, ∀ i, z * A i = A i * z) (hZZ : ∀ z ∈ Z, ∀ z' ∈ Z, z * z' = z' * z)
  (hs : ∀ P : Submodule ℂ M, Stab A Z P → P = ⊥ ∨ P = ⊤) [Nontrivial M]

include hZA hZZ hs in
/-- Schur: `Z` acts by scalars -/
theorem Z_scalar : ∃ ψ : End ℂ M → ℂ, ∀ z ∈ Z, z = ψ z • (1 : End ℂ M) := by
  have : ∀ z ∈ Z, ∃ c : ℂ, z = c • (1 : End ℂ M) := fun z hz => by
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue z
    refine ⟨c, LinearMap.ext fun x => ?_⟩
    have key : ∀ T : End ℂ M, z * T = T * z → ∀ x ∈ Module.End.eigenspace z c, T x ∈ Module.End.eigenspace z c :=
      fun T hT x hx => by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        rw [← mul_apply_eq_comp, hT, mul_apply_eq_comp, hx, map_smul]
    rcases hs (Module.End.eigenspace z c) ⟨fun i => key _ (hZA z hz i), fun z' hz' => key _ (hZZ z hz z' hz')⟩
      with h | h
    · exact absurd h hc
    · have : x ∈ Module.End.eigenspace z c := by rw [h]; trivial
      simpa using Module.End.mem_eigenspace_iff.1 this
  choose! ψ hψ using this
  exact ⟨ψ, hψ⟩

include h hZA hs in
/-- each `A_i` is a scalar plus a nilpotent operator -/
theorem A_scalar_nil : ∃ χ : Fin 3 → ℂ, ∀ i, IsNilpotent (A i - χ i • (1 : End ℂ M)) := by
  have : ∀ i, ∃ c : ℂ, IsNilpotent (A i - c • (1 : End ℂ M)) := fun i => by
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (A i)
    refine ⟨c, ?_⟩
    set S := A i - c • (1 : End ℂ M) with hS
    let P : Submodule ℂ M := ⨆ k : ℕ, LinearMap.ker (S ^ k)
    have mP : ∀ x, x ∈ P ↔ ∃ k : ℕ, (S ^ k) x = 0 := fun x => by
      rw [Submodule.mem_iSup_of_directed]
      · rfl
      · exact (monotone_nat_of_le_succ fun k v hv => by
          rw [LinearMap.mem_ker] at hv ⊢; rw [pow_succ', mul_apply_eq_comp, hv, map_zero]).directed_le
    have key : ∀ T : End ℂ M, ⁅S, ⁅S, T⁆⁆ = 0 → ∀ x ∈ P, T x ∈ P := fun T hT x hx =>
      (mP _).2 (genker hT ((mP _).1 hx))
    have hl : ∀ y : End ℂ M, ⁅S, y⁆ = ⁅A i, y⁆ := fun y => by simp [hS, Ring.lie_def, sub_mul, mul_sub]
    have hP : P = ⊤ := by
      refine (hs P ⟨fun j => key _ (by rw [hl, hl]; exact h.serre i j), fun z hz => key _ (by
        rw [hl z, Ring.lie_def (A i), hZA z hz, sub_self, lie_zero])⟩).resolve_left fun hb => ?_
      obtain ⟨x, hx, hx0⟩ := hc.exists_hasEigenvector
      have : x ∈ P := (mP x).2 ⟨1, by
        rw [pow_one, hS, LinearMap.sub_apply, Module.End.mem_eigenspace_iff.1 hx]; simp⟩
      rw [hb, Submodule.mem_bot] at this
      exact hx0 this
    exact Module.End.isNilpotent_iff_of_finite.2 fun x => (mP x).1 (by rw [hP]; trivial)
  choose χ hχ using this
  exact ⟨χ, hχ⟩

include hZA in
theorem ker_stab {T : End ℂ M} (hT : ∀ i, A i * T = T * A i) (hT' : ∀ z ∈ Z, z * T = T * z) :
    Stab A Z (LinearMap.ker T) :=
  ⟨fun i x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [← mul_apply_eq_comp, ← hT, mul_apply_eq_comp, hx, map_zero],
   fun z hz x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [← mul_apply_eq_comp, ← hT' z hz, mul_apply_eq_comp, hx, map_zero]⟩

include hZA in
omit [Nontrivial M] in
theorem Z_CC {z : End ℂ M} (hz : z ∈ Z) (i j l : Fin 3) : z * CC (brk A) i j l = CC (brk A) i j l * z := by
  have q : ∀ m, Commute z (brk A m) := fun m => (comm_brk (fun i => (hZA z hz i).symm) m).symm
  exact (((((q i).mul_right (q j)).mul_right (q l)).add_right (((q j).mul_right (q l)).mul_right (q i))).add_right
    (((q l).mul_right (q i)).mul_right (q j))).eq

include hs in
/-- three vectors with a stable span, independent, give a basis -/
theorem basis_of (b : Fin 3 → M) (hb : Stab A Z (Submodule.span ℂ (Set.range b)))
    (hli : LinearIndependent ℂ b) : ∃ B : Basis (Fin 3) ℂ M, ∀ k, B k = b k := by
  have ht := (hs _ hb).resolve_left fun h0 => by
    have : b 0 ∈ Submodule.span ℂ (Set.range b) := Submodule.subset_span ⟨0, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    exact hli.ne_zero 0 this
  exact ⟨Basis.mk hli ht.ge, fun k => Basis.mk_apply hli _ k⟩

include hs in
theorem model_of {χ : Fin 3 → ℂ} {ψ : End ℂ M → ℂ} (hψ : ∀ z ∈ Z, z = ψ z • (1 : End ℂ M))
    (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) (b : Fin 3 → M) (hli : LinearIndependent ℂ b)
    (hb : ∀ m k, (A m - χ m • (1 : End ℂ M)) (b k) = ∑ r, E m r k • b r) :
    ∃ B : Basis (Fin 3) ℂ M, Model A χ E B := by
  have e : ∀ m k, A m (b k) = χ m • b k + ∑ r, E m r k • b r := fun m k => by rw [← hb]; simp
  have st : Stab A Z (Submodule.span ℂ (Set.range b)) := by
    have hbm : ∀ k, b k ∈ Submodule.span ℂ (Set.range b) := fun k => Submodule.subset_span ⟨k, rfl⟩
    refine ⟨fun m => ?_, fun z hz x hx => ?_⟩
    · change Submodule.span ℂ (Set.range b) ≤ (Submodule.span ℂ (Set.range b)).comap (A m)
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      change A m (b k) ∈ Submodule.span ℂ (Set.range b)
      rw [e]
      exact add_mem (Submodule.smul_mem _ _ (hbm k)) (sum_mem fun r _ => Submodule.smul_mem _ _ (hbm r))
    · rw [hψ z hz]; exact Submodule.smul_mem _ _ hx
  obtain ⟨B, hB⟩ := basis_of hs b st hli
  exact ⟨B, fun m k => by simp only [hB]; exact e m k⟩

include h hZA hZZ hs in
/-- **`prop:w2-tri` (ii), `eq:w2-std`**: a simple module on which `C + C'` is injective is the standard module
or its dual, twisted by a character -/
theorem simple_U (hC : ∀ x, (Cp A + Cm A) x = 0 → x = 0) :
    ∃ (χ : Fin 3 → ℂ) (ψ : End ℂ M → ℂ) (c : ℂ) (b : Basis (Fin 3) ℂ M), c ≠ 0 ∧
      (∀ z ∈ Z, z = ψ z • (1 : End ℂ M)) ∧ (Model A χ (stdE c) b ∨ Model A χ (dualE c) b) := by
  obtain ⟨ψ, hψ⟩ := Z_scalar hZA hZZ hs
  obtain ⟨χ, hχ⟩ := A_scalar_nil h hZA hs
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : M)
  have hN := h.shift χ
  set N : Fin 3 → End ℂ M := fun i => A i - χ i • (1 : End ℂ M) with hNd
  have b0 : ∀ x, brk N 0 x = N 1 (N 2 x) - N 2 (N 1 x) := fun x => rfl
  have b1 : ∀ x, brk N 1 x = N 2 (N 0 x) - N 0 (N 2 x) := fun x => rfl
  have b2 : ∀ x, brk N 2 x = N 0 (N 1 x) - N 1 (N 0 x) := fun x => rfl
  rcases hs _ (ker_stab hZA (Cp_A h) fun z hz => Z_CC hZA hz 0 1 2) with hk | hk
  · -- `C` injective: dual case
    obtain ⟨v, w, u, μ, hμ, hv, hw, hu, j1, l1, i1, l2, j2, i2, i3, j3, l3⟩ :=
      cycle_vec hN hχ (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) (ε := 1) (by norm_num)
        (fun x => by rw [b0, one_smul]) (fun x => by rw [b1, one_smul]) (fun x => by rw [b2, one_smul])
        (fun x hx => by
          rw [CC_shift] at hx
          have : x ∈ LinearMap.ker (Cp A) := hx
          rwa [hk, Submodule.mem_bot] at this) hx₀
    let b : Fin 3 → M := ![-(μ⁻¹ • u), v, -w]
    have hb : ∀ m k, N m (b k) = ∑ r, dualE μ m r k • b r := fun m k => by
      fin_cases m <;> fin_cases k <;>
        simp [b, dualE, stdE, Fin.sum_univ_three, j1, l1, i1, l2, j2, i2, i3, j3, l3, smul_smul, hμ]
    have hli : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_three] at hg
      have g0 : g 1 = 0 := by
        have := congrArg (N 1) hg
        simp [b, j1, j2, j3] at this
        exact this.resolve_right hw
      have g2 : g 2 = 0 := by
        have := congrArg (N 2) hg
        simp [b, l1, l2, l3] at this
        exact this.resolve_right hu
      have g1 : g 0 = 0 := by simpa [b, g0, g2, hμ, hu] using hg
      intro k; fin_cases k <;> assumption
    obtain ⟨B, hB⟩ := model_of hs hψ (dualE μ) b hli hb
    exact ⟨χ, ψ, μ, B, hμ, hψ, .inr hB⟩
  · -- `C = 0`, `C'` injective: standard case
    have hCp : Cp A = 0 := LinearMap.ker_eq_top.1 hk
    obtain ⟨v, w, u, μ, hμ, hv, hw, hu, j1, l1, i1, l2, j2, i2, i3, j3, l3⟩ :=
      cycle_vec hN hχ (i := 0) (j := 2) (l := 1) (by decide) (by decide) (by decide) (ε := -1) (by norm_num)
        (fun x => by rw [b0]; module) (fun x => by rw [b2]; module) (fun x => by rw [b1]; module)
        (fun x hx => by
          rw [CC_shift] at hx
          exact hC x (by rw [hCp, zero_add]; exact hx)) hx₀
    let b : Fin 3 → M := ![v, μ⁻¹ • u, μ⁻¹ • w]
    have hb : ∀ m k, N m (b k) = ∑ r, stdE μ m r k • b r := fun m k => by
      fin_cases m <;> fin_cases k <;>
        simp [b, stdE, Fin.sum_univ_three, j1, l1, i1, l2, j2, i2, i3, j3, l3, smul_smul, hμ]
    have hli : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_three] at hg
      have g0 : g 0 = 0 := by
        have := congrArg (N 2) hg
        simp [b, j1, j2, j3] at this
        exact this.resolve_right hw
      have g2 : g 2 = 0 := by
        have := congrArg (N 1) hg
        simp [b, l1, l2, l3, hμ, hu] at this
        exact this
      have g1 : g 1 = 0 := by simpa [b, g0, g2, hμ, hu] using hg
      intro k; fin_cases k <;> assumption
    obtain ⟨B, hB⟩ := model_of hs hψ (stdE μ) b hli hb
    exact ⟨χ, ψ, μ, B, hμ, hψ, .inl hB⟩

include h hZA hZZ hs in
/-- **`prop:w2-tri` (ii), "Constituents of `V₀` are characters"** -/
theorem simple_V0 (hB : ∀ i, IsNilpotent (brk A i)) (hC : IsNilpotent (Cp A + Cm A)) :
    ∃ (χ : Fin 3 → ℂ) (ψ : End ℂ M → ℂ), Module.finrank ℂ M = 1 ∧ (∀ i, A i = χ i • (1 : End ℂ M)) ∧
      ∀ z ∈ Z, z = ψ z • (1 : End ℂ M) := by
  obtain ⟨ψ, hψ⟩ := Z_scalar hZA hZZ hs
  obtain ⟨n, hn⟩ := words_vanish h hB hC
  have hnil := nilp_of_words h.serre hZA hZZ hn
  let g := LieSubalgebra.lieSpan ℂ (End ℂ M) (Set.range A ∪ Z)
  have : LieRing.IsNilpotent g := hnil
  obtain ⟨lam, hlam⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ g M
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace M lam)
  have hv0 : v ≠ 0 := fun e => hv0 (Subtype.ext e)
  have hA : ∀ i, A i ∈ g := fun i => LieSubalgebra.subset_lieSpan (.inl ⟨i, rfl⟩)
  have hAv : ∀ i, A i v = lam ⟨A i, hA i⟩ • v := fun i => (LieModule.mem_weightSpace _ _).1 hv ⟨A i, hA i⟩
  have ht := (hs (ℂ ∙ v) ⟨fun i x hx => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul, hAv]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)),
    fun z hz x hx => by rw [hψ z hz]; exact Submodule.smul_mem _ _ hx⟩).resolve_left
      (by rwa [Submodule.span_singleton_eq_bot])
  refine ⟨fun i => lam ⟨A i, hA i⟩, ψ, ?_, fun i => LinearMap.ext fun x => ?_, hψ⟩
  · rw [← finrank_top, ← ht, finrank_span_singleton hv0]
  · have : x ∈ ℂ ∙ v := by rw [ht]; trivial
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 this
    rw [map_smul, hAv, LinearMap.smul_apply, one_apply_eq_self, smul_comm]

end Vec

section Transfer

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {A : Fin 3 → End ℂ X} {A' : Fin 3 → End ℂ Y} (f : X →ₗ[ℂ] Y)

theorem tr_brk (hf : ∀ i x, f (A i x) = A' i (f x)) (i : Fin 3) (x : X) : f (brk A i x) = brk A' i (f x) := by
  simp only [brk, LinearMap.sub_apply, mul_apply_eq_comp, map_sub, hf]

theorem tr_cc (hf : ∀ i x, f (A i x) = A' i (f x)) (x : X) :
    f ((Cp A + Cm A) x) = (Cp A' + Cm A') (f x) := by
  simp only [Cp, Cm, CC, LinearMap.add_apply, mul_apply_eq_comp, map_add, tr_brk f hf]

theorem tr_pow {T : End ℂ X} {T' : End ℂ Y} (hf : ∀ x, f (T x) = T' (f x)) (n : ℕ) (x : X) :
    f ((T ^ n) x) = (T' ^ n) (f x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, hf, ih, pow_succ', mul_apply_eq_comp]

theorem Rel.of_surj (hf : ∀ i x, f (A i x) = A' i (f x)) (hs : Function.Surjective f) (h : Rel A) : Rel A' := by
  have b := tr_brk f hf
  refine ⟨fun i j => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_⟩ <;>
    refine LinearMap.ext fun y => ?_ <;> obtain ⟨x, rfl⟩ := hs y
  · have := congrArg f (LinearMap.congr_fun (h.serre i j) x)
    simpa only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub, hf, LinearMap.zero_apply,
      map_zero] using this
  · have := congrArg f (LinearMap.congr_fun (h.comm i j hij) x)
    simpa only [mul_apply_eq_comp, hf, b] using this
  · have := congrArg f (LinearMap.congr_fun (h.w1 i j hij) x)
    simpa only [mul_apply_eq_comp, b, LinearMap.zero_apply, map_zero] using this
  · have := congrArg f (LinearMap.congr_fun (h.w2 i j hij) x)
    simpa only [mul_apply_eq_comp, b, LinearMap.zero_apply, map_zero] using this
  · have := congrArg f (LinearMap.congr_fun (h.w3 i j hij) x)
    simpa only [mul_apply_eq_comp, b, LinearMap.zero_apply, map_zero] using this

theorem Rel.of_inj (hf : ∀ i x, f (A i x) = A' i (f x)) (hs : Function.Injective f) (h : Rel A') : Rel A := by
  have b := tr_brk f hf
  refine ⟨fun i j => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_⟩ <;>
    refine LinearMap.ext fun x => hs ?_
  · have := LinearMap.congr_fun (h.serre i j) (f x)
    simpa only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub, hf, LinearMap.zero_apply,
      map_zero] using this
  · have := LinearMap.congr_fun (h.comm i j hij) (f x)
    simpa only [mul_apply_eq_comp, hf, b] using this
  · have := LinearMap.congr_fun (h.w1 i j hij) (f x)
    simpa only [mul_apply_eq_comp, b, LinearMap.zero_apply, map_zero] using this
  · have := LinearMap.congr_fun (h.w2 i j hij) (f x)
    simpa only [mul_apply_eq_comp, b, LinearMap.zero_apply, map_zero] using this
  · have := LinearMap.congr_fun (h.w3 i j hij) (f x)
    simpa only [mul_apply_eq_comp, b, LinearMap.zero_apply, map_zero] using this

end Transfer

end Circle.S45.Tri

namespace Circle.S45.TriData

open Module Tri

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (D : TriData V)

theorem comZ {z : End ℂ V} (hz : z ∈ D.Z) : Commute z D.cc := by
  have c : ∀ i j l, z * CC (brk D.A) i j l = CC (brk D.A) i j l * z := Z_CC (fun z hz => (D.Z_comm z hz).1) hz
  rw [cc_eq, Commute, SemiconjBy, mul_add, add_mul]
  exact congrArg₂ (· + ·) (c 0 1 2) (c 0 2 1)

/-- `Q/P` is a constituent: `P < Q` stable under all `A_i` and `Z`, nothing stable strictly between -/
structure Constituent (P Q : Submodule ℂ V) : Prop where
  lt : P < Q
  stP : Stab D.A D.Z P
  stQ : Stab D.A D.Z Q
  simple : ∀ R, Stab D.A D.Z R → P ≤ R → R ≤ Q → R = P ∨ R = Q

/-- the quotient module `Q/P` with its operators -/
theorem Constituent.quot {P Q : Submodule ℂ V} (hc : D.Constituent P Q) :
    ∃ (T : End ℂ V → End ℂ (Q ⧸ P.submoduleOf Q)) (π : Q →ₗ[ℂ] Q ⧸ P.submoduleOf Q),
      Function.Surjective π ∧ (∀ q, π q = 0 ↔ (q : V) ∈ P) ∧ Nontrivial (Q ⧸ P.submoduleOf Q) ∧
      (∀ S, (∀ x ∈ P, S x ∈ P) → ∀ hQ : ∀ x ∈ Q, S x ∈ Q, ∀ q : Q, T S (π q) = π ⟨S q, hQ q q.2⟩) ∧
      ∀ R : Submodule ℂ (Q ⧸ P.submoduleOf Q), Stab (fun i => T (D.A i)) (T '' D.Z) R → R = ⊥ ∨ R = ⊤ := by
  classical
  let P' := P.submoduleOf Q
  have mP' : ∀ q : Q, q ∈ P' ↔ (q : V) ∈ P := fun q => Iff.rfl
  let T : End ℂ V → End ℂ (Q ⧸ P') := fun S =>
    if h : (∀ x ∈ P, S x ∈ P) ∧ ∀ x ∈ Q, S x ∈ Q then P'.mapQ P' (S.restrict h.2) (fun q hq => h.1 _ hq) else 0
  have hT : ∀ S, (∀ x ∈ P, S x ∈ P) → ∀ hQ : ∀ x ∈ Q, S x ∈ Q, ∀ q : Q,
      T S (P'.mkQ q) = P'.mkQ ⟨S q, hQ q q.2⟩ := fun S h1 h2 q => by
    simp only [T, dite_eq_left (And.intro h1 h2)]; rfl
  have hz : ∀ q, P'.mkQ q = 0 ↔ (q : V) ∈ P := fun q => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact mP' q
  refine ⟨T, P'.mkQ, P'.mkQ_surjective, hz, ?_, hT, fun R hR => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_lt hc.lt
    exact ⟨P'.mkQ ⟨x, hx⟩, 0, fun e => hx' ((hz _).1 e)⟩
  · let R' : Submodule ℂ V := (R.comap P'.mkQ).map Q.subtype
    have mR : ∀ q : Q, (q : V) ∈ R' ↔ P'.mkQ q ∈ R := fun q => by
      constructor
      · rintro ⟨q', hq', e⟩
        rwa [← Subtype.ext (a1 := q') (a2 := q) e]
      · exact fun h => ⟨q, h, rfl⟩
    have hRQ : R' ≤ Q := by rintro _ ⟨q, -, rfl⟩; exact q.2
    have hPR : P ≤ R' := fun x hx => (mR ⟨x, hc.lt.le hx⟩).2 (by
      rw [(hz _).2 hx]; exact zero_mem _)
    have st : Stab D.A D.Z R' := by
      refine ⟨fun i x hx => ?_, fun z hZ x hx => ?_⟩
      · have := hR.1 i _ ((mR ⟨x, hRQ hx⟩).1 hx)
        rw [hT _ (hc.stP.1 i) (hc.stQ.1 i)] at this
        exact (mR ⟨_, hc.stQ.1 i x (hRQ hx)⟩).2 this
      · have := hR.2 _ ⟨z, hZ, rfl⟩ _ ((mR ⟨x, hRQ hx⟩).1 hx)
        rw [hT _ (hc.stP.2 z hZ) (hc.stQ.2 z hZ)] at this
        exact (mR ⟨_, hc.stQ.2 z hZ x (hRQ hx)⟩).2 this
    rcases hc.simple R' st hPR hRQ with h | h
    · left
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨q, rfl⟩ := P'.mkQ_surjective y
      rw [Submodule.mem_bot, hz, ← h]; exact (mR q).2 hy
    · right
      rw [eq_top_iff]
      intro y _
      obtain ⟨q, rfl⟩ := P'.mkQ_surjective y
      exact (mR q).1 (by rw [h]; exact q.2)

/-- the operators of a constituent satisfy all hypotheses of `simple_U`, `simple_V0` -/
theorem Constituent.data {P Q : Submodule ℂ V} (hc : D.Constituent P Q) :
    ∃ (T : End ℂ V → End ℂ (Q ⧸ P.submoduleOf Q)) (π : Q →ₗ[ℂ] Q ⧸ P.submoduleOf Q),
      Function.Surjective π ∧ (∀ q, π q = 0 ↔ (q : V) ∈ P) ∧ Nontrivial (Q ⧸ P.submoduleOf Q) ∧
      (∀ S, (∀ x ∈ P, S x ∈ P) → ∀ hQ : ∀ x ∈ Q, S x ∈ Q, ∀ q : Q, T S (π q) = π ⟨S q, hQ q q.2⟩) ∧
      (∀ R : Submodule ℂ (Q ⧸ P.submoduleOf Q), Stab (fun i => T (D.A i)) (T '' D.Z) R → R = ⊥ ∨ R = ⊤) ∧
      Rel (fun i => T (D.A i)) ∧ (∀ z ∈ T '' D.Z, ∀ i, z * T (D.A i) = T (D.A i) * z) ∧
      (∀ z ∈ T '' D.Z, ∀ z' ∈ T '' D.Z, z * z' = z' * z) ∧
      (∀ i, ∃ hQ : ∀ x ∈ Q, brk D.A i x ∈ Q, ∀ q : Q,
        brk (fun i => T (D.A i)) i (π q) = π ⟨brk D.A i q, hQ q q.2⟩) ∧
      ∃ hQ : ∀ x ∈ Q, D.cc x ∈ Q, ∀ q : Q,
        (Cp (fun i => T (D.A i)) + Cm (fun i => T (D.A i))) (π q) = π ⟨D.cc q, hQ q q.2⟩ := by
  obtain ⟨T, π, h1, h2, h3, h4, h5⟩ := hc.quot
  let AQ : Fin 3 → End ℂ Q := fun i => (D.A i).restrict (hc.stQ.1 i)
  have i1 : ∀ i x, Q.subtype (AQ i x) = D.A i (Q.subtype x) := fun i x => rfl
  have i2 : ∀ i x, π (AQ i x) = T (D.A i) (π x) := fun i x => (h4 _ (hc.stP.1 i) (hc.stQ.1 i) x).symm
  have rQ : Rel AQ := Rel.of_inj Q.subtype i1 Q.injective_subtype D.rel
  have bQ : ∀ i, ∀ q : Q, ((brk AQ i q : Q) : V) = brk D.A i q := fun i q => tr_brk Q.subtype i1 i q
  have cQ : ∀ q : Q, (((Cp AQ + Cm AQ) q : Q) : V) = D.cc q := fun q => by
    rw [cc_eq]; exact tr_cc Q.subtype i1 q
  refine ⟨T, π, h1, h2, h3, h4, h5, Rel.of_surj π i2 h1 rQ, ?_, ?_, fun i => ⟨fun x hx => ?_, fun q => ?_⟩,
    fun x hx => ?_, fun q => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ i
    refine LinearMap.ext fun y => ?_
    obtain ⟨q, rfl⟩ := h1 y
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h4 _ (hc.stP.1 i) (hc.stQ.1 i), h4 _ (hc.stP.2 z hz) (hc.stQ.2 z hz),
      h4 _ (hc.stP.2 z hz) (hc.stQ.2 z hz), h4 _ (hc.stP.1 i) (hc.stQ.1 i)]
    exact congrArg π (Subtype.ext (LinearMap.congr_fun ((D.Z_comm z hz).1 i) (q : V)))
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
    refine LinearMap.ext fun y => ?_
    obtain ⟨q, rfl⟩ := h1 y
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h4 _ (hc.stP.2 z hz) (hc.stQ.2 z hz),
      h4 _ (hc.stP.2 z' hz') (hc.stQ.2 z' hz'), h4 _ (hc.stP.2 z hz) (hc.stQ.2 z hz),
      h4 _ (hc.stP.2 z' hz') (hc.stQ.2 z' hz')]
    exact congrArg π (Subtype.ext (LinearMap.congr_fun ((D.Z_comm z hz).2 z' hz') (q : V)))
  · rw [← bQ i ⟨x, hx⟩]; exact (brk AQ i ⟨x, hx⟩).2
  · rw [← tr_brk π i2]; exact congrArg π (Subtype.ext (bQ i q))
  · rw [← cQ ⟨x, hx⟩]; exact ((Cp AQ + Cm AQ) ⟨x, hx⟩).2
  · rw [← tr_cc π i2]; exact congrArg π (Subtype.ext (cQ q))

/-- **the constituents of `U`** (`prop:w2-tri` (ii), `eq:w2-std`): for a constituent `Q/P` with `Q ≤ U` there are
a character `(χ,ψ)`, `c ≠ 0` and `e₁, e₂, e₃ ∈ Q`, a basis of `Q` modulo `P`, with `A_m = χ_m + E_m` modulo `P`,
`E = (E₁₂, E₂₃, cE₃₁)` or its dual `-E^T`; `Z` acts by `ψ`; and `(A - χ(a))³ = ± c a₁a₂a₃` modulo `P` for
`A = Σ a_m A_m`. `IsoU` is not assumed. -/
theorem constituent_U {P Q : Submodule ℂ V} (hc : D.Constituent P Q) (hQ : Q ≤ D.U) :
    ∃ (χ : Fin 3 → ℂ) (ψ : End ℂ V → ℂ) (c : ℂ) (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) (s : ℂ) (e : Fin 3 → V),
      c ≠ 0 ∧ (E = stdE c ∧ s = 1 ∨ E = dualE c ∧ s = -1) ∧ (∀ k, e k ∈ Q) ∧
      Q = P ⊔ Submodule.span ℂ (Set.range e) ∧ (∀ g : Fin 3 → ℂ, ∑ k, g k • e k ∈ P → g = 0) ∧
      (∀ m k, D.A m (e k) - (χ m • e k + ∑ r, E m r k • e r) ∈ P) ∧
      (∀ z ∈ D.Z, ∀ q ∈ Q, z q - ψ z • q ∈ P) ∧
      ∀ a : Fin 3 → ℂ, ∀ q ∈ Q,
        ((∑ m, a m • D.A m - (∑ m, a m * χ m) • (1 : End ℂ V)) ^ 3) q - (s * (c * a 0 * a 1 * a 2)) • q ∈ P := by
  obtain ⟨T, π, h1, h2, h3, h4, h5, hR, hZA, hZZ, -, hcQ, hcc⟩ := hc.data
  -- `C + C'` is bijective on `Q`, so injective on `Q/P`
  have hinj : Function.Injective (D.cc.restrict hcQ) := by
    rw [injective_iff_map_eq_zero]
    exact fun q hq => Subtype.ext (D.inj (hQ q.2) (congrArg Subtype.val hq))
  have hsur := LinearMap.injective_iff_surjective.1 hinj
  have hsur' : Function.Surjective (Cp (fun i => T (D.A i)) + Cm (fun i => T (D.A i))) := fun y => by
    obtain ⟨q, rfl⟩ := h1 y
    obtain ⟨q', rfl⟩ := hsur q
    exact ⟨π q', hcc q'⟩
  have hC := (injective_iff_map_eq_zero _).1 (LinearMap.injective_iff_surjective.2 hsur')
  obtain ⟨χ, ψ, c, b, hc0, hψ, hb⟩ := simple_U hR hZA hZZ h5 hC
  obtain ⟨E, s, hE, hmod, hcube⟩ : ∃ E s, (E = stdE c ∧ s = (1 : ℂ) ∨ E = dualE c ∧ s = -1) ∧
      Model (fun i => T (D.A i)) χ E b ∧
      ∀ a : Fin 3 → ℂ, (∑ m, a m • E m) ^ 3 = (s * (c * a 0 * a 1 * a 2)) • 1 := by
    rcases hb with hb | hb
    · exact ⟨_, 1, .inl ⟨rfl, rfl⟩, hb, fun a => by rw [stdE_cube, one_mul]⟩
    · exact ⟨_, -1, .inr ⟨rfl, rfl⟩, hb, fun a => by rw [dualE_cube, neg_one_mul]⟩
  choose e he using fun k => h1 (b k)
  have hTA := fun m => h4 _ (hc.stP.1 m) (hc.stQ.1 m)
  refine ⟨χ, fun z => ψ (T z), c, E, s, fun k => e k, hc0, hE, fun k => (e k).2, le_antisymm ?_ ?_, fun g hg => ?_,
    fun m k => ?_, fun z hz q hq => ?_, fun a q hq => ?_⟩
  · intro q hq
    have hs : π (⟨q, hq⟩ - ∑ k, b.repr (π ⟨q, hq⟩) k • e k) = 0 := by
      rw [map_sub, map_sum]; simp only [map_smul, he, b.sum_repr, sub_self]
    have := (h2 _).1 hs
    rw [← sub_add_cancel q (∑ k, b.repr (π ⟨q, hq⟩) k • (e k : V))]
    refine Submodule.add_mem_sup (by simpa using this) (sum_mem fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, rfl⟩))
  · refine sup_le hc.lt.le (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩; exact (e k).2
  · have : π (∑ k, g k • e k) = 0 := (h2 _).2 (by simpa using hg)
    rw [map_sum] at this
    simp only [map_smul, he] at this
    exact funext fun k => Fintype.linearIndependent_iff.1 b.linearIndependent g this k
  · have := hmod m k
    rw [← he, hTA] at this
    simp only [← he] at this
    have h0 : π (⟨D.A m (e k), hc.stQ.1 m _ (e k).2⟩ - (χ m • e k + ∑ r, E m r k • e r)) = 0 := by
      rw [map_sub, this, map_add, map_sum]; simp only [map_smul, sub_self]
    simpa using (h2 _).1 h0
  · have := LinearMap.congr_fun (hψ (T z) ⟨z, hz, rfl⟩) (π ⟨q, hq⟩)
    rw [h4 _ (hc.stP.2 z hz) (hc.stQ.2 z hz)] at this
    have h0 : π (⟨z q, hc.stQ.2 z hz _ hq⟩ - ψ (T z) • ⟨q, hq⟩) = 0 := by
      rw [map_sub, this, map_smul]; simp
    simpa using (h2 _).1 h0
  · set S : End ℂ V := ∑ m, a m • D.A m - (∑ m, a m * χ m) • (1 : End ℂ V) with hS
    have hSQ : ∀ x ∈ Q, S x ∈ Q := fun x hx => by
      simp only [hS, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, one_apply_eq_self]
      exact sub_mem (sum_mem fun m _ => Submodule.smul_mem _ _ (hc.stQ.1 m x hx)) (Submodule.smul_mem _ _ hx)
    have hSπ : ∀ x : Q, π (S.restrict hSQ x) =
        (∑ m, a m • T (D.A m) - (∑ m, a m * χ m) • (1 : End ℂ (Q ⧸ P.submoduleOf Q))) (π x) := fun x => by
      simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, one_apply_eq_self, hTA]
      simp only [← map_smul, ← map_sum, ← map_sub]
      refine congrArg π (Subtype.ext ?_)
      simp [hS]
    have h3' := tr_pow π hSπ 3 ⟨q, hq⟩
    rw [hmod.cube a (hcube a)] at h3'
    have h0 : π ((S.restrict hSQ ^ 3) ⟨q, hq⟩ - (s * (c * a 0 * a 1 * a 2)) • ⟨q, hq⟩) = 0 := by
      rw [map_sub, h3', map_smul]; simp
    have h6 := (h2 _).1 h0
    have h7 : (((S.restrict hSQ ^ 3) ⟨q, hq⟩ : Q) : V) = (S ^ 3) q :=
      tr_pow Q.subtype (T := S.restrict hSQ) (T' := S) (fun _ => rfl) 3 ⟨q, hq⟩
    rw [Submodule.coe_sub, h7] at h6
    exact h6

/-- **the constituents of `V₀` are characters** (`prop:w2-tri` (ii)): `Q/P` is a line on which `A_m` acts by
`χ_m` and `Z` by `ψ`. `IsoU` is not assumed. -/
theorem constituent_V0 {P Q : Submodule ℂ V} (hc : D.Constituent P Q) (hQ : Q ≤ D.V0) :
    ∃ (χ : Fin 3 → ℂ) (ψ : End ℂ V → ℂ), Module.finrank ℂ (Q ⧸ P.submoduleOf Q) = 1 ∧
      (∀ m, ∀ q ∈ Q, D.A m q - χ m • q ∈ P) ∧ ∀ z ∈ D.Z, ∀ q ∈ Q, z q - ψ z • q ∈ P := by
  obtain ⟨T, π, h1, h2, h3, h4, h5, hR, hZA, hZZ, hB, hcQ, hcc⟩ := hc.data
  have hBn : ∀ i, IsNilpotent (brk (fun i => T (D.A i)) i) := fun i => by
    obtain ⟨n, hn⟩ := D.nilB i
    obtain ⟨hbQ, hb⟩ := hB i
    refine ⟨n, LinearMap.ext fun y => ?_⟩
    obtain ⟨q, rfl⟩ := h1 y
    have e1 := tr_pow π (T := (brk D.A i).restrict hbQ) (fun x => (hb x).symm) n q
    have e2 := tr_pow Q.subtype (T := (brk D.A i).restrict hbQ) (T' := brk D.A i) (fun _ => rfl) n q
    rw [hn] at e2
    rw [← e1, show ((brk D.A i).restrict hbQ ^ n) q = 0 from Subtype.ext e2, map_zero]; rfl
  have hCn : IsNilpotent (Cp (fun i => T (D.A i)) + Cm (fun i => T (D.A i))) :=
    Module.End.isNilpotent_iff_of_finite.2 fun y => by
      obtain ⟨q, rfl⟩ := h1 y
      obtain ⟨n, hn⟩ := D.mem_V0.1 (hQ q.2)
      have e1 := tr_pow π (T := D.cc.restrict hcQ) (fun x => (hcc x).symm) n q
      have e2 := tr_pow Q.subtype (T := D.cc.restrict hcQ) (T' := D.cc) (fun _ => rfl) n q
      exact ⟨n, by rw [← e1, show (D.cc.restrict hcQ ^ n) q = 0 from Subtype.ext (e2.trans hn), map_zero]⟩
  obtain ⟨χ, ψ, hf, hA, hψ⟩ := simple_V0 hR hZA hZZ h5 hBn hCn
  refine ⟨χ, fun z => ψ (T z), hf, fun m q hq => ?_, fun z hz q hq => ?_⟩
  · have := LinearMap.congr_fun (hA m) (π ⟨q, hq⟩)
    rw [h4 _ (hc.stP.1 m) (hc.stQ.1 m)] at this
    have h0 : π (⟨D.A m q, hc.stQ.1 m _ hq⟩ - χ m • ⟨q, hq⟩) = 0 := by
      rw [map_sub, this, map_smul]; simp
    simpa using (h2 _).1 h0
  · have := LinearMap.congr_fun (hψ (T z) ⟨z, hz, rfl⟩) (π ⟨q, hq⟩)
    rw [h4 _ (hc.stP.2 z hz) (hc.stQ.2 z hz)] at this
    have h0 : π (⟨z q, hc.stQ.2 z hz _ hq⟩ - ψ (T z) • ⟨q, hq⟩) = 0 := by
      rw [map_sub, this, map_smul]; simp
    simpa using (h2 _).1 h0

/-- composition series: every stable `R` (for instance `U`, `V₀`) has a finite chain of constituents from `0` to
`R`; it does not depend on `a ∈ ℂ³` -/
theorem exists_chain {R : Submodule ℂ V} (hR : Stab D.A D.Z R) :
    ∃ (n : ℕ) (F : ℕ → Submodule ℂ V), F 0 = ⊥ ∧ F n = R ∧ ∀ k < n, D.Constituent (F k) (F (k + 1)) := by
  induction R using WellFoundedLT.induction with
  | ind R ih =>
    by_cases h0 : R = ⊥
    · exact ⟨0, fun _ => ⊥, rfl, h0.symm, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    · let S : Set (Submodule ℂ V) := {P | Stab D.A D.Z P ∧ P < R}
      have hne : S.Nonempty := ⟨⊥, ⟨fun i x hx => by rw [(Submodule.mem_bot ℂ).1 hx, map_zero]; exact zero_mem _,
        fun z _ x hx => by rw [(Submodule.mem_bot ℂ).1 hx, map_zero]; exact zero_mem _⟩, bot_lt_iff_ne_bot.2 h0⟩
      obtain ⟨P, ⟨hP, hPR⟩, hmax⟩ := WellFounded.has_min (wellFounded_gt (α := Submodule ℂ V)) S hne
      obtain ⟨n, F, hF0, hFn, hF⟩ := ih P hPR hP
      have hc : D.Constituent P R := ⟨hPR, hP, hR, fun Q hQ h1 h2 => by
        rcases h2.lt_or_eq with h3 | h3
        · exact .inl ((h1.lt_or_eq.resolve_left (hmax Q ⟨hQ, h3⟩)).symm)
        · exact .inr h3⟩
      refine ⟨n + 1, fun k => if k ≤ n then F k else R, by simp [hF0], by simp, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · simpa [h.le, Nat.succ_le_of_lt h] using hF k h
      · simpa [hFn] using hc

/-- `U` and `V₀` are stable -/
theorem stab_U : Stab D.A D.Z D.U :=
  ⟨fun i _ hx => U_stable (D.comA i) hx, fun z hz _ hx => U_stable (D.comZ hz) hx⟩
theorem stab_V0 : Stab D.A D.Z D.V0 :=
  ⟨fun i _ hx => V0_stable (D.comA i) hx, fun z hz _ hx => V0_stable (D.comZ hz) hx⟩

end Circle.S45.TriData
