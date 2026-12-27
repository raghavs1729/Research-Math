import P.QA.BForms
import P.QA.Eight
import P.QA.GB

/-!
# QA/BRank — the constant and first-order terms of the sign blocks (`prop:w3-bounded`, the hypotheses of the count)

`Kc j` is the matrix of `𝖡_j = S(p_j, ·, Z_j ·)` on `H` (bordered by zeros), `K1 j` the first-order term of the second
form of pair `j`. For every sign pattern `e`: `rank (Σ_j ±Kc j) ≤ b_E` (`rank_sgn_le`, from `MaxPt.rank_le_bE`), and,
when `b_D = b_E + 1` and the pattern has rank exactly `b_E`, `Σ_j ±K1 j` vanishes on the radical of `Σ_j ±Kc j`
(`first_sgn_zero`, from `lem:w3-first` (i), (iii), (iv): `MaxPt.five`, `MaxPt.first_order_zero`).
-/

open Matrix Circle Module

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ} {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L] {T : Trio m₁ m₂ m₃}
  {n₀ dH : ℕ}

/-- the constant term of pair `j` -/
def Kc (T : Trio m₁ m₂ m₃) (hb : Fin dH → Idx m₁ m₂ m₃ → L) (p : Fin n₀ → Idx m₁ m₂ m₃ → L)
    (Z : Fin n₀ → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)) (j : Fin n₀) : Matrix (Fin dH ⊕ Unit) (Fin dH ⊕ Unit) L :=
  Matrix.of fun r r' => Sum.elim (fun a => Sum.elim (fun b => S3 T (p j) (hb a) (Z j (hb b))) (fun _ => 0) r')
    (fun _ => 0) r

/-- the first-order term of pair `j` -/
def K1 (T : Trio m₁ m₂ m₃) (hb : Fin dH → Idx m₁ m₂ m₃ → L) (l : Idx m₁ m₂ m₃ → L) (p n n' : Fin n₀ → Idx m₁ m₂ m₃ → L)
    (Z : Fin n₀ → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)) (w : Fin n₀ → Fin dH → Idx m₁ m₂ m₃ → L)
    (zl : Fin n₀ → Idx m₁ m₂ m₃ → L) (j : Fin n₀) : Matrix (Fin dH ⊕ Unit) (Fin dH ⊕ Unit) L :=
  Matrix.of fun r r' => Sum.elim
    (fun a => Sum.elim (fun b => S3 T (n j) (hb a) (Z j (hb b)) + S3 T (p j) (hb a) (w j b))
      (fun _ => S3 T (p j) (hb a) (zl j) - S3 T (p j) (hb a) (n' j)) r')
    (fun _ => Sum.elim (fun b => S3 T (p j) l (Z j (hb b))) (fun _ => 0) r') r

/-- the signed family -/
def sgnF (e : Fin n₀ → Fin 2) (f : Fin n₀ → Idx m₁ m₂ m₃ → L) : Fin n₀ → Idx m₁ m₂ m₃ → L :=
  fun j => (if e j = 0 then (1 : L) else -1) • f j

theorem sgnSum_apply {O R : Type*} [CommRing O] (K : Fin n₀ → Matrix R R O) (e : Fin n₀ → Fin 2) (x y : R) :
    sgnSum K e x y = ∑ j, (if e j = 0 then (1 : O) else -1) * K j x y := by
  simp only [sgnSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem rank_fromBlocks_zero {F m n : Type*} [Field F] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m F) : (fromBlocks A (0 : Matrix m n F) 0 (0 : Matrix n n F)).rank ≤ A.rank := by
  have : fromBlocks A (0 : Matrix m n F) 0 (0 : Matrix n n F) =
      fromRows (1 : Matrix m m F) (0 : Matrix n m F) * A * fromCols (1 : Matrix m m F) (0 : Matrix m n F) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type]
  rw [this]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

variable {v : Idx m₁ m₂ m₃ → L} (M : MaxPt T v) {hb : Fin (finrank L (HL T v)) → Idx m₁ m₂ m₃ → L}
  {wb : Fin (twoK T) → Idx m₁ m₂ m₃ → L} (hhb : ∀ j, hb j ∈ HL T v)
  (hind : ∀ (a : Fin (finrank L (HL T v)) → L) (c : Fin (twoK T) → L), ∑ j, a j • hb j + ∑ j, c j • wb j = 0 →
    a = 0 ∧ c = 0)
  {il : Fin n₀ → Fin 3} {p q : Fin n₀ → Idx m₁ m₂ m₃ → L}
  {Z : Fin n₀ → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)}
  (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z)
  (hp : ∀ α, p α ∈ onList (il α) ⊓ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ onList (il α) ⊓ EL m₁ m₂ m₃ L)

theorem sgnF_mem {i : Fin n₀ → Fin 3} {f : Fin n₀ → Idx m₁ m₂ m₃ → L} (hf : ∀ α, f α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L)
    (e : Fin n₀ → Fin 2) : ∀ α, sgnF e f α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L :=
  fun α => Submodule.smul_mem _ _ (hf α)

include hd in
theorem ThetaData.sgn (e : Fin n₀ → Fin 2) : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v (sgnF e p) q Z :=
  ⟨hd.hUW, hd.skew, fun α h hh h' hh' => by
    simp only [sgnF, map_smul, LinearMap.smul_apply, hd.killp α h hh h' hh', smul_zero], hd.memZ, hd.solZ⟩

theorem sgnSum_Kc (e : Fin n₀ → Fin 2) :
    sgnSum (Kc T hb p Z) e = Matrix.of fun r r' => Sum.elim
      (fun a => Sum.elim (fun b => Bform (S3 T) (sgnF e p) Z (hb a) (hb b)) (fun _ => 0) r') (fun _ => 0) r := by
  ext r r'
  simp only [sgnSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rcases r with a | _ <;> rcases r' with b | _ <;>
    simp only [Kc, of_apply, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, Bform_apply, sgnF,
      map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- the coordinates on `H` -/
def coordH (hb : Fin dH → Idx m₁ m₂ m₃ → L) (c : Fin dH → L) : Idx m₁ m₂ m₃ → L := ∑ a, c a • hb a

include hhb in
theorem coordH_mem (c : Fin (finrank L (HL T v)) → L) : coordH hb c ∈ HL T v :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hhb a)

include M hhb hind hd hp hq in
/-- **the rank of the constant term** -/
theorem rank_sgn_le (e : Fin n₀ → Fin 2) : (sgnSum (Kc T hb p Z) e).rank ≤ bEs T := by
  rw [sgnSum_Kc]
  set G : Matrix (Fin (finrank L (HL T v))) (Fin (finrank L (HL T v))) L := Matrix.of fun a b => Bform (S3 T) (sgnF e p) Z (hb a) (hb b)
  have e1 : (Matrix.of fun r r' => Sum.elim (fun a => Sum.elim (fun b => Bform (S3 T) (sgnF e p) Z (hb a) (hb b))
      (fun _ => 0) r') (fun _ => 0) r : Matrix (Fin (finrank L (HL T v)) ⊕ Unit) (Fin (finrank L (HL T v)) ⊕ Unit) L) =
      fromBlocks G 0 0 0 := by
    ext r r'; rcases r with a | _ <;> rcases r' with b | _ <;> rfl
  rw [e1]
  refine (rank_fromBlocks_zero G).trans ?_
  -- `G` is the matrix of `FH` in the basis `hb`
  set f : (Fin (finrank L (HL T v)) → L) →ₗ[L] HL T v :=
    { toFun := fun c => ⟨coordH hb c, coordH_mem hhb c⟩
      map_add' := fun c c' => by ext; simp [coordH, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s c => by ext; simp [coordH, smul_smul, Finset.smul_sum] }
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨c, hc⟩ := span_H hhb hind y hy
    exact ⟨c, Subtype.ext hc.symm⟩
  have hrk := rank_of_surj (FH T v (sgnF e p) Z) f f hf hf G (fun a b => by
    simp [G, FH, f, coordH, Pi.single_apply])
  rw [hrk]
  have h1 := finrank_FH (T := T) (v := v) (sgnF e p) Z
  have h2 := M.rank_le_bE (hd.sgn e) il (sgnF_mem hp e) hq
  omega

theorem lin_coord (F : (Idx m₁ m₂ m₃ → L) →ₗ[L] L) (c : Fin (finrank L (HL T v)) → L) :
    ∑ a, c a * F (hb a) = F (coordH hb c) := by
  simp [coordH, map_sum, map_smul, smul_eq_mul]

theorem S1_coord (x y : Idx m₁ m₂ m₃ → L) (c : Fin (finrank L (HL T v)) → L) :
    ∑ a, c a * S3 T x (hb a) y = S3 T x (coordH hb c) y :=
  lin_coord (T := T) ((S3 T x).flip y) c

theorem S2_coord (x y : Idx m₁ m₂ m₃ → L) (c : Fin (finrank L (HL T v)) → L) :
    ∑ a, S3 T x y (hb a) * c a = S3 T x y (coordH hb c) := by
  simp [coordH, map_sum, map_smul, smul_eq_mul, mul_comm]

theorem S2Z_coord (x y : Idx m₁ m₂ m₃ → L) (Zj : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L))
    (c : Fin (finrank L (HL T v)) → L) :
    ∑ a, S3 T x y (Zj (hb a)) * c a = S3 T x y (Zj (coordH hb c)) := by
  simp [coordH, map_sum, map_smul, smul_eq_mul, mul_comm]

include M hhb hind in
theorem mem_Rset_coord {pp : Fin n₀ → Idx m₁ m₂ m₃ → L} (c : Fin (finrank L (HL T v)) → L)
    (hc : ∀ a, ∑ b, Bform (S3 T) pp Z (hb a) (hb b) * c b = 0) : coordH hb c ∈ Rset T v pp Z := by
  refine mem_Rset.mpr ⟨coordH_mem hhb c, fun h hh => ?_⟩
  obtain ⟨d, rfl⟩ := span_H hhb hind h hh
  have e1 : ∀ a, Bform (S3 T) pp Z (hb a) (coordH hb c) = 0 := fun a => by
    rw [← hc a]
    simp [coordH, map_sum, map_smul, smul_eq_mul, mul_comm]
  simp [map_sum, map_smul, e1]

include M hhb hind hd hp hq in
/-- **the first-order term vanishes on the radical of the constant term** -/
theorem first_sgn_zero {l : Idx m₁ m₂ m₃ → L} (hl : l ∈ KL T v) {n n' : Fin n₀ → Idx m₁ m₂ m₃ → L}
    (hn : ∀ j, n j ∈ onList (il j)) (hn' : ∀ j, n' j ∈ onList (il j))
    {w : Fin n₀ → Fin (finrank L (HL T v)) → Idx m₁ m₂ m₃ → L} (hw : ∀ j b, w j b ∈ EL m₁ m₂ m₃ L)
    (hws : ∀ j b, ∀ a ∈ EL m₁ m₂ m₃ L, S3 T v a (w j b) = S3 T (n' j) a (hb b) - S3 T l a (Z j (hb b)))
    {zl : Fin n₀ → Idx m₁ m₂ m₃ → L} (hzl : ∀ j, zl j ∈ EL m₁ m₂ m₃ L)
    (hzls : ∀ j, ∀ a ∈ EL m₁ m₂ m₃ L, S3 T v a (zl j) = S3 T (q j) a l + S3 T v a (n' j))
    (hb1 : bDs T = bEs T + 1) (e : Fin n₀ → Fin 2)
    (hrank : finrank L (HL T v) = bEs T + finrank L (Rset T v (sgnF e p) Z))
    (u w' : Fin (finrank L (HL T v)) ⊕ Unit → L) (hu : sgnSum (Kc T hb p Z) e *ᵥ u = 0)
    (hw' : sgnSum (Kc T hb p Z) e *ᵥ w' = 0) :
    u ⬝ᵥ (sgnSum (K1 T hb l p n n' Z w zl) e *ᵥ w') = 0 := by
  set ε : Fin n₀ → L := fun j => if e j = 0 then (1 : L) else -1
  set r := coordH hb (fun a => u (Sum.inl a))
  set r' := coordH hb (fun a => w' (Sum.inl a))
  have hcoord : ∀ (x : Fin (finrank L (HL T v)) ⊕ Unit → L), sgnSum (Kc T hb p Z) e *ᵥ x = 0 →
      coordH hb (fun a => x (Sum.inl a)) ∈ Rset T v (sgnF e p) Z := by
    intro x hx
    refine mem_Rset_coord M hhb hind (fun a => x (Sum.inl a)) fun a => ?_
    have := congrFun hx (Sum.inl a)
    rw [sgnSum_Kc] at this
    simpa [mulVec, dotProduct, Fintype.sum_sum_type] using this
  have hr := hcoord u hu
  have hr' := hcoord w' hw'
  have hrH := (mem_Rset.mp hr).1
  have hdE := hd.sgn e
  have hpE : ∀ j, sgnF e p j ∈ onList (il j) ⊓ EL m₁ m₂ m₃ L := sgnF_mem hp e
  -- the three pieces
  set W : Fin n₀ → Idx m₁ m₂ m₃ → L := fun j => ∑ b, w' (Sum.inl b) • w j b
  have hW : ∀ j, W j ∈ EL m₁ m₂ m₃ L := fun j => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hw j b)
  have hWs : ∀ j, ∀ a ∈ EL m₁ m₂ m₃ L, S3 T v a (W j) = S3 T (n' j) a r' - S3 T l a (Z j r') := by
    intro j a ha
    simp only [W, r', coordH, map_sum, map_smul, smul_eq_mul, hws j _ a ha, mul_sub, Finset.sum_sub_distrib]
  have t1 := M.first_order_zero hdE hpE hq hb1 hrank (n := sgnF e n) (n' := n')
    (fun j => Submodule.smul_mem _ _ (hn j)) hn' hl hr hr' hW hWs
  have t2 : Bform (S3 T) (sgnF e p) Z l r = 0 := M.five hdE hpE hq hb1 hrank hl hr
  have t3 : Bform (S3 T) (sgnF e p) Z l r' = 0 := M.five hdE hpE hq hb1 hrank hl hr'
  have t2' : ∑ j, ε j * (S3 T (p j) r (zl j) - S3 T (p j) r (n' j)) = 0 := by
    rw [← M.Bform_symm hdE (fun j => (hpE j).2) (fun j => (hq j).2) hrH hl] at t2
    rw [← t2, Bform_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk : zl j - n' j - Z j l ∈ KL T v := by
      intro a ha
      rw [S_swap23, map_sub, map_sub, hzls j a ha, hd.solK M j hl ha]
      ring
    have h0 : S3 T (p j) r (zl j - n' j - Z j l) = 0 := by
      rw [S_cyc, M.HKE hrH hk (hp j).2]
    simp only [sgnF, map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub] at h0 ⊢
    show ε j * _ = ε j * _
    congr 1
    linear_combination h0
  -- the expansion
  have hexp : u ⬝ᵥ (sgnSum (K1 T hb l p n n' Z w zl) e *ᵥ w') =
      (∑ j, (S3 T (sgnF e n j) r (Z j r') + S3 T (sgnF e p j) r (W j))) +
        w' (Sum.inr ()) * (∑ j, ε j * (S3 T (p j) r (zl j) - S3 T (p j) r (n' j))) +
        u (Sum.inr ()) * Bform (S3 T) (sgnF e p) Z l r' := by
    set S1 := sgnSum (K1 T hb l p n n' Z w zl) e
    have e1 : ∀ a b, S1 (Sum.inl a) (Sum.inl b) =
        ∑ j, ε j * (S3 T (n j) (hb a) (Z j (hb b)) + S3 T (p j) (hb a) (w j b)) := fun a b => by
      simp only [S1, sgnSum_apply, K1, of_apply, Sum.elim_inl, Sum.elim_inr]; rfl
    have e2 : ∀ a, S1 (Sum.inl a) (Sum.inr ()) =
        ∑ j, ε j * (S3 T (p j) (hb a) (zl j) - S3 T (p j) (hb a) (n' j)) := fun a => by
      simp only [S1, sgnSum_apply, K1, of_apply, Sum.elim_inl, Sum.elim_inr]; rfl
    have e3 : ∀ b, S1 (Sum.inr ()) (Sum.inl b) = ∑ j, ε j * S3 T (p j) l (Z j (hb b)) := fun b => by
      simp only [S1, sgnSum_apply, K1, of_apply, Sum.elim_inl, Sum.elim_inr]; rfl
    have e4 : S1 (Sum.inr ()) (Sum.inr ()) = 0 := by
      simp only [S1, sgnSum_apply, K1, of_apply, Sum.elim_inr, mul_zero, Finset.sum_const_zero]
    have hL : u ⬝ᵥ (S1 *ᵥ w') = ∑ a, u (Sum.inl a) * (∑ b, S1 (Sum.inl a) (Sum.inl b) * w' (Sum.inl b) +
        S1 (Sum.inl a) (Sum.inr ()) * w' (Sum.inr ())) +
        u (Sum.inr ()) * (∑ b, S1 (Sum.inr ()) (Sum.inl b) * w' (Sum.inl b) + S1 (Sum.inr ()) (Sum.inr ()) * w' (Sum.inr ())) := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type]
    have p1 : ∑ j, (S3 T (sgnF e n j) r (Z j r') + S3 T (sgnF e p j) r (W j)) =
        ∑ a, u (Sum.inl a) * ∑ b, S1 (Sum.inl a) (Sum.inl b) * w' (Sum.inl b) := by
      have h1 : ∀ j, S3 T (sgnF e n j) r (Z j r') + S3 T (sgnF e p j) r (W j) =
          ∑ a, u (Sum.inl a) * ∑ b, ε j * (S3 T (n j) (hb a) (Z j (hb b)) + S3 T (p j) (hb a) (w j b)) *
            w' (Sum.inl b) := by
        intro j
        have i1 : ∀ a, ∑ b, ε j * (S3 T (n j) (hb a) (Z j (hb b)) + S3 T (p j) (hb a) (w j b)) * w' (Sum.inl b) =
            ε j * (S3 T (n j) (hb a) (Z j r') + S3 T (p j) (hb a) (W j)) := by
          intro a
          rw [← S2Z_coord (T := T)]
          simp only [W, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => by ring
        simp only [i1]
        simp only [sgnF, map_smul, LinearMap.smul_apply, smul_eq_mul, r]
        rw [← S1_coord (T := T), ← S1_coord (T := T), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      simp only [h1, e1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
    have p2 : w' (Sum.inr ()) * (∑ j, ε j * (S3 T (p j) r (zl j) - S3 T (p j) r (n' j))) =
        ∑ a, u (Sum.inl a) * (S1 (Sum.inl a) (Sum.inr ()) * w' (Sum.inr ())) := by
      simp only [e2, r, ← S1_coord (T := T), Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
    have p3 : u (Sum.inr ()) * Bform (S3 T) (sgnF e p) Z l r' =
        u (Sum.inr ()) * ∑ b, S1 (Sum.inr ()) (Sum.inl b) * w' (Sum.inl b) := by
      congr 1
      simp only [e3, Bform_apply, sgnF, map_smul, LinearMap.smul_apply, smul_eq_mul, r', ← S2Z_coord (T := T),
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hL, e4, p1, p2, p3]
    simp only [zero_mul, add_zero, mul_add, Finset.sum_add_distrib]
  rw [hexp, t1, t2', t3]; ring

end QA
