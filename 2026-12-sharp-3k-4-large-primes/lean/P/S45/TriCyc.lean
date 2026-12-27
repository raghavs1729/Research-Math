import P.S45.TriNil

/-!
# S45/TriCyc — the two cycles `C`, `C'` commute with the `A_i`; long words vanish when `C + C'` is nilpotent

`lem:w2-cycles` and `lem:w2-inv` of `w2-a7.tex`, in a stronger operator form: `C` and `C'` commute with every
`A_i` (`cyc_A`), so the Fitting spaces of `C + C'` are `A`-stable without the iteration of `lem:w2-inv`.
-/

namespace Circle.S45.Tri

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- `X_i = [A_i,B_i]` -/
def XX (A : Fin 3 → End K V) (i : Fin 3) : End K V := A i * brk A i - brk A i * A i

/-- the cyclic sum `B_i B_j B_l + B_j B_l B_i + B_l B_i B_j` -/
def CC (B : Fin 3 → End K V) (i j l : Fin 3) : End K V := B i * B j * B l + B j * B l * B i + B l * B i * B j

/-- the relations of `lem:w2-tri1` used below -/
structure Rel (A : Fin 3 → End K V) : Prop where
  serre : ∀ i j, ⁅A i, ⁅A i, A j⁆⁆ = 0
  comm : ∀ i j, i ≠ j → A i * brk A j = brk A j * A i
  w1 : ∀ i j, i ≠ j → brk A i * brk A i * brk A j = 0
  w2 : ∀ i j, i ≠ j → brk A j * brk A i * brk A i = 0
  w3 : ∀ i j, i ≠ j → brk A i * brk A j * brk A i = 0

variable {A : Fin 3 → End K V} (h : Rel A)

omit [CharZero K] in
theorem XX_sum : XX A 0 + XX A 1 + XX A 2 = 0 := by
  simp only [XX, brk, Fin.isValue, Fin.reduceAdd, zero_add]; noncomm_ring

omit [CharZero K] in
theorem XX_sum' {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : XX A l = -XX A i - XX A j := by
  have := XX_sum (A := A)
  have e : XX A 0 + XX A 1 + XX A 2 = XX A i + XX A j + XX A l := by
    revert hij hil hjl; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp <;> abel
  rw [e] at this
  rw [← sub_eq_zero, ← this]; abel

include h in
/-- `[B_l,X_i] = [B_l,X_j]` -/
theorem K_rel {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    brk A l * XX A i - XX A i * brk A l = brk A l * XX A j - XX A j * brk A l := by
  have k : ∀ l, brk A l * XX A (l + 1) - XX A (l + 1) * brk A l =
      brk A l * XX A (l + 2) - XX A (l + 2) * brk A l := fun l =>
    (B_hh1 (K := K) h.serre (lev_A h.serre) l).trans (B_hh2 (K := K) h.serre (lev_A h.serre) l).symm
  rcases cases3 l i with rfl | rfl | rfl
  · exact absurd rfl hil
  · rcases cases3 l j with rfl | rfl | rfl
    exacts [absurd rfl hjl, absurd rfl hij, k l]
  · rcases cases3 l j with rfl | rfl | rfl
    exacts [absurd rfl hjl, (k l).symm, absurd rfl hij]

omit [CharZero K] in
theorem push (a b c d : End K V) (hz : b * c * d = 0) :
    (a * b - b * a) * c * d + b * (a * c - c * a) * d + b * c * (a * d - d * a) = 0 := by
  have : (a * b - b * a) * c * d + b * (a * c - c * a) * d + b * c * (a * d - d * a) =
    a * (b * c * d) - (b * c * d) * a := by noncomm_ring
  rw [this, hz, mul_zero, zero_mul, sub_zero]

/-- the certificate, in terms of `b_j, b_l, X_i, X_j` -/
theorem cert {b c x y z : End K V} (hz : z = -x - y)
    (d1 : y * b * c + b * y * c = 0) (d2 : b * z * c + b * c * z = 0) (d3 : y * c * b + b * c * y = 0)
    (d4 : z * c * b + c * z * b = 0) (k1 : b * x - x * b = b * z - z * b) (k2 : c * x - x * c = c * y - y * c) :
    x * b * c + b * c * x + c * x * b = 0 := by
  have h2 : (2 : K) • (x * b * c + b * c * x + c * x * b) =
      -(y * b * c + b * y * c) - ((b * x - x * b) - (b * z - z * b)) * c - (2 : K) • (b * z * c + b * c * z)
        + ((c * x - x * c) - (c * y - y * c)) * b - (2 : K) • (y * c * b + b * c * y)
        - (z * c * b + c * z * b) := by
    simp only [two_smul, hz]; noncomm_ring
  rw [d1, d2, d3, d4, k1, k2] at h2
  simp only [sub_self, zero_mul, smul_zero, neg_zero, add_zero] at h2
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

include h in
/-- `C` commutes with `A_i` -/
theorem CC_A {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    A i * CC (brk A) i j l = CC (brk A) i j l * A i := by
  have c : ∀ i j, i ≠ j → A i * brk A j - brk A j * A i = 0 := fun i j hij => sub_eq_zero.2 (h.comm i j hij)
  have p1 := push (A j) _ _ _ (h.w1 j l hjl)
  have p2 := push (A l) _ _ _ (h.w2 l j hjl.symm)
  have p3 := push (A j) _ _ _ (h.w3 j l hjl)
  have p4 := push (A l) _ _ _ (h.w1 l j hjl.symm)
  rw [c j l hjl, mul_zero, add_zero] at p1
  rw [c l j hjl.symm, zero_mul, zero_mul, zero_add] at p2
  rw [c j l hjl, mul_zero, zero_mul, add_zero] at p3
  rw [c l j hjl.symm, mul_zero, add_zero] at p4
  have key := cert (b := brk A j) (c := brk A l) (x := XX A i) (y := XX A j) (z := XX A l)
    (XX_sum' hij hil hjl) p1 p2 p3 p4 (K_rel h hil hij hjl.symm) (K_rel h hij hil hjl)
  have e : A i * CC (brk A) i j l - CC (brk A) i j l * A i =
      XX A i * brk A j * brk A l + brk A j * brk A l * XX A i + brk A l * XX A i * brk A j
      + brk A i * (A i * brk A j - brk A j * A i) * brk A l + brk A i * brk A j * (A i * brk A l - brk A l * A i)
      + (A i * brk A j - brk A j * A i) * brk A l * brk A i + brk A j * (A i * brk A l - brk A l * A i) * brk A i
      + (A i * brk A l - brk A l * A i) * brk A i * brk A j
      + brk A l * brk A i * (A i * brk A j - brk A j * A i) := by
    simp only [CC, XX]; noncomm_ring
  rw [key, c i j hij, c i l hil] at e
  simp only [zero_mul, mul_zero, add_zero] at e
  exact sub_eq_zero.1 e

omit [CharZero K] in
theorem CC_rot (B : Fin 3 → End K V) (i j l : Fin 3) : CC B j l i = CC B i j l := by
  simp only [CC]; abel

/-- `C` -/
def Cp (A : Fin 3 → End K V) : End K V := CC (brk A) 0 1 2
/-- `C'` -/
def Cm (A : Fin 3 → End K V) : End K V := CC (brk A) 0 2 1

omit [CharZero K] in
theorem CC_cases {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    CC (brk A) i j l = Cp A ∨ CC (brk A) i j l = Cm A := by
  have r := CC_rot (brk A)
  have a1 := r 0 1 2; have a2 := r 1 2 0; have b1 := r 0 2 1; have b2 := r 2 1 0
  rw [a1] at a2; rw [b1] at b2
  unfold Cp Cm
  revert hij hil hjl
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [a1, a2, b1, b2]

include h in
theorem Cp_A (i : Fin 3) : A i * Cp A = Cp A * A i := by
  have r := CC_rot (brk A)
  have a1 := r 0 1 2; have a2 := r 1 2 0
  rw [a1] at a2
  fin_cases i
  · exact CC_A h (by decide) (by decide) (by decide)
  · have := CC_A h (i := 1) (j := 2) (l := 0) (by decide) (by decide) (by decide); rwa [a1] at this
  · have := CC_A h (i := 2) (j := 0) (l := 1) (by decide) (by decide) (by decide); rwa [a2] at this

include h in
theorem Cm_A (i : Fin 3) : A i * Cm A = Cm A * A i := by
  have r := CC_rot (brk A)
  have a1 := r 0 2 1; have a2 := r 2 1 0
  rw [a1] at a2
  fin_cases i
  · exact CC_A h (by decide) (by decide) (by decide)
  · have := CC_A h (i := 1) (j := 0) (l := 2) (by decide) (by decide) (by decide); rwa [a2] at this
  · have := CC_A h (i := 2) (j := 1) (l := 0) (by decide) (by decide) (by decide); rwa [a1] at this

omit [CharZero K] in
theorem comm_brk {T : End K V} (hT : ∀ i, A i * T = T * A i) (i : Fin 3) : brk A i * T = T * brk A i := by
  simp only [brk, sub_mul, mul_sub]
  rw [mul_assoc, hT, ← mul_assoc, hT, mul_assoc, mul_assoc (A (i + 2)), hT, ← mul_assoc (A (i + 2)), hT, mul_assoc]

include h in
omit [CharZero K] in
/-- `C B_i = B_i B_j B_l B_i` -/
theorem CC_B {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) :
    CC (brk A) i j l * brk A i = brk A i * brk A j * brk A l * brk A i := by
  have e1 : brk A j * brk A l * brk A i * brk A i = 0 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc (brk A l), h.w2 i l hil, mul_zero]
  have e2 : brk A l * brk A i * brk A j * brk A i = 0 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc (brk A i), h.w3 i j hij, mul_zero]
  rw [CC, add_mul, add_mul, e1, e2, add_zero, add_zero]

include h in
omit [CharZero K] in
theorem Cp_Cm : Cp A * Cm A = 0 :=
  cyc_mul_cyc (brk A) fun i j hij => ⟨h.w1 i j hij, h.w2 i j hij, h.w3 i j hij⟩

include h in
theorem Cm_Cp : Cm A * Cp A = 0 := by
  have c := comm_brk (Cm_A h)
  have : Cm A * Cp A = Cp A * Cm A := by
    have t : ∀ i j l, Cm A * (brk A i * brk A j * brk A l) = brk A i * brk A j * brk A l * Cm A := fun i j l => by
      have q : ∀ i, Commute (Cm A) (brk A i) := fun i => (c i).symm
      exact ((q i).mul_right (q j)).mul_right (q l)
    conv_lhs => rw [Cp, CC, mul_add, mul_add, t, t, t, ← add_mul, ← add_mul]
    rfl
  rw [this, Cp_Cm h]

include h in
omit [CharZero K] in
/-- a word beginning with `B_p B_p` is `0` or a power of `B_p` -/
theorem W_rep (p : Fin 3) (t : List (Fin 3)) :
    W (brk A) (p :: p :: t) = 0 ∨ W (brk A) (p :: p :: t) = brk A p ^ (t.length + 2) := by
  induction t with
  | nil => right; simp [W, pow_two]
  | cons q t ih =>
    by_cases hq : p = q
    · subst hq
      rcases ih with ih | ih
      · left; rw [W_cons, ih, mul_zero]
      · right; rw [W_cons, ih, ← pow_succ']; rfl
    · left
      simp only [W_cons]
      rw [← mul_assoc, ← mul_assoc, h.w1 p q hq, zero_mul]

include h in
theorem W_long {M : ℕ} (hM : ∀ i, brk A i ^ M = 0) (n : ℕ) (s : List (Fin 3)) (hs : 3 * n + M ≤ s.length)
    (h4 : 3 * n + 1 ≤ s.length) :
    ∃ y, W (brk A) s = Cp A ^ n * y ∨ W (brk A) s = Cm A ^ n * y := by
  induction n generalizing s with
  | zero => exact ⟨W (brk A) s, .inl (by simp)⟩
  | succ n ih =>
    match s, hs, h4 with
    | p :: q :: r :: t :: s, hs, h4 =>
      simp only [List.length_cons] at hs h4
      by_cases hpq : p = q
      · subst hpq
        refine ⟨0, .inl ?_⟩
        rw [mul_zero]
        rcases W_rep h p (r :: t :: s) with h0 | h0
        · exact h0
        · rw [h0]; exact pow_eq_zero_of_le (by simp only [List.length_cons]; omega) (hM p)
      by_cases hqr : q = r
      · subst hqr
        refine ⟨0, .inl ?_⟩
        simp only [W_cons]
        rw [← mul_assoc, ← mul_assoc, h.w2 q p (Ne.symm hpq), zero_mul, mul_zero]
      by_cases hpr : p = r
      · subst hpr
        refine ⟨0, .inl ?_⟩
        simp only [W_cons]
        rw [← mul_assoc, ← mul_assoc, h.w3 p q hpq, zero_mul, mul_zero]
      by_cases hqt : q = t
      · subst hqt
        refine ⟨0, .inl ?_⟩
        simp only [W_cons]
        rw [← mul_assoc (brk A q), ← mul_assoc (brk A q * brk A r), h.w3 q r hqr, zero_mul, mul_zero, mul_zero]
      by_cases hrt : r = t
      · subst hrt
        refine ⟨0, .inl ?_⟩
        simp only [W_cons]
        rw [← mul_assoc (brk A q), ← mul_assoc (brk A q * brk A r), h.w2 r q (Ne.symm hqr), zero_mul, mul_zero,
          mul_zero]
      have hpt : p = t := by revert hpq hqr hpr hqt hrt; revert p q r t; decide
      subst hpt
      obtain ⟨y, hy⟩ := ih (p :: s) (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      have e : W (brk A) (p :: q :: r :: p :: s) = CC (brk A) p q r * W (brk A) (p :: s) := by
        simp only [W_cons]; rw [← mul_assoc (CC _ _ _ _), CC_B h hpq hpr]; simp only [mul_assoc]
      rw [e]
      rcases CC_cases (A := A) hpq hpr hqr with hc | hc <;> rw [hc] <;> rcases hy with hy | hy <;> rw [hy]
      · exact ⟨y, .inl (by rw [pow_succ', mul_assoc])⟩
      · rcases n with _ | n
        · exact ⟨y, .inl (by simp)⟩
        · exact ⟨0, .inl (by rw [pow_succ', mul_assoc, ← mul_assoc, Cp_Cm h, zero_mul, mul_zero])⟩
      · rcases n with _ | n
        · exact ⟨y, .inr (by simp)⟩
        · exact ⟨0, .inl (by rw [pow_succ', mul_assoc, ← mul_assoc, Cm_Cp h, zero_mul, mul_zero])⟩
      · exact ⟨y, .inr (by rw [pow_succ', mul_assoc])⟩

include h in
/-- `lem:w2-cycles` on `V₀`: all sufficiently long words vanish -/
theorem words_vanish (hB : ∀ i, IsNilpotent (brk A i)) (hC : IsNilpotent (Cp A + Cm A)) :
    ∃ N, ∀ s : List (Fin 3), N ≤ s.length → W (brk A) s = 0 := by
  obtain ⟨k, hk⟩ := hC
  choose m hm using hB
  have hM : ∀ i, brk A i ^ (∑ i, m i) = 0 := fun i =>
    pow_eq_zero_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hm i)
  have e1 : ∀ n, Cp A * (Cp A + Cm A) ^ n = Cp A ^ (n + 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_add, pow_succ _ n, mul_assoc _ _ (Cm A), Cp_Cm h, mul_zero,
        add_zero, ← pow_succ, ← pow_succ]
  have e2 : ∀ n, Cm A * (Cp A + Cm A) ^ n = Cm A ^ (n + 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_add, pow_succ _ n, mul_assoc _ _ (Cp A), Cm_Cp h, mul_zero,
        zero_add, ← pow_succ, ← pow_succ]
  refine ⟨3 * (k + 1) + ∑ i, m i + 1, fun s hs => ?_⟩
  obtain ⟨y, hy | hy⟩ := W_long h hM (k + 1) s (by omega) (by omega)
  · rw [hy, ← e1, hk, mul_zero, zero_mul]
  · rw [hy, ← e2, hk, mul_zero, zero_mul]

end Circle.S45.Tri
