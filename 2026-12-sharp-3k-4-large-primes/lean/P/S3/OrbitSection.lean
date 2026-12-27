import P.S3.OrbitSubst

/-!
# S3/OrbitSection — B3.12: the transported section (w2-a6.tex, Proposition `lem:w2-posfields`, "Descent")

Source: "Define a map `ψ^*𝓗_Q ⇢ 𝓗_Q` by sending a section `Y(T, p)` to `Y(qT, M(T)^{-ᵀ}p)` … At `T = 0, ∞` it is
regular and respects the output orders; at a point `T_n` with `T_{n+1}` also constrained by the same kind of condition,
and `M^{±1}` regular, it carries the value condition at `T_{n+1}` to that at `T_n`; the remaining points … are boundedly
many, and at each of them the map has a pole of order bounded … Hence `ψ^*𝓗_Q → 𝓗_Q(𝖣)` for a divisor `𝖣` of
bounded degree."

For a section `c` of twist `k` (`GammaSet`), `W_a(T) = Σ_u c_{a,u}(Ñ(T)p) ζ^u T^u` is `π(T)^{3d_F+1}`
times the transported output; `ρ(T) = (T − 1)(T − ζ^R) π(T)` (`R = ⌊aQ⌋ − L`) kills the two boundary points
(`T_Q = 1`, the last point `T_R` of `𝒮`) and the zero of `π`. `cT c` (the coefficients of `ρ W`) is a section of twist
`k − (9 d_F + 8)` (`cT_mem`): the exponents move by at most `3(3d_F+1) + 5`, the multidegree is kept (`Ñ` is block
diagonal), and the value conditions at `T_s` follow from those of `c` at `T_{s+1}` (`OrbitValues`), or hold trivially
where `ρ(ζ^s) = 0`. This replaces the bundle map `ψ^*𝓗_Q → 𝓗_Q(𝖣)` by an explicit map of global sections.
-/

open Finset Circle MvPolynomial LaurentPolynomial

set_option linter.unusedSectionVars false

noncomputable section

namespace S3.Orb

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "𝐓" => LaurentPolynomial.T
local notation "𝐂" => LaurentPolynomial.C

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool)
  (hne : ∀ a, (T.digitsOfArc Q closed a).Nonempty)

/-- multidegree of the outputs of arc `a` -/
def degA (dF : ℕ) (a : Idx m₁ m₂ m₃) : Fin 3 → ℕ := fun l => if l = listOf a then dF + 1 else dF

theorem sum_degA (dF : ℕ) (a : Idx m₁ m₂ m₃) : ∑ l, (degA dF a l : ℤ) = 3 * dF + 1 := by
  simp only [degA, Fin.sum_univ_three]
  rcases a with i | i | i <;> simp [listOf] <;> ring

/-- `W_a(T) = Σ_u c_{a,u}(Ñ(T) p) ζ^u T^u` -/
def Wa (c : Idx m₁ m₂ m₃ → ℤ → Rp) (a : Idx m₁ m₂ m₃) : Rp[T;T⁻¹] :=
  ∑ u ∈ T.digitsOfArc Q closed a, subst T Q closed hne (c a u) * 𝐂 (MvPolynomial.C (zeta Q ^ u)) * 𝐓 u

/-- the last point of `𝒮` -/
def Rcut (L : ℕ) : ℕ := ⌊T.A.mass * Q⌋₊ - L

/-- `ρ(T) = (T − 1)(T − ζ^R) π(T)` -/
def rho (L : ℕ) : Rp[T;T⁻¹] :=
  (𝐓 1 - 1) * (𝐓 1 - 𝐂 (MvPolynomial.C (zeta Q ^ Rcut T Q L))) * piL' T Q closed hne

/-- **the transported section**: the coefficients of `ρ W` -/
def cT (L : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → Rp) : Idx m₁ m₂ m₃ → ℤ → Rp :=
  fun a u => (rho T Q closed hne L * Wa T Q closed hne c a).coeff u

/-! ## support -/

theorem SuppIn_rho (L : ℕ) : LR.SuppIn (rho T Q closed hne L) 0 5 := by
  have h1 : LR.SuppIn (𝐓 1 - 1 : Rp[T;T⁻¹]) 0 1 :=
    SuppIn_sub ((LR.SuppIn.T 1).mono (by norm_num) le_rfl) (by simpa using (LR.SuppIn.C (1 : Rp)).mono le_rfl zero_le_one)
  have h2 : LR.SuppIn (𝐓 1 - 𝐂 (MvPolynomial.C (zeta Q ^ Rcut T Q L)) : Rp[T;T⁻¹]) 0 1 :=
    SuppIn_sub ((LR.SuppIn.T 1).mono (by norm_num) le_rfl) ((LR.SuppIn.C _).mono le_rfl zero_le_one)
  exact ((h1.mul h2).mul (SuppIn_piL' T Q closed hne)).mono (by norm_num) (by norm_num)

theorem SuppIn_Wa {dF k : ℕ} {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hc : IK.TwistSupp T Q closed k c)
    (hh : ∀ a u, MultiHomog (c a u) (degA dF a)) (a : Idx m₁ m₂ m₃) :
    LR.SuppIn (Wa T Q closed hne c a) (IK.firstDigit T Q closed hne a)
      (lastDigit T Q closed hne a - k + 3 * (3 * dF + 1)) := by
  refine LR.SuppIn.sum _ _ fun u hu => ?_
  by_cases h0 : c a u = 0
  · rw [h0, map_zero, zero_mul, zero_mul]; exact LR.SuppIn.zero _ _
  obtain ⟨-, u', hu', hle⟩ := hc a u h0
  have hS := (subst_of_homog T Q closed hne ((multiHomog_iff _ _).1 (hh a u))).2
  rw [sum_degA] at hS
  have hu1 := IK.firstDigit_le T Q closed hne hu
  have hu2 : u' ≤ lastDigit T Q closed hne a := le_max' _ _ hu'
  refine ((hS.mul (LR.SuppIn.C _)).mul (LR.SuppIn.T u)).mono (by omega) (by omega)

theorem SuppIn_rhoW {dF k : ℕ} (L : ℕ) {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hc : IK.TwistSupp T Q closed k c)
    (hh : ∀ a u, MultiHomog (c a u) (degA dF a)) (a : Idx m₁ m₂ m₃) :
    LR.SuppIn (rho T Q closed hne L * Wa T Q closed hne c a) (IK.firstDigit T Q closed hne a)
      (lastDigit T Q closed hne a - (k - (9 * dF + 8) : ℤ)) :=
  ((SuppIn_rho T Q closed hne L).mul (SuppIn_Wa T Q closed hne hc hh a)).mono (by omega) (by omega)

theorem cT_twist {dF k : ℕ} (L : ℕ) (hk : 9 * dF + 8 ≤ k) {c : Idx m₁ m₂ m₃ → ℤ → Rp}
    (hc : IK.TwistSupp T Q closed k c) (hh : ∀ a u, MultiHomog (c a u) (degA dF a)) :
    IK.TwistSupp T Q closed (k - (9 * dF + 8)) (cT T Q closed hne L c) := by
  intro a u hu
  have hs := SuppIn_rhoW T Q closed hne L hc hh a u (Finsupp.mem_support_iff.2 hu)
  have hk' : ((k - (9 * dF + 8) : ℕ) : ℤ) = (k : ℤ) - (9 * dF + 8) := by push_cast [Nat.cast_sub hk]; ring
  refine ⟨?_, lastDigit T Q closed hne a, max'_mem _ _, ?_⟩
  · rw [digitsOfArc_eq T Q closed hne a, mem_Icc]; constructor <;> omega
  · omega

theorem YL_cT {dF k : ℕ} (L : ℕ) (hk : 9 * dF + 8 ≤ k) {c : Idx m₁ m₂ m₃ → ℤ → Rp}
    (hc : IK.TwistSupp T Q closed k c) (hh : ∀ a u, MultiHomog (c a u) (degA dF a)) (a : Idx m₁ m₂ m₃) :
    IK.YL T Q closed (cT T Q closed hne L c) a = rho T Q closed hne L * Wa T Q closed hne c a := by
  rw [IK.YL]
  symm
  refine eq_sum_coeff _ _ fun e he => ?_
  have hs := SuppIn_rhoW T Q closed hne L hc hh a e (Finsupp.mem_support_iff.2 he)
  rw [digitsOfArc_eq T Q closed hne a, mem_Icc]; constructor <;> omega

/-! ## multidegree -/

theorem HC_rho (L : ℕ) : HC (rho T Q closed hne L) 0 := by
  have h1 : HC (1 : Rp[T;T⁻¹]) 0 := by simpa using HC.T (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 0
  have := ((HC.T 1).sub h1).mul (((HC.T 1).sub (HC.C (isWeightedHomogeneous_C (R := ℂ)
    (wt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (zeta Q ^ Rcut T Q L)))).mul (HC_eval₂ (piP T Q closed hne)))
  simpa [rho, piL', mul_assoc] using this

theorem cT_homog {dF : ℕ} (L : ℕ) {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hh : ∀ a u, MultiHomog (c a u) (degA dF a))
    (a : Idx m₁ m₂ m₃) (u : ℤ) : MultiHomog (cT T Q closed hne L c a u) (degA dF a) := by
  rw [multiHomog_iff]
  have hW : HC (Wa T Q closed hne c a) (degA dF a) := by
    refine HC.sum _ _ fun u _ => ?_
    have := ((subst_of_homog T Q closed hne ((multiHomog_iff _ _).1 (hh a u))).1.mul
      (HC.C (isWeightedHomogeneous_C (R := ℂ) (wt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (zeta Q ^ u)))).mul (HC.T u)
    simpa using this
  have := (HC_rho T Q closed hne L).mul hW
  rw [zero_add] at this
  exact this u

/-! ## values at the grid points -/

/-- `ρ(ζ^s)` -/
def rhoS (L s : ℕ) : ℂ :=
  (tauS Q s - 1) * (tauS Q s - zeta Q ^ Rcut T Q L) * (piP T Q closed hne).eval (tauS Q s)

theorem ev_rho (L s : ℕ) : LR.ev Q s (rho T Q closed hne L) = MvPolynomial.C (rhoS T Q closed hne L s) := by
  have hT : LR.ev Q s (𝐓 1 : Rp[T;T⁻¹]) = MvPolynomial.C (tauS Q s) := by rw [LR.ev_T, mul_one]; rfl
  have hι : (LR.ev Q s).comp ιL = (algebraMap ℂ Rp) := by
    ext z; simp only [RingHom.comp_apply, ιL, LR.ev_C]; rfl
  have hπ : LR.ev Q s (piL' T Q closed hne) = MvPolynomial.C ((piP T Q closed hne).eval (tauS Q s)) := by
    rw [piL', Polynomial.hom_eval₂, hι, hT, ← Polynomial.eval₂_at_apply]; rfl
  rw [rho, map_mul, map_mul, map_sub, map_sub, hT, map_one, LR.ev_C, hπ, rhoS]
  simp only [map_mul, map_sub, map_one]

theorem Θ_C (s : ℕ) (z : ℂ) : Θ T Q closed hne s (MvPolynomial.C z) = MvPolynomial.C z := by
  rw [Θ, aeval_C]; rfl

theorem ev_Wa (s : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → Rp) (a : Idx m₁ m₂ m₃) :
    LR.ev Q s (Wa T Q closed hne c a) =
      Θ T Q closed hne s (∑ u ∈ T.digitsOfArc Q closed a, c a u * MvPolynomial.C ((zeta Q ^ ((s + 1 : ℕ) : ℤ)) ^ u)) := by
  rw [Wa, map_sum, map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [map_mul, map_mul, map_mul, ev_subst, LR.ev_C, LR.ev_T, Θ_C, mul_assoc]
  congr 1
  rw [IK.algebraMap_eq_C, ← map_mul]
  congr 1
  rw [← zpow_mul, ← zpow_add₀ zeta_ne_zero']
  congr 1
  push_cast; ring

/-- **`y'_l(T_s) = ρ(ζ^s) Θ_s(y_l(T_{s+1}))`** -/
theorem yAt_cT (L s : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → Rp) (hk : ∀ a, IK.YL T Q closed (cT T Q closed hne L c) a =
      rho T Q closed hne L * Wa T Q closed hne c a) (l : Fin 3) :
    T.yAt Q closed (cT T Q closed hne L c) s l =
      MvPolynomial.C (rhoS T Q closed hne L s) * Θ T Q closed hne s (T.yAt Q closed c (s + 1) l) := by
  have e1 : T.yAt Q closed (cT T Q closed hne L c) s l =
      ∑ a ∈ arcsOf l, LR.ev Q s (IK.YL T Q closed (cT T Q closed hne L c) a) := by
    rw [Trio.yAt]; refine sum_congr rfl fun a _ => ?_; rw [IK.ev_YL]
  rw [e1, Trio.yAt, map_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [hk a, map_mul, ev_rho, ev_Wa]

/-! ## the value conditions -/

theorem Θ_lsum_xAt (s : ℕ) (l : Fin 3) :
    Θ T Q closed hne s (lsum l (T.xAt Q closed (s + 1))) =
      MvPolynomial.C ((piP T Q closed hne).eval (tauS Q s)) * lsum l (T.xAt Q closed s) := by
  rw [lsum, lsum, map_sum, mul_sum]
  exact sum_congr rfl fun a _ => theta_xAt T Q closed hne s a

theorem Θ_aeval_xAt (s : ℕ) (f : Rp) {d : ℕ} (hf : f.IsHomogeneous d) :
    Θ T Q closed hne s (aeval (T.xAt Q closed (s + 1)) f) =
      MvPolynomial.C ((piP T Q closed hne).eval (tauS Q s) ^ d) * aeval (T.xAt Q closed s) f := by
  have h1 : Θ T Q closed hne s (aeval (T.xAt Q closed (s + 1)) f) =
      aeval (fun a => Θ T Q closed hne s (T.xAt Q closed (s + 1) a)) f := by
    rw [← comp_aeval]; rfl
  have h2 : (fun a => Θ T Q closed hne s (T.xAt Q closed (s + 1) a)) =
      (piP T Q closed hne).eval (tauS Q s) • T.xAt Q closed s := by
    funext a; rw [theta_xAt, Pi.smul_apply, MvPolynomial.smul_eq_C_mul]
  rw [h1, h2, hf.aeval_smul, MvPolynomial.smul_eq_C_mul]

theorem tauS_Q : tauS Q Q = 1 := by rw [tauS, zpow_natCast, zeta_pow_self]

theorem inv_factor (s : ℕ) :
    (1 : ℂ) / ((Q : ℂ) * tauS Q (s + 1) ^ (Q - 1)) = zeta Q * (1 / ((Q : ℂ) * tauS Q s ^ (Q - 1))) := by
  have hz := zeta_ne_zero' (Q := Q)
  have hτ := tauS_ne_zero Q s
  have hQ : (Q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have hζ : zeta Q ^ (Q - 1) * zeta Q = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne Q)), zeta_pow_self]
  rw [tauS_succ, mul_pow, eq_inv_of_mul_eq_one_left hζ]
  field_simp

theorem Θ_rNum (Rsp : SeparatedResponse m₁ m₂ m₃) (s : ℕ) (l : Fin 3) {d : ℕ}
    (hn : (Rsp.num l).IsHomogeneous (d + 1)) (hd : (Rsp.den l).IsHomogeneous d)
    (h0 : lsum l (T.xAt Q closed s) = 0) (h1 : lsum l (T.xAt Q closed (s + 1)) = 0) :
    Θ T Q closed hne s (T.rNum Rsp Q closed (s + 1) l) =
      MvPolynomial.C ((piP T Q closed hne).eval (tauS Q s)) ^ (d + 1) * T.rNum Rsp Q closed s l := by
  set π := (piP T Q closed hne).eval (tauS Q s)
  have hD := theta_xDer T Q closed hne s l h0 h1
  have ht : Θ T Q closed hne s (lsum l (T.xDerAt Q closed (s + 1))) *
      Θ T Q closed hne s (MvPolynomial.C (1 / ((Q : ℂ) * (zeta Q ^ ((s + 1 : ℕ) : ℤ)) ^ (Q - 1)))) =
      MvPolynomial.C π * (lsum l (T.xDerAt Q closed s) * MvPolynomial.C (1 / ((Q : ℂ) * (zeta Q ^ (s : ℤ)) ^ (Q - 1)))) := by
    rw [Θ_C, show (zeta Q ^ ((s + 1 : ℕ) : ℤ)) = tauS Q (s + 1) from rfl, inv_factor, map_mul,
      ← mul_assoc, mul_comm (Θ T Q closed hne s _), hD]
    ring
  have hbv : Θ T Q closed hne s (lsum l (fun a => MvPolynomial.C ((T.startOf a : ℝ) : ℂ) * T.xAt Q closed (s + 1) a)) =
      MvPolynomial.C π * lsum l (fun a => MvPolynomial.C ((T.startOf a : ℝ) : ℂ) * T.xAt Q closed s a) := by
    rw [lsum, lsum, map_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [map_mul, Θ_C, theta_xAt]; ring
  simp only [Trio.rNum]
  simp only [map_sub, map_add, map_mul]
  rw [ht, hbv, Θ_aeval_xAt T Q closed hne s _ hd, Θ_aeval_xAt T Q closed hne s _ hn]
  simp only [map_pow]
  ring

theorem Θ_rDen (Rsp : SeparatedResponse m₁ m₂ m₃) (s : ℕ) (l : Fin 3) {d : ℕ}
    (hd : (Rsp.den l).IsHomogeneous d) :
    Θ T Q closed hne s (T.rDen Rsp Q closed (s + 1) l) =
      MvPolynomial.C ((piP T Q closed hne).eval (tauS Q s)) ^ d * T.rDen Rsp Q closed s l := by
  rw [Trio.rDen, Θ_aeval_xAt T Q closed hne s _ hd, map_pow, Trio.rDen]

theorem piP_ne_of_rhoS {L s : ℕ} (h : rhoS T Q closed hne L s ≠ 0) : (piP T Q closed hne).eval (tauS Q s) ≠ 0 :=
  fun h' => h (by rw [rhoS, h', mul_zero])

/-- **the value condition on `Ω'`** for the transported section -/
theorem cT_omega (L : ℕ) {c : Idx m₁ m₂ m₃ → ℤ → Rp}
    (hYL : ∀ a, IK.YL T Q closed (cT T Q closed hne L c) a = rho T Q closed hne L * Wa T Q closed hne c a)
    (hc : ∀ s ∈ Icc (⌊T.A.mass * Q⌋₊ + 1) Q, ∀ l l' : Fin 3,
      T.yAt Q closed c s l * lsum l' (T.xAt Q closed s) = T.yAt Q closed c s l' * lsum l (T.xAt Q closed s)) :
    ∀ s ∈ Icc (⌊T.A.mass * Q⌋₊ + 1) Q, ∀ l l' : Fin 3,
      T.yAt Q closed (cT T Q closed hne L c) s l * lsum l' (T.xAt Q closed s) =
        T.yAt Q closed (cT T Q closed hne L c) s l' * lsum l (T.xAt Q closed s) := by
  intro s hs l l'
  rw [yAt_cT T Q closed hne L s c hYL, yAt_cT T Q closed hne L s c hYL]
  by_cases hρ : rhoS T Q closed hne L s = 0
  · simp [hρ]
  have hsQ : s ≠ Q := by
    rintro rfl; apply hρ; rw [rhoS, tauS_Q]; ring
  have hs1 : s + 1 ∈ Icc (⌊T.A.mass * Q⌋₊ + 1) Q := by
    rw [mem_Icc] at hs ⊢; omega
  have hπ := piP_ne_of_rhoS T Q closed hne hρ
  have key := congrArg (Θ T Q closed hne s) (hc (s + 1) hs1 l l')
  rw [map_mul, map_mul, Θ_lsum_xAt, Θ_lsum_xAt] at key
  have hC : MvPolynomial.C ((piP T Q closed hne).eval (tauS Q s)) ≠ (0 : Rp) := by
    rwa [Ne, MvPolynomial.C_eq_zero]
  have key' : Θ T Q closed hne s (T.yAt Q closed c (s + 1) l) * lsum l' (T.xAt Q closed s) =
      Θ T Q closed hne s (T.yAt Q closed c (s + 1) l') * lsum l (T.xAt Q closed s) := by
    apply mul_left_cancel₀ hC
    linear_combination key
  rw [mul_assoc, key', ← mul_assoc]

/-- **the value condition on `𝒮`** for the transported section -/
theorem cT_S (Rsp : SeparatedResponse m₁ m₂ m₃) (L : ℕ) {c : Idx m₁ m₂ m₃ → ℤ → Rp}
    (hYL : ∀ a, IK.YL T Q closed (cT T Q closed hne L c) a = rho T Q closed hne L * Wa T Q closed hne c a)
    (hin : ∀ n ∈ Icc 1 (⌊T.A.mass * Q⌋₊ - L), ∀ l, lsum l (T.xAt Q closed n) = 0)
    (hc : ∀ s ∈ Icc 1 (⌊T.A.mass * Q⌋₊ - L), ∀ l l' : Fin 3,
      T.yAt Q closed c s l * T.rNum Rsp Q closed s l' * T.rDen Rsp Q closed s l =
        T.yAt Q closed c s l' * T.rNum Rsp Q closed s l * T.rDen Rsp Q closed s l') :
    ∀ s ∈ Icc 1 (⌊T.A.mass * Q⌋₊ - L), ∀ l l' : Fin 3,
      T.yAt Q closed (cT T Q closed hne L c) s l * T.rNum Rsp Q closed s l' * T.rDen Rsp Q closed s l =
        T.yAt Q closed (cT T Q closed hne L c) s l' * T.rNum Rsp Q closed s l * T.rDen Rsp Q closed s l' := by
  intro s hs l l'
  rw [yAt_cT T Q closed hne L s c hYL, yAt_cT T Q closed hne L s c hYL]
  by_cases hρ : rhoS T Q closed hne L s = 0
  · simp [hρ]
  have hsR : s ≠ Rcut T Q L := by
    rintro rfl; apply hρ; rw [rhoS, tauS, zpow_natCast]; ring
  have hs1 : s + 1 ∈ Icc 1 (⌊T.A.mass * Q⌋₊ - L) := by
    rw [mem_Icc] at hs ⊢; rw [Rcut] at hsR; omega
  have hπ := piP_ne_of_rhoS T Q closed hne hρ
  obtain ⟨d, hdn, hdd⟩ := Rsp.homog l
  obtain ⟨d', hdn', hdd'⟩ := Rsp.homog l'
  have key := congrArg (Θ T Q closed hne s) (hc (s + 1) hs1 l l')
  rw [map_mul, map_mul, map_mul, map_mul,
    Θ_rNum T Q closed hne Rsp s l' hdn' hdd' (hin s hs l') (hin (s + 1) hs1 l'),
    Θ_rNum T Q closed hne Rsp s l hdn hdd (hin s hs l) (hin (s + 1) hs1 l),
    Θ_rDen T Q closed hne Rsp s l hdd, Θ_rDen T Q closed hne Rsp s l' hdd'] at key
  set P := MvPolynomial.C ((piP T Q closed hne).eval (tauS Q s))
  have hC : P ^ (d + d' + 1) ≠ (0 : Rp) := pow_ne_zero _ (by rwa [Ne, MvPolynomial.C_eq_zero])
  have key' : Θ T Q closed hne s (T.yAt Q closed c (s + 1) l) * T.rNum Rsp Q closed s l' * T.rDen Rsp Q closed s l =
      Θ T Q closed hne s (T.yAt Q closed c (s + 1) l') * T.rNum Rsp Q closed s l * T.rDen Rsp Q closed s l' := by
    apply mul_left_cancel₀ hC
    linear_combination key
  linear_combination (MvPolynomial.C (rhoS T Q closed hne L s)) * key'

/-- **the transported section is a section of twist `k − (9 d_F + 8)`** -/
theorem cT_mem (Rsp : SeparatedResponse m₁ m₂ m₃) {L dF k : ℕ} (hk : 9 * dF + 8 ≤ k)
    (hin : ∀ n ∈ Icc 1 (⌊T.A.mass * Q⌋₊ - L), ∀ l, lsum l (T.xAt Q closed n) = 0)
    {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hc : c ∈ T.GammaSet Rsp Q closed L dF k) :
    cT T Q closed hne L c ∈ T.GammaSet Rsp Q closed L dF (k - (9 * dF + 8)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hh : ∀ a u, MultiHomog (c a u) (degA dF a) := h2
  have hYL := YL_cT T Q closed hne L hk h1 hh
  exact ⟨cT_twist T Q closed hne L hk h1 hh, fun a u => cT_homog T Q closed hne L hh a u,
    cT_omega T Q closed hne L hYL h3, cT_S T Q closed hne Rsp L hYL hin h4⟩

end S3.Orb
