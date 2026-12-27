import P.QA.LocForm
import P.QA.Forms

/-!
# QA/FhatAlg — `s F_loc` on adapted vectors, over an extension field (`lem:w3-expansion`, algebraic form)

Over a field `L ⊇ ℂ` and `O = L⟦X⟧`: for `p ∈ E` and `m ∈ D` put `av p m = p + e(u m) + X π m`; then `D_X (av p m) =
p + X m`, and (`Fhat_av`)
`F̂(av p₁ m₁, av p₂ m₂, av p₃ m₃) ≡ J(m₁, m₂, m₃) + X S(p₁, p₂, p₃) + X² (S(m₁,p₂,p₃) + S(p₁,m₂,p₃) + S(p₁,p₂,m₃))`
modulo `X³`. Every vector used in `lem:w3-pole` is of this form.
-/

open Matrix Circle PowerSeries

noncomputable section

namespace QA

section tR

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]

/-- trilinear evaluation -/
def tR (τ : ι → ι → ι → R) (a b c : ι → R) : R := ∑ i, a i * ∑ j, b j * ∑ k, c k * τ i j k

/-- change of basis in the three slots -/
def tr3 (τ : ι → ι → ι → R) (A B D : Matrix ι ι R) : ι → ι → ι → R :=
  fun i j k => ∑ u, A u i * ∑ v, B v j * ∑ w, D w k * τ u v w

theorem slot (a : ι → R) (A : Matrix ι ι R) (g : ι → R) :
    ∑ i, a i * ∑ u, A u i * g u = ∑ u, (A *ᵥ a) u * g u := by
  simp only [Finset.mul_sum, mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pull (b : ι → R) (c : ι → R) (g : ι → ι → R) :
    ∑ j, b j * ∑ u, c u * g u j = ∑ u, c u * ∑ j, b j * g u j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem tR_tr3 (τ : ι → ι → ι → R) (A B D : Matrix ι ι R) (a b c : ι → R) :
    tR (tr3 τ A B D) a b c = tR τ (A *ᵥ a) (B *ᵥ b) (D *ᵥ c) := by
  have e1 : ∀ i, ∑ j, b j * ∑ k, c k * ∑ u, A u i * ∑ v, B v j * ∑ w, D w k * τ u v w =
      ∑ u, A u i * ∑ v, (B *ᵥ b) v * ∑ w, (D *ᵥ c) w * τ u v w := by
    intro i
    have h1 : ∀ j, ∑ k, c k * ∑ u, A u i * ∑ v, B v j * ∑ w, D w k * τ u v w =
        ∑ u, A u i * ∑ v, B v j * ∑ w, (D *ᵥ c) w * τ u v w := fun j => by
      rw [pull c (fun u => A u i) fun u k => ∑ v, B v j * ∑ w, D w k * τ u v w]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [pull c (fun v => B v j) fun v k => ∑ w, D w k * τ u v w]
      congr 1
      exact Finset.sum_congr rfl fun v _ => by rw [slot c D fun w => τ u v w]
    simp only [h1]
    rw [pull b (fun u => A u i) fun u j => ∑ v, B v j * ∑ w, (D *ᵥ c) w * τ u v w]
    exact Finset.sum_congr rfl fun u _ => by rw [slot b B fun v => ∑ w, (D *ᵥ c) w * τ u v w]
  simp only [tR, tr3, e1]
  exact slot a A fun u => ∑ v, (B *ᵥ b) v * ∑ w, (D *ᵥ c) w * τ u v w

theorem tR_add_tensor (τ σ : ι → ι → ι → R) (a b c : ι → R) :
    tR (fun i j k => τ i j k + σ i j k) a b c = tR τ a b c + tR σ a b c := by
  simp only [tR, mul_add, Finset.sum_add_distrib]

theorem tR_smul_tensor (r : R) (τ : ι → ι → ι → R) (a b c : ι → R) :
    tR (fun i j k => r * τ i j k) a b c = r * tR τ a b c := by
  simp only [tR, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem tR_add1 (τ : ι → ι → ι → R) (a a' b c : ι → R) : tR τ (a + a') b c = tR τ a b c + tR τ a' b c := by
  simp only [tR, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem tR_add2 (τ : ι → ι → ι → R) (a b b' c : ι → R) : tR τ a (b + b') c = tR τ a b c + tR τ a b' c := by
  simp only [tR, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

theorem tR_add3 (τ : ι → ι → ι → R) (a b c c' : ι → R) : tR τ a b (c + c') = tR τ a b c + tR τ a b c' := by
  simp only [tR, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

theorem tR_smul1 (τ : ι → ι → ι → R) (r : R) (a b c : ι → R) : tR τ (r • a) b c = r * tR τ a b c := by
  simp only [tR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem tR_smul2 (τ : ι → ι → ι → R) (r : R) (a b c : ι → R) : tR τ a (r • b) c = r * tR τ a b c := by
  simp only [tR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem tR_smul3 (τ : ι → ι → ι → R) (r : R) (a b c : ι → R) : tR τ a b (r • c) = r * tR τ a b c := by
  simp only [tR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem tR_map {S : Type*} [CommRing S] (f : R →+* S) (τ : ι → ι → ι → R) (a b c : ι → R) :
    f (tR τ a b c) = tR (fun i j k => f (τ i j k)) (fun i => f (a i)) (fun i => f (b i)) fun i => f (c i) := by
  simp only [tR, map_sum, map_mul]

theorem tR_dvd {τ : ι → ι → ι → R} {d : R} (h : ∀ i j k, d ∣ τ i j k) (a b c : ι → R) : d ∣ tR τ a b c :=
  Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (Finset.dvd_sum fun j _ => Dvd.dvd.mul_left
    (Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (h i j k) _) _) _

theorem tR_zero {τ : ι → ι → ι → R} (h : ∀ i j k, τ i j k = 0) (a b c : ι → R) : tR τ a b c = 0 := by
  simp [tR, h]

theorem tR_single [DecidableEq ι] (τ : ι → ι → ι → R) (i j k : ι) :
    tR τ (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) = τ i j k := by
  simp [tR, Pi.single_apply, Finset.sum_ite_eq']

end tR

variable {m₁ m₂ m₃ : ℕ}

theorem tri_eq_tR {L : Type} [Field L] (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L)
    (a b c : Idx m₁ m₂ m₃ → L) : tri τ a b c = tR τ a b c := by
  rw [tri_eq_sum]
  simp only [tR, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem tri3_eq_tR (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (a b c : Idx m₁ m₂ m₃ → ℂ) : Circle.tri3 τ a b c = tR τ a b c := by
  simp only [Circle.tri3, tR, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L] (T : Trio m₁ m₂ m₃)

/-- the projection `π` over `L` -/
def pwL (L : Type) [Field L] [Algebra ℂ L] : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) L := (pwM T).map (algebraMap ℂ L)

variable {T}

theorem listSum_zero {F : Type*} [Field F] (v : Idx m₁ m₂ m₃ → F) : listSum 0 v = ∑ i, v (Sum.inl i) := by
  change ∑ u ∈ Finset.univ.filter (fun u => listOf u = 0), v u = _
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [listOf]

theorem listSum_one {F : Type*} [Field F] (v : Idx m₁ m₂ m₃ → F) : listSum 1 v = ∑ i, v (Sum.inr (Sum.inl i)) := by
  change ∑ u ∈ Finset.univ.filter (fun u => listOf u = 1), v u = _
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [listOf]

theorem listSum_two {F : Type*} [Field F] (v : Idx m₁ m₂ m₃ → F) : listSum 2 v = ∑ i, v (Sum.inr (Sum.inr i)) := by
  change ∑ u ∈ Finset.univ.filter (fun u => listOf u = 2), v u = _
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [listOf]

theorem pwM_sq (h : MassPos T) : pwM T * pwM T = pwM T := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec]
  set u := pwM T *ᵥ v
  have hu : u ∈ (zeroSum : Submodule ℂ _) := pwM_mem h v
  have hs : ∀ l : Fin 3, listSum l u = 0 := fun l => by
    simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker] at hu; exact hu l
  have e : ∀ {m : ℕ} (x y : Fin m → ℝ) (w : Fin m → ℂ), ∑ i, w i = 0 → Fuchs.projE x y *ᵥ w = w := by
    intro m x y w hw; rw [projE_mulVec, hw]; simp
  rw [pwM_mulVec_A, e, e, e]
  · funext a; rcases a with a | a | a <;> rfl
  · rw [← listSum_two]; exact hs 2
  · rw [← listSum_one]; exact hs 1
  · rw [← listSum_zero]; exact hs 0

omit [Algebra ℝ L] [CharZero L] in
theorem pwL_sq (h : MassPos T) : pwL T L * pwL T L = pwL T L := by
  rw [pwL, ← Matrix.map_mul, pwM_sq h]

omit [Algebra ℝ L] [CharZero L] in
theorem uvec_pwL (h : MassPos T) (m : Idx m₁ m₂ m₃ → L) : uvec (pwL T L *ᵥ m) = 0 := by
  have h1 : ∀ b, ∀ l : Fin 3, ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), pwM T a b = 0 := by
    intro b l
    have := pwM_mem h (Pi.single b 1)
    simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker] at this
    have := this l
    simpa [listSum] using this
  funext l
  rw [uvec_apply, Pi.zero_apply]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.sum_mul]
  have := congrArg (algebraMap ℂ L) (h1 b l)
  rw [map_sum, map_zero] at this
  simp only [pwL, Matrix.map_apply, this, zero_mul]

theorem mem_E_iff_uvec' {F : Type} [Field F] {x : Idx m₁ m₂ m₃ → F} : x ∈ EL m₁ m₂ m₃ F ↔ uvec x = 0 := by
  rw [show EL m₁ m₂ m₃ F = LinearMap.ker uvec from zeroSum_eq_ker]; rfl

omit [Algebra ℝ L] [CharZero L] in
theorem pwL_mem (h : MassPos T) (m : Idx m₁ m₂ m₃ → L) : pwL T L *ᵥ m ∈ EL m₁ m₂ m₃ L := by
  exact mem_E_iff_uvec'.mpr (uvec_pwL h m)

omit [Algebra ℝ L] [CharZero L] in
theorem pwL_of_mem {p : Idx m₁ m₂ m₃ → L} (hp : p ∈ EL m₁ m₂ m₃ L) : pwL T L *ᵥ p = p := by
  have hs : ∀ l : Fin 3, listSum l p = 0 := fun l => by
    simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker] at hp; exact hp l
  have e : ∀ a b, (1 - pwM T) a b = (1 - pwM T) a b := fun _ _ => rfl
  have key : (pwL T L - 1) *ᵥ p = 0 := by
    have h0 := hs 0
    have h1 := hs 1
    have h2 := hs 2
    rw [listSum_zero] at h0
    rw [listSum_one] at h1
    rw [listSum_two] at h2
    funext a
    rcases a with a | a | a <;>
      simp only [mulVec, dotProduct, pwL, pwM, Fuchs.blk3, Fuchs.projE, Fuchs.Bmat, Fintype.sum_sum_type,
        Matrix.sub_apply, Matrix.map_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.smul_apply, vecMulVec_apply, Matrix.zero_apply, smul_eq_mul, mul_one, map_zero,
        Matrix.one_apply, reduceCtorEq, if_false, sub_self, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        Sum.inl.injEq, Sum.inr.injEq, map_sub, Pi.zero_apply]
    · rw [Finset.sum_congr rfl fun x _ => show _ = -(algebraMap ℂ L (1 / (Fuchs.mass T.A.b T.A.e : ℂ) *
        Fuchs.widths T.A.b T.A.e a)) * p (Sum.inl x) by split_ifs <;> simp, ← Finset.mul_sum, h0, mul_zero]
    · rw [Finset.sum_congr rfl fun x _ => show _ = -(algebraMap ℂ L (1 / (Fuchs.mass T.B.b T.B.e : ℂ) *
        Fuchs.widths T.B.b T.B.e a)) * p (Sum.inr (Sum.inl x)) by split_ifs <;> simp, ← Finset.mul_sum, h1, mul_zero]
    · rw [Finset.sum_congr rfl fun x _ => show _ = -(algebraMap ℂ L (1 / (Fuchs.mass T.C.b T.C.e : ℂ) *
        Fuchs.widths T.C.b T.C.e a)) * p (Sum.inr (Sum.inr x)) by split_ifs <;> simp, ← Finset.mul_sum, h2, mul_zero]
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at key
  exact key

/-- constants in `O` -/
def cv (a : Idx m₁ m₂ m₃ → L) : Idx m₁ m₂ m₃ → L⟦X⟧ := fun i => C (a i)

variable (T) in
/-- the adapted vector `av p m = p + e(u m) + X π m` -/
def av (p m : Idx m₁ m₂ m₃ → L) : Idx m₁ m₂ m₃ → L⟦X⟧ :=
  cv (p + (m - pwL T L *ᵥ m)) + (X : L⟦X⟧) • cv (pwL T L *ᵥ m)

theorem mapC_mulVec (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) L) (a : Idx m₁ m₂ m₃ → L) :
    M.map (C (R := L)) *ᵥ cv a = cv (M *ᵥ a) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, cv, map_sum, map_mul]

theorem cv_add (a b : Idx m₁ m₂ m₃ → L) : cv (a + b) = cv a + cv b := by funext i; simp [cv]

variable (T) in
/-- `D_X` over `L⟦X⟧` -/
def DXL (L : Type) [Field L] [Algebra ℂ L] : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) L⟦X⟧ :=
  (pwL T L).map C + (X : L⟦X⟧) • (1 - pwL T L).map C

/-- `D_X (av p m) = p + X m` -/
theorem DXL_av (h : MassPos T) {p : Idx m₁ m₂ m₃ → L} (hp : p ∈ EL m₁ m₂ m₃ L) (m : Idx m₁ m₂ m₃ → L) :
    DXL T L *ᵥ av T p m = cv p + (X : L⟦X⟧) • cv m := by
  have e1 : pwL T L *ᵥ (pwL T L *ᵥ m) = pwL T L *ᵥ m := by rw [mulVec_mulVec, pwL_sq h]
  have e2 : pwL T L *ᵥ (p + (m - pwL T L *ᵥ m)) = p := by
    rw [mulVec_add, mulVec_sub, pwL_of_mem hp, e1, sub_self, add_zero]
  have e3 : (1 - pwL T L) *ᵥ (p + (m - pwL T L *ᵥ m)) = m - pwL T L *ᵥ m := by
    rw [sub_mulVec, one_mulVec, e2]; abel
  have e4 : (1 - pwL T L) *ᵥ (pwL T L *ᵥ m) = 0 := by rw [sub_mulVec, one_mulVec, e1, sub_self]
  rw [DXL, av, add_mulVec, smul_mulVec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]
  simp only [mapC_mulVec, e1, e2, e3, e4]
  have e5 : cv m = cv (m - pwL T L *ᵥ m) + cv (pwL T L *ᵥ m) := by rw [← cv_add, sub_add_cancel]
  rw [e5]
  have e6 : cv (0 : Idx m₁ m₂ m₃ → L) = 0 := by funext i; simp [cv]
  rw [e6]
  simp only [smul_zero, add_zero, smul_add]
  abel

theorem tR_C (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L) (a b c : Idx m₁ m₂ m₃ → L) :
    tR (fun i j k => C (τ i j k)) (cv a) (cv b) (cv c) = C (tri τ a b c) := by
  rw [tri_eq_tR, tR_map (C (R := L))]; rfl

/-- trilinear expansion on vectors `a + X a'` -/
theorem tR_C_expand (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L)
    (a a' b b' c c' : Idx m₁ m₂ m₃ → L) :
    tR (fun i j k => C (τ i j k)) (cv a + (X : L⟦X⟧) • cv a') (cv b + (X : L⟦X⟧) • cv b')
      (cv c + (X : L⟦X⟧) • cv c') = C (tri τ a b c) + X * C (tri τ a' b c + tri τ a b' c + tri τ a b c') +
      X ^ 2 * (C (tri τ a' b' c + tri τ a' b c' + tri τ a b' c') + X * C (tri τ a' b' c')) := by
  simp only [tR_add1, tR_add2, tR_add3, tR_smul1, tR_smul2, tR_smul3, tR_C, map_add]
  ring

theorem tR_J_av (h : MassPos T) {p₁ p₂ p₃ : Idx m₁ m₂ m₃ → L} (h₁ : p₁ ∈ EL m₁ m₂ m₃ L) (h₂ : p₂ ∈ EL m₁ m₂ m₃ L)
    (h₃ : p₃ ∈ EL m₁ m₂ m₃ L) (q₁ q₂ q₃ : Idx m₁ m₂ m₃ → L) :
    tR (fun i j k => C ((Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L) i j k)) (av T p₁ q₁) (av T p₂ q₂)
      (av T p₃ q₃) = C (tri Jform q₁ q₂ q₃) := by
  have hu : ∀ {p : Idx m₁ m₂ m₃ → L} (_ : p ∈ EL m₁ m₂ m₃ L) (q : Idx m₁ m₂ m₃ → L),
      uvec (p + (q - pwL T L *ᵥ q)) = uvec q := fun hp q => by
    rw [map_add, map_sub, uvec_pwL h, mem_E_iff_uvec'.mp hp]; simp
  rw [av, av, av, tR_C_expand]
  simp only [tri_J, hu h₁, hu h₂, hu h₃, uvec_pwL h]
  simp

variable (T) in
/-- the form `S'` over `L` agrees with `S` when two arguments have sum zero -/
def AgreeE (S' : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ a b c : Idx m₁ m₂ m₃ → ℂ,
    ((a ∈ (zeroSum : Submodule ℂ _) ∧ b ∈ (zeroSum : Submodule ℂ _)) ∨
      (a ∈ (zeroSum : Submodule ℂ _) ∧ c ∈ (zeroSum : Submodule ℂ _)) ∨
      (b ∈ (zeroSum : Submodule ℂ _) ∧ c ∈ (zeroSum : Submodule ℂ _))) →
    Circle.tri3 S' a b c = Circle.tri3 (T.Sneg (F := ℂ)) a b c

omit [Algebra ℝ L] [CharZero L] in
theorem agree_aux {δ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ} {A B D : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ}
    (h : ∀ a b c, tR δ (A *ᵥ a) (B *ᵥ b) (D *ᵥ c) = 0) (a b c : Idx m₁ m₂ m₃ → L) :
    tR (fun i j k => algebraMap ℂ L (δ i j k)) (A.map (algebraMap ℂ L) *ᵥ a) (B.map (algebraMap ℂ L) *ᵥ b)
      (D.map (algebraMap ℂ L) *ᵥ c) = 0 := by
  rw [← tR_tr3]
  refine tR_zero (fun i j k => ?_) _ _ _
  have h1 : tr3 δ A B D i j k = 0 := by rw [← tR_single (tr3 δ A B D), tR_tr3, h]
  have h2 := congrArg (algebraMap ℂ L) h1
  simp only [tr3, map_sum, map_mul, map_zero] at h2
  exact h2

theorem Sneg_map (i j k : Idx m₁ m₂ m₃) :
    algebraMap ℂ L (T.Sneg (F := ℂ) i j k) = T.Sneg (F := L) i j k := by
  have h : ∀ n : ℤ, algebraMap ℂ L (algebraMap ℝ ℂ (-(n : ℝ))) = algebraMap ℝ L (-(n : ℝ)) := fun n => by
    simp
  rcases i with i | i | i <;> rcases j with j | j | j <;> rcases k with k | k | k <;>
    simp only [Trio.Sneg, altExtend, map_zero, h, map_neg (algebraMap ℂ L)]

variable (T) in
/-- `S'` over `L` -/
def SpL (S' : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (L : Type) [Field L] [Algebra ℂ L] :
    Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L := fun i j k => algebraMap ℂ L (S' i j k)

theorem agree_sub {S' : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ} {a b c : Idx m₁ m₂ m₃ → L}
    (h : tR (fun i j k => algebraMap ℂ L (S' i j k - T.Sneg (F := ℂ) i j k)) a b c = 0) :
    tri (SpL S' L) a b c = tri (T.Sneg (F := L)) a b c := by
  rw [tri_eq_tR, tri_eq_tR, ← sub_eq_zero, ← h, sub_eq_add_neg, ← neg_one_mul, ← tR_smul_tensor, ← tR_add_tensor]
  congr 1
  funext i j k
  rw [map_sub, Sneg_map, SpL]; ring

theorem agree_L (h : MassPos T) {S' : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ} (hS : AgreeE T S')
    {a b c : Idx m₁ m₂ m₃ → L} : (a ∈ EL m₁ m₂ m₃ L → b ∈ EL m₁ m₂ m₃ L → tri (SpL S' L) a b c = S3 T a b c) ∧
      (a ∈ EL m₁ m₂ m₃ L → c ∈ EL m₁ m₂ m₃ L → tri (SpL S' L) a b c = S3 T a b c) ∧
      (b ∈ EL m₁ m₂ m₃ L → c ∈ EL m₁ m₂ m₃ L → tri (SpL S' L) a b c = S3 T a b c) := by
  have h0 : ∀ A B D : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ, (∀ a b c : Idx m₁ m₂ m₃ → ℂ,
      tri3 S' (A *ᵥ a) (B *ᵥ b) (D *ᵥ c) = tri3 (T.Sneg (F := ℂ)) (A *ᵥ a) (B *ᵥ b) (D *ᵥ c)) →
      ∀ a b c, tR (fun i j k => S' i j k - T.Sneg (F := ℂ) i j k) (A *ᵥ a) (B *ᵥ b) (D *ᵥ c) = 0 := by
    intro A B D hh a b c
    have := hh a b c
    rw [tri3_eq_tR, tri3_eq_tR, ← sub_eq_zero, sub_eq_add_neg, ← neg_one_mul, ← tR_smul_tensor,
      ← tR_add_tensor] at this
    rw [← this]; congr 1; funext i j k; ring
  have one : ∀ v : Idx m₁ m₂ m₃ → L, (1 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ).map (algebraMap ℂ L) *ᵥ v = v :=
    fun v => by rw [Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  have sw23 : ∀ a b c : Idx m₁ m₂ m₃ → L, tri (T.Sneg (F := L)) a b c = -tri (T.Sneg (F := L)) a c b := fun a b c =>
    tri_swap23 _ a b c
  have sw12 : ∀ a b c : Idx m₁ m₂ m₃ → L, tri (T.Sneg (F := L)) a b c = -tri (T.Sneg (F := L)) b a c := fun a b c =>
    tri_swap12 _ a b c
  refine ⟨fun ha hb => ?_, fun ha hc => ?_, fun hb hc => ?_⟩
  · rw [S3_eq_neg T ha hb]
    refine agree_sub ?_
    have := agree_aux (L := L) (h0 (pwM T) (pwM T) 1 fun a b c => hS _ _ _ (Or.inl ⟨pwM_mem h a, pwM_mem h b⟩)) a b c
    change tR _ (pwL T L *ᵥ a) (pwL T L *ᵥ b) _ = 0 at this
    rwa [one, pwL_of_mem ha, pwL_of_mem hb] at this
  · rw [S_swap23, S3_eq_neg T ha hc, ← sw23]
    refine agree_sub ?_
    have := agree_aux (L := L) (h0 (pwM T) 1 (pwM T) fun a b c =>
      hS _ _ _ (Or.inr (Or.inl ⟨pwM_mem h a, pwM_mem h c⟩))) a b c
    change tR _ (pwL T L *ᵥ a) _ (pwL T L *ᵥ c) = 0 at this
    rwa [one, pwL_of_mem ha, pwL_of_mem hc] at this
  · have e : S3 T a b c = tri (T.Sneg (F := L)) a b c := by
      rw [S_swap12, S_swap23, neg_neg, S3_eq_neg T hb hc, sw12 a, sw23 b a, neg_neg]
    rw [e]
    refine agree_sub ?_
    have := agree_aux (L := L) (h0 1 (pwM T) (pwM T) fun a b c =>
      hS _ _ _ (Or.inr (Or.inr ⟨pwM_mem h b, pwM_mem h c⟩))) a b c
    change tR _ _ (pwL T L *ᵥ b) (pwL T L *ᵥ c) = 0 at this
    rwa [one, pwL_of_mem hb, pwL_of_mem hc] at this

/-- `F̂` over `L` -/
def FhL (Fh : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ⟦X⟧) (L : Type) [Field L] [Algebra ℂ L] :
    Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L⟦X⟧ := fun a b d => PowerSeries.map (algebraMap ℂ L) (Fh a b d)

/-- **`F̂` on adapted vectors** -/
theorem Fhat_av (h : MassPos T) {Fh : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ⟦X⟧}
    {S' : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ}
    (hF : ∀ a b d, X ^ 3 ∣ Fh a b d - (C (Jform a b d) + X * transR (fun a b d => C (S' a b d)) (DX T) a b d))
    (hS : AgreeE T S') {p₁ p₂ p₃ : Idx m₁ m₂ m₃ → L} (h₁ : p₁ ∈ EL m₁ m₂ m₃ L) (h₂ : p₂ ∈ EL m₁ m₂ m₃ L)
    (h₃ : p₃ ∈ EL m₁ m₂ m₃ L) (q₁ q₂ q₃ : Idx m₁ m₂ m₃ → L) :
    X ^ 3 ∣ tR (FhL Fh L) (av T p₁ q₁) (av T p₂ q₂) (av T p₃ q₃) -
      (C (tri Jform q₁ q₂ q₃) + X * C (S3 T p₁ p₂ p₃) +
        X ^ 2 * C (S3 T q₁ p₂ p₃ + S3 T p₁ q₂ p₃ + S3 T p₁ p₂ q₃)) := by
  set τJ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L⟦X⟧ := fun i j k => C (Jform i j k)
  set τS : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L⟦X⟧ := fun i j k => C (SpL S' L i j k)
  -- the difference of tensors
  have hent : ∀ i j k, X ^ 3 ∣ FhL Fh L i j k - (τJ i j k + X * tr3 τS (DXL T L) (DXL T L) (DXL T L) i j k) := by
    intro i j k
    have h1 := map_dvd (PowerSeries.map (algebraMap ℂ L)) (hF i j k)
    rw [map_pow, PowerSeries.map_X, map_sub, map_add, map_mul, PowerSeries.map_X, PowerSeries.map_C] at h1
    have e1 : algebraMap ℂ L (Jform i j k) = Jform i j k := by
      rcases i with i | i | i <;> rcases j with j | j | j <;> rcases k with k | k | k <;> simp [Jform, altExtend]
    have e2 : ∀ a b, PowerSeries.map (algebraMap ℂ L) (DX T a b) = DXL T L a b := fun a b => by
      simp only [DX, DXL, map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X, Matrix.add_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul, pwL, Matrix.sub_apply, map_sub, Matrix.one_apply, apply_ite (algebraMap ℂ L),
        map_one, map_zero]
    have e3 : PowerSeries.map (algebraMap ℂ L) (transR (fun a b d => C (S' a b d)) (DX T) i j k) =
        tr3 τS (DXL T L) (DXL T L) (DXL T L) i j k := by
      simp only [transR, tr3, map_sum, map_mul, PowerSeries.map_C, e2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        simp only [τS, SpL]; ring
    rw [e1, e3] at h1
    exact h1
  have h4 := tR_dvd hent (av T p₁ q₁) (av T p₂ q₂) (av T p₃ q₃)
  have h5 : tR (fun i j k => FhL Fh L i j k - (τJ i j k + X * tr3 τS (DXL T L) (DXL T L) (DXL T L) i j k))
      (av T p₁ q₁) (av T p₂ q₂) (av T p₃ q₃) = tR (FhL Fh L) (av T p₁ q₁) (av T p₂ q₂) (av T p₃ q₃) -
        (tR τJ (av T p₁ q₁) (av T p₂ q₂) (av T p₃ q₃) + X * tR τS (cv p₁ + (X : L⟦X⟧) • cv q₁)
          (cv p₂ + (X : L⟦X⟧) • cv q₂) (cv p₃ + (X : L⟦X⟧) • cv q₃)) := by
    rw [← DXL_av h h₁, ← DXL_av h h₂, ← DXL_av h h₃, ← tR_tr3, ← tR_smul_tensor, ← tR_add_tensor, sub_eq_add_neg,
      ← neg_one_mul, ← tR_smul_tensor, ← tR_add_tensor]
    congr 1; funext i j k; ring
  rw [h5, tR_J_av h h₁ h₂ h₃, tR_C_expand, (agree_L h hS).1 h₁ h₂, (agree_L h hS).2.2 h₂ h₃,
    (agree_L h hS).2.1 h₁ h₃, (agree_L h hS).1 h₁ h₂] at h4
  obtain ⟨r, hr⟩ := h4
  refine ⟨r + (C (tri (SpL S' L) q₁ q₂ p₃ + tri (SpL S' L) q₁ p₂ q₃ + tri (SpL S' L) p₁ q₂ q₃) +
    X * C (tri (SpL S' L) q₁ q₂ q₃)), ?_⟩
  linear_combination hr

end QA
