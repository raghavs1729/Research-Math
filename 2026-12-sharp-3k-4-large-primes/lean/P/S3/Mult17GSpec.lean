import P.S3.Mult17Cover

/-!
# S3/Mult17GSpec — specialization algebra for the glue `(a)–(c) ⇒ GraphPointwise (ii)`

At a complex point `p`, an element `a ∈ 𝕂 = Frac ℂ[σ]` regular at `p` has the value `val p a` (`RegAt`).
* closure of `RegAt` under the ring operations, finite sums and products, inverses, integer powers, determinants;
* `Generic P`: `P p` holds off a nonzero polynomial (closed under `∧` and finite `∀`);
* `PolyAt` (coefficientwise) closure, `polyAt_aeval`, uniqueness;
* for the project (`σ = ZX`): the line polynomial specializes to `lineC` (`polyAt_linePoly`), `ω` specializes to the
  pointwise contraction (`regAt_omega`), and a vector of `H` specializes into the pointwise kernel (`mem_ker_spec`).
-/

open Polynomial

noncomputable section

namespace S3.M17

section General

variable {σ : Type*} {p : σ → ℂ}

local notation "R" => MvPolynomial σ ℂ
local notation "𝕂" => FractionRing (MvPolynomial σ ℂ)

theorem RegAt.ofR (q : R) : RegAt p (algebraMap R 𝕂 q) (MvPolynomial.eval p q) :=
  ⟨q, 1, by simp, by simp, by simp⟩

theorem RegAt.const (c : ℂ) : RegAt p (algebraMap ℂ 𝕂 c) c := by
  have := RegAt.ofR (p := p) (MvPolynomial.C c)
  rwa [MvPolynomial.eval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at this

theorem RegAt.zero : RegAt p (0 : 𝕂) 0 := by simpa using RegAt.ofR (p := p) 0

theorem RegAt.one : RegAt p (1 : 𝕂) 1 := by simpa using RegAt.ofR (p := p) 1

theorem RegAt.intCast (n : ℤ) : RegAt p (n : 𝕂) n := by simpa using RegAt.ofR (p := p) (n : R)

theorem RegAt.add {a b : 𝕂} {v w : ℂ} (ha : RegAt p a v) (hb : RegAt p b w) : RegAt p (a + b) (v + w) := by
  obtain ⟨n, d, hd, e, ev⟩ := ha
  obtain ⟨n', d', hd', e', ev'⟩ := hb
  refine ⟨n * d' + n' * d, d * d', by simp [hd, hd'], ?_, ?_⟩
  · simp only [map_add, map_mul, e, e']; ring
  · simp only [map_add, map_mul, ev, ev']; ring

theorem RegAt.mul {a b : 𝕂} {v w : ℂ} (ha : RegAt p a v) (hb : RegAt p b w) : RegAt p (a * b) (v * w) := by
  obtain ⟨n, d, hd, e, ev⟩ := ha
  obtain ⟨n', d', hd', e', ev'⟩ := hb
  refine ⟨n * n', d * d', by simp [hd, hd'], ?_, ?_⟩
  · simp only [map_mul, e, e']; ring
  · simp only [map_mul, ev, ev']; ring

theorem RegAt.neg {a : 𝕂} {v : ℂ} (ha : RegAt p a v) : RegAt p (-a) (-v) := by
  obtain ⟨n, d, hd, e, ev⟩ := ha
  exact ⟨-n, d, hd, by simp [e], by simp [ev]⟩

theorem RegAt.sub {a b : 𝕂} {v w : ℂ} (ha : RegAt p a v) (hb : RegAt p b w) : RegAt p (a - b) (v - w) := by
  simpa [sub_eq_add_neg] using ha.add hb.neg

theorem RegAt.sum {ι : Type*} (s : Finset ι) {a : ι → 𝕂} {v : ι → ℂ} (h : ∀ i ∈ s, RegAt p (a i) (v i)) :
    RegAt p (∑ i ∈ s, a i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RegAt.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem RegAt.prod {ι : Type*} (s : Finset ι) {a : ι → 𝕂} {v : ι → ℂ} (h : ∀ i ∈ s, RegAt p (a i) (v i)) :
    RegAt p (∏ i ∈ s, a i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RegAt.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem RegAt.pow {a : 𝕂} {v : ℂ} (ha : RegAt p a v) (n : ℕ) : RegAt p (a ^ n) (v ^ n) := by
  induction n with
  | zero => simpa using RegAt.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul ha

theorem RegAt.inv {a : 𝕂} {v : ℂ} (ha : RegAt p a v) (hv : v ≠ 0) : RegAt p a⁻¹ v⁻¹ := by
  obtain ⟨n, d, hd, e, ev⟩ := ha
  have hn : MvPolynomial.eval p n ≠ 0 := by rw [ev]; exact mul_ne_zero hv hd
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul, (IsFractionRing.injective R 𝕂).eq_iff' (map_zero _)] at e
    exact hn (by rw [e, map_zero])
  refine ⟨d, n, hn, ?_, ?_⟩
  · rw [e, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
  · rw [ev]; field_simp

theorem RegAt.zpow {a : 𝕂} {v : ℂ} (ha : RegAt p a v) (hv : v ≠ 0) (n : ℤ) : RegAt p (a ^ n) (v ^ n) := by
  rcases n with n | n
  · simpa using ha.pow n
  · simp only [zpow_negSucc]
    exact (ha.pow (n + 1)).inv (pow_ne_zero _ hv)

theorem RegAt.det {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n 𝕂} {Ap : Matrix n n ℂ}
    (h : ∀ i j, RegAt p (A i j) (Ap i j)) : RegAt p A.det Ap.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine RegAt.sum _ fun τ _ => ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
  exact (RegAt.intCast _).mul (RegAt.prod _ fun i _ => h _ _)

open Classical in
/-- the value at `p` (junk `0` where not regular) -/
def val (p : σ → ℂ) (a : 𝕂) : ℂ := if h : ∃ v, RegAt p a v then h.choose else 0

theorem RegAt.val_eq {a : 𝕂} {v : ℂ} (h : RegAt p a v) : val p a = v := by
  have hex : ∃ v, RegAt p a v := ⟨v, h⟩
  rw [val, dif_pos hex]
  exact hex.choose_spec.unique h

/-- `P` holds off a nonzero polynomial -/
def Generic (P : (σ → ℂ) → Prop) : Prop :=
  ∃ D : R, D ≠ 0 ∧ ∀ p, MvPolynomial.eval p D ≠ 0 → P p

theorem Generic.mono {P Q : (σ → ℂ) → Prop} (h : Generic P) (hPQ : ∀ p, P p → Q p) : Generic Q := by
  obtain ⟨D, hD, h⟩ := h
  exact ⟨D, hD, fun p hp => hPQ p (h p hp)⟩

theorem Generic.and {P Q : (σ → ℂ) → Prop} (hP : Generic P) (hQ : Generic Q) : Generic fun p => P p ∧ Q p := by
  obtain ⟨D, hD, h⟩ := hP
  obtain ⟨D', hD', h'⟩ := hQ
  refine ⟨D * D', mul_ne_zero hD hD', fun p hp => ?_⟩
  rw [map_mul] at hp
  exact ⟨h p (left_ne_zero_of_mul hp), h' p (right_ne_zero_of_mul hp)⟩

theorem Generic.forall {ι : Type*} [Fintype ι] {P : ι → (σ → ℂ) → Prop} (h : ∀ i, Generic (P i)) :
    Generic fun p => ∀ i, P i p := by
  classical
  choose D hD hP using h
  refine ⟨∏ i, D i, Finset.prod_ne_zero_iff.2 fun i _ => hD i, fun p hp i => hP i p ?_⟩
  rw [map_prod] at hp
  exact Finset.prod_ne_zero_iff.1 hp i (Finset.mem_univ i)

theorem Generic.ne_zero_poly (D : R) (hD : D ≠ 0) : Generic fun p => MvPolynomial.eval p D ≠ 0 :=
  ⟨D, hD, fun _ h => h⟩

/-- a representation `a = n / d` -/
theorem exists_frac (a : 𝕂) : ∃ n d : R, d ≠ 0 ∧ algebraMap R 𝕂 n = a * algebraMap R 𝕂 d := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) a
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  refine ⟨n, d, hd0, ?_⟩
  rw [div_mul_cancel₀]
  exact (IsFractionRing.injective R 𝕂).ne_iff' (map_zero _) |>.2 hd0

theorem regAt_of_frac {a : 𝕂} {n d : R} (e : algebraMap R 𝕂 n = a * algebraMap R 𝕂 d)
    (hp : MvPolynomial.eval p d ≠ 0) : RegAt p a (MvPolynomial.eval p n / MvPolynomial.eval p d) :=
  ⟨n, d, hp, e, by field_simp⟩

theorem generic_regAt (a : 𝕂) : Generic fun p => RegAt p a (val p a) := by
  obtain ⟨n, d, hd, e⟩ := exists_frac a
  exact ⟨d, hd, fun p hp => by have h := regAt_of_frac e hp; rwa [← h.val_eq] at h⟩

theorem generic_val_ne_zero {a : 𝕂} (ha : a ≠ 0) : Generic fun p => RegAt p a (val p a) ∧ val p a ≠ 0 := by
  obtain ⟨n, d, hd, e⟩ := exists_frac a
  have hn : n ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, mul_eq_zero] at e
    rcases e with e | e
    · exact ha e
    · exact hd ((IsFractionRing.injective R 𝕂).eq_iff' (map_zero _) |>.1 e)
  refine ⟨n * d, mul_ne_zero hn hd, fun p hp => ?_⟩
  rw [map_mul] at hp
  have h := regAt_of_frac e (right_ne_zero_of_mul hp)
  rw [h.val_eq]
  exact ⟨h, div_ne_zero (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)⟩

/-- the value map is continuous where the chosen denominator does not vanish -/
theorem exists_val_continuous [Fintype σ] (a : 𝕂) : ∃ d : R, d ≠ 0 ∧ (∀ p, MvPolynomial.eval p d ≠ 0 →
    RegAt p a (val p a)) ∧ ContinuousOn (fun p => val p a) {p | MvPolynomial.eval p d ≠ 0} := by
  obtain ⟨n, d, hd, e⟩ := exists_frac a
  refine ⟨d, hd, fun p hp => by have h := regAt_of_frac e hp; rwa [← h.val_eq] at h, ?_⟩
  have : Set.EqOn (fun p => val p a) (fun p => MvPolynomial.eval p n / MvPolynomial.eval p d)
      {p | MvPolynomial.eval p d ≠ 0} := fun p hp => (regAt_of_frac e hp).val_eq
  refine ContinuousOn.congr ?_ this
  exact (MvPolynomial.continuous_eval n).continuousOn.div (MvPolynomial.continuous_eval d).continuousOn
    fun p hp => hp

/-! ### polynomials over `𝕂` -/

theorem PolyAt.unique {P : 𝕂[X]} {Pp Pp' : ℂ[X]} (h : PolyAt p P Pp) (h' : PolyAt p P Pp') : Pp = Pp' :=
  Polynomial.ext_iff.2 fun n => (h n).unique (h' n)

theorem PolyAt.C' {a : 𝕂} {v : ℂ} (h : RegAt p a v) : PolyAt p (C a) (C v) := by
  intro n
  rw [coeff_C, coeff_C]
  split_ifs
  · exact h
  · exact RegAt.zero

theorem PolyAt.X' : PolyAt p (X : 𝕂[X]) X := by
  intro n
  rw [coeff_X, coeff_X]
  split_ifs
  · exact RegAt.one
  · exact RegAt.zero

theorem PolyAt.add {P Q : 𝕂[X]} {Pp Qp : ℂ[X]} (hP : PolyAt p P Pp) (hQ : PolyAt p Q Qp) :
    PolyAt p (P + Q) (Pp + Qp) := fun n => by rw [coeff_add, coeff_add]; exact (hP n).add (hQ n)

theorem PolyAt.mul {P Q : 𝕂[X]} {Pp Qp : ℂ[X]} (hP : PolyAt p P Pp) (hQ : PolyAt p Q Qp) :
    PolyAt p (P * Q) (Pp * Qp) := fun n => by
  rw [coeff_mul, coeff_mul]
  exact RegAt.sum _ fun x _ => (hP x.1).mul (hQ x.2)

theorem polyAt_aeval {τ : Type*} (φ : τ → 𝕂[X]) (φp : τ → ℂ[X]) (hφ : ∀ o, PolyAt p (φ o) (φp o))
    (f : MvPolynomial τ ℂ) : PolyAt p (MvPolynomial.aeval φ f) (MvPolynomial.aeval φp f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact PolyAt.C' (RegAt.const c)
  | add f g hf hg => rw [map_add, map_add]; exact hf.add hg
  | mul_X f o hf => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; exact hf.mul (hφ o)

end General

/-! ### the project's quantities -/

open Circle

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃

theorem regAt_genPt (p : ZX m₁ m₂ m₃ → ℂ) (o : ZX m₁ m₂ m₃) : RegAt p (genPt o : K) (p o) := by
  have h := RegAt.ofR (p := p) (MvPolynomial.X o)
  rw [MvPolynomial.eval_X] at h
  exact h

/-- the complex line polynomial `ε ↦ f(z, A + εB)` -/
def lineC (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (z : ℂ) (A B : Idx m₁ m₂ m₃ → ℂ) : ℂ[X] :=
  MvPolynomial.aeval (fun o => Option.elim o (C z) (fun a => C (A a) + X * C (B a))) f

theorem polyAt_linePoly (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (h₀ : Idx m₁ m₂ m₃ → K) (p : ZX m₁ m₂ m₃ → ℂ)
    {hp : Idx m₁ m₂ m₃ → ℂ} (hreg : ∀ a, RegAt p (h₀ a) (hp a)) :
    PolyAt p (linePoly f h₀) (lineC f (p none) hp (fun a => p (some a))) := by
  refine polyAt_aeval _ _ (fun o => ?_) f
  rcases o with _ | a
  · exact PolyAt.C' (regAt_genPt p none)
  · exact (PolyAt.C' (hreg a)).add (PolyAt.X'.mul (PolyAt.C' (regAt_genPt p (some a))))

theorem regAt_altExtend {p : ZX m₁ m₂ m₃ → ℂ} {g : Fin m₁ → Fin m₂ → Fin m₃ → K}
    {g' : Fin m₁ → Fin m₂ → Fin m₃ → ℂ} (h : ∀ i j k, RegAt p (g i j k) (g' i j k)) (u v w : Idx m₁ m₂ m₃) :
    RegAt p (altExtend g u v w) (altExtend g' u v w) := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp only [altExtend] <;> first | exact RegAt.zero | exact h _ _ _ | exact (h _ _ _).neg

theorem regAt_omega (T : Trio m₁ m₂ m₃) {p : ZX m₁ m₂ m₃ → ℂ} (hz : p none ≠ 0) (v w : Idx m₁ m₂ m₃) :
    RegAt p (omegaGen T v w) (Circle.contract (T.tauZ (p none)) (fun a => p (some a)) v w) := by
  simp only [omegaGen, Circle.contract]
  refine RegAt.sum _ fun u _ => (regAt_genPt p (some u)).mul ?_
  exact regAt_altExtend (fun i j k => (regAt_genPt p none).zpow hz _) u v w

/-- the pointwise contraction at `p` -/
def omegaAt (T : Trio m₁ m₂ m₃) (p : ZX m₁ m₂ m₃ → ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  Circle.contract (T.tauZ (p none)) (fun a => p (some a))

theorem regAt_mulVec {n : Type*} [Fintype n] {p : ZX m₁ m₂ m₃ → ℂ} {M : Matrix n n K} {Mp : Matrix n n ℂ}
    (hM : ∀ i j, RegAt p (M i j) (Mp i j)) {h : n → K} {hp : n → ℂ} (hh : ∀ a, RegAt p (h a) (hp a)) (i : n) :
    RegAt p (M.mulVec h i) (Mp.mulVec hp i) :=
  RegAt.sum _ fun j _ => (hM i j).mul (hh j)

/-- a vector of `H` specializes into the pointwise kernel -/
theorem mem_ker_spec (T : Trio m₁ m₂ m₃) {p : ZX m₁ m₂ m₃ → ℂ} (hz : p none ≠ 0) {h : Idx m₁ m₂ m₃ → K}
    (hh : h ∈ Hgen T) {hp : Idx m₁ m₂ m₃ → ℂ} (hreg : ∀ a, RegAt p (h a) (hp a)) :
    hp ∈ LinearMap.ker (omegaAt T p).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext i
  have h1 := regAt_mulVec (regAt_omega T hz) hreg i
  have h0 : (omegaGen T).mulVec h i = 0 := by
    have : (omegaGen T).mulVecLin h = 0 := LinearMap.mem_ker.1 hh
    rw [Matrix.mulVecLin_apply] at this
    rw [this]; rfl
  rw [h0] at h1
  exact (h1.unique RegAt.zero)

end S3.M17
