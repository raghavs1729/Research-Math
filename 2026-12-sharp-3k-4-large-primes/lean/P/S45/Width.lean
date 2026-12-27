import P.Circle.S4Defs
import P.Poly.ReducedWidth

/-!
# S45/Width — the scaled width `𝒲` and the substitutions `z = w^d`, `w ↦ ζ w`

`Circle.width T d` (S4Defs) is the difference of the extreme weights of `P/Width.lean` and
`P/Poly/Window.lean`. Consequences used in B4.15–B4.18: additivity, nonnegativity, monotonicity for
divisors, `𝒲(f(w^d, x)) = d · w(f)` and `𝒲(F(ζw, x)) = 𝒲(F)`.
-/

open MvPolynomial Finsupp
open CirclePlan.Poly CirclePlan.Poly.Window CirclePlan.Poly.ReducedWidth

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

/-- polynomials in `(w, x)` -/
abbrev Pwx (m₁ m₂ m₃ : ℕ) := MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- start weights and end weights at scale `d` -/
def lo (d : ℕ) : ZX m₁ m₂ m₃ → ℝ := wt d T.startOf
def hi (d : ℕ) : ZX m₁ m₂ m₃ → ℝ := wt d T.endOf

theorem start_le_end (a : Idx m₁ m₂ m₃) : T.startOf a ≤ T.endOf a := by
  rcases a with i | j | k
  exacts [(T.A.pos i).le, (T.B.pos j).le, (T.C.pos k).le]

theorem lo_le_hi (d : ℕ) (o : ZX m₁ m₂ m₃) : lo T d o ≤ hi T d o := by
  rcases o with _ | a
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (start_le_end T a) (Nat.cast_nonneg d)

theorem width_eq (d : ℕ) {f : Pwx m₁ m₂ m₃} (hf : f ≠ 0) :
    width T d f = topWeight (hi T d) f hf - lowW (lo T d) f hf := by
  have h : f.support.Nonempty := support_nonempty.2 hf
  have hm : ∀ p : Idx m₁ m₂ m₃ → ℝ, monoWeight p d = fun s => weight (wt d p) s := fun p => by
    funext s; rw [weight_wt]; rfl
  rw [width, dite_eq_left h, hm, hm]
  congr 1
  apply le_antisymm
  · obtain ⟨s, hs, hst⟩ := exists_topWeight (-lo T d) hf
    rw [lowW, ← hst, weight_neg, neg_neg]
    exact Finset.inf'_le _ hs
  · refine Finset.le_inf' _ _ fun s hs => ?_
    exact (inWin_self (hi := hi T d) hf s hs).1

theorem width_nonneg (d : ℕ) (f : Pwx m₁ m₂ m₃) : 0 ≤ width T d f := by
  by_cases hf : f = 0
  · subst hf; simp [width]
  · rw [width_eq T d hf]; exact sub_nonneg.2 (lowW_le_topWeight hf (lo_le_hi T d))

theorem width_mul' (d : ℕ) {f g : Pwx m₁ m₂ m₃} (hf : f ≠ 0) (hg : g ≠ 0) :
    width T d (f * g) = width T d f + width T d g := by
  rw [width_eq T d (mul_ne_zero hf hg), width_eq T d hf, width_eq T d hg, topWeight_mul _ hf hg,
    lowW_mul hf hg]
  ring

theorem width_C (d : ℕ) {c : ℂ} (hc : c ≠ 0) : width T d (C c : Pwx m₁ m₂ m₃) = 0 := by
  have h1 := width_mul' T d (C_ne_zero.2 hc) (C_ne_zero.2 hc) (f := (C c : Pwx m₁ m₂ m₃))
    (g := C c)
  have hs : ∀ c' : ℂ, c' ≠ 0 → (C c' : Pwx m₁ m₂ m₃).support = {0} := fun c' h' => by
    classical
    rw [C_apply, support_monomial, ite_eq_right h']
  have h2 : width T d (C c * C c : Pwx m₁ m₂ m₃) = width T d (C c : Pwx m₁ m₂ m₃) := by
    rw [← C_mul]; simp only [width, hs c hc, hs (c * c) (mul_ne_zero hc hc)]
  linarith

theorem width_one (d : ℕ) : width T d (1 : Pwx m₁ m₂ m₃) = 0 := by
  rw [← C_1]; exact width_C T d one_ne_zero

theorem width_prod (d : ℕ) {ι : Type*} (s : Finset ι) (f : ι → Pwx m₁ m₂ m₃)
    (hf : ∀ i ∈ s, f i ≠ 0) : width T d (∏ i ∈ s, f i) = ∑ i ∈ s, width T d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [width_one]
  | insert a s ha ih =>
    have h1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, width_mul' T d
      (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 h1), ih h1]

theorem width_le_of_dvd (d : ℕ) {f g : Pwx m₁ m₂ m₃} (hg : g ≠ 0) (h : f ∣ g) :
    width T d f ≤ width T d g := by
  obtain ⟨q, rfl⟩ := h
  rw [width_mul' T d (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  linarith [width_nonneg T d q]

/-! ### Monomial substitutions -/

/-- a linear map sending each monomial `s` to a nonzero multiple of the monomial `φ s` -/
theorem support_monoMap (L : Pwx m₁ m₂ m₃ →ₗ[ℂ] Pwx m₁ m₂ m₃)
    (φ : (ZX m₁ m₂ m₃ →₀ ℕ) → (ZX m₁ m₂ m₃ →₀ ℕ)) (hφ : Function.Injective φ)
    (χ : (ZX m₁ m₂ m₃ →₀ ℕ) → ℂ) (hχ : ∀ s, χ s ≠ 0)
    (hL : ∀ s a, L (monomial s a) = monomial (φ s) (χ s * a)) (f : Pwx m₁ m₂ m₃) :
    ∀ s, s ∈ (L f).support ↔ ∃ s₀ ∈ f.support, φ s₀ = s := by
  classical
  have hLf : L f = ∑ s ∈ f.support, monomial (φ s) (χ s * f.coeff s) := by
    conv_lhs => rw [f.as_sum, map_sum]
    exact Finset.sum_congr rfl fun s _ => hL _ _
  have hc : ∀ s₀ ∈ f.support, (L f).coeff (φ s₀) = χ s₀ * f.coeff s₀ := by
    intro s₀ hs₀
    rw [hLf, coeff_sum, Finset.sum_eq_single s₀]
    · simp
    · intro s _ hne; rw [coeff_monomial, ite_eq_right fun h => hne (hφ h).symm]
    · intro h; exact absurd hs₀ h
  intro s
  constructor
  · intro hs
    rw [MvPolynomial.mem_support_iff, hLf, coeff_sum] at hs
    obtain ⟨s₀, hs₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨s₀, hs₀, ?_⟩
    by_contra h
    exact hne (by rw [coeff_monomial, ite_eq_right (Ne.symm h)])
  · rintro ⟨s₀, hs₀, rfl⟩
    rw [MvPolynomial.mem_support_iff, hc s₀ hs₀]
    exact mul_ne_zero (hχ _) (MvPolynomial.mem_support_iff.1 hs₀)

theorem topWeight_scale {w w' : ZX m₁ m₂ m₃ → ℝ} {φ : (ZX m₁ m₂ m₃ →₀ ℕ) → (ZX m₁ m₂ m₃ →₀ ℕ)}
    {k : ℝ} (hk : 0 ≤ k) (hw : ∀ s, weight w' (φ s) = k * weight w s) {f g : Pwx m₁ m₂ m₃}
    (hs : ∀ s, s ∈ g.support ↔ ∃ s₀ ∈ f.support, φ s₀ = s) (hf : f ≠ 0) (hg : g ≠ 0) :
    topWeight w' g hg = k * topWeight w f hf := by
  apply le_antisymm
  · obtain ⟨s, hs1, hs2⟩ := exists_topWeight w' hg
    obtain ⟨s₀, h0, rfl⟩ := (hs s).1 hs1
    rw [← hs2, hw]
    exact mul_le_mul_of_nonneg_left (weight_le_topWeight w hf h0) hk
  · obtain ⟨s, hs1, hs2⟩ := exists_topWeight w hf
    rw [← hs2, ← hw]
    exact weight_le_topWeight w' hg ((hs _).2 ⟨s, hs1, rfl⟩)

/-- `s ↦ s` with the exponent of `w` multiplied by `d` -/
def expandExp (d : ℕ) (s : ZX m₁ m₂ m₃ →₀ ℕ) : ZX m₁ m₂ m₃ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun o => Option.elim o (d * s none) fun a => s (some a)

theorem expandExp_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (expandExp (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) d) := by
  intro s t h
  ext o
  have ho := congrArg (fun f => f o) h
  rcases o with _ | a
  · exact Nat.eq_of_mul_eq_mul_left hd ho
  · exact ho

theorem coverSubst_monomial (d : ℕ) (s : ZX m₁ m₂ m₃ →₀ ℕ) (a : ℂ) :
    coverSubst d (monomial s a) = monomial (expandExp d s) (1 * a) := by
  rw [one_mul, coverSubst, aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option, Fintype.prod_option]
  simp [expandExp, pow_mul]

theorem rot_monomial (ζ : ℂ) (s : ZX m₁ m₂ m₃ →₀ ℕ) (a : ℂ) :
    rot ζ (monomial s a) = monomial (id s) (ζ ^ s none * a) := by
  rw [rot, aeval_monomial, id, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option, Fintype.prod_option]
  simp only [Option.elim, algebraMap_eq, map_mul, map_pow]
  ring

theorem weight_expandExp (d : ℕ) (p : Idx m₁ m₂ m₃ → ℝ) (s : ZX m₁ m₂ m₃ →₀ ℕ) :
    weight (wt d p) (expandExp d s) = d * weight (wt 1 p) s := by
  rw [weight_wt, weight_wt]
  simp only [expandExp, Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim]
  push_cast; ring

theorem coverSubst_support {d : ℕ} (hd : 0 < d) (f : Pwx m₁ m₂ m₃) :
    ∀ s, s ∈ (coverSubst d f).support ↔ ∃ s₀ ∈ f.support, expandExp d s₀ = s :=
  support_monoMap (aeval _).toLinearMap _ (expandExp_injective hd) (fun _ => 1)
    (fun _ => one_ne_zero) (coverSubst_monomial d) f

theorem rot_support {ζ : ℂ} (hζ : ζ ≠ 0) (f : Pwx m₁ m₂ m₃) :
    ∀ s, s ∈ (rot ζ f).support ↔ ∃ s₀ ∈ f.support, id s₀ = s :=
  support_monoMap (aeval _).toLinearMap _ Function.injective_id (fun s => ζ ^ s none)
    (fun _ => pow_ne_zero _ hζ) (rot_monomial ζ) f

theorem ne_zero_of_support {φ : (ZX m₁ m₂ m₃ →₀ ℕ) → (ZX m₁ m₂ m₃ →₀ ℕ)} {f g : Pwx m₁ m₂ m₃}
    (hs : ∀ s, s ∈ g.support ↔ ∃ s₀ ∈ f.support, φ s₀ = s) (hf : f ≠ 0) : g ≠ 0 := by
  obtain ⟨s, hs0⟩ := support_nonempty.2 hf
  exact support_nonempty.1 ⟨_, (hs _).2 ⟨s, hs0, rfl⟩⟩

/-- `𝒲(f(w^d, x)) = d · w(f)` -/
theorem width_coverSubst {d : ℕ} (hd : 0 < d) {f : Pwx m₁ m₂ m₃} (hf : f ≠ 0) :
    width T d (coverSubst d f) = d * width T 1 f := by
  have hs := coverSubst_support hd f
  have hg := ne_zero_of_support hs hf
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [width_eq T d hg, width_eq T 1 hf, lowW, lowW,
    topWeight_scale hd0 (w := hi T 1) (w' := hi T d) (weight_expandExp d T.endOf) hs hf hg,
    topWeight_scale hd0 (w := -lo T 1) (w' := -lo T d) (fun s => by
      rw [weight_neg, weight_neg, lo, lo, weight_expandExp]; ring) hs hf hg]
  ring_nf

/-- `𝒲(F(ζ w, x)) = 𝒲(F)` -/
theorem width_rot {ζ : ℂ} (hζ : ζ ≠ 0) (d : ℕ) {f : Pwx m₁ m₂ m₃} (hf : f ≠ 0) :
    width T d (rot ζ f) = width T d f := by
  have hs := rot_support hζ f
  have hg := ne_zero_of_support hs hf
  rw [width_eq T d hg, width_eq T d hf, lowW, lowW,
    topWeight_scale zero_le_one (fun s => (one_mul _).symm) hs hf hg,
    topWeight_scale zero_le_one (fun s => (one_mul _).symm) hs hf hg]
  ring

end S45

end Circle
