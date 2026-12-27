import P.QA.GenericE
import P.QA.BddGen
import P.QA.FhatRank

/-!
# QA/BddAlg — `prop:w3-bounded`, the algebraic half: `X^q` divides every coefficient

For a formal expansion `F̂` of `f(s) = s F_loc(s)` at `z = 1` (`QA.exists_Fhat`), substitute `F̂` for the tensor
variables of `𝒫`: the result `Qp` is a polynomial in the inputs `k` over `ℂ⟦X⟧`. **`bdd_coeff_dvd`**: if the list
pattern is good for `b_E` (`QA.GoodE`) and `b_E < b_D`, then `X^q` divides every coefficient of `Qp`
(`q = (2r + b_D) ν`, `b = 2 b_D ν`). Proof: at the generic point of the inputs, the base input is an adapted vector
`av v l` at the generic point `v` of `E` (`QA.generic_maxPt`), the directions are generic, and `QA.core_dvd` applies;
then `QA.generic_coeff_dvd`.
-/

open Matrix Circle Module PowerSeries

noncomputable section

set_option linter.unusedSectionVars false

namespace QA

variable {m₁ m₂ m₃ : ℕ}

/-- `Ev 𝒫 = Pval` over any commutative `ℂ`-algebra -/
theorem ev_Pcov' {R : Type*} [CommRing R] [Algebra ℂ R] {n₀ q : ℕ} (il : Fin n₀ → Fin 3) (b : ℕ)
    (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (k : Fuchs.PIn n₀ q → Idx m₁ m₂ m₃ → R) :
    Fuchs.Ev (Fuchs.Pcov m₁ m₂ m₃ il q b) τ k = Fuchs.Pval il b τ k := by
  rw [Fuchs.Ev, Fuchs.Pcov]
  have h := Fuchs.Pval_map (MvPolynomial.aeval (Sum.elim (fun t => τ t.1 t.2.1 t.2.2) fun c => k c.1 c.2) :
    MvPolynomial (Fuchs.CVar (Idx m₁ m₂ m₃) (Fuchs.PIn n₀ q)) ℂ →ₐ[ℂ] R).toRingHom il b
    (fun a b d => MvPolynomial.X (Sum.inl (a, b, d))) fun c u => MvPolynomial.X (Sum.inr (c, u))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr] at h
  exact h.symm

/-- `Pval` sees the direction inputs only through their projections on the lists -/
theorem Pval_congr {S : Type*} [CommRing S] {n₀ q : ℕ} (il : Fin n₀ → Fin 3) (b : ℕ)
    (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → S) {k k' : Fuchs.PIn n₀ q → Idx m₁ m₂ m₃ → S}
    (h0 : k (Sum.inl ()) = k' (Sum.inl ()))
    (h1 : ∀ α, Fuchs.prjV (il α.1) (k (Sum.inr (Sum.inl α))) = Fuchs.prjV (il α.1) (k' (Sum.inr (Sum.inl α))))
    (h2 : ∀ t, k (Sum.inr (Sum.inr t)) = k' (Sum.inr (Sum.inr t))) :
    Fuchs.Pval il b τ k = Fuchs.Pval il b τ k' := by
  have hU : ∀ σ, Fuchs.Umat σ k = Fuchs.Umat σ k' := fun σ => by
    funext a s; exact congrFun (h2 _) _
  have h1' : ∀ j c, Fuchs.prjV (il j) (k (Sum.inr (Sum.inl (j, c)))) =
      Fuchs.prjV (il j) (k' (Sum.inr (Sum.inl (j, c)))) := fun j c => h1 (j, c)
  simp only [Fuchs.Pval, Fuchs.Lmat, hU, h0, h1']

/-- the polynomial in the inputs obtained by substituting `F̂` for the tensor -/
def Qp {κ : Type} (P : MvPolynomial (Fuchs.CVar (Idx m₁ m₂ m₃) κ) ℂ)
    (Fh : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ⟦X⟧) : MvPolynomial (κ × Idx m₁ m₂ m₃) ℂ⟦X⟧ :=
  MvPolynomial.aeval (Sum.elim (fun t => MvPolynomial.C (Fh t.1 t.2.1 t.2.2)) MvPolynomial.X) P

theorem eval_Qp {κ : Type} (P : MvPolynomial (Fuchs.CVar (Idx m₁ m₂ m₃) κ) ℂ)
    (Fh : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ⟦X⟧) {L : Type} [Field L] [Algebra ℂ L]
    (kk : κ × Idx m₁ m₂ m₃ → L⟦X⟧) :
    MvPolynomial.eval₂ (PowerSeries.map (algebraMap ℂ L)) kk (Qp P Fh) = Fuchs.Ev P (FhL Fh L) fun c u => kk (c, u) := by
  rw [Qp, Fuchs.Ev, ← MvPolynomial.coe_eval₂Hom, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply,
    ← AlgHom.coe_toRingHom]
  congr 1
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, MvPolynomial.algHom_C, MvPolynomial.coe_eval₂Hom]
    rw [MvPolynomial.algebraMap_apply, MvPolynomial.eval₂_C]
    ext n
    simp [PowerSeries.coeff_C, PowerSeries.algebraMap_apply]
  · rcases i with t | c <;> simp [FhL]

/-- the generic base and direction parameters among the inputs of `𝒫` -/
def ιq (n₀ q : ℕ) : Idx m₁ m₂ m₃ ⊕ Par n₀ m₁ m₂ m₃ → Fuchs.PIn n₀ q × Idx m₁ m₂ m₃
  | Sum.inl u => (Sum.inl (), u)
  | Sum.inr (α, true, u) => (Sum.inr (Sum.inl (α, 0)), u)
  | Sum.inr (α, false, u) => (Sum.inr (Sum.inl (α, 1)), u)

theorem ιq_injective (n₀ q : ℕ) : Function.Injective (ιq (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) n₀ q) := by
  rintro (u | ⟨α, _ | _, u⟩) (u' | ⟨α', _ | _, u'⟩) h <;> simp_all [ιq]

theorem listSum_genPt_ne_zero {σ : Type} (h₁ : 0 < m₁) (f : Idx m₁ m₂ m₃ → σ) (hf : Function.Injective f) :
    listSum 0 (fun u => (genPt (f u) : GenField σ ℂ)) ≠ 0 := by
  set s := Finset.univ.filter (fun u : Idx m₁ m₂ m₃ => listOf u = 0)
  have e : listSum 0 (fun u => (genPt (f u) : GenField σ ℂ)) =
      algebraMap (MvPolynomial σ ℂ) (GenField σ ℂ) (∑ u ∈ s, MvPolynomial.X (f u)) := by
    change ∑ u ∈ s, _ = _
    rw [map_sum]; rfl
  rw [e, ne_eq, (injective_iff_map_eq_zero' _).mp (IsFractionRing.injective (MvPolynomial σ ℂ) (GenField σ ℂ))]
  intro h0
  have h1 := congrArg (MvPolynomial.aeval (fun _ : σ => (1 : ℂ))) h0
  simp only [map_sum, MvPolynomial.aeval_X, Finset.sum_const, nsmul_eq_mul, mul_one, map_zero,
    Nat.cast_eq_zero, Finset.card_eq_zero] at h1
  have : (Sum.inl ⟨0, h₁⟩ : Idx m₁ m₂ m₃) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [h1] at this; simp at this

variable {T : Trio m₁ m₂ m₃}

/-- **`prop:w3-bounded`, algebraic half**: `X^q` divides every coefficient of `𝒫(F̂, ·)` -/
theorem bdd_coeff_dvd (h : MassPos T) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hr2 : twoR T = twoK T + 2)
    (hbE : bEs T < bDs T) {n₀ : ℕ} {il : Fin n₀ → Fin 3} (hg : GoodE T il)
    {W : ℂ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ} {Fh : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ⟦X⟧}
    {S' : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ}
    (hA : ∀ a b d, Asym (fun s => fS T W s a b d) (Fh a b d))
    (hF : ∀ a b d, X ^ 3 ∣ Fh a b d - (C (Jform a b d) + X * transR (fun a b d => C (S' a b d)) (DX T) a b d))
    (hS : AgreeE T S') {q : ℕ} (hq : q = twoR T * 2 ^ n₀ + bDs T * 2 ^ n₀) :
    ∀ m, (X : ℂ⟦X⟧) ^ q ∣ (Qp (Fuchs.Pcov m₁ m₂ m₃ il q (2 * (bDs T * 2 ^ n₀))) Fh).coeff m := by
  set ι := ιq (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) n₀ q
  have hι := ιq_injective (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) n₀ q
  set L := GenField (Fuchs.PIn n₀ q × Idx m₁ m₂ m₃) ℂ
  have M := generic_maxPt T ι il h h₁ h₂ h₃ hr2.le hg hι
  set v := vg (T := T) ι
  set x₀ : Idx m₁ m₂ m₃ → L := fun u => genPt (Sum.inl (), u)
  have hv : v = pwL T L *ᵥ x₀ := rfl
  set yv : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → L := fun α => onL (il α.1) fun u => genPt (Sum.inr (Sum.inl α), u)
  obtain ⟨Z, hd⟩ := M.exists_Z (p := fun j => pwL T L *ᵥ yv (j, 0)) (q := fun j => pwL T L *ᵥ yv (j, 1))
    (fun _ => pwL_mem h _) (fun _ => pwL_mem h _)
  have hgen : ∀ e : Fin n₀ → Fin 2,
      finrank L (HL T v) = bEs T + finrank L (Rset T v (sgnF e (fun j => pwL T L *ᵥ yv (j, 0))) Z) :=
    fun e => generic_rank_sgn T ι il h h₁ h₂ h₃ hr2.le hg hι Z hd e
  obtain ⟨l, hl, hls⟩ := M.exists_sum (fun i => listSum i x₀)
  have hσ0 : uvec l 0 ≠ 0 := by
    change listSum 0 l ≠ 0
    rw [hls]
    exact listSum_genPt_ne_zero h₁ (fun u => (Sum.inl (), u)) fun a b hab => by simpa using hab
  have hx : v + (l - pwL T L *ᵥ l) = x₀ := by
    have hE : l - x₀ ∈ EL m₁ m₂ m₃ L := mem_E_iff_uvec'.mpr (by
      funext i; rw [map_sub, Pi.sub_apply]; exact sub_eq_zero.mpr (hls i))
    have h0 := pwL_of_mem (T := T) hE
    rw [mulVec_sub] at h0
    rw [hv]
    funext u
    have h1 := congrFun h0 u
    simp only [Pi.add_apply, Pi.sub_apply] at h1 ⊢
    linear_combination -h1
  set k : Fuchs.PIn n₀ q → Idx m₁ m₂ m₃ → L⟦X⟧ := Sum.elim (fun _ => av T v l)
    (Sum.elim (fun α => cv (yv α)) fun t => cv fun u => genPt (Sum.inr (Sum.inr t), u))
  have hcore := core_dvd h M hr2
    (fun p₁ p₂ p₃ h₁ h₂ h₃ q₁ q₂ q₃ => Fhat_av h hF hS h₁ h₂ h₃ q₁ q₂ q₃)
    (fun a b d => by simp only [FhL, Fh_swap hA a b d, map_neg])
    (fun x t ht r c => Fhat_minors hA x ht r c) hl hσ0 il yv (fun α => onL_mem _ _) Z hd hbE (fun _ => hgen)
    hq k rfl (fun α => rfl)
  set k₁ : Fuchs.PIn n₀ q × Idx m₁ m₂ m₃ → L⟦X⟧ :=
    fun s => Sum.elim (fun _ => C ((pwL T L *ᵥ l) s.2)) (fun _ => 0) s.1
  set kk : Fuchs.PIn n₀ q × Idx m₁ m₂ m₃ → L⟦X⟧ := fun s => C (genPt s) + X * k₁ s
  have heq : Fuchs.Pval il (2 * (bDs T * 2 ^ n₀)) (FhL Fh L) (fun c u => kk (c, u)) =
      Fuchs.Pval il (2 * (bDs T * 2 ^ n₀)) (FhL Fh L) k := by
    refine Pval_congr il _ _ ?_ (fun α => ?_) (fun t => ?_)
    · funext u
      change C (genPt (Sum.inl (), u)) + X * C ((pwL T L *ᵥ l) u) = av T v l u
      rw [av, hx]
      simp only [cv, x₀, smul_eq_mul, Pi.add_apply]
      rfl
    · funext a
      simp only [Fuchs.prjV, kk, k₁, k, yv, cv, onL, lst_eq_listOf', Sum.elim_inr, Sum.elim_inl, mul_zero, add_zero]
      split_ifs <;> simp_all
    · funext u
      simp [kk, k₁, k, cv]
  have hdiv : (X : L⟦X⟧) ^ q ∣ MvPolynomial.eval₂ (PowerSeries.map (algebraMap ℂ L))
      (fun s => C (genPt s) + X * k₁ s) (Qp (Fuchs.Pcov m₁ m₂ m₃ il q (2 * (bDs T * 2 ^ n₀))) Fh) := by
    rw [eval_Qp, ev_Pcov', heq]
    exact hcore
  exact generic_coeff_dvd _ k₁ hdiv

end QA
