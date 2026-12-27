import P.S45.BranchLibQBase
import P.S45.BranchLibQTanPoint2

/-!
# B3.9(b): the family `(t, q, c) ↦ (e^t, e^{tb}(y(t, v_q) + c₁ n₁ + c₂ n₂))`

`v_q = gE q` (coordinates on `E`), `n₁, n₂` holomorphic sections of `K ∩ ker ν_i` built from kernel sections `S_a`
(`nsec`). The derivative of the family at `(t₀, q₀, 0)` is injective when `n₁, n₂` are lifts of `e_j, e_k` there
(`fam_fderiv_injective`): its image is `ℂ ∂_t ⊕ e^{tb}(T ⊕ ℂn₁ ⊕ ℂn₂)`, of dimension `|D| = dim` of the parameters.
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {H : FocalChart m₁ m₂ m₃}

theorem card_NRi (hn : Nonempty3 m₁ m₂ m₃) : Fintype.card (NRi hn) + 3 = Fintype.card (Idx m₁ m₂ m₃) := by
  classical
  have h1 := Fintype.card_subtype_compl (fun a : Idx m₁ m₂ m₃ => IsRep hn a)
  have h2 : Fintype.card {a : Idx m₁ m₂ m₃ // IsRep hn a} = 3 := by
    rw [Fintype.card_congr (show {a : Idx m₁ m₂ m₃ // IsRep hn a} ≃ Fin 3 from
      { toFun := fun a => listOf a.1
        invFun := fun l => ⟨rep hn l, by unfold IsRep; rw [listOf_rep]⟩
        left_inv := fun a => Subtype.ext (a.2.symm)
        right_inv := fun l => listOf_rep hn l })]
    simp
  have h3 : Fintype.card {a : Idx m₁ m₂ m₃ // IsRep hn a} ≤ Fintype.card (Idx m₁ m₂ m₃) :=
    Fintype.card_subtype_le _
  rw [show Fintype.card (NRi hn) = Fintype.card {a : Idx m₁ m₂ m₃ // ¬ IsRep hn a} from rfl, h1]
  omega

/-- the start shifts -/
abbrev shf (T : Trio m₁ m₂ m₃) (t : ℂ) (a : Idx m₁ m₂ m₃) : ℂ := Complex.exp (t * (T.startOf a : ℂ))

theorem rank_Lt_eq (t : ℂ) (X : Idx m₁ m₂ m₃ → ℂ) :
    (T.Lt t X).rank = (contract (T.tauZ (Complex.exp t)) (fun a => shf T t a * X a)).rank := by
  rw [Lt_eq_conj, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_shift T t),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_shift T t)]
  rfl

theorem ker_Lt_of (t : ℂ) (X h : Idx m₁ m₂ m₃ → ℂ)
    (hh : contract (T.tauZ (Complex.exp t)) (fun a => shf T t a * X a) *ᵥ h = 0) :
    T.Lt t X *ᵥ (fun a => h a / shf T t a) = 0 := by
  rw [Lt_eq_conj, ← mulVec_mulVec, ← mulVec_mulVec]
  have : diagonal (shift T t) *ᵥ (fun a => h a / shf T t a) = h := by
    funext a; rw [mulVec_diagonal]; simp only [shift]; field_simp
  have hh' : contract (T.tauZ (Complex.exp t)) (fun a => shift T t a * X a) *ᵥ h = 0 := hh
  rw [this, hh', mulVec_zero]

/-- sections of `K ∩ ker ν_i` from kernel sections `S` -/
def nsec (H : FocalChart m₁ m₂ m₃) (S : Fin 3 → ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) (i m : Fin 3)
    (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : Idx m₁ m₂ m₃ → ℂ :=
  H.nu z.1 z.2 (S i z) i • S m z - H.nu z.1 z.2 (S m z) i • S i z

theorem nsec_nu (S : Fin 3 → ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) (i m : Fin 3)
    (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : H.nu z.1 z.2 (nsec H S i m z) i = 0 := by
  simp only [nsec, ← nuL_apply_Q, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem nsec_mem (S : Fin 3 → ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) (i m : Fin 3)
    {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hS : ∀ a, S a z ∈ H.Kker T z.1 z.2) : nsec H S i m z ∈ H.Kker T z.1 z.2 :=
  GoodPt.Kker_sub (GoodPt.Kker_smul _ (hS m)) (GoodPt.Kker_smul _ (hS i))

/-- the point of the family -/
def famX (H : FocalChart m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (S : Fin 3 → ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ)
    (i : Fin 3) (w : ℂ × (NRi hn → ℂ) × (Fin 2 → ℂ)) : Idx m₁ m₂ m₃ → ℂ :=
  H.y w.1 (gE hn ℂ *ᵥ w.2.1) + w.2.2 0 • nsec H S i (i + 1) (w.1, gE hn ℂ *ᵥ w.2.1) +
    w.2.2 1 • nsec H S i (i + 2) (w.1, gE hn ℂ *ᵥ w.2.1)

/-- the family in `ℂ^{ZX}` -/
def famφ (T : Trio m₁ m₂ m₃) (H : FocalChart m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃)
    (S : Fin 3 → ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) (i : Fin 3)
    (w : ℂ × (NRi hn → ℂ) × (Fin 2 → ℂ)) : ZX m₁ m₂ m₃ → ℂ :=
  fun o => Option.elim o (Complex.exp w.1) (fun a => shf T w.1 a * famX H hn S i w a)

theorem differentiableAt_famX (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H)
    {S : Fin 3 → ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ} (i : Fin 3) {w : ℂ × (NRi hn → ℂ) × (Fin 2 → ℂ)}
    (hbox : (w.1, gE hn ℂ *ᵥ w.2.1) ∈ box H)
    (hS : ∀ a, DifferentiableAt ℂ (S a) (w.1, gE hn ℂ *ᵥ w.2.1)) :
    DifferentiableAt ℂ (famX H hn S i) w := by
  set L : ℂ × (NRi hn → ℂ) × (Fin 2 → ℂ) → ℂ × (Idx m₁ m₂ m₃ → ℂ) := fun w => (w.1, gE hn ℂ *ᵥ w.2.1)
  have hL : Differentiable ℂ L := differentiable_fst.prodMk
    ((Matrix.mulVecLin (gE hn ℂ)).toContinuousLinearMap.differentiable.comp (differentiable_fst.comp differentiable_snd))
  have hy : DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => H.y z.1 z.2) (L w) := by
    have hp := differentiableAt_pu hH hbox
    simp only [FocalChart.y]
    have hsum : DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ∑ l, H.p z.1 z.2 l • eVec l) (L w) :=
      DifferentiableAt.fun_sum fun l _ => ((differentiableAt_pi.1 hp) l).smul_const (eVec l : Idx m₁ m₂ m₃ → ℂ)
    exact differentiableAt_snd.add (differentiableAt_fst.fun_smul hsum)
  have hnu : ∀ a, DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => H.nu z.1 z.2 (S a z) i) (L w) :=
    fun a => differentiableAt_nu hHol hH hbox (hS a) i
  have hn' : ∀ m, DifferentiableAt ℂ (nsec H S i m) (L w) := fun m =>
    ((hnu i).smul (hS m)).sub ((hnu m).smul (hS i))
  have hc : ∀ r : Fin 2, DifferentiableAt ℂ (fun w : ℂ × (NRi hn → ℂ) × (Fin 2 → ℂ) => w.2.2 r) w := fun r =>
    (differentiableAt_pi.1 (differentiableAt_snd.comp w differentiableAt_snd)) r
  exact ((hy.comp w (hL w)).add ((hc 0).smul ((hn' _).comp w (hL w)))).add ((hc 1).smul ((hn' _).comp w (hL w)))

theorem differentiableAt_famφ (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H)
    {S : Fin 3 → ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ} (i : Fin 3) {w : ℂ × (NRi hn → ℂ) × (Fin 2 → ℂ)}
    (hbox : (w.1, gE hn ℂ *ᵥ w.2.1) ∈ box H)
    (hS : ∀ a, DifferentiableAt ℂ (S a) (w.1, gE hn ℂ *ᵥ w.2.1)) :
    DifferentiableAt ℂ (famφ T H hn S i) w := by
  have hX := differentiableAt_famX hHol hn hH i hbox hS
  rw [differentiableAt_pi]
  intro o
  rcases o with _ | a
  · exact Complex.differentiable_exp.differentiableAt.comp w differentiableAt_fst
  · exact (Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_fst.mul_const _)).mul
      ((differentiableAt_pi.1 hX) a)

end S3Q
