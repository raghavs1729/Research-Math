import P.Grid.OverlapPair
import P.Grid.Claim2
import P.Grid.OverlapCore

/-!
# Grid/OverlapAt — the overlap identity (6) at grid data with `GoodAt` (gradientoverlap.md l.186–229)

`Dl u v = φ(u+v) − Σ_{s∈S} h_s r_C(s) (wfib_A(u) + wfib_B(v)) ζ^{s(u+v)}`. Both one-sided sums vanish
(`half_identity` for the lists `(A,B)` and `(B,A)`, plus `Σ_u ȧ(u)ζ^{su} = 0` on the run), and `Dl` is
invariant under moving one step from `u` to `v` inside the arcs, so `overlap_core` writes it as a
combination of the run characters; this is (6) with `d_s` the coefficients.
-/

open Finset Matrix Module Pointwise

noncomputable section

namespace Circle.Grid

section OverlapDelta
/-! ### (formerly `OverlapDelta.lean`)

# Grid/OverlapDelta — one-sided form of the paired identity (gradientoverlap.md l.213–224)

`wfib l s u`: the weight `α_l(arc of u) + d/Q` of the digit `u` (summed over its representatives `d`;
there is exactly one for `u` a digit of list `l`). `rdot_eq` writes the derivative `ṙ_l` along a
direction supported on list `l` as `Σ_u ȧ(u) wfib(u) ζ^{su}`; `half_identity` is `pair_identity` in
the form `Σ_u ȧ(u) (φ(u+v) − Σ_{s∈S} h r_C wfib_i(u) ζ^{s(u+v)}) = 0`.
-/

variable {m₁ m₂ m₃ : ℕ} (Q : ℕ) [NeZero Q]

theorem listSum_eq_filter (l : Fin 3) (y : Idx m₁ m₂ m₃ → ℂ) :
    listSum l y = ∑ c ∈ univ.filter (fun c => listOf c = l), y c := rfl

/-- the derivative of the line coordinate along data of one list -/
theorem rdot_eq (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (V : Idx m₁ m₂ m₃ → ℂ)
    (g : Fin 3 → ZMod Q → ℂ) (l : Fin 3) (hg : ∀ l', l' ≠ l → g l' = 0) (z : ℂ) :
    rdot Rsp V (Vz T Q g z) (Pz T Q g z) l = ∑ c ∈ univ.filter (fun c => listOf c = l),
      ∑ d ∈ repsOf T Q c, g l (d : ZMod Q) * (alpha T Rsp 1 l V c + (d : ℂ) / Q) * z ^ d := by
  simp only [rdot, listSum_eq_filter]
  have h2 : ∑ c, Rsp.grad l V c * Vz T Q g z c =
      ∑ c ∈ univ.filter (fun c => listOf c = l), Rsp.grad l V c * Vz T Q g z c := by
    refine (Finset.sum_subset (subset_univ _) fun c _ hc => ?_).symm
    have : listOf c ≠ l := fun h => hc (mem_filter.2 ⟨mem_univ _, h⟩)
    simp [Vz, hg _ this]
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcl : listOf c = l := (mem_filter.1 hc).2
  simp only [Vz, Pz, hcl, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [alpha]; ring

/-- regrouping a sum over representatives by residues -/
theorem fiber_sum {ι : Type*} (S : Finset ι) (D : ι → Finset ℤ) (F : ι → ℤ → ℂ) :
    ∑ c ∈ S, ∑ d ∈ D c, F c d =
      ∑ u : ZMod Q, ∑ c ∈ S, ∑ d ∈ (D c).filter (fun d : ℤ => (d : ZMod Q) = u), F c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact (Finset.sum_fiberwise (D c) (fun d : ℤ => (d : ZMod Q)) (F c)).symm

/-- the weight of a digit -/
def wfib (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (V : Idx m₁ m₂ m₃ → ℂ)
    (l : Fin 3) (u : ZMod Q) : ℂ :=
  ∑ c ∈ univ.filter (fun c => listOf c = l),
    ∑ d ∈ (repsOf T Q c).filter (fun d : ℤ => (d : ZMod Q) = u), (alpha T Rsp 1 l V c + (d : ℂ) / Q)

theorem rdot_eq_wfib (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (V : Idx m₁ m₂ m₃ → ℂ)
    (g : Fin 3 → ZMod Q → ℂ) (l : Fin 3) (hg : ∀ l', l' ≠ l → g l' = 0) (s : ZMod Q) :
    rdot Rsp V (Vz T Q g (ell Q s)) (Pz T Q g (ell Q s)) l =
      ∑ u, g l u * wfib Q T Rsp V l u * zeta Q ^ (s.val * u.val) := by
  rw [rdot_eq Q T Rsp V g l hg, fiber_sum Q]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [wfib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d hd => ?_
  have hdu : (d : ZMod Q) = u := (mem_filter.1 hd).2
  rw [← zeta_pow_val_intCast, hdu]

/-- representatives of two arcs of one list with the same residue coincide -/
theorem reps_cast_inj (T : Trio m₁ m₂ m₃) {c c' : Idx m₁ m₂ m₃} (hl : listOf c = listOf c')
    {d d' : ℤ} (hd : d ∈ repsOf T Q c) (hd' : d' ∈ repsOf T Q c') (h : (d : ZMod Q) = d') :
    c = c' ∧ d = d' := by
  rcases c with i | i | i <;> rcases c' with j | j | j <;> simp [listOf] at hl <;>
    simp only [repsOf] at hd hd'
  all_goals
    have e := eq_of_cast_eq Q _ _ hd hd' h
    subst e
    refine ⟨?_, rfl⟩
    by_contra hij
    have hij' : i ≠ j := fun h => hij (by rw [h])
    exact Finset.disjoint_left.1 (arcReps_disjoint Q _ _ hij') hd hd'

theorem wfib_single (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (V : Idx m₁ m₂ m₃ → ℂ)
    {c : Idx m₁ m₂ m₃} {d : ℤ} (hd : d ∈ repsOf T Q c) :
    wfib Q T Rsp V (listOf c) (d : ZMod Q) = alpha T Rsp 1 (listOf c) V c + (d : ℂ) / Q := by
  unfold wfib
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single d]
    · intro d' hd' hne
      obtain ⟨hd'1, hd'2⟩ := mem_filter.1 hd'
      exact absurd (reps_cast_inj Q T rfl hd'1 hd hd'2).2 hne
    · intro h; exact absurd (mem_filter.2 ⟨hd, (rfl : (d : ZMod Q) = d)⟩) h
  · intro c' hc' hne
    refine Finset.sum_eq_zero fun d' hd' => ?_
    obtain ⟨hd'1, hd'2⟩ := mem_filter.1 hd'
    exact absurd (reps_cast_inj Q T (mem_filter.1 hc').2 hd'1 hd hd'2).1 hne
  · intro h; exact absurd (mem_filter.2 ⟨mem_univ c, (rfl : listOf c = listOf c)⟩) h

/-- the frequency side `φ(w) = −Σ_{t∈Ω} x_C H ζ^{tw}` -/
def phiZ (R : ℕ) (x2 H : ZMod Q → ℂ) (w : ZMod Q) : ℂ :=
  -∑ t ∈ univ.filter (fun t : ZMod Q => t ∈ Omega Q R), x2 t * H t * zeta Q ^ (t.val * w.val)

theorem swap_aux (S : Finset (ZMod Q)) (ad : ZMod Q → ℂ) (K : ZMod Q → ℂ) (W : ZMod Q → ZMod Q → ℂ)
    (v : ZMod Q) :
    ∑ w, ad w * ∑ s ∈ S, K s * W s w * zeta Q ^ (s.val * (w + v).val) =
      ∑ s ∈ S, K s * (∑ w, ad w * W s w * zeta Q ^ (s.val * w.val)) * chi Q v s := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [chi, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [zeta_pow_val_mul_add]; ring

theorem swap_phi (R : ℕ) (x2 H ad : ZMod Q → ℂ) (v : ZMod Q) :
    ∑ w, ad w * phiZ Q R x2 H (w + v) =
      -∑ t ∈ univ.filter (fun t : ZMod Q => t ∈ Omega Q R), H t * x2 t * transformOf Q ad t * chi Q v t := by
  simp only [phiZ, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [transformOf, chi]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [zeta_pow_val_mul_add]; ring

/-- **one-sided form of the paired identity** -/
theorem half_identity (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (R : ℕ)
    (x : Fin 3 → ZMod Q → ℂ) (hxW : ∀ l, x l ∈ Wspace Q (digits MM Q l) R)
    (hbig : ∀ l, R < (digits MM Q l).card)
    (hsys : ∀ i, ∀ w ∈ Wspace Q (digits MM Q i) R, ∀ t : ℂ,
      (sysMat Q R (digits MM Q) x + t • pertMat Q R (digits MM Q) i w).rank ≤
        (sysMat Q R (digits MM Q) x).rank)
    (hgood : GoodAt Q MM Rsp R (fun l u => coefL Q u (x l)))
    (u : ZMod Q → (ZMod Q → ℂ) →ₗ[ℂ] ℂ)
    (hu : ∀ s ∈ Srun Q R, ∀ f ∈ multipliers Q R (digits MM Q) x, ∀ l Y,
      IsExt Q R (digits MM Q) x l f Y →
        Y s = rco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
          (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) l * u s f)
    {nb : ℕ} (fb gb : Fin nb → ZMod Q → ℂ) (hf : ∀ b, fb b ∈ multipliers Q R (digits MM Q) x)
    (hg : ∀ b, gb b ∈ multipliers Q R (digits MM Q) x)
    {i j : Fin 3} (hij : i ≠ j) (hi2 : i ≠ 2) (hj2 : j ≠ 2)
    (ad : ZMod Q → ℂ) (had : ∀ u ∉ digits MM Q i, ad u = 0)
    (hadW : ∀ s ∈ Srun Q R, transformOf Q ad s = 0)
    (v : ZMod Q) (hv : v ∈ digits MM Q j) :
    ∑ w, ad w * (phiZ Q R (x 2) (fun t => ∑ b, fb b t * gb b t) (w + v) -
      ∑ s ∈ univ.filter (fun s => s ∈ Srun Q R),
        (∑ b, u s (fb b) * u s (gb b)) *
          rco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
            (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) 2 *
          wfib Q MM.T Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) i w *
          zeta Q ^ (s.val * (w + v).val)) = 0 := by
  classical
  have P := pair_identity Q MM Rsp R x hxW hbig hsys hgood u hu fb gb hf hg hij hi2 hj2 ad had hadW
    (chi Q v) (chi_mem_Vspace Q _ v hv)
  have hadF : ∀ l', l' ≠ i → (fun l => if l = i then ad else fun _ => (0 : ℂ)) l' = 0 := by
    intro l' hl'; funext; simp [hl']
  simp only [rdot_eq_wfib Q _ Rsp _ _ i hadF, ite_true] at P
  have key : ∀ F : ZMod Q → ℂ, ∑ t : Omega Q R, F t =
      ∑ t ∈ univ.filter (fun t : ZMod Q => t ∈ Omega Q R), F t :=
    fun F => (Finset.sum_subtype _ (fun t => by simp) F).symm
  rw [key (fun t => (∑ b, fb b t * gb b t) * x 2 t * transformOf Q ad t * chi Q v t)] at P
  have E1 : ∑ w, ad w * phiZ Q R (x 2) (fun t => ∑ b, fb b t * gb b t) (w + v) =
      -∑ t ∈ univ.filter (fun t : ZMod Q => t ∈ Omega Q R),
        (∑ b, fb b t * gb b t) * x 2 t * transformOf Q ad t * chi Q v t := by
    exact swap_phi Q R (x 2) _ ad v
  have E2 : ∑ w, ad w * ∑ s ∈ univ.filter (fun s => s ∈ Srun Q R),
        (∑ b, u s (fb b) * u s (gb b)) *
          rco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
            (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) 2 *
          wfib Q MM.T Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) i w *
          zeta Q ^ (s.val * (w + v).val) =
      ∑ s ∈ univ.filter (fun s => s ∈ Srun Q R),
        (∑ b, u s (fb b) * u s (gb b)) *
          rco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
            (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) 2 *
          (∑ w, ad w * wfib Q MM.T Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) i w *
            zeta Q ^ (s.val * w.val)) * chi Q v s := by
    exact swap_aux Q _ ad (fun s => (∑ b, u s (fb b) * u s (gb b)) *
          rco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
            (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) 2)
      (fun s w => wfib Q MM.T Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) i w) v
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [E1, E2]
  linear_combination -P

end OverlapDelta

section OverlapAt

variable {m₁ m₂ m₃ : ℕ} (Q : ℕ) [NeZero Q]

/-- the difference in (6) -/
def Dl (R : ℕ) (x2 H K : ZMod Q → ℂ) (w0 w1 : ZMod Q → ZMod Q → ℂ) (u v : ZMod Q) : ℂ :=
  phiZ Q R x2 H (u + v) - ∑ s ∈ univ.filter (fun s => s ∈ Srun Q R),
    K s * (w0 s u + w1 s v) * zeta Q ^ (s.val * (u + v).val)

theorem Dl_split (R : ℕ) (x2 H K : ZMod Q → ℂ) (w0 w1 : ZMod Q → ZMod Q → ℂ) (u v : ZMod Q) :
    Dl Q R x2 H K w0 w1 u v = (phiZ Q R x2 H (u + v) - ∑ s ∈ univ.filter (fun s => s ∈ Srun Q R),
      K s * w0 s u * zeta Q ^ (s.val * (u + v).val)) - ∑ s ∈ univ.filter (fun s => s ∈ Srun Q R),
      K s * w1 s v * zeta Q ^ (s.val * (u + v).val) := by
  simp only [Dl, mul_add, add_mul, Finset.sum_add_distrib]; ring

theorem Dl_split' (R : ℕ) (x2 H K : ZMod Q → ℂ) (w0 w1 : ZMod Q → ZMod Q → ℂ) (u v : ZMod Q) :
    Dl Q R x2 H K w0 w1 u v = (phiZ Q R x2 H (v + u) - ∑ s ∈ univ.filter (fun s => s ∈ Srun Q R),
      K s * w1 s v * zeta Q ^ (s.val * (v + u).val)) - ∑ s ∈ univ.filter (fun s => s ∈ Srun Q R),
      K s * w0 s u * zeta Q ^ (s.val * (v + u).val) := by
  rw [Dl_split, add_comm u v]; ring

theorem kill_transform (R : ℕ) (a : ZMod Q → ℂ) (ha : ∀ s ∈ Srun Q R, transformOf Q a s = 0)
    (K c : ZMod Q → ℂ) (v : ZMod Q) :
    ∑ w, a w * ∑ s ∈ univ.filter (fun s => s ∈ Srun Q R),
      K s * c s * zeta Q ^ (s.val * (w + v).val) = 0 := by
  rw [swap_aux Q _ a K (fun s _ => c s) v]
  refine Finset.sum_eq_zero fun s hs => ?_
  have h0 := ha s (mem_filter.1 hs).2
  have : ∑ w, a w * c s * zeta Q ^ (s.val * w.val) = c s * transformOf Q a s := by
    simp only [transformOf, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
  rw [this, h0]; ring

theorem mem_runDigits {m : ℕ} {X : ArcList m} {closed : Bool} {u : ZMod Q}
    (hu : u ∈ runDigits Q X closed 1) :
    ∃ i, ∃ d ∈ arcReps Q X closed i, d + 1 ∈ arcReps Q X closed i ∧ (d : ZMod Q) = u := by
  rw [runDigits, digitsOf, mem_biUnion] at hu
  obtain ⟨i, -, hi⟩ := hu
  obtain ⟨d, hd, rfl⟩ := mem_image.1 hi
  rw [mem_filter] at hd
  exact ⟨i, d, hd.1, by exact_mod_cast hd.2, rfl⟩

theorem sk_mem {R : ℕ} (hRQ : R < Q) (k : Fin R) : sk Q k ∈ Srun Q R ∧ (sk Q k).val = 1 + k.1 := by
  have hv : (sk Q k).val = 1 + k.1 := by
    rw [sk, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, hv⟩
  show 1 ≤ (sk Q k).val ∧ (sk Q k).val ≤ R
  rw [hv]; omega

/-- coefficients indexed by run frequencies -/
theorem run_coeffs {R : ℕ} (hRQ : R < Q) (d : Fin R → ℂ) :
    ∃ d' : ZMod Q → ℂ, ∀ w : ZMod Q, ∑ k, d k * zeta Q ^ ((1 + k.1) * w.val) =
      ∑ s ∈ univ.filter (fun s => s ∈ Srun Q R), d' s * zeta Q ^ (s.val * w.val) := by
  classical
  refine ⟨fun s => ∑ k, if sk Q k = s then d k else 0, fun w => ?_⟩
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_ite_eq]
  rw [if_pos (mem_filter.2 ⟨mem_univ _, (sk_mem Q hRQ k).1⟩), (sk_mem Q hRQ k).2]

/-- **(6) at grid data with `GoodAt`** -/
theorem overlap_at (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (R : ℕ)
    (hRQ : R < Q) (hRA : R ≤ (runDigits Q MM.T.A true 1).card)
    (hRB : R ≤ (runDigits Q MM.T.B true 1).card)
    (x : Fin 3 → ZMod Q → ℂ) (hxW : ∀ l, x l ∈ Wspace Q (digits MM Q l) R)
    (hbig : ∀ l, R < (digits MM Q l).card)
    (hsys : ∀ i, ∀ w ∈ Wspace Q (digits MM Q i) R, ∀ t : ℂ,
      (sysMat Q R (digits MM Q) x + t • pertMat Q R (digits MM Q) i w).rank ≤
        (sysMat Q R (digits MM Q) x).rank)
    (hgood : GoodAt Q MM Rsp R (fun l u => coefL Q u (x l)))
    (u : ZMod Q → (ZMod Q → ℂ) →ₗ[ℂ] ℂ)
    (hu : ∀ s ∈ Srun Q R, ∀ f ∈ multipliers Q R (digits MM Q) x, ∀ l Y,
      IsExt Q R (digits MM Q) x l f Y →
        Y s = rco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
          (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) l * u s f)
    {nb : ℕ} (fb gb : Fin nb → ZMod Q → ℂ) (hf : ∀ b, fb b ∈ multipliers Q R (digits MM Q) x)
    (hg : ∀ b, gb b ∈ multipliers Q R (digits MM Q) x) :
    ∃ d : ZMod Q → ℂ, ∀ (i : Fin m₁) (j : Fin m₂),
      ∀ uu ∈ arcReps Q MM.T.A true i, ∀ vv ∈ arcReps Q MM.T.B true j,
        phiZ Q R (x 2) (fun t => ∑ b, fb b t * gb b t) ((uu + vv : ℤ) : ZMod Q) =
          ∑ s ∈ univ.filter (fun s => s ∈ Srun Q R),
            ((∑ b, u s (fb b) * u s (gb b)) *
                rco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
                  (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) 2 *
              (alpha MM.T Rsp 1 0 (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) (Sum.inl i) +
                alpha MM.T Rsp 1 1 (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
                  (Sum.inr (Sum.inl j)) + ((uu + vv : ℤ) : ℂ) / Q) + d s) *
            zeta Q ^ (s.val * ((uu + vv : ℤ) : ZMod Q).val) := by
  classical
  set X0 := digits MM Q
  set V : ZMod Q → Idx m₁ m₂ m₃ → ℂ := fun s => Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)
  set H : ZMod Q → ℂ := fun t => ∑ b, fb b t * gb b t
  set K : ZMod Q → ℂ := fun s => (∑ b, u s (fb b) * u s (gb b)) *
    rco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
      (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) 2
  set w0 : ZMod Q → ZMod Q → ℂ := fun s u => wfib Q MM.T Rsp (V s) 0 u
  set w1 : ZMod Q → ZMod Q → ℂ := fun s u => wfib Q MM.T Rsp (V s) 1 u
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  -- left and right identities
  have hleft : ∀ a : ZMod Q → ℂ, (∀ u ∉ X0 0, a u = 0) → (∀ s ∈ Srun Q R, transformOf Q a s = 0) →
      ∀ v ∈ X0 1, ∑ w ∈ X0 0, a w * Dl Q R (x 2) H K w0 w1 w v = 0 := by
    intro a ha hW v hv
    rw [Finset.sum_subset (subset_univ _) (fun w _ hw => by rw [ha w hw, zero_mul])]
    simp only [Dl_split, mul_sub, Finset.sum_sub_distrib]
    have hh := half_identity Q MM Rsp R x hxW hbig hsys hgood u hu fb gb hf hg h01 h02 h12 a ha hW v hv
    rw [kill_transform Q R a hW K (fun s => w1 s v) v, sub_zero]
    simp only [mul_sub, Finset.sum_sub_distrib] at hh
    exact hh
  have hright : ∀ b : ZMod Q → ℂ, (∀ v ∉ X0 1, b v = 0) → (∀ s ∈ Srun Q R, transformOf Q b s = 0) →
      ∀ w ∈ X0 0, ∑ v ∈ X0 1, b v * Dl Q R (x 2) H K w0 w1 w v = 0 := by
    intro b hb hW w hw
    rw [Finset.sum_subset (subset_univ _) (fun v _ hv => by rw [hb v hv, zero_mul])]
    simp only [Dl_split', mul_sub, Finset.sum_sub_distrib]
    have hh := half_identity Q MM Rsp R x hxW hbig hsys hgood u hu fb gb hf hg h01.symm h12 h02 b hb
      hW w hw
    rw [kill_transform Q R b hW K (fun s => w0 s w) w, sub_zero]
    simp only [mul_sub, Finset.sum_sub_distrib] at hh
    exact hh
  -- the shift
  have hsA : ∀ {i : Fin m₁} {d : ℤ}, d ∈ arcReps Q MM.T.A true i → ∀ s,
      w0 s (d : ZMod Q) = alpha MM.T Rsp 1 0 (V s) (Sum.inl i) + (d : ℂ) / Q := fun {i d} hd s =>
    wfib_single Q MM.T Rsp (V s) (c := Sum.inl i) hd
  have hsB : ∀ {j : Fin m₂} {d : ℤ}, d ∈ arcReps Q MM.T.B true j → ∀ s,
      w1 s (d : ZMod Q) = alpha MM.T Rsp 1 1 (V s) (Sum.inr (Sum.inl j)) + (d : ℂ) / Q :=
    fun {j d} hd s => wfib_single Q MM.T Rsp (V s) (c := Sum.inr (Sum.inl j)) hd
  have hshift : ∀ w ∈ runDigits Q MM.T.A true 1, ∀ v ∈ runDigits Q MM.T.B true 1,
      Dl Q R (x 2) H K w0 w1 (w + 1) v = Dl Q R (x 2) H K w0 w1 w (v + 1) := by
    intro w hw v hv
    obtain ⟨i, d, hd, hd1, rfl⟩ := mem_runDigits Q hw
    obtain ⟨j, e, he, he1, rfl⟩ := mem_runDigits Q hv
    have hc : ∀ z : ℤ, (z : ZMod Q) + 1 = ((z + 1 : ℤ) : ZMod Q) := fun z => by push_cast; ring
    simp only [Dl]
    rw [show (d : ZMod Q) + 1 + e = d + (e + 1) by ring, hc d, hc e]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hsA hd1, hsA hd, hsB he1, hsB he]
    push_cast; ring
  obtain ⟨dk, hdk⟩ := overlap_core Q R hRQ (X0 0) (X0 1) _ _ (runDigits_mem Q MM.T.A true)
    (runDigits_mem Q MM.T.B true) hRA hRB (Dl Q R (x 2) H K w0 w1) hleft hright hshift
  obtain ⟨d', hd'⟩ := run_coeffs Q hRQ dk
  refine ⟨d', fun i j uu huu vv hvv => ?_⟩
  have hu0 : (uu : ZMod Q) ∈ X0 0 := by
    show _ ∈ listDigits Q MM.T.A true
    rw [listDigits_eq, digitsOf, mem_biUnion]; exact ⟨i, mem_univ _, mem_image_of_mem _ huu⟩
  have hv1 : (vv : ZMod Q) ∈ X0 1 := by
    show _ ∈ listDigits Q MM.T.B true
    rw [listDigits_eq, digitsOf, mem_biUnion]; exact ⟨j, mem_univ _, mem_image_of_mem _ hvv⟩
  have key := hdk _ hu0 _ hv1
  rw [hd'] at key
  simp only [Dl] at key
  rw [show ((uu + vv : ℤ) : ZMod Q) = (uu : ZMod Q) + vv by push_cast; rfl]
  rw [sub_eq_iff_eq_add] at key
  rw [key, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hsA huu, hsB hvv]
  push_cast; ring

end OverlapAt

end Circle.Grid
