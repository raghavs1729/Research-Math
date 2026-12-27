import P.Grid.OverlapPair
import P.Grid.TwoSevenths
import P.Grid.GenericMax

/-!
# Grid/GoodGeneric — `GoodAt` at generic inputs (B2.11, from `IsLineResponse` and B2.8)

At a run frequency `s`, the data `(v(s), p(s))` of the inputs `inputsOf c` are linear in `c`, so the
polynomial `G` of `line_poly` pulls back to a polynomial `Ψ_s` in `c`. It is nonzero as soon as some
input tuple has `v(s) = e₀` and the list sums of `p(s)` equal those of `p₀` (hypothesis `hsurj`: the
surjectivity of B2.8, discharged in `OverlapFinal.lean`). Off the zeros of `∏_s Ψ_s`, every run
frequency has the line property at the data, maximal rank of the local test there, and the line
property along every admissible line through the data off the finitely many roots of `Ψ` restricted
to that line.
-/

open Finset Matrix MvPolynomial Module

noncomputable section

namespace Circle.Grid

section GoodPoly
/-! ### (formerly `GoodPoly.lean`)

# Grid/GoodPoly — the line property and maximal rank off one hypersurface of `E × ℂ^Idx`

`IsLineResponse` holds off a hypersurface of the whole `(v, p)`-space and concerns `(projE' v, p)`.
The local test `ι_v S + ι_p J` and the line coordinates depend on `p` only through its list sums
(`contract Jform` vanishes on `E`). Translating the hypersurface by a constant vector (`κ₀` in the
`v`-variables, and the list-average correction in the `p`-variables) gives one polynomial `G` with a
nonzero value at some `(e₀, p₀)`, `e₀ ∈ E`, such that `G(e, p) ≠ 0` with `e ∈ E` gives the line
property at `(e, p)` and the maximal rank of the local test there (`line_poly`).
-/

variable {m₁ m₂ m₃ : ℕ}

theorem listSum_eq_sum_filter (l : Fin 3) (y : Idx m₁ m₂ m₃ → ℂ) :
    listSum l y = ∑ c ∈ univ.filter (fun c => listOf c = l), y c := rfl

theorem mem_zeroSum_iff (x : Idx m₁ m₂ m₃ → ℂ) : x ∈ zeroSum ↔ ∀ l, listSum l x = 0 := by
  simp [zeroSum, Submodule.mem_iInf]

/-- the list sum of `x` over the list of `v` -/
theorem projE'_apply (x : Idx m₁ m₂ m₃ → ℂ) (v : Idx m₁ m₂ m₃) :
    projE' x v = x v - listSum (listOf v) x /
      ((univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v)).card : ℂ) := rfl

theorem listSum_projE' (x : Idx m₁ m₂ m₃ → ℂ) (l : Fin 3) : listSum l (projE' x) = 0 := by
  rw [listSum_eq_sum_filter]
  set F := univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l)
  have h1 : ∀ v ∈ F, projE' x v = x v - listSum l x / (F.card : ℂ) := by
    intro v hv
    rw [projE'_apply, (mem_filter.1 hv).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← listSum_eq_sum_filter]
  by_cases hF : (F.card : ℂ) = 0
  · have : F = ∅ := Finset.card_eq_zero.1 (by exact_mod_cast hF)
    rw [listSum_eq_sum_filter, show univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l) = F from rfl,
      this]
    simp
  · field_simp; ring

theorem projE'_mem (x : Idx m₁ m₂ m₃ → ℂ) : projE' x ∈ zeroSum :=
  (mem_zeroSum_iff _).2 (listSum_projE' x)

theorem projE'_of_mem {e : Idx m₁ m₂ m₃ → ℂ} (he : e ∈ zeroSum) : projE' e = e := by
  funext v
  rw [projE'_apply, (mem_zeroSum_iff e).1 he, zero_div, sub_zero]

theorem projE'_add (x y : Idx m₁ m₂ m₃ → ℂ) : projE' (x + y) = projE' x + projE' y := by
  funext v
  simp only [projE'_apply, map_add, Pi.add_apply, add_div]; ring

theorem projE'_sub (x y : Idx m₁ m₂ m₃ → ℂ) : projE' (x - y) = projE' x - projE' y := by
  funext v
  simp only [projE'_apply, map_sub, Pi.sub_apply, sub_div]; ring

theorem contract_Jform_eq {p p' : Idx m₁ m₂ m₃ → ℂ} (h : p' - p ∈ zeroSum) :
    contract (Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) p' = contract Jform p := by
  have := contract_add_smul Jform p (p' - p) 1
  rw [one_smul, one_smul, contract_Jform_of_mem h, add_zero, add_sub_cancel] at this
  exact this

/-- the local test as a polynomial matrix in `(v, p)`, through `projE'` -/
def Bpoly (T : Trio m₁ m₂ m₃) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ) :=
  Matrix.of fun a b =>
    ∑ c, (X (Sum.inl c) - (∑ w ∈ univ.filter (fun w => listOf w = listOf c), X (Sum.inl w)) *
        C (1 / ((univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf c)).card : ℂ))) *
      C (T.Sexp (F := ℂ) c a b) +
    ∑ c, X (Sum.inr c) * C ((Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) c a b)

theorem Bpoly_eval (T : Trio m₁ m₂ m₃) (xp : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ) :
    (Bpoly T).map (eval xp) = Btest T (projE' (fun a => xp (Sum.inl a))) (fun a => xp (Sum.inr a)) := by
  ext a b
  rw [map_apply]
  simp only [Bpoly, of_apply, Btest, Matrix.add_apply, contract]
  rw [map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_sub, map_mul, map_sum, eval_X, eval_C, eval_C, projE'_apply,
      listSum_eq_sum_filter]
    simp only [eval_X]
    ring
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, eval_X, eval_C]

theorem eval_aeval' {σ τ : Type*} (f : σ → MvPolynomial τ ℂ) (G : MvPolynomial σ ℂ) (x : τ → ℂ) :
    eval x (aeval f G) = eval (fun k => eval x (f k)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, hp, aeval_X, eval_X]

theorem Btest_eq_of_sub_mem (T : Trio m₁ m₂ m₃) (e : Idx m₁ m₂ m₃ → ℂ) {p p' : Idx m₁ m₂ m₃ → ℂ}
    (h : p' - p ∈ zeroSum) : Btest T e p' = Btest T e p := by
  simp only [Btest, contract_Jform_eq h]

/-- **the line property and maximal rank off one hypersurface of `E × ℂ^Idx`** -/
theorem line_poly (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp) :
    ∃ G : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ, ∃ e0 p0 : Idx m₁ m₂ m₃ → ℂ, e0 ∈ zeroSum ∧
      eval (Sum.elim e0 p0) G ≠ 0 ∧
      (∀ e p p', (∀ l, listSum l p = listSum l p') →
        eval (Sum.elim e p) G = eval (Sum.elim e p') G) ∧
      ∀ e ∈ zeroSum, ∀ p, eval (Sum.elim e p) G ≠ 0 →
        LineAt Rsp T e p ∧ ∀ v' ∈ zeroSum, ∀ p', (Btest T v' p').rank ≤ (Btest T e p).rank := by
  classical
  obtain ⟨G0, hG0, hP⟩ := hR.and (generically_rank_eval_eq_genRank (Bpoly T))
  obtain ⟨xp0, hx0⟩ := exists_eval_ne_zero G0 hG0
  set v0 : Idx m₁ m₂ m₃ → ℂ := fun a => xp0 (Sum.inl a)
  set p0 : Idx m₁ m₂ m₃ → ℂ := fun a => xp0 (Sum.inr a)
  set e0 := projE' v0
  let sh : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ := fun k =>
    match k with
    | Sum.inl a => X (Sum.inl a) + C (v0 a - e0 a)
    | Sum.inr a => (∑ w ∈ univ.filter (fun w => listOf w = listOf a), X (Sum.inr w)) *
        C (1 / ((univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf a)).card : ℂ)) +
          C (projE' p0 a)
  have hsh : ∀ e p, (fun k => eval (Sum.elim e p) (sh k)) =
      Sum.elim (e + (v0 - e0)) (p - projE' p + projE' p0) := by
    intro e p; funext k; rcases k with a | a
    · simp [sh]
    · simp only [sh, map_add, map_mul, map_sum, eval_X, eval_C, Sum.elim_inr, Pi.add_apply,
        Pi.sub_apply, projE'_apply, listSum_eq_sum_filter]
      ring
  have hpp : ∀ p : Idx m₁ m₂ m₃ → ℂ, (p - projE' p + projE' p0) - p ∈ zeroSum := by
    intro p
    rw [show p - projE' p + projE' p0 - p = projE' (p0 - p) by rw [projE'_sub]; ring]
    exact projE'_mem _
  have hve : ∀ e ∈ zeroSum, projE' (e + (v0 - e0)) = e := by
    intro e he
    rw [projE'_add, projE'_sub, projE'_of_mem he, projE'_of_mem (projE'_mem v0), sub_self, add_zero]
  refine ⟨aeval sh G0, e0, p0, projE'_mem v0, ?_, ?_⟩
  · rw [eval_aeval', hsh]
    have : Sum.elim (e0 + (v0 - e0)) (p0 - projE' p0 + projE' p0) = xp0 := by
      funext k; rcases k with a | a <;> simp [v0, p0]
    rw [this]; exact hx0
  refine ⟨fun e p p' h => ?_, ?_⟩
  · rw [eval_aeval', eval_aeval', hsh, hsh]
    have : p - projE' p + projE' p0 = p' - projE' p' + projE' p0 := by
      funext v
      simp only [Pi.add_apply, Pi.sub_apply, projE'_apply, h]
      ring
    rw [this]
  intro e he p hne
  rw [eval_aeval', hsh] at hne
  obtain ⟨⟨hden, hker⟩, hrank⟩ := hP _ hne
  simp only [Sum.elim_inl, Sum.elim_inr] at hden hker hrank
  have hv : projE' (fun a => (e + (v0 - e0)) a) = e := hve e he
  rw [hv] at hden hker
  rw [Bpoly_eval] at hrank
  simp only [Sum.elim_inl, Sum.elim_inr] at hrank
  rw [hv, Btest_eq_of_sub_mem T e (hpp p)] at hrank
  have hsum : ∀ l, listSum l (p - projE' p + projE' p0) = listSum l p := by
    intro l
    have := (mem_zeroSum_iff _).1 (hpp p) l
    rw [map_sub, sub_eq_zero] at this
    exact this
  refine ⟨⟨hden, ?_⟩, fun v' hv' p' => ?_⟩
  · have hB := Btest_eq_of_sub_mem T e (hpp p)
    simp only [Btest] at hB
    rw [hB] at hker
    simp only [hsum] at hker
    exact hker
  · rw [hrank]
    have := rank_eval_le_genRank (Bpoly T) (Sum.elim v' p')
    rw [Bpoly_eval] at this
    simpa [projE'_of_mem hv'] using this

end GoodPoly

section GoodGeneric

variable {m₁ m₂ m₃ : ℕ} (Q : ℕ) [NeZero Q]

theorem poly_of_additive {σ : Type*} [Fintype σ] [DecidableEq σ] (f : (σ → ℂ) → ℂ)
    (hadd : ∀ c c', f (c + c') = f c + f c') (hsmul : ∀ (r : ℂ) c, f (r • c) = r * f c) :
    ∃ φ : MvPolynomial σ ℂ, ∀ c, eval c φ = f c := by
  let L : (σ → ℂ) →ₗ[ℂ] ℂ := { toFun := f, map_add' := hadd, map_smul' := hsmul }
  refine ⟨∑ k, C (f fun j => if k = j then 1 else 0) * X k, fun c => ?_⟩
  have := LinearMap.pi_apply_eq_sum_univ L c
  simp only [map_sum, map_mul, eval_C, eval_X]
  change _ = L c
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
  ring

theorem Vz_add (T : Trio m₁ m₂ m₃) (g g' : Fin 3 → ZMod Q → ℂ) (z : ℂ) :
    Vz T Q (fun l u => g l u + g' l u) z = Vz T Q g z + Vz T Q g' z := by
  funext a; simp only [Vz, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem Vz_smul (T : Trio m₁ m₂ m₃) (r : ℂ) (g : Fin 3 → ZMod Q → ℂ) (z : ℂ) :
    Vz T Q (fun l u => r * g l u) z = r • Vz T Q g z := by
  funext a; simp only [Vz, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem Pz_add (T : Trio m₁ m₂ m₃) (g g' : Fin 3 → ZMod Q → ℂ) (z : ℂ) :
    Pz T Q (fun l u => g l u + g' l u) z = Pz T Q g z + Pz T Q g' z := by
  funext a; simp only [Pz, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem Pz_smul (T : Trio m₁ m₂ m₃) (r : ℂ) (g : Fin 3 → ZMod Q → ℂ) (z : ℂ) :
    Pz T Q (fun l u => r * g l u) z = r • Pz T Q g z := by
  funext a; simp only [Pz, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- the data `(v(s), p(s))` of the inputs with coefficients `c` -/
def dataPt (MM : MatchedMinimum m₁ m₂ m₃) (R : ℕ) (s : ZMod Q)
    (c : InVar Q R (digits MM Q) → ℂ) : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ :=
  Sum.elim (Vz MM.T Q (fun l u => coefL Q u (inputsOf Q R (digits MM Q) c l)) (ell Q s))
    (Pz MM.T Q (fun l u => coefL Q u (inputsOf Q R (digits MM Q) c l)) (ell Q s))

theorem inputsOf_add (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (c c' : InVar Q R X0 → ℂ) (l : Fin 3)
    (u : ZMod Q) :
    coefL Q u (inputsOf Q R X0 (c + c') l) = coefL Q u (inputsOf Q R X0 c l) +
      coefL Q u (inputsOf Q R X0 c' l) := by
  rw [← map_add]; congr 1; funext t
  simp only [inputsOf_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem inputsOf_smul (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (r : ℂ) (c : InVar Q R X0 → ℂ)
    (l : Fin 3) (u : ZMod Q) :
    coefL Q u (inputsOf Q R X0 (r • c) l) = r * coefL Q u (inputsOf Q R X0 c l) := by
  rw [← smul_eq_mul, ← map_smul]; congr 1; funext t
  simp only [inputsOf_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem dataPt_poly (MM : MatchedMinimum m₁ m₂ m₃) (R : ℕ) (s : ZMod Q)
    (k : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) :
    ∃ φ : MvPolynomial (InVar Q R (digits MM Q)) ℂ, ∀ c, eval c φ = dataPt Q MM R s c k := by
  classical
  apply poly_of_additive
  · intro c c'
    simp only [dataPt, inputsOf_add]
    rcases k with a | a
    · simp only [Sum.elim_inl, Vz_add]; rfl
    · simp only [Sum.elim_inr, Pz_add]; rfl
  · intro r c
    simp only [dataPt, inputsOf_smul]
    rcases k with a | a
    · simp only [Sum.elim_inl, Vz_smul]; rfl
    · simp only [Sum.elim_inr, Pz_smul]; rfl

theorem Vz_mem_zeroSum (MM : MatchedMinimum m₁ m₂ m₃) (g : Fin 3 → ZMod Q → ℂ)
    (hg : ∀ l u, u ∉ digits MM Q l → g l u = 0) {s : ZMod Q} (h0 : ∀ l, transformOf Q (g l) s = 0) :
    Vz MM.T Q g (ell Q s) ∈ zeroSum :=
  (mem_zeroSum_iff _).2 fun l => by rw [listSum_Vz Q MM g hg l s]; exact h0 l

/-- **`GoodAt` at generic inputs**, given the surjectivity of B2.8 at each run frequency -/
theorem goodAt_generic (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (R : ℕ)
    (hR : IsLineResponse MM.T Rsp)
    (hsurj : ∀ s ∈ Srun Q R, ∀ e ∈ zeroSum, ∀ p : Idx m₁ m₂ m₃ → ℂ,
      ∃ x : Fin 3 → ZMod Q → ℂ, (∀ l, x l ∈ Wspace Q (digits MM Q l) R) ∧
        Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s) = e ∧
        ∀ l, listSum l (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) = listSum l p) :
    Generically (σ := InVar Q R (digits MM Q)) (K := ℂ)
      (fun c => GoodAt Q MM Rsp R (fun l u => coefL Q u (inputsOf Q R (digits MM Q) c l))) := by
  classical
  obtain ⟨G, e0, p0, he0, hG0, hinv, hG⟩ := line_poly MM.T Rsp hR
  set X0 := digits MM Q
  choose φ hφ using dataPt_poly Q MM R
  set Ψ : ZMod Q → MvPolynomial (InVar Q R X0) ℂ := fun s => aeval (φ s) G
  have hΨ : ∀ s c, eval c (Ψ s) = eval (dataPt Q MM R s c) G := by
    intro s c
    simp only [Ψ]
    rw [eval_aeval', show (fun k => eval c (φ s k)) = dataPt Q MM R s c from
      funext fun k => hφ s k c]
  have hΨne : ∀ s ∈ Srun Q R, Ψ s ≠ 0 := by
    intro s hs h0
    obtain ⟨x, hxW, hV, hP⟩ := hsurj s hs e0 he0 p0
    obtain ⟨c0, hc0⟩ := exists_inputsOf Q R X0 x hxW
    apply hG0
    have h1 := hΨ s c0
    rw [h0, map_zero] at h1
    rw [h1, ← hinv e0 _ p0 hP, ← hV]
    simp only [dataPt]
    rw [show inputsOf Q R (digits MM Q) c0 = x from hc0]
  refine ⟨∏ s ∈ univ.filter (fun s => s ∈ Srun Q R), Ψ s,
    Finset.prod_ne_zero_iff.2 fun s hs => hΨne s (mem_filter.1 hs).2, fun c hc => ?_⟩
  rw [eval_prod, Finset.prod_ne_zero_iff] at hc
  intro s hs
  have hne : eval (dataPt Q MM R s c) G ≠ 0 := by
    rw [← hΨ]; exact hc s (mem_filter.2 ⟨mem_univ _, hs⟩)
  set x := inputsOf Q R X0 c
  set a : Fin 3 → ZMod Q → ℂ := fun l u => coefL Q u (x l)
  have hxW : ∀ l, x l ∈ Wspace Q (X0 l) R := inputsOf_mem Q R X0 c
  have ha : ∀ l u, u ∉ X0 l → a l u = 0 := fun l u hu => (eq_sum_coef Q _ (hxW l).1).2 u hu
  have hV : Vz MM.T Q a (ell Q s) ∈ zeroSum := Vz_mem_zeroSum Q MM a ha fun l => by
    rw [transformOf_coef Q (hxW l).1]; exact (hxW l).2 s hs
  have hD : dataPt Q MM R s c = Sum.elim (Vz MM.T Q a (ell Q s)) (Pz MM.T Q a (ell Q s)) := rfl
  rw [hD] at hne
  obtain ⟨hline, hrank⟩ := hG _ hV _ hne
  refine ⟨hline.1, hrank, fun ad had hadS => ?_⟩
  have hVd : Vz MM.T Q ad (ell Q s) ∈ zeroSum := Vz_mem_zeroSum Q MM ad had hadS
  set q := lineAeval (Sum.elim (Vz MM.T Q a (ell Q s)) (Pz MM.T Q a (ell Q s)))
    (Sum.elim (Vz MM.T Q ad (ell Q s)) (Pz MM.T Q ad (ell Q s))) G
  have hq : ∀ t, q.eval t = eval (Sum.elim (Vz MM.T Q a (ell Q s) + t • Vz MM.T Q ad (ell Q s))
      (Pz MM.T Q a (ell Q s) + t • Pz MM.T Q ad (ell Q s))) G := by
    intro t
    rw [lineAeval_eval]
    congr 2
    funext k; rcases k with b | b <;> simp
  have hq0 : q ≠ 0 := by
    intro h
    apply hne
    have := hq 0
    rw [h] at this
    simpa using this.symm
  refine ⟨q.roots.toFinset, fun t ht => ?_⟩
  have hqt : q.eval t ≠ 0 := fun h0 =>
    ht (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hq0).2 h0))
  rw [hq] at hqt
  exact (hG _ (add_mem hV (Submodule.smul_mem _ t hVd)) _ hqt).1

end GoodGeneric

end Circle.Grid
