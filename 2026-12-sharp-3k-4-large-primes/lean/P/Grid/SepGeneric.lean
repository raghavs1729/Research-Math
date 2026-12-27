import P.Grid.SepQuad
import P.Grid.OverlapFinal
import P.Grid.Active

/-!
# Grid/SepGeneric — the separation identity everywhere on `E` (step S5)

w1-rank.tex, proof of Lemma `lem:separation`. Let `κ = −N/D` be the invariant representative of the
residual vector (`KappaRep`), `i, j, k` the three lists, and
`Φ(e, p, w) = (σ_i(p) D(e) + N_i(e)) Z_j(e, w) − (σ_j(p) D(e) + N_j(e)) Z_i(e, w)` with
`Z_l(e, w) = Σ_a w_a (∂_a N_l · D − N_l · ∂_a D)(e)` (`Phi`, `Zv`): `D³ (r_i ṙ_j − r_j ṙ_i)` for
`r = σ(p) + N/D` and the derivative along `w`.

`phi_vanishes`: `Φ(e, p, w) = 0` for every `e ∈ E`, every `p` and every `w ∈ E` supported on list `k`.
Proof: fix a large grid (claim (2) and S1: `active_large`; B2.8: `simultaneous_generic`). For generic
inputs `c` some run frequency `s` is active, and `quad_at` gives `Φ(v(s), p(s), v̇(s)) = 0` for every
direction `c'` on list `k`. So the polynomial `g(c) · Π_s Φ(v(s)(c), p(s)(c), v̇(s)(c'))` vanishes
identically; one factor vanishes identically, and the data map of that frequency is onto (B2.8).

`sep_deriv`: hence `Z_i(e, w) = 0` when `D(e) ≠ 0`, for `i ≠ k` (vary `σ_j(p)`).
-/

open Finset Matrix Module MvPolynomial

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- the directional derivative numerator `Σ_a w_a (∂_a N_l · D − N_l · ∂_a D)(e)` -/
def Zv {T : Trio m₁ m₂ m₃} (K : KappaRep T) (l : Fin 3) (e w : Idx m₁ m₂ m₃ → ℂ) : ℂ :=
  ∑ a, w a * (eval e (pderiv a (K.N l)) * eval e K.D - eval e (K.N l) * eval e (pderiv a K.D))

/-- the separation polynomial in `(e, p, w)` -/
def Phi {T : Trio m₁ m₂ m₃} (K : KappaRep T) (i j : Fin 3) :
    MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ :=
  let Ls : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ := fun l =>
    ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), X (Sum.inr (Sum.inl a))
  let Z : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ := fun l =>
    ∑ a, X (Sum.inr (Sum.inr a)) *
      rename Sum.inl (pderiv a (K.N l) * K.D - K.N l * pderiv a K.D)
  (Ls i * rename Sum.inl K.D + rename Sum.inl (K.N i)) * Z j -
    (Ls j * rename Sum.inl K.D + rename Sum.inl (K.N j)) * Z i

theorem eval_Phi {T : Trio m₁ m₂ m₃} (K : KappaRep T) (i j : Fin 3) (e p w : Idx m₁ m₂ m₃ → ℂ) :
    eval (Sum.elim e (Sum.elim p w)) (Phi K i j) =
      (listSum i p * eval e K.D + eval e (K.N i)) * Zv K j e w -
        (listSum j p * eval e K.D + eval e (K.N j)) * Zv K i e w := by
  simp only [Phi, Zv, map_sub, map_add, map_mul, map_sum, eval_X, eval_rename, Sum.elim_comp_inl,
    Sum.elim_inr, Sum.elim_inl, listSum_eq_filter']

theorem grad_sum {T : Trio m₁ m₂ m₃} (K : KappaRep T) (l : Fin 3) (v w : Idx m₁ m₂ m₃ → ℂ) :
    ∑ a, K.resp.grad l v a * w a = Zv K l v w / eval v K.D ^ 2 := by
  simp only [GResp.grad, KappaRep.resp, Zv, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem phi_alg (σi σj ni nj zi zj d : ℂ) (hd : d ≠ 0)
    (h : (σi + ni / d) * (zj / d ^ 2) = (σj + nj / d) * (zi / d ^ 2)) :
    (σi * d + ni) * zj - (σj * d + nj) * zi = 0 := by
  field_simp at h
  linear_combination h

theorem Vz_dir (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (k : Fin 3) (g : ZMod Q → ℂ) (z : ℂ)
    (a : Idx m₁ m₂ m₃) :
    Vz T Q (fun l => if l = k then g else fun _ => 0) z a =
      if listOf a = k then Vz T Q (fun _ => g) z a else 0 := by
  unfold Vz
  split_ifs with h <;> simp [h]

theorem Pz_dir (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (k : Fin 3) (g : ZMod Q → ℂ) (z : ℂ)
    (a : Idx m₁ m₂ m₃) (ha : listOf a ≠ k) :
    Pz T Q (fun l => if l = k then g else fun _ => 0) z a = 0 := by
  unfold Pz
  simp [ha]

/-- **the separation identity on the image of the grid data, hence everywhere** -/
theorem phi_vanishes (MM : MatchedMinimum m₁ m₂ m₃) (K : KappaRep MM.T) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e : Idx m₁ m₂ m₃ → ℂ) (he : e ∈ zeroSum)
    (p w : Idx m₁ m₂ m₃ → ℂ) (hw : w ∈ zeroSum) (hwk : ∀ a, listOf a ≠ k → w a = 0) :
    eval (Sum.elim e (Sum.elim p w)) (Phi K i j) = 0 := by
  classical
  set M := m₁ + m₂ + m₃
  obtain ⟨qA, LA, hqA, hA⟩ := simultaneous_generic MM.T.A true 1
  obtain ⟨qB, LB, hqB, hB⟩ := simultaneous_generic MM.T.B true 1
  obtain ⟨qC, LC, hqC, hC⟩ := simultaneous_generic MM.T.C false 1
  obtain ⟨L₀, hact0⟩ := active_large MM
  set L := LA + LB + LC + 2 * M + L₀
  obtain ⟨q₁, Q₁, hq₁, hact1⟩ := hact0 L (by omega)
  set q := qA * qB * qC * (12 * (M + 1)) * q₁
  have hq : 0 < q := by positivity
  set Q := q * (Q₁ + 1)
  have hQpos : 0 < Q := by positivity
  have : NeZero Q := ⟨hQpos.ne'⟩
  have hdvd : q ∣ Q := Dvd.intro _ rfl
  have hQ : 12 * (M + 1) ≤ Q :=
    Nat.le_of_dvd hQpos (dvd_trans ⟨qA * qB * qC * q₁, by ring⟩ hdvd)
  set R := ⌊MM.T.A.mass * Q⌋₊ - L with hRdef
  obtain ⟨hRQ, hbig, hRA, hRB⟩ := grid_bounds MM L (by omega) Q hQ
  have h1Q : 1 ≤ Q := hQpos
  have hdA : Admissible qA Q := ⟨hQpos, dvd_trans ⟨qB * qC * (12 * (M + 1)) * q₁, by ring⟩ hdvd⟩
  have hdB : Admissible qB Q := ⟨hQpos, dvd_trans ⟨qA * qC * (12 * (M + 1)) * q₁, by ring⟩ hdvd⟩
  have hdC : Admissible qC Q := ⟨hQpos, dvd_trans ⟨qA * qB * (12 * (M + 1)) * q₁, by ring⟩ hdvd⟩
  have hd1 : Admissible q₁ Q := ⟨hQpos, dvd_trans ⟨qA * qB * qC * (12 * (M + 1)), by ring⟩ hdvd⟩
  have hQ₁ : Q₁ ≤ Q := by
    have := Nat.le_mul_of_pos_left (Q₁ + 1) hq
    omega
  have hBm : MM.T.B.mass = MM.T.A.mass := MM.balanced.1.symm
  have hCm : MM.T.C.mass = MM.T.A.mass := MM.balanced.2.symm.trans MM.balanced.1.symm
  have hsA := hA Q hdA h1Q
  have hsB := hB Q hdB h1Q
  have hsC := hC Q hdC h1Q
  dsimp only at hsA hsB hsC
  rw [hBm] at hsB
  rw [hCm] at hsC
  have hsurj := surj_run Q MM R
    (fun s hs w ρ hw => by
      have hle : R ≤ ⌊MM.T.A.mass * Q⌋₊ - LA := by omega
      obtain ⟨a, ha, hv, hd⟩ := hsA {s}
        (fun s' hs' => by rw [mem_singleton] at hs'; subst hs'; exact Srun_mono Q hle hs)
        (by simp) (fun _ => w) (fun _ => ρ) (fun _ _ => hw)
      exact ⟨a, fun u hu => ha u (not_mem_listDigits Q hu), fun s' hs' => hv s' (Srun_mono Q hle hs'),
        (hd s (mem_singleton_self s)).1, (hd s (mem_singleton_self s)).2⟩)
    (fun s hs w ρ hw => by
      have hle : R ≤ ⌊MM.T.A.mass * Q⌋₊ - LB := by omega
      obtain ⟨a, ha, hv, hd⟩ := hsB {s}
        (fun s' hs' => by rw [mem_singleton] at hs'; subst hs'; exact Srun_mono Q hle hs)
        (by simp) (fun _ => w) (fun _ => ρ) (fun _ _ => hw)
      exact ⟨a, fun u hu => ha u (not_mem_listDigits Q hu), fun s' hs' => hv s' (Srun_mono Q hle hs'),
        (hd s (mem_singleton_self s)).1, (hd s (mem_singleton_self s)).2⟩)
    (fun s hs w ρ hw => by
      have hle : R ≤ ⌊MM.T.A.mass * Q⌋₊ - LC := by omega
      obtain ⟨a, ha, hv, hd⟩ := hsC {s}
        (fun s' hs' => by rw [mem_singleton] at hs'; subst hs'; exact Srun_mono Q hle hs)
        (by simp) (fun _ => w) (fun _ => ρ) (fun _ _ => hw)
      exact ⟨a, fun u hu => ha u (not_mem_listDigits Q hu), fun s' hs' => hv s' (Srun_mono Q hle hs'),
        (hd s (mem_singleton_self s)).1, (hd s (mem_singleton_self s)).2⟩)
  set X0 := digits MM Q
  have hact := hact1 Q hd1 hQ₁
  dsimp only at hact
  obtain ⟨g, hg, Hg⟩ := ((generic_max Q R X0).and
    (ggoodAt_generic Q MM K.resp R (kresp_line MM K) hsurj)).and hact
  -- the data as polynomials
  choose φ hφ using dataPt_poly Q MM R
  set dirF : (InVar Q R X0 → ℂ) → Fin 3 → ZMod Q → ℂ := fun c' l =>
    if l = k then (fun u => coefL Q u (inputsOf Q R X0 c' k)) else fun _ => 0
  have hψ : ∀ (s : ZMod Q) (a : Idx m₁ m₂ m₃), ∃ ψ : MvPolynomial (InVar Q R X0) ℂ,
      ∀ c', eval c' ψ = Vz MM.T Q (dirF c') (ell Q s) a := by
    intro s a
    apply poly_of_additive
    · intro c c'
      simp only [Vz, dirF, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs
      · simp only [inputsOf_add]; ring
      · ring
    · intro r c
      simp only [Vz, dirF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs
      · simp only [inputsOf_smul]; ring
      · ring
  choose ψ hψ using hψ
  set Ψ : ZMod Q → MvPolynomial (InVar Q R X0 ⊕ InVar Q R X0) ℂ := fun s =>
    aeval (Sum.elim (fun a => rename Sum.inl (φ s (Sum.inl a)))
      (Sum.elim (fun a => rename Sum.inl (φ s (Sum.inr a))) (fun a => rename Sum.inr (ψ s a))))
      (Phi K i j)
  have hΨ : ∀ s c c', eval (Sum.elim c c') (Ψ s) =
      eval (Sum.elim (Vz MM.T Q (fun l u => coefL Q u (inputsOf Q R X0 c l)) (ell Q s))
        (Sum.elim (Pz MM.T Q (fun l u => coefL Q u (inputsOf Q R X0 c l)) (ell Q s))
          (Vz MM.T Q (dirF c') (ell Q s)))) (Phi K i j) := by
    intro s c c'
    simp only [Ψ]
    rw [eval_aeval']
    refine congrArg (fun v => eval v (Phi K i j)) (funext fun t => ?_)
    rcases t with t | t | t
    · simp only [Sum.elim_inl, eval_rename, Sum.elim_comp_inl, hφ, dataPt] <;> rfl
    · simp only [Sum.elim_inr, Sum.elim_inl, eval_rename, Sum.elim_comp_inl, hφ, dataPt] <;> rfl
    · simp only [Sum.elim_inr, eval_rename, Sum.elim_comp_inr, hψ]
  -- at generic inputs some frequency is active, and the identity holds there in all directions
  have key : ∀ c, eval c g ≠ 0 → ∃ s ∈ Srun Q R, ∀ c', eval (Sum.elim c c') (Ψ s) = 0 := by
    intro c hc
    obtain ⟨⟨hsys, hgood⟩, hne⟩ := Hg c hc
    set x := inputsOf Q R X0 c
    have hxW : ∀ l, x l ∈ Wspace Q (X0 l) R := inputsOf_mem Q R X0 c
    have hR := small_of_big Q R X0 (digits_avoid MM Q) hbig
    obtain ⟨f, hf, hfne⟩ : ∃ f ∈ multipliers Q R X0 x, evalVec Q R X0 x 2 f ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hne
      rw [evalSpace, Submodule.span_eq_bot]
      rintro _ ⟨f, hf, rfl⟩
      exact hcon f hf
    rw [evalVec_eq Q R X0 x hR hf] at hfne
    obtain ⟨⟨s, hs⟩, hs0⟩ := Function.ne_iff.1 hfne
    refine ⟨s, hs, fun c' => ?_⟩
    rw [hΨ, eval_Phi]
    set ad : ZMod Q → ℂ := fun u => coefL Q u (inputsOf Q R X0 c' k)
    have had : ∀ u ∉ X0 k, ad u = 0 := fun u hu =>
      (eq_sum_coef Q _ (inputsOf_mem Q R X0 c' k).1).2 u hu
    have hadW : ∀ s ∈ Srun Q R, transformOf Q ad s = 0 := fun s hs => by
      rw [transformOf_coef Q (inputsOf_mem Q R X0 c' k).1]
      exact (inputsOf_mem Q R X0 c' k).2 s hs
    have hq := quad_at Q MM K.resp R x hxW hbig hsys hgood hij hjk hik ad had hadW hs hf
      ⟨2, hs0⟩
    have hdF : (fun l => if l = k then ad else fun _ => 0) = dirF c' := rfl
    rw [hdF] at hq
    set V := Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)
    set P := Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)
    set Vd := Vz MM.T Q (dirF c') (ell Q s)
    have hpd : ∀ a, listOf a ≠ k → Pz MM.T Q (dirF c') (ell Q s) a = 0 :=
      fun a ha => Pz_dir MM.T Q k ad (ell Q s) a ha
    have hD : eval V K.D ≠ 0 := (hgood s hs).1 0
    rw [grdot_other K.resp V Vd _ hjk hpd, grdot_other K.resp V Vd _ hik hpd,
      grad_sum, grad_sum] at hq
    simp only [grco, GResp.F, KappaRep.resp] at hq
    exact phi_alg _ _ _ _ _ _ _ hD hq
  -- one factor vanishes identically
  set run := univ.filter (fun s : ZMod Q => s ∈ Srun Q R)
  have hprod : rename Sum.inl g * ∏ s ∈ run, Ψ s = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul, eval_rename, map_prod, map_zero]
    by_cases hz : eval (z ∘ Sum.inl) g = 0
    · rw [hz, zero_mul]
    obtain ⟨s, hs, hs0⟩ := key _ hz
    rw [Finset.prod_eq_zero (mem_filter.2 ⟨mem_univ s, hs⟩) _, mul_zero]
    have hz' : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
      funext t; rcases t with t | t <;> rfl
    rw [hz']
    exact hs0 _
  have hgr : rename (Sum.inl : InVar Q R X0 → InVar Q R X0 ⊕ InVar Q R X0) g ≠ 0 :=
    (rename_injective _ Sum.inl_injective).ne_iff' (map_zero _) |>.2 hg
  obtain ⟨s, hs, hΨ0⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 hprod).resolve_left hgr)
  have hs' : s ∈ Srun Q R := (mem_filter.1 hs).2
  -- the data map of `s` reaches `(e, p, w)`
  obtain ⟨x₁, hx₁W, hV₁, hP₁⟩ := hsurj s hs' e he p
  obtain ⟨c₁, hc₁⟩ := exists_inputsOf Q R X0 x₁ hx₁W
  obtain ⟨x₂, hx₂W, hV₂, -⟩ := hsurj s hs' w hw 0
  obtain ⟨c₂, hc₂⟩ := exists_inputsOf Q R X0 x₂ hx₂W
  have h0 := congrArg (eval (Sum.elim c₁ c₂)) hΨ0
  rw [hΨ, map_zero, eval_Phi, hc₁, hV₁] at h0
  have hw' : Vz MM.T Q (dirF c₂) (ell Q s) = w := by
    funext a
    simp only [dirF]
    rw [Vz_dir, hc₂]
    split_ifs with ha
    · rw [← hV₂]
      unfold Vz
      rw [ha]
    · exact (hwk a ha).symm
  rw [hw', hP₁, hP₁] at h0
  rw [eval_Phi]
  exact h0

theorem third_list : ∀ i k : Fin 3, ∃ j : Fin 3, j ≠ i ∧ j ≠ k := by decide

/-- **zero derivatives along the other lists** (step S5) -/
theorem sep_deriv (MM : MatchedMinimum m₁ m₂ m₃) (K : KappaRep MM.T) {i k : Fin 3} (hik : i ≠ k)
    (e : Idx m₁ m₂ m₃ → ℂ) (he : e ∈ zeroSum) (hD : eval e K.D ≠ 0)
    (w : Idx m₁ m₂ m₃ → ℂ) (hw : w ∈ zeroSum) (hwk : ∀ a, listOf a ≠ k → w a = 0) :
    Zv K i e w = 0 := by
  have h₁ : 0 < m₁ := by have := MM.counts.1; omega
  have h₂ : 0 < m₂ := by have := MM.counts.2.1; omega
  have h₃ : 0 < m₃ := by have := MM.counts.2.2; omega
  obtain ⟨j, hji, hjk⟩ := third_list i k
  have H := fun p => phi_vanishes MM K (Ne.symm hji) hjk hik e he p w hw hwk
  have H0 := H 0
  have H1 := H (Pi.single (rep h₁ h₂ h₃ j) 1)
  rw [eval_Phi] at H0 H1
  have hs : ∀ l, listSum l (Pi.single (rep h₁ h₂ h₃ j) (1 : ℂ) : Idx m₁ m₂ m₃ → ℂ) =
      if j = l then 1 else 0 := by
    intro l
    rw [listSum_eq_filter', Finset.sum_pi_single']
    simp only [mem_filter, mem_univ, true_and, listOf_rep]
  rw [hs, hs, if_neg hji, if_pos rfl] at H1
  simp only [map_zero] at H0
  have : eval e K.D * Zv K i e w = 0 := by linear_combination H0 - H1
  exact (mul_eq_zero.1 this).resolve_left hD

end Circle.Grid
