import P.QF2.Kernel1
import P.QF2.ShortCoreE

/-!
# QF2/Kernel2 — **Block A `KernelQ`, proved**

`w3-roots.tex` l.44-50 (proof of `lem:w3-inj`): if a nonzero functional `𝖯₀` on the forms of degree `b`
kills all `𝗁(η) = H_η`, `η ∈ Ω`, the argument of prop:w3-short (`QF2/ShortCoreE.short_coreE`, with
`𝖬 = Sym^b M` of degree `≤ b`, `n_b = dim 𝓕_b`) gives a constant subspace `𝖫₀`, nonzero and proper,
invariant under `𝖬(0)` and `𝖬(∞)`; here `𝖬(T) = Nmat b (Mtp)` (`QF2/SymMat`), `𝖬(0) = substT C_B`, its top
coefficient `(−c)^b substT C_E`. Inputs: the recurrence `QF2/Kernel1.substT_Hm`, `H_η ≠ 0` (`Hm_ne_zero`),
`det Mtp = κ (T − q^{−1}) (T − q^{R−1})^{m−1}` (`QC.det_Mtp_roots`), `C_B^{q₁} = C_E^{q₁} = 1`
(`QC.compan_pow`, rational endpoints), and the arithmetic `q^{q₁(j − Ra)} = 1`, `4 ∣ q₁`, `4R = Q` ⇒ `j = 0`
for `j < Q/q₁`.
-/

open MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QF2

open Circle.QB Circle.QF Circle.QC
open scoped Matrix

variable {m₁ m₂ m₃ : ℕ}

/-- the rows along a recurrence `N(t) H_t = s(t) H_{qt}` -/
lemma rws_kill {κ : Type*} [Fintype κ] [DecidableEq κ] (q : ℂ) (N : Matrix κ κ (Polynomial ℂ)) (P₀ : κ → ℂ)
    (H : ℂ → κ → ℂ) (s : ℂ → ℂ)
    (hrec : ∀ t : ℂ, t ≠ 0 → (N.map (Polynomial.eval t)) *ᵥ H t = s t • H (q * t)) (hq : q ≠ 0) :
    ∀ (l : ℕ) (t : ℂ), t ≠ 0 → ∃ σ : ℂ,
      ∑ c, (rws q N (fun c => Polynomial.C (P₀ c)) l c).eval t * H t c = σ * ∑ c, P₀ c * H (q ^ l * t) c := by
  intro l
  induction l with
  | zero => intro t _; exact ⟨1, by simp [rws_zero]⟩
  | succ l ih =>
    intro t ht
    obtain ⟨σ, hσ⟩ := ih (q * t) (mul_ne_zero hq ht)
    refine ⟨s t * σ, ?_⟩
    have h1 : ∀ c, (rws q N (fun c => Polynomial.C (P₀ c)) (l + 1) c).eval t =
        ∑ c', (rws q N (fun c => Polynomial.C (P₀ c)) l c').eval (q * t) * (N c' c).eval t := by
      intro c
      rw [rws_succ, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Polynomial.eval_mul, QC.sub_apply, Polynomial.eval_comp]
      simp
    have h2 := hrec t ht
    simp only [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h3 : ∀ c', ∑ c, (rws q N (fun c => Polynomial.C (P₀ c)) l c').eval (q * t) * (N c' c).eval t * H t c =
        (rws q N (fun c => Polynomial.C (P₀ c)) l c').eval (q * t) * (s t * H (q * t) c') := by
      intro c'
      have := congrFun h2 c'
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [Finset.sum_congr rfl fun c' _ => h3 c']
    have h4 : ∑ c', (rws q N (fun c => Polynomial.C (P₀ c)) l c').eval (q * t) * (s t * H (q * t) c') =
        s t * ∑ c', (rws q N (fun c => Polynomial.C (P₀ c)) l c').eval (q * t) * H (q * t) c' := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [h4, hσ, show q ^ l * (q * t) = q ^ (l + 1) * t by ring]
    ring

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} {l : Fin 3}

lemma Hm_isHomogeneous (G : LGrid T Q l) (t : ℂ) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {b : ℕ}
    (hf : (atOne f).IsHomogeneous b) : (Hm G t f).IsHomogeneous b := by
  have := hf.aeval (Lt G t) (n := 1) fun v => by
    simp only [Lt]
    split_ifs
    · exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
    · exact isHomogeneous_zero _ _ _
  rwa [one_mul] at this

lemma card_mon (m b : ℕ) : Fintype.card (Mon m b) = (Finset.Nat.antidiagonalTuple m b).card :=
  Fintype.card_coe _

lemma card_mon_pos {m b : ℕ} (hm : 1 ≤ m) : 1 ≤ Fintype.card (Mon m b) := by
  rw [Nat.one_le_iff_ne_zero, Ne, Fintype.card_eq_zero_iff, not_isEmpty_iff]
  refine ⟨⟨fun i => if (i : ℕ) = 0 then b else 0, ?_⟩⟩
  rw [Finset.Nat.mem_antidiagonalTuple, Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · simp
  · intro i _ hi; rw [if_neg]; intro h; exact hi (Fin.ext h)
  · simp

/-- **Block A** -/
theorem kernelQ : KernelQ := by
  classical
  intro hQU m₁ m₂ m₃ QM S3 l hW hfi
  obtain ⟨q₁, hq₁, h4, hden⟩ := exists_q1 QM
  obtain ⟨b₀, hb₀⟩ := (S3.hf l).2.2.2
  set m₀ := Fintype.card (ListIdx m₁ m₂ m₃ l)
  set K := (Finset.Nat.antidiagonalTuple m₀ b₀).card
  set J := K * (0 + b₀ * K)
  refine ⟨q₁, q₁ * (J + 1) + 4 * (J + K + 1) + 2 * q₁, hq₁, fun Q hadm hQ1 G b hb hS => ?_⟩
  -- `b = b₀`
  have hf0 : S3.f l ≠ 0 := (S3.hf l).2.1.ne_zero
  obtain ⟨c₀, hc₀⟩ : (S3.f l).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hf0 (support_eq_empty.1 h)
  have hbb : b = b₀ := (hb c₀ hc₀).symm.trans (hb₀ c₀ hc₀)
  subst hbb
  have hmG : G.m = m₀ := by
    show G.m = Fintype.card (ListIdx m₁ m₂ m₃ l); rw [Fintype.card_congr G.e, Fintype.card_fin]
  have hK : Fintype.card (Mon G.m b) = K := by rw [card_mon, hmG]
  set f := S3.f l
  set q := zq Q
  have hQ : 0 < Q := hadm.1
  have hq : IsPrimitiveRoot q Q := zq_prim hQ
  have hq0 : q ≠ 0 := hq.ne_zero hQ.ne'
  have hok := gridOK QM hq₁ hden hadm (by omega) G
  have hm1 : 1 ≤ G.m := by have := G.hm; omega
  have hf : (atOne f).IsHomogeneous b := atOne_isHomogeneous hb
  set B := G.B
  set E := G.E
  set R := G.R
  have h4R : 4 * R = Q := hok.hR
  set c := cR (q := q) B E G.m
  have hc : c = q ^ (1 - (R : ℤ)) := cR_eq G.e hQ B E G.hBE hok.hgap hok.hwrap
  have hc0 : c ≠ 0 := by rw [hc]; exact zpow_ne_zero _ hq0
  -- the forms and their coordinates
  set Hf : ℂ → MvPolynomial (Fin G.m) ℂ := fun t => Hm G t f
  set Hv : ℂ → Mon G.m b → ℂ := fun t => polyVec b (Hf t)
  have hHom : ∀ t, (Hf t).IsHomogeneous b := fun t => Hm_isHomogeneous G t hf
  -- the matrix `N(T)`
  set Mp := Mtp (q := q) (m := G.m) B E
  set N := Nmat b Mp
  have hNeval : ∀ t, N.map (Polynomial.eval t) = matOf b (substT (Mt (q := q) (m := G.m) B E t)) := by
    intro t; rw [Nmat_eval, Mtp_eval]
  have hrec : ∀ t : ℂ, t ≠ 0 → (N.map (Polynomial.eval t)) *ᵥ Hv t = ((1 - c * t) ^ b) • Hv (q * t) := by
    intro t ht
    rw [hNeval, ← polyVec_map, vecPoly_polyVec (hHom t), substT_Hm QM hQ G hok hf ht, polyVec_smul]
  -- the functional `P₀`
  set Vset : Set (Mon G.m b → ℂ) := (fun n : ℕ => Hv (q ^ (n : ℤ))) '' {n | R ≤ n ∧ n < Q}
  set V := Submodule.span ℂ Vset
  obtain ⟨H0, hH0hom, hH0⟩ : ∃ H, H.IsHomogeneous b ∧
      H ∉ Submodule.span ℂ ((fun n => Hpol G n f) '' {n | G.R ≤ n ∧ n < Q}) := by
    by_contra hc'; push Not at hc'; exact hS hc'
  have hxV : polyVec b (rename G.e H0) ∉ V := by
    intro hx
    have hle : V.map (vecPolyL (m := G.m) (b := b)) ≤
        (Submodule.span ℂ ((fun n => Hpol G n f) '' {n | G.R ≤ n ∧ n < Q})).map
          (rename G.e : MvPolynomial (ListIdx m₁ m₂ m₃ l) ℂ →ₐ[ℂ] _).toLinearMap := by
      rw [Submodule.map_span, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨Hpol G n f, ⟨n, hn, rfl⟩, ?_⟩
      show rename G.e (Hpol G n f) = vecPoly (polyVec b (Hm G (q ^ (n : ℤ)) f))
      rw [vecPoly_polyVec (hHom _), rename_Hpol]
    have := hle (Submodule.mem_map_of_mem hx)
    obtain ⟨H', hH', he⟩ := Submodule.mem_map.1 this
    have he' : rename G.e H' = rename G.e H0 := by
      rw [AlgHom.toLinearMap_apply] at he
      rw [he]; exact vecPoly_polyVec (m := G.m) (b := b) (hH0hom.rename_isHomogeneous)
    exact hH0 (rename_injective _ G.e.injective he' ▸ hH')
  obtain ⟨φ, hφx, hφV⟩ := V.exists_dual_map_eq_bot_of_notMem hxV inferInstance
  set P₀ : Mon G.m b → ℂ := fun s => φ (fun j => if s = j then 1 else 0)
  have hφ : ∀ v, φ v = ∑ s, P₀ s * v s := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun s _ => by rw [smul_eq_mul, mul_comm]
  have hφ0 : ∀ v ∈ V, ∑ s, P₀ s * v s = 0 := fun v hv => by
    rw [← hφ]
    have : φ v ∈ V.map φ := Submodule.mem_map_of_mem hv
    rw [hφV] at this
    exact (Submodule.mem_bot ℂ).1 this
  have hP0 : (fun s => Polynomial.C (P₀ s)) ≠ 0 := by
    intro h
    apply hφx
    rw [hφ]
    refine Finset.sum_eq_zero fun s _ => ?_
    have := congrFun h s
    simp only [Pi.zero_apply, Polynomial.C_eq_zero] at this
    rw [this, zero_mul]
  -- the points `S`
  set K' := Fintype.card (Mon G.m b)
  have hK1 : 1 ≤ K' := card_mon_pos hm1
  set S : Finset ℂ := (Finset.Icc R (Q - K')).image fun n : ℕ => q ^ (n : ℤ)
  have hinj : Set.InjOn (fun n : ℕ => q ^ (n : ℤ)) (Finset.Icc R (Q - K') : Set ℕ) := by
    intro n hn n' hn' h
    simp only [Finset.coe_Icc, Set.mem_Icc] at hn hn'
    simp only [zpow_natCast] at h
    exact hq.pow_inj (by omega) (by omega) h
  have hScard : S.card = Q - K' + 1 - R := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
  have hmemS : ∀ t ∈ S, ∃ n : ℕ, R ≤ n ∧ n + K' ≤ Q ∧ t = q ^ (n : ℤ) := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.mem_Icc] at hn
    exact ⟨n, hn.1, by omega, rfl⟩
  set J' := K' * (0 + b * K')
  have hJJ : J' = J := by simp only [J', J, K', hK]
  -- the hypotheses of `short_coreE`
  have hN : ∀ s s', (N s s').natDegree ≤ b := Nmat_natDegree (Mtp_natDegree (q := q) B E)
  have hSJ : J' < S.card := by
    rw [hScard, hJJ]
    have : K' = K := hK
    omega
  have hH0' : ∀ t ∈ S, Hv t ≠ 0 := by
    intro t ht h0
    obtain ⟨n, hn1, hn2, rfl⟩ := hmemS t ht
    exact Hm_ne_zero hQ G hfi hn1 (by omega) (polyVec_eq_zero (hHom _) h0)
  have hH : ∀ t ∈ S, ∀ l' < K', ∑ s, (rws q N (fun s => Polynomial.C (P₀ s)) l' s).eval t * Hv t s = 0 := by
    intro t ht l' hl'
    obtain ⟨n, hn1, hn2, rfl⟩ := hmemS t ht
    obtain ⟨σ, hσ⟩ := rws_kill q N P₀ Hv (fun t => (1 - c * t) ^ b) hrec hq0 l' _ (zpow_ne_zero _ hq0)
    rw [hσ]
    have hpow : q ^ l' * q ^ (n : ℤ) = q ^ ((n + l' : ℕ) : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ hq0]; push_cast; ring_nf
    rw [hpow, hφ0 _ (Submodule.subset_span ⟨n + l', ⟨by omega, by omega⟩, rfl⟩), mul_zero]
  -- the companion matrices
  have hωB : Function.Injective fun a : ListIdx m₁ m₂ m₃ l => q ^ B a := by
    intro a a' h
    have h1 := injOn_pow hq hQ B E G.hwrap ((mem_digU B E).2 ⟨a, le_rfl, G.hBE a⟩)
      ((mem_digU B E).2 ⟨a', le_rfl, G.hBE a'⟩) h
    exact B_injective G.e B E G.hBE hok.hgap h1
  have hωE : Function.Injective fun a : ListIdx m₁ m₂ m₃ l => q ^ E a := by
    intro a a' h
    have h1 := injOn_pow hq hQ B E G.hwrap ((mem_digU B E).2 ⟨a, G.hBE a, le_rfl⟩)
      ((mem_digU B E).2 ⟨a', G.hBE a', le_rfl⟩) h
    exact E_injective G.e B E G.hBE hok.hgap h1
  have hBcis : ∀ a : ListIdx m₁ m₂ m₃ l, q ^ B a = cis1 (QM.T.startOf a.1) := fun a =>
    zq_pow_eq_cis1 hQ _ _ (hok.hB a)
  have hEcis : ∀ a : ListIdx m₁ m₂ m₃ l, q ^ E a = cis1 (QM.T.endOf a.1) := fun a =>
    zq_pow_eq_cis1 hQ _ _ (hok.hE a)
  have hCB : compan G.m (polB (q := q) B) ^ q₁ = 1 :=
    compan_pow G.e (fun a => q ^ B a) hωB fun a => by rw [hBcis]; exact cis1_pow_eq_one _ (hden a.1).1
  have hCE : compan G.m (polE (q := q) E) ^ q₁ = 1 :=
    compan_pow G.e (fun a => q ^ E a) hωE fun a => by rw [hEcis]; exact cis1_pow_eq_one _ (hden a.1).2
  have hcompB : compB QM.T l G.m = compan G.m (polB (q := q) B) := by
    rw [compB, polB]; congr 1; exact Finset.prod_congr rfl fun a _ => by rw [hBcis]
  have hcompE : compE QM.T l G.m = compan G.m (polE (q := q) E) := by
    rw [compE, polE]; congr 1; exact Finset.prod_congr rfl fun a _ => by rw [hEcis]
  have hN0' : N.map (Polynomial.evalRingHom 0) = matOf b (substT (compan G.m (polB (q := q) B))) := by
    rw [Nmat_eval_zero, Mtp_coeff0]
  have hNtop : (N.map fun p => p.coeff b) = (-c) ^ b • matOf b (substT (compan G.m (polE (q := q) E))) := by
    rw [Nmat_coeff_top (Mtp_natDegree (q := q) B E), Mtp_coeff1, matOf_substT_smul]
  have hN0 : (N.map (Polynomial.evalRingHom 0)) ^ q₁ = 1 := by
    rw [hN0', matOf_substT_pow, hCB, substT_one, matOf_id]
  set μ : ℂ := ((-c) ^ q₁) ^ b
  have hμ : μ ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.2 hc0))
  have hN2 : (N.map fun p => p.coeff b) ^ q₁ = μ • 1 := by
    rw [Nmat_coeff_top (Mtp_natDegree (q := q) B E), Mtp_coeff1, matOf_substT_pow, smul_pow, hCE,
      matOf_substT_smul, substT_one, matOf_id]
  -- the determinant
  obtain ⟨κ, hκ, hdetM⟩ := det_Mtp_roots G.e hq hQ B E G.hBE hok.hgap hok.hwrap hm1
  set r₁ : ℂ := q ^ (-1 : ℤ)
  set r₂ : ℂ := q ^ ((R : ℤ) - 1)
  have hdetMt : ∀ t, (Mt (q := q) (m := G.m) B E t).det = κ * (t - r₁) * (t - r₂) ^ (G.m - 1) := by
    intro t
    rw [← Mtp_eval, ← Polynomial.coe_evalRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdetM]
    simp [r₁, r₂, R, LGrid.R, B, E]
  have hNdet_eval : ∀ t, N.det.eval t = (matOf b (substT (Mt (q := q) (m := G.m) B E t))).det := by
    intro t
    rw [← hNeval, ← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
  have hr0 : ∀ t, (Mt (q := q) (m := G.m) B E t).det ≠ 0 → N.det.eval t ≠ 0 := fun t ht => by
    rw [hNdet_eval]; exact det_matOf_ne_zero ht
  have hM0 : (Mt (q := q) (m := G.m) B E 0).det ≠ 0 := by
    rw [hdetMt]
    refine mul_ne_zero (mul_ne_zero hκ ?_) (pow_ne_zero _ ?_)
    · simp only [zero_sub, neg_ne_zero, r₁]; exact zpow_ne_zero _ hq0
    · simp only [zero_sub, neg_ne_zero, r₂]; exact zpow_ne_zero _ hq0
  have hNdet0 : N.det ≠ 0 := fun h => hr0 0 hM0 (by rw [h, Polynomial.eval_zero])
  obtain ⟨κd, hκd, α, β, hdet⟩ := two_root_form hNdet0 r₁ r₂ fun t ht => by
    by_contra hne; push Not at hne
    refine hr0 t ?_ ht
    rw [hdetMt]
    exact mul_ne_zero (mul_ne_zero hκ (sub_ne_zero.2 hne.1)) (pow_ne_zero _ (sub_ne_zero.2 hne.2))
  -- the arithmetic `j = 0`
  have hroots : ∀ a b' j n : ℕ, a + b' = b * n → j ≤ J' →
      μ ^ n * q ^ (j * q₁) * ((-r₁) ^ a * (-r₂) ^ b') ^ q₁ = 1 → j = 0 := by
    intro a b' j n hab hj h
    have e1 : μ ^ n = ((-c) ^ q₁) ^ (a + b') := by rw [hab, ← pow_mul]
    have e2 : (-c) * (-r₁) = q ^ (-(R : ℤ)) := by
      rw [neg_mul_neg, hc, show r₁ = q ^ (-1 : ℤ) from rfl, ← zpow_add₀ hq0]; ring_nf
    have e3 : (-c) * (-r₂) = 1 := by
      rw [neg_mul_neg, hc, show r₂ = q ^ ((R : ℤ) - 1) from rfl, ← zpow_add₀ hq0]; ring_nf; simp
    have e4 : μ ^ n * ((-r₁) ^ a * (-r₂) ^ b') ^ q₁ = ((-c) * (-r₁)) ^ (a * q₁) * ((-c) * (-r₂)) ^ (b' * q₁) := by
      have hm1 : ∀ k : ℕ, (-1 : ℂ) ^ (k * 2) = 1 := fun k => by rw [pow_mul']; simp
      rw [e1]; ring_nf; rw [hm1, hm1]; ring
    have hRq : q ^ ((R : ℤ) * q₁) = 1 := by
      obtain ⟨w, hw⟩ := h4
      rw [show (R : ℤ) * q₁ = (Q : ℤ) * w by rw [hw]; push_cast; linear_combination (w : ℤ) * (by exact_mod_cast h4R : (4 : ℤ) * R = Q)]
      rw [zpow_mul, zpow_natCast, zpow_natCast, hq.pow_eq_one, one_pow]
    have e5 : (q ^ (-(R : ℤ))) ^ (a * q₁) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, show -(R : ℤ) * ((a * q₁ : ℕ) : ℤ) = ((R : ℤ) * q₁) * (-(a : ℤ)) by
        push_cast; ring, zpow_mul, hRq, one_zpow]
    have h' : q ^ (j * q₁) = 1 := by
      rw [mul_right_comm, e4, e2, e3, e5, one_pow, mul_one, mul_comm] at h
      simpa using h
    have hdvd := (hq.pow_eq_one_iff_dvd _).1 h'
    have hlt : j * q₁ < Q := by
      have hJQ : q₁ * (J' + 1) ≤ Q := by rw [hJJ]; omega
      calc j * q₁ ≤ J' * q₁ := Nat.mul_le_mul_right _ hj
        _ < (J' + 1) * q₁ := Nat.mul_lt_mul_of_pos_right (by omega) hq₁
        _ = q₁ * (J' + 1) := by ring
        _ ≤ Q := hJQ
    have := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    rcases Nat.mul_eq_zero.1 this with h0 | h0
    · exact h0
    · omega
  -- the constant kernel
  obtain ⟨L, hLtop, hLinv, ⟨t₀, ht₀, hHt₀⟩, -⟩ := short_coreE (dg := b) q hq0 N (fun s => Polynomial.C (P₀ s))
    hP0 (d := 0) (J := J') (fun s => by simp) hN le_rfl S hSJ Hv hH0' hH hq₁ hμ hN0 hN2 hκd hdet hroots
  -- back to forms
  refine ⟨L.map (vecPolyL (m := G.m) (b := b)), ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩; exact vecPoly_hom y
  · intro h0
    have hmem : vecPoly (Hv t₀) ∈ L.map (vecPolyL (m := G.m) (b := b)) := Submodule.mem_map_of_mem hHt₀
    rw [h0, Submodule.mem_bot, vecPoly_polyVec (hHom t₀)] at hmem
    obtain ⟨n, hn1, hn2, rfl⟩ := hmemS t₀ ht₀
    exact Hm_ne_zero hQ G hfi hn1 (by omega) hmem
  · intro h0
    apply hLtop
    rw [eq_top_iff]
    intro y _
    have : vecPoly y ∈ L.map (vecPolyL (m := G.m) (b := b)) := by rw [h0]; exact vecPoly_hom y
    obtain ⟨y', hy', he⟩ := Submodule.mem_map.1 this
    exact (vecPoly_injective (show vecPoly y' = vecPoly y from he)) ▸ hy'
  · rintro _ ⟨y, hy, rfl⟩
    rw [hcompB]
    have hy' := hLinv 0 y hy
    have e : (N.map fun p => p.coeff 0) = matOf b (substT (compan G.m (polB (q := q) B))) := by
      rw [← hN0']; ext s s'; simp [Polynomial.coeff_zero_eq_eval_zero]
    rw [e] at hy'
    show substT _ (vecPoly y) ∈ _
    rw [← vecPoly_polyVec (substT_presHom _ _ (vecPoly_hom y)), polyVec_map]
    exact Submodule.mem_map_of_mem hy'
  · rintro _ ⟨y, hy, rfl⟩
    rw [hcompE]
    have hy' := L.smul_mem (((-c) ^ b)⁻¹) (hLinv b y hy)
    rw [hNtop, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 hc0)),
      one_smul] at hy'
    show substT _ (vecPoly y) ∈ _
    rw [← vecPoly_polyVec (substT_presHom _ _ (vecPoly_hom y)), polyVec_map]
    exact Submodule.mem_map_of_mem hy'

/-- **`SpanClaimQ35` from Block B alone** -/
theorem spanClaimQ35_of_group (hB : GroupSymQ) : SpanClaimQ35 := spanClaimQ35_of_blocks kernelQ hB

/-- **`Q35Fi` from Block B alone** -/
theorem q35Fi_of_group (hB : GroupSymQ) : Q35Fi := q35Fi_of_blocks kernelQ hB

end Circle.QF2
