import P.S3.OutputsGSimulCore
import P.S3.OutputsGClaim2

/-!
# Circle.OGrid — Grid/Simultaneous — BLUEPRINT B2.8, simultaneous genericity (gradientoverlap.md l.75–98)

The data map `Φ : a ↦ ((x̂(s))_{s∈S}, (v_i(s))_{s∈T,i}, (p(s))_{s∈T})` on inputs supported on the
digits. A functional vanishing on `Φ(δ_d)` for every digit `d` has, by `dual_core`, the form
`Σ_{s∈T} c_s (Σ_i v_i(s) − x̂(s))`, so it vanishes on every target `(0, w, ρ)` with `Σ_i w_{s,i} = 0`;
hence such targets are values of `Φ`. `simultaneous_generic` is the statement of
`Circle.simultaneous_generic` (`OverlapStatements.lean`).
-/

open Finset Module

noncomputable section

namespace Circle.OGrid

variable (Q : ℕ) [NeZero Q] {m : ℕ} (X : ArcList m) (closed : Bool)

theorem transformOf_single (U : ℤ) (s : ZMod Q) :
    transformOf Q (Pi.single (U : ZMod Q) 1) s = ell Q s ^ U := by
  unfold transformOf
  rw [Finset.sum_eq_single (U : ZMod Q) (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  simp [zeta_pow_val_intCast]

theorem vData_single {i₀ : Fin m} {U : ℤ} (hU : U ∈ arcReps Q X closed i₀) (s : ZMod Q)
    (i : Fin m) :
    vData Q (fun i => arcReps Q X closed i) (Pi.single (U : ZMod Q) 1) s i =
      if i = i₀ then ell Q s ^ U else 0 := by
  unfold vData
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single U (fun b hb hbU => by
      have : (b : ZMod Q) ≠ U := fun h' => hbU (eq_of_cast_eq Q X closed hb hU h')
      simp [Pi.single_apply, this]) (fun h' => absurd hU h')]
    simp [zeta_pow_val_intCast]
  · refine Finset.sum_eq_zero fun b hb => ?_
    have : (b : ZMod Q) ≠ U := fun h' => by
      have := eq_of_cast_eq Q X closed hb hU h'
      subst this
      exact Finset.disjoint_left.1 (arcReps_disjoint Q X closed h) hb hU
    simp [Pi.single_apply, this]

theorem pData_single {i₀ : Fin m} {U : ℤ} (hU : U ∈ arcReps Q X closed i₀) (s : ZMod Q) :
    pData Q X (fun i => arcReps Q X closed i) (Pi.single (U : ZMod Q) 1) s =
      ((U : ℂ) / Q - X.b i₀) * ell Q s ^ U := by
  unfold pData
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single U (fun b hb hbU => by
      have : (b : ZMod Q) ≠ U := fun h' => hbU (eq_of_cast_eq Q X closed hb hU h')
      simp [Pi.single_apply, this]) (fun h' => absurd hU h')]
    simp [zeta_pow_val_intCast]
  · intro i _ hi
    refine Finset.sum_eq_zero fun b hb => ?_
    have : (b : ZMod Q) ≠ U := fun h' => by
      have := eq_of_cast_eq Q X closed hb hU h'
      subst this
      exact Finset.disjoint_left.1 (arcReps_disjoint Q X closed hi) hb hU
    simp [Pi.single_apply, this]
  · simp

/-- index set of the data -/
abbrev DIdx (R : ℕ) (T : Finset (ZMod Q)) (m : ℕ) := Fin R ⊕ (T × Fin m) ⊕ T

/-- the data map -/
def dataMap (R : ℕ) (T : Finset (ZMod Q)) : (ZMod Q → ℂ) →ₗ[ℂ] (DIdx Q R T m → ℂ) where
  toFun a := fun j => match j with
    | Sum.inl k => transformOf Q a (sk Q k)
    | Sum.inr (Sum.inl (s, i)) => vData Q (fun i => arcReps Q X closed i) a s.1 i
    | Sum.inr (Sum.inr s) => pData Q X (fun i => arcReps Q X closed i) a s.1
  map_add' a b := by
    funext j
    rcases j with k | (⟨s, i⟩ | s) <;>
      simp [transformOf, vData, pData, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    funext j
    rcases j with k | (⟨s, i⟩ | s) <;>
      simp [transformOf, vData, pData, Finset.mul_sum, mul_assoc, mul_left_comm]

/-- the target `(0, w, ρ)` -/
def target (R : ℕ) (T : Finset (ZMod Q)) (w : ZMod Q → Fin m → ℂ) (ρ : ZMod Q → ℂ) :
    DIdx Q R T m → ℂ := fun j => match j with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl (s, i)) => w s.1 i
  | Sum.inr (Sum.inr s) => ρ s.1

theorem mem_listDigits_of {i : Fin m} {U : ℤ} (hU : U ∈ arcReps Q X closed i) :
    (U : ZMod Q) ∈ listDigits Q X closed := by
  rw [listDigits_eq, digitsOf]
  exact mem_biUnion.2 ⟨i, mem_univ _, mem_image.2 ⟨U, hU, rfl⟩⟩

theorem target_mem_span (R : ℕ) (hRQ : R < Q) (T : Finset (ZMod Q))
    (hT : ∀ s ∈ T, s ∈ Srun Q R)
    (hrun : R ≤ (runDigits Q X closed (2 * T.card)).card)
    (harc : ∀ i, ∃ U ∈ arcReps Q X closed i, U + (2 * T.card : ℕ) ∈ arcReps Q X closed i)
    (w : ZMod Q → Fin m → ℂ) (ρ : ZMod Q → ℂ) (hw : ∀ s ∈ T, ∑ i, w s i = 0) :
    target Q R T w ρ ∈ Submodule.span ℂ (Set.range fun d : listDigits Q X closed =>
      dataMap Q X closed R T (Pi.single d.1 1)) := by
  by_contra ht
  obtain ⟨f, hft, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  have hfg : ∀ d : listDigits Q X closed, f (dataMap Q X closed R T (Pi.single d.1 1)) = 0 :=
    fun d => by
      have : f (dataMap Q X closed R T (Pi.single d.1 1)) ∈ Submodule.map f
          (Submodule.span ℂ (Set.range fun d : listDigits Q X closed =>
            dataMap Q X closed R T (Pi.single d.1 1))) :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨d, rfl⟩)
      rw [hf] at this
      exact (Submodule.mem_bot ℂ).1 this
  set γ : DIdx Q R T m → ℂ := fun j => f (fun j' => if j = j' then 1 else 0)
  have hfrep : ∀ y, f y = (∑ k, y (Sum.inl k) * γ (Sum.inl k)) +
      (∑ s : T, ∑ i, y (Sum.inr (Sum.inl (s, i))) * γ (Sum.inr (Sum.inl (s, i)))) +
      ∑ s : T, y (Sum.inr (Sum.inr s)) * γ (Sum.inr (Sum.inr s)) := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_prod_type, add_assoc]
    rfl
  set c : Fin R → ℂ := fun k => γ (Sum.inl k)
  set α : ZMod Q → Fin m → ℂ := fun s i =>
    if h : s ∈ T then γ (Sum.inr (Sum.inl (⟨s, h⟩, i))) else 0
  set e : ZMod Q → ℂ := fun s => if h : s ∈ T then γ (Sum.inr (Sum.inr ⟨s, h⟩)) else 0
  have hG : ∀ i, ∀ U ∈ arcReps Q X closed i, Gfun Q X R T c α e i U = 0 := by
    intro i U hU
    have h := hfg ⟨(U : ZMod Q), mem_listDigits_of Q X closed hU⟩
    rw [hfrep] at h
    simp only [dataMap, LinearMap.coe_mk, AddHom.coe_mk, transformOf_single,
      vData_single Q X closed hU, pData_single Q X closed hU, ite_mul, zero_mul,
      Finset.sum_ite_eq', mem_univ, if_true] at h
    rw [← h, Gfun, ← Finset.sum_coe_sort T, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · refine Finset.sum_congr rfl fun s _ => ?_
      simp only [α, e, s.2, dite_true, Subtype.coe_eta]
      ring
  obtain ⟨h1, h2, h3⟩ := dual_core Q X closed R hRQ T hT c α e hG hrun harc
  apply hft
  rw [hfrep]
  simp only [target, zero_mul, Finset.sum_const_zero, zero_add]
  have hγe : ∀ s : T, γ (Sum.inr (Sum.inr s)) = 0 := by
    intro s
    have := h2 s.1 s.2
    simpa [e, s.2] using this
  have hγα : ∀ s : T, ∃ k, ∀ i, γ (Sum.inr (Sum.inl (s, i))) = - c k := by
    intro s
    obtain ⟨hs1, hs2⟩ := hT s.1 s.2
    refine ⟨⟨s.1.val - 1, by omega⟩, fun i => ?_⟩
    have := h3 s.1 s.2 i ⟨s.1.val - 1, by omega⟩ (by
      rw [sk, show 1 + (s.1.val - 1) = s.1.val by omega, ZMod.natCast_zmod_val])
    simpa [α, s.2] using this
  have hB : ∑ s : T, ρ s.1 * γ (Sum.inr (Sum.inr s)) = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [hγe s, mul_zero]
  have hA : ∑ s : T, ∑ i, w s.1 i * γ (Sum.inr (Sum.inl (s, i))) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    obtain ⟨k, hk⟩ := hγα s
    rw [Finset.sum_congr rfl (fun i _ => by rw [hk i]), ← Finset.sum_mul, hw s.1 s.2, zero_mul]
  linear_combination hA + hB

omit [NeZero Q] in
theorem card_le_Q (Q : ℕ) [NeZero Q] (S : Finset (ZMod Q)) : S.card ≤ Q := by
  have := Finset.card_le_univ S; rwa [ZMod.card] at this

/-- **B2.8** simultaneous genericity (statement of `Circle.simultaneous_generic`) -/
theorem simultaneous_generic {m : ℕ} (X : ArcList m) (closed : Bool) (M : ℕ) :
    ∃ (q₀ L : ℕ), 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → M ≤ Q →
      let R := ⌊X.mass * Q⌋₊ - L
      ∀ (T : Finset (ZMod Q)), (∀ s ∈ T, s ∈ Srun Q R) → T.card ≤ M →
      ∀ (w : ZMod Q → Fin m → ℂ) (ρ : ZMod Q → ℂ), (∀ s ∈ T, ∑ i, w s i = 0) →
        ∃ a : ZMod Q → ℂ,
          (∀ u, (∀ i, u ∉ (arcReps Q X closed i).image ((↑) : ℤ → ZMod Q)) → a u = 0) ∧
          (∀ s ∈ Srun Q R, transformOf Q a s = 0) ∧
          ∀ s ∈ T, vData Q (fun i => arcReps Q X closed i) a s = w s ∧
            pData Q X (fun i => arcReps Q X closed i) a s = ρ s := by
  refine ⟨(∑ i, ⌈(2 * M + 2 : ℝ) / (X.e i - X.b i)⌉₊) + 1, m * (2 * M + 1) + 1, Nat.succ_pos _, ?_⟩
  intro Q _ hadm _ R T hT hTM w ρ hw
  have hRdef : R = ⌊X.mass * Q⌋₊ - (m * (2 * M + 1) + 1) := rfl
  have hQ := Nat.le_of_dvd hadm.1 hadm.2
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hadm.1
  -- every arc is long on the grid
  have hlong : ∀ i, (2 * M + 2 : ℝ) < Q * (X.e i - X.b i) := by
    intro i
    have hwi := X.width_pos i
    have h1 : ⌈(2 * M + 2 : ℝ) / (X.e i - X.b i)⌉₊ ≤ ∑ i, ⌈(2 * M + 2 : ℝ) / (X.e i - X.b i)⌉₊ :=
      Finset.single_le_sum (f := fun i => ⌈(2 * M + 2 : ℝ) / (X.e i - X.b i)⌉₊)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h2 : ((2 * M + 2 : ℝ) / (X.e i - X.b i)) < Q := by
      have := Nat.le_ceil ((2 * M + 2 : ℝ) / (X.e i - X.b i))
      have h3n : ⌈(2 * M + 2 : ℝ) / (X.e i - X.b i)⌉₊ < Q := by omega
      have h3 : (⌈(2 * M + 2 : ℝ) / (X.e i - X.b i)⌉₊ : ℝ) < Q := by exact_mod_cast h3n
      linarith
    rw [div_lt_iff₀ (by simpa [ArcList.width] using hwi)] at h2
    linarith
  have hmass := card_listDigits_ge Q X closed
  have hcardQ : ((listDigits Q X closed).card : ℝ) ≤ Q := by exact_mod_cast card_le_Q Q _
  have hTr : (T.card : ℝ) ≤ M := by exact_mod_cast hTM
  have hrunc := card_runDigits_ge Q X closed (2 * T.card)
  have hR : R = 0 ∨ (R : ℝ) + (m * (2 * M + 1) + 1) ≤ X.mass * Q := by
    rcases le_or_gt ⌊X.mass * Q⌋₊ (m * (2 * M + 1) + 1) with h | h
    · left; omega
    · right
      have hpos : 0 ≤ X.mass * Q := by
        by_contra hneg; push_neg at hneg
        rw [Nat.floor_eq_zero.2 (by linarith)] at h; omega
      have : (R : ℝ) = ⌊X.mass * Q⌋₊ - (m * (2 * M + 1) + 1 : ℕ) := by
        rw [hRdef, Nat.cast_sub h.le]
      rw [this]; push_cast
      linarith [Nat.floor_le hpos]
  have hRQ : R < Q := by
    rcases hR with h | h
    · rw [h]; exact hadm.1
    · have : (R : ℝ) < Q := by
        have hm0 : (0 : ℝ) ≤ m * (2 * M) := by positivity
        nlinarith
      exact_mod_cast this
  have hrun : R ≤ (runDigits Q X closed (2 * T.card)).card := by
    rcases hR with h | h
    · rw [h]; exact Nat.zero_le _
    · have : (R : ℝ) ≤ (runDigits Q X closed (2 * T.card)).card := by
        push_cast at hrunc
        have : (m : ℝ) * (2 * T.card + 1) ≤ m * (2 * M + 1) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _); linarith
        linarith
      exact_mod_cast this
  have harc : ∀ i, ∃ U ∈ arcReps Q X closed i, U + (2 * T.card : ℕ) ∈ arcReps Q X closed i := by
    intro i
    have h1 := card_arcReps_ge Q X closed i
    have h2 := card_filter_shift_ge Q X closed i (2 * T.card)
    have h3 := hlong i
    have : 0 < ((arcReps Q X closed i).filter
        (fun u : ℤ => u + ((2 * T.card : ℕ) : ℤ) ∈ arcReps Q X closed i)).card := by
      have : (0 : ℝ) < ((arcReps Q X closed i).filter
          (fun u : ℤ => u + ((2 * T.card : ℕ) : ℤ) ∈ arcReps Q X closed i)).card := by
        push_cast at h2 ⊢; linarith
      exact_mod_cast this
    obtain ⟨U, hU⟩ := card_pos.1 this
    rw [mem_filter] at hU
    exact ⟨U, hU.1, hU.2⟩
  have hspan := target_mem_span Q X closed R hRQ T hT hrun harc w ρ hw
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hspan
  set a : ZMod Q → ℂ := ∑ d : listDigits Q X closed, lam d • Pi.single d.1 (1 : ℂ)
  have hΦ : dataMap Q X closed R T a = target Q R T w ρ := by
    simp only [a, map_sum, map_smul]; exact hlam
  refine ⟨a, ?_, ?_, ?_⟩
  · intro u hu
    have hu' : u ∉ listDigits Q X closed := by
      intro h
      obtain ⟨i, U, hU, rfl⟩ := mem_listDigits h
      exact hu i (mem_image.2 ⟨U, hU, rfl⟩)
    simp only [a, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun d _ => ?_
    have : d.1 ≠ u := fun h => hu' (h ▸ d.2)
    simp [Pi.single_apply, Ne.symm this]
  · intro s hs
    obtain ⟨h1, h2⟩ := hs
    have := congrFun hΦ (Sum.inl ⟨s.val - 1, by omega⟩)
    simp only [dataMap, LinearMap.coe_mk, AddHom.coe_mk, target] at this
    rwa [sk, show 1 + (s.val - 1) = s.val by omega, ZMod.natCast_zmod_val] at this
  · intro s hs
    constructor
    · funext i
      exact congrFun hΦ (Sum.inr (Sum.inl (⟨s, hs⟩, i)))
    · exact congrFun hΦ (Sum.inr (Sum.inr ⟨s, hs⟩))

end Circle.OGrid
