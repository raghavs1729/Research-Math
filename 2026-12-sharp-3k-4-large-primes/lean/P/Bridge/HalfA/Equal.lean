import P.Bridge.HalfA.Region

-- ===== ZeroDichotomy =====

/-!
# Behaviour of a profile at zero (LIMITFORMS l.45, l.57: "sparse at zero" / "full at zero")

`dens T p 0 = 0`. If all increments on `[s, u] ⊆ (0, η]` are `0` or full, the profile is `0` on `[0, η]`
or the identity there. `const_of_breaks`: a Lipschitz function with zero increments on all intervals
avoiding a finite set is constant.
-/

namespace BridgePlan.HalfA

open Finset Filter Topology

variable {T : ℕ → Finset ℤ} {p : ℕ → ℕ}

theorem dens_zero (hP : Profile T p) : dens T p 0 = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (dens_nonneg hP le_rfl)
  rw [zero_add]
  refine le_of_tendsto (dens_tendsto hP le_rfl) ?_
  filter_upwards [hP.sub, inv_small hP hε] with n hs hinv
  have hp : (0 : ℝ) < p n := by
    by_contra h; push_neg at h; nlinarith [Nat.cast_nonneg (α := ℝ) (p n)]
  unfold ratio cntR
  rw [div_le_iff₀ hp, zero_mul]
  have : ((T n).filter (fun z : ℤ => (z : ℝ) ≤ 0)) ⊆ {0} := by
    intro z hz
    simp only [mem_filter] at hz
    have h1 := (hs z hz.1).1
    have h2 : z ≤ 0 := by exact_mod_cast hz.2
    simp only [mem_singleton]; omega
  have := card_le_card this
  simp only [card_singleton] at this
  have : (((T n).filter (fun z : ℤ => (z : ℝ) ≤ 0)).card : ℝ) ≤ 1 := by exact_mod_cast this
  linarith

theorem zero_dichotomy (hP : Profile T p) {η : ℝ} (hη : 0 < η)
    (hinc : ∀ s u, 0 < s → s ≤ u → u ≤ η →
      dens T p u - dens T p s = 0 ∨ dens T p u - dens T p s = u - s) :
    (∀ t, 0 ≤ t → t ≤ η → dens T p t = 0) ∨ (∀ t, 0 ≤ t → t ≤ η → dens T p t = t) := by
  have h0 := dens_zero hP
  have hle : ∀ s, 0 ≤ s → dens T p s ≤ s := fun s hs => by
    have := dens_lip hP le_rfl hs; linarith
  -- each value is `0` or `t`
  have hval : ∀ t, 0 < t → t ≤ η → dens T p t = 0 ∨ dens T p t = t := by
    intro t ht htη
    by_contra hne
    push_neg at hne
    set d := dens T p t
    have hd0 : 0 ≤ d := dens_nonneg hP ht.le
    have hdt : d ≤ t := hle t ht.le
    have hd0' : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hne.1)
    have hdt' : d < t := lt_of_le_of_ne hdt hne.2
    set s := min d (t - d) / 2
    have hsdef : s = min d (t - d) / 2 := rfl
    have hs0 : 0 < s := by positivity
    have hsd : s < d := by have := min_le_left d (t - d); linarith
    have hstd : s < t - d := by have := min_le_right d (t - d); linarith
    rcases hinc s t hs0 (by linarith) htη with h | h
    · have := hle s hs0.le; linarith
    · have := dens_nonneg hP hs0.le; linarith
  by_cases hall : ∀ t, 0 < t → t ≤ η → dens T p t = t
  · right; intro t ht htη
    rcases ht.lt_or_eq with ht | ht
    · exact hall t ht htη
    · subst ht; exact h0
  · left
    push_neg at hall
    obtain ⟨t1, ht1, ht1η, hne⟩ := hall
    have hz1 : dens T p t1 = 0 := (hval t1 ht1 ht1η).resolve_right hne
    intro t ht htη
    rcases ht.lt_or_eq with ht | ht
    · rcases hval t ht htη with h | h
      · exact h
      · exfalso
        rcases le_or_gt t t1 with htt | htt
        · have := dens_mono hP ht.le htt; linarith
        · rcases hinc t1 t ht1 htt.le htη with h' | h' <;> linarith
    · subst ht; exact h0

/-- **Constant from finitely many breakpoints**: `f` `K`-Lipschitz on `[a, b]` with `f u = f s` whenever
`[s, u] ⊆ [a, b]` misses the finite set `B` ⇒ `f b = f a`. -/
theorem const_of_breaks (f : ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∀ (n : ℕ) (B : Finset ℝ), B.card ≤ n → ∀ a b : ℝ, a ≤ b →
      (∀ s u, a ≤ s → s ≤ u → u ≤ b → |f u - f s| ≤ K * (u - s)) →
      (∀ s u, a ≤ s → s ≤ u → u ≤ b → (∀ β ∈ B, β ∉ Set.Icc s u) → f u = f s) → f b = f a := by
  -- closeness to a point by Lipschitz
  have hclose : ∀ a b x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      (∀ s u, a ≤ s → s ≤ u → u ≤ b → |f u - f s| ≤ K * (u - s)) →
      (∀ u, x < u → u ≤ y → f u = f y) → f x = f y := by
    intro a b x y hax hxy hyb hlip hu
    rcases hxy.lt_or_eq with hxy | hxy
    · refine eq_of_abs_sub_le_all fun ε hε => ?_
      set u := min y (x + ε / (K + 1))
      have hu1 : x < u := lt_min hxy (by have : 0 < ε / (K + 1) := by positivity
                                         linarith)
      have hu2 : u ≤ y := min_le_left _ _
      have h1 := hlip x u hax hu1.le (hu2.trans hyb)
      rw [← hu u hu1 hu2]
      have h3 : u - x ≤ ε / (K + 1) := by have := min_le_right y (x + ε / (K + 1)); linarith
      have h4 : K * (u - x) ≤ ε := by
        calc K * (u - x) ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left h3 hK
          _ ≤ (K + 1) * (ε / (K + 1)) := by nlinarith [show 0 ≤ ε / (K + 1) by positivity]
          _ = ε := by field_simp
      rw [abs_sub_comm]; linarith
    · rw [hxy]
  intro n
  induction n with
  | zero =>
    intro B hB a b hab _ hinc
    have : B = ∅ := card_eq_zero.1 (Nat.le_zero.1 hB)
    exact hinc a b le_rfl hab le_rfl (by simp [this])
  | succ n ih =>
    intro B hB a b hab hlip hinc
    classical
    by_cases hin : ∃ β ∈ B, β ∈ Set.Icc a b
    · set B' := B.filter (fun β => β ∈ Set.Icc a b)
      have hne : B'.Nonempty := by obtain ⟨β, hβ, h⟩ := hin; exact ⟨β, mem_filter.2 ⟨hβ, h⟩⟩
      set β := B'.max' hne
      have hβB' : β ∈ B' := max'_mem _ _
      have hβB : β ∈ B := (mem_filter.1 hβB').1
      have hβab : β ∈ Set.Icc a b := (mem_filter.1 hβB').2
      have hmax : ∀ γ ∈ B, γ ∈ Set.Icc a b → γ ≤ β := fun γ hγ h => le_max' _ _ (mem_filter.2 ⟨hγ, h⟩)
      -- `f b = f β`
      have hb : f β = f b := by
        refine hclose a b β b hβab.1 hβab.2 le_rfl hlip fun u hu hub => ?_
        refine (hinc u b (hβab.1.trans hu.le) hub le_rfl fun γ hγ hγu => ?_).symm
        have := hmax γ hγ ⟨hβab.1.trans (hu.le.trans hγu.1), hγu.2⟩
        linarith [hγu.1]
      -- `f β = f a`: from the left
      have hleft : ∀ v, a ≤ v → v < β → f v = f a := by
        intro v hav hvβ
        refine ih (B.erase β) ?_ a v hav (fun s u h1 h2 h3 => hlip s u h1 h2 (h3.trans
          (hvβ.le.trans hβab.2))) fun s u h1 h2 h3 hav' => hinc s u h1 h2 (h3.trans (hvβ.le.trans hβab.2))
          fun γ hγ hγs => ?_
        · have := card_erase_of_mem hβB; omega
        · by_cases hγβ : γ = β
          · subst hγβ; linarith [hγs.2]
          · exact hav' γ (mem_erase.2 ⟨hγβ, hγ⟩) hγs
      have hβa : f β = f a := by
        rcases hβab.1.lt_or_eq with hlt | heq
        · refine eq_of_abs_sub_le_all fun ε hε => ?_
          set v := max a (β - ε / (K + 1))
          have hv1 : v < β := max_lt hlt (by have : 0 < ε / (K + 1) := by positivity
                                             linarith)
          have hv2 : a ≤ v := le_max_left _ _
          have h1 := hlip v β hv2 hv1.le hβab.2
          rw [← hleft v hv2 hv1]
          have h3 : β - v ≤ ε / (K + 1) := by have := le_max_right a (β - ε / (K + 1)); linarith
          have h4 : K * (β - v) ≤ ε := by
            calc K * (β - v) ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left h3 hK
              _ ≤ (K + 1) * (ε / (K + 1)) := by nlinarith [show 0 ≤ ε / (K + 1) by positivity]
              _ = ε := by field_simp
          linarith
        · rw [heq]
      rw [← hb, hβa]
    · push_neg at hin
      exact hinc a b le_rfl hab le_rfl fun β hβ hβs => hin β hβ hβs

-- ===== ClassEqual =====

/-- **Equal class profiles** (LIMITFORMS l.51: "all residue limits are equal, since the shifts generate
the full residue group"). Class functions `c r` (`g`-periodic in `r`), monotone, `1`-Lipschitz, `0` at
`0`, with increments `0` or full off the finite set `B`; every `ρ ∈ R` moves full intervals of the class
`r` into (slightly shrunk) full intervals of the class `r + ρ`; `R` and `g` generate `ℤ`. Then all classes
agree on `[0, κ]`. -/
theorem classes_equal {g : ℤ} (hg : 0 < g) (c : ℤ → ℝ → ℝ) (hper : ∀ r, c (r + g) = c r) {κ : ℝ}
    (B : Finset ℝ)
    (hmono : ∀ r s u, 0 ≤ s → s ≤ u → u ≤ κ → c r s ≤ c r u)
    (hlip : ∀ r s u, 0 ≤ s → s ≤ u → u ≤ κ → c r u - c r s ≤ u - s)
    (hinc : ∀ r s u, 0 ≤ s → s ≤ u → u ≤ κ → (∀ β ∈ B, β ∉ Set.Icc s u) →
      c r u - c r s = 0 ∨ c r u - c r s = u - s)
    (h0 : ∀ r, c r 0 = 0) (R : Set ℤ)
    (htr : ∀ ρ ∈ R, ∀ r s t δ, 0 ≤ s → 0 < δ → s + 2 * δ ≤ t → t + δ < κ → c r t - c r s = t - s →
      c (r + ρ) (t - δ) - c (r + ρ) (s + δ) = (t - δ) - (s + δ))
    (hgen : (1 : ℤ) ∈ AddSubgroup.closure (insert g R)) :
    ∀ r r' x, 0 ≤ x → x ≤ κ → c r x = c r' x := by
  -- the relation "every full piece of `r` is full for `r'`"
  set rel : ℤ → ℤ → Prop := fun r r' => ∀ s u, 0 ≤ s → s ≤ u → u < κ → (∀ β ∈ B, β ∉ Set.Icc s u) →
    c r u - c r s = u - s → c r' u - c r' s = u - s
  have hrelR : ∀ ρ ∈ R, ∀ r, rel r (r + ρ) := by
    intro ρ hρ r s u hs hsu hu hB hfull
    rcases hsu.lt_or_eq with hlt | heq
    · set δ := min ((u - s) / 4) ((κ - u) / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ1 : δ ≤ (u - s) / 4 := min_le_left _ _
      have hδ2 : δ ≤ (κ - u) / 2 := min_le_right _ _
      have h := htr ρ hρ r s u δ hs hδ (by linarith) (by linarith) hfull
      rcases hinc (r + ρ) s u hs hsu hu.le hB with h' | h'
      · exfalso
        have a1 := hmono (r + ρ) s (s + δ) hs (by linarith) (by linarith)
        have a2 := hmono (r + ρ) (u - δ) u (by linarith) (by linarith) hu.le
        linarith
      · exact h'
    · subst heq; simp
  have hrefl : ∀ r, rel r r := fun r s u _ _ _ _ h => h
  have htrans : ∀ r r' r'', rel r r' → rel r' r'' → rel r r'' :=
    fun r r' r'' h1 h2 s u hs hsu hu hB hf => h2 s u hs hsu hu hB (h1 s u hs hsu hu hB hf)
  have hperm : ∀ r (m : ℤ), c (r + m * g) = c r := by
    intro r m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih => rw [show r + (k + 1) * g = (r + k * g) + g by ring, hper, ih]
    | pred k ih =>
      have := hper (r + (-(k : ℤ) - 1) * g)
      rw [show r + (-(k : ℤ) - 1) * g + g = r + -(k : ℤ) * g by ring, ih] at this
      exact this.symm
  -- the subgroup of good displacements
  set S : AddSubgroup ℤ :=
    { carrier := {d | ∀ r, rel r (r + d)}
      zero_mem' := fun r => by simpa using hrefl r
      add_mem' := fun {a b} ha hb r => by
        have := htrans r (r + a) (r + a + b) (ha r) (hb (r + a))
        rwa [add_assoc] at this
      neg_mem' := fun {a} ha r => by
        -- `-a = (g - 1) a + (-a) g`
        have hn : ∀ n : ℕ, ∀ r, rel r (r + n * a) := by
          intro n
          induction n with
          | zero => intro r; simpa using hrefl r
          | succ k ih =>
            intro r
            have := htrans r (r + k * a) (r + k * a + a) (ih r) (ha (r + k * a))
            rwa [show r + ((k + 1 : ℕ) : ℤ) * a = r + k * a + a by push_cast; ring]
        have h1 := hn (g - 1).toNat r
        have hg1 : (((g - 1).toNat : ℕ) : ℤ) = g - 1 := Int.toNat_of_nonneg (by omega)
        rw [hg1] at h1
        intro s u hs hsu hu hB hf
        have := h1 s u hs hsu hu hB hf
        have e : r + (g - 1) * a = r + -a + a * g := by ring
        rw [e, hperm] at this
        exact this }
  have hsub : insert g R ⊆ (S : Set ℤ) := by
    intro d hd
    rcases hd with hdg | hd
    · rw [hdg]
      intro r s u hs hsu hu hB hf
      have := hperm r 1
      rw [one_mul] at this
      show c (r + g) u - c (r + g) s = u - s
      rw [this]; exact hf
    · exact hrelR d hd
  have h1S : (1 : ℤ) ∈ S := (AddSubgroup.closure_le S).2 hsub hgen
  have hall : ∀ r r', rel r r' := by
    intro r r'
    have : r' - r ∈ S := by
      have := S.zsmul_mem h1S (r' - r)
      simpa using this
    have := this r
    rwa [show r + (r' - r) = r' by ring] at this
  intro r r' x hx hxκ
  -- `f = c r − c r'` is constant on `[0, x']`, `x' < κ`
  have hconst : ∀ x', 0 ≤ x' → x' < κ → c r x' - c r' x' = 0 := by
    intro x' hx' hx'κ
    have := const_of_breaks (fun y => c r y - c r' y) (K := 2) (by norm_num) B.card B le_rfl 0 x' hx'
      (fun s u hs hsu hu => by
        have a1 := hmono r s u hs hsu (hu.trans hx'κ.le)
        have a2 := hmono r' s u hs hsu (hu.trans hx'κ.le)
        have a3 := hlip r s u hs hsu (hu.trans hx'κ.le)
        have a4 := hlip r' s u hs hsu (hu.trans hx'κ.le)
        rw [abs_le]; constructor <;> linarith)
      (fun s u hs hsu hu hB => by
        have hu' : u < κ := lt_of_le_of_lt hu hx'κ
        rcases hinc r s u hs hsu hu'.le hB with h1 | h1
        · rcases hinc r' s u hs hsu hu'.le hB with h2 | h2
          · linarith
          · have := hall r' r s u hs hsu hu' hB h2; linarith
        · have := hall r r' s u hs hsu hu' hB h1; linarith)
    simp only [h0, sub_zero] at this
    exact this
  rcases hxκ.lt_or_eq with hlt | heq
  · linarith [hconst x hx hlt]
  · -- `x = κ`: by continuity
    subst heq
    have hκ0 : 0 ≤ x := hx
    rcases hκ0.lt_or_eq with hpos | hzero
    · refine sub_eq_zero.1 (eq_of_abs_sub_le_all fun ε hε => ?_)
      set y := max 0 (x - ε / 4)
      have hy0 : 0 ≤ y := le_max_left _ _
      have hyx : y < x := max_lt hpos (by linarith)
      have hxy : x - y ≤ ε / 4 := by have := le_max_right 0 (x - ε / 4); linarith
      have h1 := hconst y hy0 hyx
      have a1 := hmono r y x hy0 hyx.le le_rfl
      have a2 := hmono r' y x hy0 hyx.le le_rfl
      have a3 := hlip r y x hy0 hyx.le le_rfl
      have a4 := hlip r' y x hy0 hyx.le le_rfl
      rw [sub_zero, abs_le]; constructor <;> linarith
    · subst hzero; rw [h0, h0]

end BridgePlan.HalfA
