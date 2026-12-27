import P.Bridge.HalfA.Cut
import P.Bridge.HalfA.Region
import P.Bridge.HalfA.Hi

-- ===== SparseCutHelpers =====

/-!
# The cut of the sparse case (LIMITFORMS l.47; TIPS l.35–37)

If every class of every side is empty near zero (profile `0` on `[0, η]`, no limit breakpoint in `(0, η]`),
there is a cut `N = o(p)`, `N / W → ∞`, with `o(W)` deficits over the three sides in `(N/2, N]` — the
hypotheses of `HighSparseStmt` other than divisibility.
-/

namespace BridgePlan.HalfA

open Finset Filter Topology Blocks

theorem V_profile' (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (i : Fin 3) :
    Profile (fun n => (c n).V i) F.p := by
  refine ⟨Filter.Eventually.of_forall fun n z hz => ?_, fun M => ?_⟩
  · have := LiftCfg.V_range hz; have := (c n).L_lt i; constructor <;> omega
  · exact Nat.hyperfilter_le_atTop ((eventually_ge_atTop M).mono fun n hn => le_trans hn (F.mono.id_le n))

/-- `W = o(p)` in the common setting. -/
theorem W_small (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ((c n).W : ℝ) ≤ ε * F.p n := by
  intro ε hε
  set ε' := ε / 20
  filter_upwards [hS.diam ε' (by positivity), hS.size ε' (by positivity), hS.qsmall ε' (by positivity),
    inv_small (V_profile' F c 0) (show 0 < ε' by positivity)] with n hL hs hq hinv
  have hE : ∀ i, |((c n).E i : ℝ)| ≤ 3 * ε' * F.p n := by
    intro i
    have h := (c n).E_eq i
    have h' : ((c n).E i : ℝ) = (c n).L i - F.p n + (c n).sz (i + 1) + (c n).sz (i + 2) := by exact_mod_cast h
    have a := abs_le.1 (hL i); have b := abs_le.1 (hs (i + 1)); have d := abs_le.1 (hs (i + 2))
    rw [h', abs_le]; constructor <;> linarith
  have hW : ((c n).W : ℝ) = 1 + |((c n).q : ℝ)| + max |((c n).E 0 : ℝ)| (max |((c n).E 1 : ℝ)| |((c n).E 2 : ℝ)|) := by
    unfold LiftCfg.W; push_cast; rfl
  rw [hW]
  have : max |((c n).E 0 : ℝ)| (max |((c n).E 1 : ℝ)| |((c n).E 2 : ℝ)|) ≤ 3 * ε' * F.p n :=
    max_le (hE 0) (max_le (hE 1) (hE 2))
  simp only [ε'] at *
  linarith

/-- Finite sums of small sequences are small. -/
theorem small_sum {α : Type*} (s : Finset α) (f : α → ℕ → ℝ)
    (h : ∀ a ∈ s, ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, f a n ≤ ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ∑ a ∈ s, f a n ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => intro ε hε; exact Eventually.of_forall fun n => by simp; linarith
  | insert a s ha ih =>
    intro ε hε
    filter_upwards [h a (mem_insert_self a s) (ε / 2) (by positivity),
      ih (fun b hb => h b (mem_insert_of_mem hb)) (ε / 2) (by positivity)] with n h1 h2
    rw [sum_insert ha]; linarith

theorem cntI_anti (V : Finset ℤ) {A A' B : ℤ} (h : A ≤ A') : cntI V A' B ≤ cntI V A B := by
  unfold cntI
  exact card_le_card fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega, hx.2.2⟩

/-- Points of `V` in `(gA + g, gB]` are counted by the classes in `(A, B]`. -/
theorem count_by_classes (V : Finset ℤ) {g : ℤ} (hg : 0 < g) (A B : ℤ) :
    (V.filter (fun v => g * A + g < v ∧ v ≤ g * B)).card ≤
      ∑ r ∈ range g.toNat, cntI (cls V g r) A B := by
  classical
  have hsub : V.filter (fun v => g * A + g < v ∧ v ≤ g * B) ⊆
      (range g.toNat).biUnion (fun r => ((cls V g r).filter (fun k => A < k ∧ k ≤ B)).image
        (fun k => (r : ℤ) + g * k)) := by
    intro v hv
    simp only [Finset.mem_filter] at hv
    obtain ⟨hvV, h1, h2⟩ := hv
    have hr0 : 0 ≤ v % g := Int.emod_nonneg _ hg.ne'
    have hrg : v % g < g := Int.emod_lt_of_pos _ hg
    have e := Int.emod_add_mul_ediv v g
    simp only [mem_biUnion, mem_range, mem_image, Finset.mem_filter]
    refine ⟨(v % g).toNat, by omega, v / g, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem_cls hg.ne', Int.toNat_of_nonneg hr0, e]; exact hvV
    · by_contra h; push_neg at h
      have : g * (v / g) ≤ g * A := mul_le_mul_of_nonneg_left h hg.le
      linarith
    · by_contra h; push_neg at h
      have : g * (B + 1) ≤ g * (v / g) := mul_le_mul_of_nonneg_left (by omega) hg.le
      linarith
    · rw [Int.toNat_of_nonneg hr0, e]
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun r _ => ?_))
  exact card_image_le

-- ===== SparseCut =====

/-- **The sparse cut** (LIMITFORMS l.47): all classes of all sides empty near zero ⇒ a cut
`N = o(p)`, `N / W → ∞`, with `o(W)` deficits in `(N/2, N]` over the three sides. -/
theorem sparse_cut (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c) {g : ℤ}
    (hg1 : 1 ≤ g) (hg10 : g ≤ 10) (Kb : ℕ → ℤ)
    (hmin : ∀ T : Fin 3, ∀ r : ℤ, 0 ≤ r → r < g → ∀ᶠ n in Uf,
      minT (fun n => cls ((c n).V T) g r) (fun n => (Kb n).toNat) (fun n => F.p n / (Kb n).toNat + 1) n ≤
        20000 * (c n).W)
    (hKb : ∀ᶠ n in Uf, 1 ≤ (Kb n).toNat ∧ (Kb n : ℤ) ≤ 2 * (c n).W)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hsp : ∀ T : Fin 3, ∀ r : ℤ, 0 ≤ r → r < g →
      (∀ β ∈ Set.Ioc 0 η, β ∉ limPts (chPts (fun n => cls ((c n).V T) g r) F.p (fun n => (Kb n).toNat)
        (fun n => F.p n / (Kb n).toNat + 1))) ∧ dens (fun n => cls ((c n).V T) g r) F.p η = 0) :
    ∃ N : ℕ → ℕ, (∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (N n : ℝ) ≤ ε * F.p n) ∧
      (∀ M : ℝ, ∀ᶠ n in Uf, M * (c n).W ≤ N n) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ n in Uf,
        ((∑ i, ((c n).defic i (N n / 2 + 1) (N n)).card : ℕ) : ℝ) ≤ ε * (c n).W) := by
  classical
  set Wn : ℕ → ℕ := fun n => (Kb n).toNat
  set nbn : ℕ → ℕ := fun n => F.p n / (Kb n).toNat + 1
  have hg0 : 0 < g := by omega
  have hWs := W_small F c hS
  have hW1c : ∀ n, 1 ≤ (c n).W := fun n => by
    unfold LiftCfg.W
    have := abs_nonneg (c n).q
    have : 0 ≤ max |(c n).E 0| (max |(c n).E 1| |(c n).E 2|) :=
      le_max_of_le_left (abs_nonneg _)
    omega
  have hW1 : ∀ᶠ n in Uf, 1 ≤ Wn n := hKb.mono fun n hn => hn.1
  have hcov : ∀ᶠ n in Uf, (F.p n : ℤ) < (nbn n : ℤ) * Wn n := by
    filter_upwards [hKb] with n hn
    have : F.p n < (F.p n / Wn n + 1) * Wn n := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (b := Wn n) hn.1
    exact_mod_cast this
  have hsmall : ∀ T : Fin 3, ∀ r : ℤ, 0 ≤ r → r < g → ∀ ε > (0 : ℝ), ∀ᶠ n in Uf,
      (Wn n : ℝ) + minT (fun n => cls ((c n).V T) g r) Wn nbn n ≤ ε * F.p n := by
    intro T r hr0 hrg ε hε
    filter_upwards [hKb, hmin T r hr0 hrg, hWs (ε / 20002) (by positivity)] with n hn hm hw
    have h1 : ((Wn n : ℕ) : ℤ) ≤ 2 * (c n).W := by
      have := hn.2; have h1 := hn.1; have : ((Wn n : ℕ) : ℤ) = Kb n := Int.toNat_of_nonneg (by omega)
      omega
    have h2 : ((Wn n : ℕ) : ℤ) + minT (fun n => cls ((c n).V T) g r) Wn nbn n ≤ 20002 * (c n).W := by
      have : minT (fun n => cls ((c n).V T) g r) Wn nbn n ≤ 20000 * (c n).W := hm
      omega
    have h3 : (((Wn n : ℕ) : ℤ) + minT (fun n => cls ((c n).V T) g r) Wn nbn n : ℤ) ≤ ((20002 * (c n).W : ℤ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    have : (20002 : ℝ) * (c n).W ≤ ε * F.p n := by
      have := mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 20002)
      linarith [show (20002 : ℝ) * (ε / 20002 * F.p n) = ε * F.p n by ring]
    linarith
  -- the region of each class
  have hreg : ∀ (T : Fin 3) (r : ℕ), (r : ℤ) < g → ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ n in Uf, b n ≤ ε) ∧
      ∀ᶠ n in Uf, (cntI (cls ((c n).V T) g r) ⌊b n * F.p n⌋ ⌊η * F.p n⌋ : ℤ) ≤
        minT (fun n => cls ((c n).V T) g r) Wn nbn n + 2 * Wn n := fun T r hr =>
    sparse_region (cls_profile (V_profile' F c T) hg0 (Nat.cast_nonneg r) hr) Wn nbn hW1 hcov
      (hsmall T r (Nat.cast_nonneg r) hr) hη hη1 (hsp T r (Nat.cast_nonneg r) hr).1
      (hsp T r (Nat.cast_nonneg r) hr).2
  choose! b hb0 hbε hbc using hreg
  set B : ℕ → ℝ := fun n => ∑ T : Fin 3, ∑ r ∈ range g.toNat, b T r n
  have hrange : ∀ r ∈ range g.toNat, (r : ℤ) < g := fun r hr => by
    have := mem_range.1 hr; omega
  have hB0 : ∀ n, 0 < B n := by
    intro n
    apply Finset.sum_pos (fun T _ => Finset.sum_pos (fun r hr => hb0 T r (hrange r hr) n)
      ⟨0, mem_range.2 (by omega)⟩) univ_nonempty
  have hBle : ∀ T r, r ∈ range g.toNat → ∀ n, b T r n ≤ B n := by
    intro T r hr n
    calc b T r n ≤ ∑ r ∈ range g.toNat, b T r n :=
          single_le_sum (fun r hr => (hb0 T r (hrange r hr) n).le) hr
      _ ≤ B n := single_le_sum (f := fun T => ∑ r ∈ range g.toNat, b T r n)
          (fun T _ => sum_nonneg fun r hr => (hb0 T r (hrange r hr) n).le) (mem_univ T)
  have hBε : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, B n ≤ ε :=
    small_sum univ (fun T n => ∑ r ∈ range g.toNat, b T r n) fun T _ =>
      small_sum (range g.toNat) (fun r n => b T r n) fun r hr => hbε T r (hrange r hr)
  -- count on each side in `(g⌊Bp⌋ + g, g⌊ηp⌋]`
  have hside : ∀ T : Fin 3, ∀ᶠ n in Uf,
      ((((c n).V T).filter (fun v => g * ⌊B n * F.p n⌋ + g < v ∧ v ≤ g * ⌊η * F.p n⌋)).card : ℤ) ≤
        200040 * (c n).W := by
    intro T
    have hall : ∀ᶠ n in Uf, ∀ r ∈ range g.toNat,
        (cntI (cls ((c n).V T) g r) ⌊b T r n * F.p n⌋ ⌊η * F.p n⌋ : ℤ) ≤
          minT (fun n => cls ((c n).V T) g r) Wn nbn n + 2 * Wn n ∧
        minT (fun n => cls ((c n).V T) g r) Wn nbn n ≤ 20000 * (c n).W :=
      (eventually_all_finset _).2 fun r hr => (hbc T r (hrange r hr)).and
        (hmin T r (Nat.cast_nonneg r) (hrange r hr))
    filter_upwards [hall, hKb] with n hn hk
    have hc := count_by_classes ((c n).V T) hg0 ⌊B n * F.p n⌋ ⌊η * F.p n⌋
    have hterm : ∀ r ∈ range g.toNat,
        (cntI (cls ((c n).V T) g r) ⌊B n * F.p n⌋ ⌊η * F.p n⌋ : ℤ) ≤ 20004 * (c n).W := by
      intro r hr
      have h1 := cntI_anti (cls ((c n).V T) g r) (B := ⌊η * F.p n⌋)
        (Int.floor_mono (mul_le_mul_of_nonneg_right (hBle T r hr n) (Nat.cast_nonneg (F.p n))))
      obtain ⟨h2, h3⟩ := hn r hr
      have h4 : ((Wn n : ℕ) : ℤ) ≤ 2 * (c n).W := by
        have := hk.2; have h1 := hk.1; have : ((Wn n : ℕ) : ℤ) = Kb n := Int.toNat_of_nonneg (by omega)
        omega
      have h1' : (cntI (cls ((c n).V T) g r) ⌊B n * F.p n⌋ ⌊η * F.p n⌋ : ℤ) ≤
          cntI (cls ((c n).V T) g r) ⌊b T r n * F.p n⌋ ⌊η * F.p n⌋ := by exact_mod_cast h1
      omega
    have hc' : ((((c n).V T).filter (fun v => g * ⌊B n * F.p n⌋ + g < v ∧ v ≤ g * ⌊η * F.p n⌋)).card : ℤ) ≤
        ∑ r ∈ range g.toNat, (cntI (cls ((c n).V T) g r) ⌊B n * F.p n⌋ ⌊η * F.p n⌋ : ℤ) := by
      exact_mod_cast hc
    have hsum := sum_le_sum hterm
    rw [sum_const, card_range, nsmul_eq_mul] at hsum
    have hgt : ((g.toNat : ℕ) : ℤ) ≤ 10 := by omega
    have := hW1c n
    nlinarith
  -- scales
  set a : ℕ → ℝ := fun n => max ((g * ⌊B n * F.p n⌋ + g : ℤ) : ℝ) ((c n).W : ℝ)
  have ha1 : ∀ᶠ n in Uf, 1 ≤ a n := Eventually.of_forall fun n => by
    have : (1 : ℝ) ≤ (c n).W := by exact_mod_cast hW1c n
    exact this.trans (le_max_right _ _)
  have ha : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, a n ≤ ε * F.p n := by
    intro ε hε
    filter_upwards [hBε (ε / 40) (by positivity), hWs ε hε,
      inv_small (V_profile' F c 0) (show 0 < ε / 40 by positivity)] with n hb hw hinv
    refine max_le ?_ hw
    have hg' : (g : ℝ) ≤ 10 := by exact_mod_cast hg10
    have hg0' : (0 : ℝ) < g := by exact_mod_cast hg0
    have hfl : (⌊B n * F.p n⌋ : ℝ) ≤ B n * F.p n := Int.floor_le _
    have hp0 : (0 : ℝ) ≤ F.p n := Nat.cast_nonneg _
    push_cast
    have h1 : (g : ℝ) * ⌊B n * F.p n⌋ ≤ 10 * (B n * F.p n) := by
      have hB0' : (0 : ℝ) ≤ B n * F.p n := mul_nonneg (hB0 n).le hp0
      have hfl0 : (0 : ℝ) ≤ ⌊B n * F.p n⌋ := by exact_mod_cast Int.floor_nonneg.2 hB0'
      nlinarith
    have h2 : 10 * (B n * F.p n) ≤ 10 * (ε / 40 * F.p n) := by
      have := mul_le_mul_of_nonneg_right hb hp0; linarith
    have : (1 : ℝ) ≤ ε / 40 * F.p n := hinv
    nlinarith
  obtain ⟨N₀, Top, hN₀, hN₀a, hdbl, hTop⟩ := scales F.p a ha1 ha
  set TT : ℕ → Finset ℤ := fun n => (c n).V 0 ∪ (c n).V 1 ∪ (c n).V 2
  set W' : ℕ → ℕ := fun n => ((c n).W).toNat
  have hW' : ∀ n, ((W' n : ℕ) : ℝ) = ((c n).W : ℝ) := fun n => by
    have : ((W' n : ℕ) : ℤ) = (c n).W := Int.toNat_of_nonneg (by have := hW1c n; omega)
    exact_mod_cast this
  have hcount : ∀ᶠ n in Uf, (((TT n).filter (fun x => N₀ n < x ∧ x ≤ Top n)).card : ℝ) ≤ 600120 * W' n := by
    filter_upwards [hside 0, hside 1, hside 2, hN₀a 1, hTop (η / 2) (by positivity),
      inv_small (V_profile' F c 0) (show 0 < η / 2 by positivity)] with n h0 h1 h2 hNa hT hinv
    have hlow : g * ⌊B n * F.p n⌋ + g ≤ N₀ n := by
      have : ((g * ⌊B n * F.p n⌋ + g : ℤ) : ℝ) ≤ N₀ n := (le_max_left _ _).trans (by linarith [hNa])
      exact_mod_cast this
    have hhigh : Top n ≤ g * ⌊η * F.p n⌋ := by
      have hp0 : (0 : ℝ) ≤ F.p n := Nat.cast_nonneg _
      have h3 : Top n ≤ ⌊η * F.p n⌋ := Int.le_floor.2 (by nlinarith)
      have h4 : 0 ≤ ⌊η * F.p n⌋ := Int.floor_nonneg.2 (by positivity)
      nlinarith
    have hsub : (TT n).filter (fun x => N₀ n < x ∧ x ≤ Top n) ⊆
        (((c n).V 0).filter (fun v => g * ⌊B n * F.p n⌋ + g < v ∧ v ≤ g * ⌊η * F.p n⌋) ∪
          ((c n).V 1).filter (fun v => g * ⌊B n * F.p n⌋ + g < v ∧ v ≤ g * ⌊η * F.p n⌋)) ∪
          ((c n).V 2).filter (fun v => g * ⌊B n * F.p n⌋ + g < v ∧ v ≤ g * ⌊η * F.p n⌋) := by
      intro x hx
      simp only [TT, Finset.mem_filter, Finset.mem_union] at hx ⊢
      obtain ⟨hx, h1, h2⟩ := hx
      have : g * ⌊B n * F.p n⌋ + g < x ∧ x ≤ g * ⌊η * F.p n⌋ := ⟨by omega, by omega⟩
      tauto
    have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have hc' : (((TT n).filter (fun x => N₀ n < x ∧ x ≤ Top n)).card : ℤ) ≤ 600120 * (c n).W := by
      have : (((TT n).filter (fun x => N₀ n < x ∧ x ≤ Top n)).card : ℤ) ≤
          ((((c n).V 0).filter (fun v => g * ⌊B n * F.p n⌋ + g < v ∧ v ≤ g * ⌊η * F.p n⌋)).card : ℤ) +
          ((((c n).V 1).filter (fun v => g * ⌊B n * F.p n⌋ + g < v ∧ v ≤ g * ⌊η * F.p n⌋)).card : ℤ) +
          ((((c n).V 2).filter (fun v => g * ⌊B n * F.p n⌋ + g < v ∧ v ≤ g * ⌊η * F.p n⌋)).card : ℤ) := by
        exact_mod_cast hc
      omega
    rw [hW']
    exact_mod_cast hc'
  have hN₀W : ∀ M : ℝ, ∀ᶠ n in Uf, M * W' n ≤ N₀ n := by
    intro M
    filter_upwards [hN₀a M, hN₀] with n h h0
    rw [hW']
    rcases le_or_gt 0 M with hM | hM
    · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hM).trans h
    · have : (0 : ℝ) < N₀ n := by exact_mod_cast h0
      have : (0 : ℝ) ≤ (c n).W := by exact_mod_cast (show (0 : ℤ) ≤ (c n).W by have := hW1c n; omega)
      nlinarith
  obtain ⟨N, hNp, hNW, hNc⟩ := cut_of_region F.p W' TT N₀ Top 600120 (by norm_num) hN₀ hdbl hcount hTop hN₀W
  refine ⟨N, hNp, fun M => (hNW M).mono fun n hn => by rw [hW'] at hn; exact hn, fun ε hε => ?_⟩
  filter_upwards [hNc (ε / 3) (by positivity)] with n hn
  rw [hW'] at hn
  have hsub : ∀ i, (c n).defic i (N n / 2 + 1) (N n) ⊆ (TT n).filter (fun x => (N n : ℤ) / 2 < x ∧ x ≤ (N n : ℤ)) := by
    intro i v hv
    obtain ⟨hvV, h1, h2⟩ := LiftCfg.defic_sub_V hv
    simp only [TT, Finset.mem_filter, Finset.mem_union]
    refine ⟨?_, by omega, h2⟩
    fin_cases i <;> simp_all
  have : ∑ i, ((c n).defic i (N n / 2 + 1) (N n)).card ≤
      ∑ _i : Fin 3, ((TT n).filter (fun x => (N n : ℤ) / 2 < x ∧ x ≤ (N n : ℤ))).card :=
    sum_le_sum fun i _ => card_le_card (hsub i)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  have : ((∑ i, ((c n).defic i (N n / 2 + 1) (N n)).card : ℕ) : ℝ) ≤
      3 * (((TT n).filter (fun x => (N n : ℤ) / 2 < x ∧ x ≤ (N n : ℤ))).card : ℝ) := by
    exact_mod_cast this
  linarith

end BridgePlan.HalfA
