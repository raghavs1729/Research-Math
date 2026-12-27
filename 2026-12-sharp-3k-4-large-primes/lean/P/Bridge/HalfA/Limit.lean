import P.Bridge.HalfA.Basic

-- ===== LimitLift =====

/-!
# Reversal and the choice of the lift (LIMITFORMS l.21–23, "By ENDPOINT we may reverse all sides")

`LiftCfg.rev`: the reversed lift `L_i − S_i` (direction `−d`), with forbidden lift `ΣL − q`; same
diameters and sizes. `LiftCfg.shift`: `q` changed by a multiple of `p`. `endpoint_lift`: from
`EndpointStmt`, a lift of the same sides, same diameters and sizes, with `|q| ≤ 2^(10^12) · max E`.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} (c : LiftCfg p)

/-- The reversed lift. -/
def rev : LiftCfg p where
  S i := (c.S i).image (fun x => c.L i - x)
  L := c.L
  q := c.L 0 + c.L 1 + c.L 2 - c.q
  sub i x hx := by
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    have := c.sub i z hz; constructor <;> omega
  zero_mem i := mem_image.2 ⟨c.L i, c.L_mem i, by ring⟩
  L_mem i := mem_image.2 ⟨0, c.zero_mem i, by ring⟩
  L_lt := c.L_lt
  avoid x hx y hy z hz h := by
    obtain ⟨x0, hx0, rfl⟩ := mem_image.1 hx
    obtain ⟨y0, hy0, rfl⟩ := mem_image.1 hy
    obtain ⟨z0, hz0, rfl⟩ := mem_image.1 hz
    apply c.avoid x0 hx0 y0 hy0 z0 hz0
    have := dvd_neg.2 h
    rwa [show -(c.L 0 - x0 + (c.L 1 - y0) + (c.L 2 - z0) - (c.L 0 + c.L 1 + c.L 2 - c.q)) =
      x0 + y0 + z0 - c.q by ring] at this

/-- `q` shifted by `k p`. -/
def shift (k : ℤ) : LiftCfg p where
  S := c.S
  L := c.L
  q := c.q + k * p
  sub := c.sub
  zero_mem := c.zero_mem
  L_mem := c.L_mem
  L_lt := c.L_lt
  avoid x hx y hy z hz h := by
    apply c.avoid x hx y hy z hz
    have := dvd_add h (dvd_mul_left (p : ℤ) k)
    rwa [show x + y + z - (c.q + k * p) + k * p = x + y + z - c.q by ring] at this

theorem rev_sz (i : Fin 3) : c.rev.sz i = c.sz i := by
  unfold sz; simp only [rev]
  rw [card_image_of_injective _ (fun a b h => by simpa using h)]

theorem maxE_congr {c c' : LiftCfg p} (hL : ∀ i, c'.L i = c.L i) (hs : ∀ i, c'.sz i = c.sz i) :
    c'.maxE = c.maxE := by
  have hr : c'.r = c.r := by unfold r; rw [hs 0, hs 1, hs 2]
  have hE : ∀ i, c'.E i = c.E i := fun i => by unfold E; rw [hL i, hs i, hr]
  unfold maxE; rw [hE 0, hE 1, hE 2]

theorem rev_lift [Fact p.Prime] {X : Fin 3 → Finset (ZMod p)} (hc : c.IsLiftOf X) : c.rev.IsLiftOf X := by
  obtain ⟨d, hd, t, hX, hq⟩ := hc
  refine ⟨-d, neg_ne_zero.2 hd, fun i => t i + d * (c.L i : ZMod p), fun i => ?_, ?_⟩
  · rw [hX i]; simp only [rev]; rw [image_image]
    apply image_congr
    intro z _
    simp only [Function.comp]; push_cast; ring
  · simp only [rev]; push_cast; linear_combination hq

theorem shift_lift [Fact p.Prime] {X : Fin 3 → Finset (ZMod p)} (k : ℤ) (hc : c.IsLiftOf X) :
    (c.shift k).IsLiftOf X := by
  obtain ⟨d, hd, t, hX, hq⟩ := hc
  refine ⟨d, hd, t, hX, ?_⟩
  simp only [shift]; push_cast; simp only [ZMod.natCast_self, mul_zero, add_zero]; exact hq

theorem cdist_neg {p : ℕ} (hp : 0 < p) (v : ℤ) : cdist p (-v) = cdist p v := by
  unfold cdist
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have h0 := Int.emod_nonneg v (ne_of_gt hp'); have h1 := Int.emod_lt_of_pos v hp'
  by_cases hr : v % p = 0
  · have : (-v) % p = 0 := Int.emod_eq_zero_of_dvd (dvd_neg.2 (Int.dvd_of_emod_eq_zero hr))
    rw [this, hr]
  · have : (-v) % p = p - v % p := by
      have := (Int.ediv_emod_unique hp' (a := -v) (q := -(v / p) - 1) (r := p - v % p)).2
        ⟨by have := Int.emod_add_mul_ediv v p; linarith, by omega, by omega⟩
      exact this.2
    rw [this]; rw [min_comm]; congr 1; ring

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ}

theorem cdist_shift (u k : ℤ) : cdist p (u + k * p) = cdist p u := by
  unfold cdist; rw [Int.add_mul_emod_self_right]

theorem exists_rep (hp : 0 < p) (u : ℤ) : ∃ k : ℤ, |u + k * p| = cdist p u := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have h0 := Int.emod_nonneg u (ne_of_gt hp'); have h1 := Int.emod_lt_of_pos u hp'
  have hd := Int.emod_add_mul_ediv u p
  unfold cdist
  rcases le_total (u % p) (p - u % p) with h | h
  · refine ⟨-(u / p), ?_⟩
    rw [min_eq_left h, show u + -(u / p) * p = u % p by linarith, abs_of_nonneg h0]
  · refine ⟨-(u / p) - 1, ?_⟩
    rw [min_eq_right h, show u + (-(u / p) - 1) * p = u % p - p by linarith, abs_of_nonpos (by omega)]
    ring

theorem rev_cdist (c : LiftCfg p) (hp : 0 < p) : cdist p c.rev.q = cdist p (c.q - c.P) := by
  have : c.rev.q = -(c.q - c.P) + 1 * p := by simp only [rev, P]; ring
  rw [this, cdist_shift, cdist_neg hp]

end LiftCfg

open LowDensity

/-- From `EndpointStmt`: a lift of the same sides with the same diameters and sizes and
`|q| ≤ 2^(10^12) · max E` (reverse if the far endpoint is the near one, then pick the representative). -/
theorem endpoint_lift (hEP : EndpointStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C) :
    ∃ c' : LiftCfg p, c'.IsLiftOf (side A B C) ∧ (∀ i, c'.L i = c.L i) ∧ (∀ i, c'.sz i = c.sz i) ∧
      |c'.q| ≤ 2 ^ (10 ^ 12) * c'.maxE := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h := hEP p A B C c hE hc hr
  rcases le_total (cdist p c.q) (cdist p (c.q - c.P)) with h1 | h1
  · rw [min_eq_left h1] at h
    obtain ⟨k, hk⟩ := LiftCfg.exists_rep hp c.q
    refine ⟨c.shift k, c.shift_lift k hc, fun i => rfl, fun i => rfl, ?_⟩
    rw [LiftCfg.maxE_congr (c := c) (c' := c.shift k) (fun i => rfl) (fun i => rfl)]
    have : (c.shift k).q = c.q + k * p := rfl
    rw [this, hk]; exact h
  · rw [min_eq_right h1] at h
    obtain ⟨k, hk⟩ := LiftCfg.exists_rep hp c.rev.q
    refine ⟨c.rev.shift k, c.rev.shift_lift k (c.rev_lift hc), fun i => rfl,
      fun i => c.rev_sz i, ?_⟩
    rw [LiftCfg.maxE_congr (c := c) (c' := c.rev.shift k) (fun i => rfl) (fun i => c.rev_sz i)]
    have : (c.rev.shift k).q = c.rev.q + k * p := rfl
    rw [this, hk, c.rev_cdist hp]; exact h

end BridgePlan.HalfA

-- ===== LimitSetting =====

/-!
# The common setting along `Uf` (LIMITFORMS l.21–23; 2.4, 2.5 first part)

Under `HalfTurn`: at each index take the least common-direction diameters, lift (`exists_lift`),
and move `q` next to `0` by `endpoint_lift`. Then `HalfSetting` holds and eventually
`0 < |q| ≤ 2^(10^12) · max E`. Inputs: 1.5(c) (`DiamPairStmt`) and `EndpointStmt`.
-/

open Finset Filter Topology

namespace BridgePlan.HalfA

open LowDensity

/-- A default lift at indices where nothing is claimed. -/
def dfltCfg (p : ℕ) [hp : Fact p.Prime] : LiftCfg p where
  S _ := {0}
  L _ := 0
  q := 1
  sub _ x hx := by rw [mem_singleton.1 hx]; exact ⟨le_rfl, le_rfl⟩
  zero_mem _ := mem_singleton_self _
  L_mem _ := mem_singleton_self _
  L_lt _ := by exact_mod_cast hp.out.pos
  avoid x hx y hy z hz h := by
    rw [mem_singleton.1 hx, mem_singleton.1 hy, mem_singleton.1 hz] at h
    have h1 : (p : ℤ) ∣ 1 := by have := dvd_neg.2 h; simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h1
    have : p = 1 := by exact_mod_cast this
    exact hp.out.one_lt.ne' this

/-- The properties of the chosen lift at index `n`. -/
def GoodLift (K : ℤ) (F : FailSeq) (d : (n : ℕ) → ZMod (F.p n)) (n : ℕ) (c : LiftCfg (F.p n)) : Prop :=
  (letI := F.fact n; c.IsLiftOf (fun i => F.X i n)) ∧
    (∀ i m, DiamLE (d n) (F.X i n) m → c.L i ≤ m) ∧ (∀ i, DiamLE (d n) (F.X i n) (c.L i).toNat) ∧
    |c.q| ≤ K * c.maxE

/-- The lift choice of `endpoint_lift`, with an abstract constant. -/
def LiftChoice (K : ℤ) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}, Extremal A B C → ∀ c : LiftCfg p,
    c.IsLiftOf (side A B C) → 10 ≤ trioR A B C →
    ∃ c' : LiftCfg p, c'.IsLiftOf (side A B C) ∧ (∀ i, c'.L i = c.L i) ∧ (∀ i, c'.sz i = c.sz i) ∧
      |c'.q| ≤ K * c'.maxE

theorem liftChoice_of_endpoint (hEP : EndpointStmt) : LiftChoice (2 ^ (10 ^ 12)) :=
  fun hE c hc hr => endpoint_lift hEP hE c hc hr

theorem goodLift_exists {K : ℤ} (hLC : LiftChoice K) (F : FailSeq) (d : (n : ℕ) → ZMod (F.p n)) (n : ℕ)
    (hd : d n ≠ 0) (hcov : ∀ i, DiamLE (d n) (F.X i n) ⌊((1 : ℝ) / 2 + 1 / 4) * F.p n⌋₊)
    (hr : 10 ≤ trioR (F.A n) (F.B n) (F.C n)) : ∃ c, GoodLift K F d n c := by
  classical
  have := F.fact n
  set p := F.p n
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlt : ⌊((1 : ℝ) / 2 + 1 / 4) * p⌋₊ < p := by
    apply (Nat.floor_lt (by positivity)).2; linarith
  have hex : ∀ i, ∃ m, DiamLE (d n) (F.X i n) m := fun i => ⟨_, hcov i⟩
  set m : Fin 3 → ℕ := fun i => Nat.find (hex i)
  have hm : ∀ i, DiamLE (d n) (F.X i n) (m i) := fun i => Nat.find_spec (hex i)
  have hmin : ∀ i k, DiamLE (d n) (F.X i n) k → m i ≤ k := fun i k hk => Nat.find_min' (hex i) hk
  obtain ⟨hA, hB, hC, hav, -⟩ := (F.extremal n).bad.1
  have hne : ∀ j, (F.X j n).Nonempty := by
    intro j; fin_cases j
    exacts [hA, hB, hC]
  obtain ⟨c0, hc0, hL0, hLd⟩ := exists_lift (fun j => F.X j n) hne hav (d n) hd m
    (fun i => lt_of_le_of_lt (hmin i _ (hcov i)) hlt) hm
  obtain ⟨c, hc, hLc, -, hq⟩ := hLC (F.extremal n) c0 hc0 hr
  refine ⟨c, hc, fun i k hk => ?_, fun i => by rw [hLc i]; exact hLd i, hq⟩
  rw [hLc i]
  have := hL0 i; have := hmin i k hk; omega

theorem trioR_eq (F : FailSeq) (n : ℕ) :
    trioR (F.A n) (F.B n) (F.C n) = (F.p n : ℤ) - (F.X 0 n).card - (F.X 1 n).card - (F.X 2 n).card := rfl

/-- **LIMITFORMS, the lift** (l.21–23), abstract constant: `HalfSetting` with `0 < |q| ≤ K · max E` eventually. -/
theorem limit_setting_gen (hdp : DiamPairStmt) {K : ℤ} (hK0 : 0 < K) (hLC : LiftChoice K) (F : FailSeq)
    (hF : HalfTurn F) :
    ∃ c : (n : ℕ) → LiftCfg (F.p n), HalfSetting F c ∧
      ∀ᶠ n in Uf, (c n).q ≠ 0 ∧ |(c n).q| ≤ K * (c n).maxE := by
  classical
  have hsz := halfTurn_sizes_proved hdp F hF
  obtain ⟨d, hd, hdiam⟩ := hF
  have hlow := halfTurn_diams_proved hdp F d hd hdiam
  set c : (n : ℕ) → LiftCfg (F.p n) := fun n =>
    if h : ∃ c, GoodLift K F d n c then h.choose else (letI := F.fact n; dfltCfg (F.p n)) with hcdef
  -- sizes as eventual estimates
  have hsz' : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ∀ i, |((F.X i n).card : ℝ) - F.p n / 4| ≤ ε * F.p n := by
    intro ε hε
    have h3 : ∀ i, ∀ᶠ n in Uf, |((F.X i n).card : ℝ) - F.p n / 4| ≤ ε * F.p n := by
      intro i
      filter_upwards [(Metric.tendsto_nhds.1 (hsz i)) ε hε] with n hn
      have hp0 : (0 : ℝ) < F.p n := by
        have := F.fact n; exact_mod_cast (Fact.out : (F.p n).Prime).pos
      rw [Real.dist_eq] at hn
      have : |((F.X i n).card : ℝ) - F.p n / 4| = |((F.X i n).card : ℝ) / F.p n - 1 / 4| * F.p n := by
        rw [← abs_of_pos hp0, ← abs_mul, abs_of_pos hp0]; congr 1; field_simp
      rw [this]; exact mul_le_mul_of_nonneg_right hn.le hp0.le
    filter_upwards [h3 0, h3 1, h3 2] with n h0 h1 h2
    intro i; fin_cases i
    exacts [h0, h1, h2]
  have hp_large : ∀ᶠ n in Uf, 1000 ≤ F.p n :=
    Nat.hyperfilter_le_atTop ((eventually_ge_atTop 1000).mono fun n hn => le_trans hn (F.mono.id_le n))
  have hgood : ∀ᶠ n in Uf, ∃ c, GoodLift K F d n c := by
    filter_upwards [hd, hdiam (1 / 4) (by norm_num), hsz' (1 / 100) (by norm_num), hp_large]
      with n hdn hcov hs hpn
    refine goodLift_exists hLC F d n hdn hcov ?_
    have : (10 : ℝ) ≤ ((trioR (F.A n) (F.B n) (F.C n) : ℤ) : ℝ) := by
      rw [trioR_eq]; push_cast
      have := abs_le.1 (hs 0); have := abs_le.1 (hs 1); have := abs_le.1 (hs 2)
      have : (1000 : ℝ) ≤ F.p n := by exact_mod_cast hpn
      obtain ⟨-, a0⟩ := abs_le.1 (hs 0); obtain ⟨-, a1⟩ := abs_le.1 (hs 1); obtain ⟨-, a2⟩ := abs_le.1 (hs 2)
      linarith
    exact_mod_cast this
  have hc : ∀ n, (∃ c, GoodLift K F d n c) → GoodLift K F d n (c n) := by
    intro n h
    simp only [hcdef, dif_pos h]
    exact h.choose_spec
  have hcg : ∀ᶠ n in Uf, GoodLift K F d n (c n) := hgood.mono fun n h => hc n h
  have hdiam' : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ∀ i, |((c n).L i : ℝ) - F.p n / 2| ≤ ε * F.p n := by
    intro ε hε
    filter_upwards [hcg, hdiam ε hε, hlow ε hε] with n hg h1 h2
    intro i
    have hL0 := (c n).L_nonneg i
    have hp0 : (0 : ℝ) ≤ F.p n := Nat.cast_nonneg _
    have up : ((c n).L i : ℝ) ≤ ((1 : ℝ) / 2 + ε) * F.p n := by
      have h' := hg.2.1 i _ (h1 i)
      have : (((c n).L i : ℤ) : ℝ) ≤ ((⌊((1 : ℝ) / 2 + ε) * F.p n⌋₊ : ℕ) : ℝ) := by exact_mod_cast h'
      exact this.trans (Nat.floor_le (by positivity))
    have lo : ((1 : ℝ) / 2 - ε) * F.p n ≤ (c n).L i := by
      have := h2 i ((c n).L i).toNat (hg.2.2.1 i)
      rwa [show ((((c n).L i).toNat : ℕ) : ℝ) = ((c n).L i : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hL0]] at this
    rw [abs_le]; constructor <;> linarith
  have hsize' : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ∀ i, |((c n).sz i : ℝ) - F.p n / 4| ≤ ε * F.p n := by
    intro ε hε
    filter_upwards [hcg, hsz' ε hε] with n hg hs
    intro i
    have := F.fact n
    have hcard : (F.X i n).card = ((c n).S i).card := (c n).card_of_lift hg.1 i
    have : ((c n).sz i : ℝ) = ((F.X i n).card : ℝ) := by
      unfold LiftCfg.sz; rw [hcard]; push_cast; rfl
    rw [this]; exact hs i
  have hK : (0 : ℝ) < K := by exact_mod_cast hK0
  refine ⟨c, ⟨hcg.mono fun n hg => hg.1, hdiam', hsize', fun ε hε => ?_⟩, ?_⟩
  · set ε' := ε / (5 * K)
    have hε' : 0 < ε' := by positivity
    filter_upwards [hcg, hdiam' ε' hε', hsize' ε' hε'] with n hg hL hs
    have hq := hg.2.2.2
    have hE : ∀ i, ((c n).E i : ℝ) ≤ 5 * ε' * F.p n := by
      intro i
      have hEd : ((c n).E i : ℝ) = (c n).L i - (c n).sz i - (F.p n - (c n).sz 0 - (c n).sz 1 - (c n).sz 2) := by
        unfold LiftCfg.E LiftCfg.r; push_cast; ring
      obtain ⟨-, l1⟩ := abs_le.1 (hL i)
      obtain ⟨s1, -⟩ := abs_le.1 (hs i)
      obtain ⟨-, a0⟩ := abs_le.1 (hs 0); obtain ⟨-, a1⟩ := abs_le.1 (hs 1); obtain ⟨-, a2⟩ := abs_le.1 (hs 2)
      fin_cases i <;> simp only [hEd] <;> simp at s1 l1 ⊢ <;> linarith
    have hmax : ((c n).maxE : ℝ) ≤ 5 * ε' * F.p n := by
      unfold LiftCfg.maxE; push_cast
      exact max_le (hE 0) (max_le (hE 1) (hE 2))
    have hq' : (|(c n).q| : ℝ) ≤ K * (c n).maxE := by
      have : ((|(c n).q| : ℤ) : ℝ) ≤ ((K * (c n).maxE : ℤ) : ℝ) := by exact_mod_cast hq
      push_cast at this; exact this
    have : K * ((c n).maxE : ℝ) ≤ K * (5 * ε' * F.p n) := mul_le_mul_of_nonneg_left hmax hK.le
    have h5 : (K : ℝ) * (5 * ε' * F.p n) = ε * F.p n := by
      simp only [ε']; field_simp
    calc |((c n).q : ℝ)| = ((|(c n).q| : ℤ) : ℝ) := by push_cast; rfl
      _ ≤ _ := by push_cast; linarith
  · filter_upwards [hcg] with n hg
    refine ⟨fun h0 => ?_, hg.2.2.2⟩
    exact (c n).avoid 0 ((c n).zero_mem 0) 0 ((c n).zero_mem 1) 0 ((c n).zero_mem 2) ⟨0, by rw [h0]; ring⟩

/-- **LIMITFORMS, the lift** (l.21–23): from 1.5(c) and `EndpointStmt`. -/
theorem limit_setting (hdp : DiamPairStmt) (hEP : EndpointStmt) (F : FailSeq) (hF : HalfTurn F) :
    ∃ c : (n : ℕ) → LiftCfg (F.p n), HalfSetting F c ∧
      ∀ᶠ n in Uf, (c n).q ≠ 0 ∧ |(c n).q| ≤ 2 ^ (10 ^ 12) * (c n).maxE :=
  limit_setting_gen hdp (pow_pos (by norm_num) _) (liftChoice_of_endpoint hEP) F hF

end BridgePlan.HalfA
