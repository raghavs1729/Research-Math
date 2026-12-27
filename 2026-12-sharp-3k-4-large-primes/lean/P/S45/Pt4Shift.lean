import P.S45.Chart4TriChart

/-! # S45/Pt4Shift — `ChartTriFacts` is invariant under a shift of the first lift by `H₀` (block the local chart) -/

open Matrix Module

noncomputable section

namespace Circle

namespace S45

section Alg

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- the endomorphisms with values in `K` -/
def KV (K : Submodule R M) : Submodule R (Module.End R M) where
  carrier := {X | ∀ z, X z ∈ K}
  add_mem' hX hY z := K.add_mem (hX z) (hY z)
  zero_mem' _ := K.zero_mem
  smul_mem' c _ hX z := K.smul_mem c (hX z)

variable {K : Submodule R M}

theorem KV.mul_right {X : Module.End R M} (hX : X ∈ KV K) (Y : Module.End R M) : X * Y ∈ KV K :=
  fun z => hX (Y z)

theorem KV.mul_left {X Y : Module.End R M} (hY : K ≤ K.comap Y) (hX : X ∈ KV K) : Y * X ∈ KV K :=
  fun z => hY (hX z)

theorem KV.comm {X Y : Module.End R M} (hY : K ≤ K.comap Y) (hX : X ∈ KV K) : Y * X - X * Y ∈ KV K :=
  sub_mem (KV.mul_left hY hX) (KV.mul_right hX Y)

theorem pres_mul {X Y : Module.End R M} (hX : K ≤ K.comap X) (hY : K ≤ K.comap Y) :
    K ≤ K.comap (X * Y) := fun _ hz => hX (hY hz)

theorem pres_sub {X Y : Module.End R M} (hX : K ≤ K.comap X) (hY : K ≤ K.comap Y) :
    K ≤ K.comap (X - Y) := fun _ hz => K.sub_mem (hX hz) (hY hz)

theorem pres_add {X Y : Module.End R M} (hX : K ≤ K.comap X) (hY : K ≤ K.comap Y) :
    K ≤ K.comap (X + Y) := fun _ hz => K.add_mem (hX hz) (hY hz)

theorem pres_pow {X : Module.End R M} (hX : K ≤ K.comap X) (n : ℕ) : K ≤ K.comap (X ^ n) := by
  induction n with
  | zero => exact fun _ hz => hz
  | succ n ih => rw [pow_succ]; exact pres_mul ih hX

/-- the commutator of the shifted pair differs from the old one by a `K`-valued operator -/
theorem shift_N {a b B₁ B₂ : Module.End R M}
    (c1b : B₁ * b - b * B₁ ∈ KV K) (c2a : B₂ * a - a * B₂ ∈ KV K) (c12 : B₁ * B₂ - B₂ * B₁ ∈ KV K) :
    (a + B₁) * (b + B₂) - (b + B₂) * (a + B₁) - (a * b - b * a) ∈ KV K := by
  have e : (a + B₁) * (b + B₂) - (b + B₂) * (a + B₁) - (a * b - b * a) =
      (B₁ * b - b * B₁) - (B₂ * a - a * B₂) + (B₁ * B₂ - B₂ * B₁) := by noncomm_ring
  rw [e]
  exact add_mem (sub_mem c1b c2a) c12

/-- the double commutator after the shift -/
theorem shift_comm {a B Bi N : Module.End R M} (ha : K ≤ K.comap a)
    (hB : K ≤ K.comap B) (x y : Module.End R M) (hBi : Bi = x * y - y * x)
    (hx : K ≤ K.comap x) (hy : K ≤ K.comap y)
    (cx : B * x - x * B ∈ KV K) (cy : B * y - y * B ∈ KV K)
    (hN : N ∈ KV K) (h : a * Bi - Bi * a ∈ KV K) :
    (a + B) * (Bi + N) - (Bi + N) * (a + B) ∈ KV K := by
  have e : (a + B) * (Bi + N) - (Bi + N) * (a + B) =
      (a * Bi - Bi * a) + (a * N - N * a) + (B * N - N * B) +
        ((B * x - x * B) * y + x * (B * y - y * B) - (B * y - y * B) * x - y * (B * x - x * B)) := by
    rw [hBi]; noncomm_ring
  rw [e]
  exact add_mem (add_mem (add_mem h (KV.comm ha hN)) (KV.comm hB hN))
    (sub_mem (sub_mem (add_mem (KV.mul_right cx y) (KV.mul_left hx cy)) (KV.mul_right cy x))
      (KV.mul_left hy cx))

/-- powers after a `K`-valued perturbation -/
theorem shift_pow {X N : Module.End R M} (hX : K ≤ K.comap X) (hN : N ∈ KV K) (n : ℕ) :
    (X + N) ^ n - X ^ n ∈ KV K := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (X + N) ^ (n + 1) - X ^ (n + 1) = ((X + N) ^ n - X ^ n) * (X + N) + X ^ n * N := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [e]
    exact add_mem (KV.mul_right ih _) (KV.mul_left (pres_pow hX n) hN)

end Alg

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
  {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

/-- the commutator of a representing operator of `g ∈ H₀` with one of `l ∈ K` is `K`-valued -/
theorem ChartTriFacts.commK (F : ChartTriFacts G T t v ρ vs A) {g l : Idx m₁ m₂ m₃ → ℂ}
    (hg : g ∈ G.Kker T t v) (hgT : G.nu t v g = 0)
    (hl : l ∈ G.Kker T t v) {B B' : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hB : G.Represents T t v ρ g B)
    (hB' : G.Represents T t v ρ l B') : B * B' - B' * B ∈ KV (Ksub G T t v) := by
  have hX : Ksub G T t v ≤ (Ksub G T t v).comap (B * B' - B' * B) :=
    pres_sub (pres_mul (F.rep_le hg hB) (F.rep_le hl hB')) (pres_mul (F.rep_le hl hB') (F.rep_le hg hB))
  exact F.into_K hX (fun x hx p hp => by
    have h := F.h2 g hg l hl B B' hB hB' x hx p hp
    change G.ωth T t v ρ (B (B' x) - B' (B x)) p = 0
    rw [h, hgT]
    simp [FocalChart.det3, Matrix.det_fin_three])

theorem rep_add_smul {g h : Idx m₁ m₂ m₃ → ℂ}
    {X B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hX : G.Represents T t v ρ g X)
    (hB : G.Represents T t v ρ h B) (c : ℂ) : G.Represents T t v ρ (g + c • h) (X + c • B) := by
  intro z p
  rw [S3.theta_add1, S3.theta_smul1, LinearMap.add_apply, ← ωL_apply, map_add, LinearMap.add_apply,
    ωL_apply, ωL_apply, hX z p, LinearMap.smul_apply, ← ωL_apply, map_smul, LinearMap.smul_apply,
    ωL_apply, hB z p, smul_eq_mul]

/-- the facts at a chart point survive the change of the lift `vs 0` by an element of `H₀ = K ∩ ker ν` -/
theorem ChartTriFacts.shift0 (F : ChartTriFacts G T t v ρ vs A) {h₀ : Idx m₁ m₂ m₃ → ℂ}
    (hh₀ : h₀ ∈ G.Kker T t v) (hν : G.nu t v h₀ = 0) (c : ℂ) :
    ∃ A' : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ),
      ChartTriFacts G T t v ρ (fun j => if j = 0 then vs 0 + c • h₀ else vs j) A' := by
  obtain ⟨B, hB⟩ := F.hrep h₀ hh₀
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin 3 → ℂ, γ = fun j => if j = 0 then c else 0 := ⟨_, rfl⟩
  have evs : (fun j : Fin 3 => if j = 0 then vs 0 + c • h₀ else vs j) = fun j => vs j + γ j • h₀ := by
    funext j
    rw [hγ]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  rw [evs]
  have hBK : Ksub G T t v ≤ (Ksub G T t v).comap B := F.rep_le hh₀ hB
  have hsB : ∀ x : ℂ, Ksub G T t v ≤ (Ksub G T t v).comap (x • B) := fun x z hz =>
    (Ksub G T t v).smul_mem x (hBK hz)
  have cB : ∀ (x : ℂ) (j : Fin 3), (x • B) * A j - A j * (x • B) ∈ KV (Ksub G T t v) := fun x j => by
    have e : (x • B) * A j - A j * (x • B) = x • (B * A j - A j * B) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [e]
    exact Submodule.smul_mem _ _ (F.commK hh₀ hν (F.hvs j) hB (F.hA j))
  have cBB : ∀ x y : ℂ, (x • B) * (y • B) - (y • B) * (x • B) ∈ KV (Ksub G T t v) := fun x y => by
    have e : (x • B) * (y • B) - (y • B) * (x • B) = 0 := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm y x, sub_self]
    rw [e]; exact zero_mem _
  refine ⟨fun j => A j + γ j • B, ⟨F.hν, F.hθ, F.hrad, F.hrep, F.hsa, ?_, ?_, ?_, F.h2, ?_⟩⟩
  · intro j
    exact (Ksub G T t v).add_mem (F.hvs j) ((Ksub G T t v).smul_mem _ hh₀)
  · intro j
    rw [← nuL_apply, map_add, map_smul, nuL_apply, nuL_apply, hν, smul_zero, add_zero, F.hνvs]
  · intro j
    exact rep_add_smul (F.hA j) hB (γ j)
  · intro i j k hj hk
    obtain ⟨h1, h2, n, hn⟩ := F.h3 i j k hj hk
    have h1' : A j * (A j * A k - A k * A j) - (A j * A k - A k * A j) * A j ∈ KV (Ksub G T t v) :=
      fun z => (F.hrad _).1 (h1 z)
    have h2' : A k * (A j * A k - A k * A j) - (A j * A k - A k * A j) * A k ∈ KV (Ksub G T t v) :=
      fun z => (F.hrad _).1 (h2 z)
    obtain ⟨N, hNdef⟩ : ∃ N, N = (A j + γ j • B) * (A k + γ k • B) - (A k + γ k • B) * (A j + γ j • B) -
      (A j * A k - A k * A j) := ⟨_, rfl⟩
    have hN : N ∈ KV (Ksub G T t v) := by
      rw [hNdef]; exact shift_N (cB _ k) (cB _ j) (cBB _ _)
    have eBi : (A j + γ j • B) * (A k + γ k • B) - (A k + γ k • B) * (A j + γ j • B) =
        (A j * A k - A k * A j) + N := by rw [hNdef]; abel
    have hBiK : Ksub G T t v ≤ (Ksub G T t v).comap (A j * A k - A k * A j) :=
      pres_sub (pres_mul (F.A_le j) (F.A_le k)) (pres_mul (F.A_le k) (F.A_le j))
    have g1 := shift_comm (F.A_le j) (hsB (γ j)) (A j) (A k) rfl (F.A_le j) (F.A_le k)
      (cB _ j) (cB _ k) hN h1'
    have g2 := shift_comm (F.A_le k) (hsB (γ k)) (A j) (A k) rfl (F.A_le j) (F.A_le k)
      (cB _ j) (cB _ k) hN h2'
    have g3 := shift_pow hBiK hN n
    rw [← eBi] at g1 g2 g3
    refine ⟨fun z p => F.ωth_K_left (g1 z) p, fun z p => F.ωth_K_left (g2 z) p, n, fun z => ?_⟩
    have hn' : ((A j * A k - A k * A j) ^ n) z ∈ Ksub G T t v := hn z
    have := (Ksub G T t v).add_mem (g3 z) hn'
    rw [LinearMap.sub_apply, sub_add_cancel] at this
    exact this

end S45

end Circle
