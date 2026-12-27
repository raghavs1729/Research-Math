import P.Bridge.Cited.KemKneser

/-!
# Fold: the finite combinatorics of w5 Lemma equalspans (projection modulo the span, missing sums)

Pure statements about finite sets of integers.

* `card_classes_le`: an interval of length `ℓ` contains at most `(ℓ + 2k)/k` elements of each class
  modulo `k`.
* `card_le_of_periodic`: a proper `k`-periodic subset of `[0, M)` (`k ∣ M`) misses a full class, so
  has at most `M - M/k` elements.
* `fold_kneser` (w5 "Projection modulo the span", the Kneser step): for `X ⊆ [0, M]`, `Y ⊆ [0, M + e]`
  whose projections modulo `M` have a proper sumset `E`, Kneser's theorem (`kneser_holes`) gives a
  modulus `k ∣ M` with `|X| + |Y| ≤ |E| + M/k + e + 2` and density bounds for `X` and `Y` on every
  interval (both sets lie in few classes modulo `k`).
* `fold_missing` (w5 "Missing sums"): with `0, M` the ends of the span of `X` (lifted at `a₀`,
  `a₁ = a₀ + M`), every residue `c` away from `0` meets at most one of the events `c ∈ Y`,
  `c ∉ S`, `c + M ∉ S`, except those outside the sumset of the projections.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Above.Fold

open BridgePlan.Finite BridgePlan.Cited

/-- At most `(ℓ + 2k)/k` elements of one class modulo `k` in an interval of length `ℓ`. -/
theorem card_class_le {k : ℤ} (hk : 0 < k) {c1 c2 : ℤ} (h12 : c1 ≤ c2) (w : ℤ) :
    k * (((Ico c1 c2).filter (fun z => z % k = w)).card : ℤ) ≤ c2 - c1 + 2 * k := by
  set T := (Ico c1 c2).filter (fun z => z % k = w)
  have hinj : Set.InjOn (fun z : ℤ => z / k) (T : Set ℤ) := by
    intro x hx y hy hxy
    simp only [T, coe_filter, Set.mem_ofPred_eq, mem_Ico] at hx hy
    have e1 := Int.emod_add_mul_ediv x k
    have e2 := Int.emod_add_mul_ediv y k
    simp only at hxy
    rw [hx.2, hxy] at e1
    rw [hy.2] at e2
    linarith
  have hmaps : Set.MapsTo (fun z : ℤ => z / k) (T : Set ℤ) (Icc (c1 / k) (c2 / k) : Set ℤ) := by
    intro x hx
    simp only [T, coe_filter, Set.mem_ofPred_eq, mem_Ico] at hx
    simp only [coe_Icc, Set.mem_Icc]
    exact ⟨Int.ediv_le_ediv hk hx.1.1, Int.ediv_le_ediv hk hx.1.2.le⟩
  have hc := card_le_card_of_injOn _ hmaps hinj
  have hq := Int.ediv_le_ediv hk h12
  have hc' : (T.card : ℤ) ≤ c2 / k + 1 - c1 / k := by
    have h1 : ((Icc (c1 / k) (c2 / k)).card : ℤ) = c2 / k + 1 - c1 / k :=
      Int.card_Icc_of_le _ _ (by linarith)
    have : (T.card : ℤ) ≤ ((Icc (c1 / k) (c2 / k)).card : ℤ) := by exact_mod_cast hc
    linarith
  have a1 := Int.emod_add_mul_ediv c1 k
  have a2 := Int.emod_add_mul_ediv c2 k
  have b1 := Int.emod_lt_of_pos c1 hk
  have b3 := Int.emod_nonneg c2 hk.ne'
  have := mul_le_mul_of_nonneg_left hc' hk.le
  nlinarith

/-- At most `(ℓ + 2k)|W|/k` elements of the classes `W` modulo `k` in an interval of length `ℓ`. -/
theorem card_classes_le {k : ℤ} (hk : 0 < k) (W : Finset ℤ) {c1 c2 : ℤ} (h12 : c1 ≤ c2) :
    k * (((Ico c1 c2).filter (fun z => z % k ∈ W)).card : ℤ) ≤ (c2 - c1 + 2 * k) * W.card := by
  have hsub : (Ico c1 c2).filter (fun z => z % k ∈ W) ⊆
      W.biUnion (fun w => (Ico c1 c2).filter (fun z => z % k = w)) := by
    intro z hz
    simp only [mem_filter] at hz
    exact mem_biUnion.2 ⟨_, hz.2, mem_filter.2 ⟨hz.1, rfl⟩⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := W) (t := fun w => (Ico c1 c2).filter (fun z => z % k = w))
  have h3 : ∑ w ∈ W, k * (((Ico c1 c2).filter (fun z => z % k = w)).card : ℤ) ≤
      ∑ _w ∈ W, (c2 - c1 + 2 * k) := sum_le_sum fun w _ => card_class_le hk h12 w
  rw [← mul_sum, sum_const, nsmul_eq_mul] at h3
  have h4 : (((Ico c1 c2).filter (fun z => z % k ∈ W)).card : ℤ) ≤
      ∑ w ∈ W, (((Ico c1 c2).filter (fun z => z % k = w)).card : ℤ) := by
    have := h1.trans h2
    exact_mod_cast this
  have := mul_le_mul_of_nonneg_left h4 hk.le
  linarith

/-- A proper `k`-periodic subset of `[0, M)` has at most `M - M/k` elements. -/
theorem card_le_of_periodic {M k : ℤ} (hM : 0 < M) (hk : 0 < k) (hkM : k ∣ M) {E : Finset ℤ}
    (hE : ∀ s ∈ E, 0 ≤ s ∧ s < M) (hper : ∀ s ∈ E, (s + k) % M ∈ E) (hlt : (E.card : ℤ) < M) :
    (E.card : ℤ) ≤ M - M / k := by
  have hsubI : E ⊆ Ico 0 M := fun s hs => mem_Ico.2 (hE s hs)
  obtain ⟨z, hzI, hzE⟩ : ∃ z ∈ Ico 0 M, z ∉ E := by
    by_contra hne
    push Not at hne
    have := card_le_card hne
    rw [Int.card_Ico] at this
    omega
  obtain ⟨hz0, hzM⟩ := mem_Ico.1 hzI
  obtain ⟨q, hq⟩ := hkM
  have hq0 : 0 < q := by
    by_contra hc; push Not at hc
    have : k * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le hc
    omega
  have hMk : M / k = q := by rw [hq, Int.mul_ediv_cancel_left _ hk.ne']
  -- no element of `E` in the class of `z`
  have hcls : ∀ w ∈ E, w % k ≠ z % k := by
    intro w hw hwz
    have iter : ∀ j : ℕ, (w + (j : ℤ) * k) % M ∈ E := by
      intro j
      induction j with
      | zero => simpa [Int.emod_eq_of_lt (hE w hw).1 (hE w hw).2] using hw
      | succ j ih =>
        have := hper _ ih
        rw [Int.emod_add_emod] at this
        push_cast
        rwa [show w + ((j : ℤ) + 1) * k = w + (j : ℤ) * k + k by ring]
    obtain ⟨t, ht⟩ : k ∣ z - w := by
      have := Int.ModEq.dvd (show w ≡ z [ZMOD k] from hwz)
      exact this
    have := iter (t % q).toNat
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')] at this
    have e : (w + t % q * k) % M = z := by
      apply emod_eq_of_dvd hz0 hzM
      refine ⟨-(t / q), ?_⟩
      have := Int.emod_add_mul_ediv t q
      rw [hq]
      nlinarith
    rw [e] at this
    exact hzE this
  -- `E` avoids the full class of `z`
  have hsub : E ⊆ Ico 0 M \ cls M k (z % k) := by
    intro s hs
    refine mem_sdiff.2 ⟨hsubI hs, fun hc => ?_⟩
    exact hcls s hs (mem_filter.1 hc).2
  have hcl := card_cls (n := M) (c := z % k) hk ⟨q, hq⟩ hM (Int.emod_nonneg _ hk.ne')
    (Int.emod_lt_of_pos _ hk)
  have hclsub : cls M k (z % k) ⊆ Ico 0 M := filter_subset _ _
  have := card_le_card hsub
  rw [card_sdiff_of_subset hclsub, Int.card_Ico] at this
  have h1 : (E.card : ℤ) ≤ ((M - 0).toNat : ℤ) - (cls M k (z % k)).card := by
    have h2 := card_le_card hclsub
    rw [Int.card_Ico] at h2
    omega
  rw [Int.toNat_of_nonneg (by omega), hcl] at h1
  linarith

theorem resid_resid {X : Finset ℤ} {M k : ℤ} (hkM : k ∣ M) :
    resid (X.image (· % M)) k = resid X k := by
  ext s
  simp only [resid, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (Int.emod_emod_of_dvd x hkM).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x % M, ⟨x, hx, rfl⟩, Int.emod_emod_of_dvd x hkM⟩

/-- A set in `[0, M + e]` loses at most `e + 1` elements under reduction modulo `M`. -/
theorem card_resid_ge {X : Finset ℤ} {M e : ℤ} (hM : 0 < M) (he : 0 ≤ e)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x ≤ M + e) : (X.card : ℤ) ≤ (resid X M).card + e + 1 := by
  have h1 : X.filter (· < M) ⊆ resid X M := by
    intro x hx
    obtain ⟨hxX, hxM⟩ := mem_filter.1 hx
    exact mem_image.2 ⟨x, hxX, Int.emod_eq_of_lt (hX x hxX).1 hxM⟩
  have h2 : X.filter (fun x => ¬ x < M) ⊆ Icc M (M + e) := by
    intro x hx
    obtain ⟨hxX, hxM⟩ := mem_filter.1 hx
    exact mem_Icc.2 ⟨not_lt.1 hxM, (hX x hxX).2⟩
  have h3 := card_filter_add_card_filter_not (s := X) (fun x => x < M)
  have c1 := card_le_card h1
  have c2 := card_le_card h2
  have c3 : ((Icc M (M + e)).card : ℤ) = e + 1 := by
    rw [Int.card_Icc_of_le _ _ (by linarith)]; ring
  have : (X.card : ℤ) = (X.filter (· < M)).card + (X.filter (fun x => ¬ x < M)).card := by
    exact_mod_cast h3.symm
  have : ((X.filter (fun x => ¬ x < M)).card : ℤ) ≤ (Icc M (M + e)).card := by exact_mod_cast c2
  have : ((X.filter (· < M)).card : ℤ) ≤ (resid X M).card := by exact_mod_cast c1
  linarith

/-- A set in `[0, N)` lies in the classes of its residues modulo `k`: density bound. -/
theorem card_le_classes {X : Finset ℤ} {k N : ℤ} (hk : 0 < k) (hN : 0 ≤ N)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x < N) : k * (X.card : ℤ) ≤ (N + 2 * k) * (resid X k).card := by
  have hsub : X ⊆ (Ico 0 N).filter (fun z => z % k ∈ resid X k) := by
    intro x hx
    exact mem_filter.2 ⟨mem_Ico.2 (hX x hx), mem_image.2 ⟨x, hx, rfl⟩⟩
  have := card_classes_le hk (resid X k) hN
  have h := card_le_card hsub
  have : (X.card : ℤ) ≤ ((Ico 0 N).filter (fun z => z % k ∈ resid X k)).card := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_left this hk.le
  linarith

/-- **The Kneser step** (w5, "Projection modulo the span"). -/
theorem fold_kneser {M e : ℤ} (hM : 0 < M) (he : 0 ≤ e) {X Y : Finset ℤ} (hXne : X.Nonempty)
    (hYne : Y.Nonempty) (hX : ∀ x ∈ X, 0 ≤ x ∧ x ≤ M) (hY : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ M + e)
    (hlt : ((resid (resid X M + resid Y M) M).card : ℤ) < M) :
    ∃ k : ℤ, 0 < k ∧ k ∣ M ∧
      (X.card : ℤ) + Y.card ≤ (resid (resid X M + resid Y M) M).card + M / k + e + 2 ∧
      (∀ c1 c2 : ℤ, c1 ≤ c2 → (((Ico c1 c2).filter (· ∈ X)).card : ℤ) * (M + e + 1 + 2 * k) ≤
        (c2 - c1 + 2 * k) * (M + e + 1 + 2 * k - Y.card)) ∧
      (∀ c1 c2 : ℤ, c1 ≤ c2 → (((Ico c1 c2).filter (· ∈ Y)).card : ℤ) * (M + 1 + 2 * k) ≤
        (c2 - c1 + 2 * k) * (M + 1 + 2 * k - X.card)) := by
  have hP : ∀ x ∈ resid X M, 0 ≤ x ∧ x < M := fun x hx => resid_bd hM hx
  have hQ : ∀ y ∈ resid Y M, 0 ≤ y ∧ y < M := fun y hy => resid_bd hM hy
  obtain ⟨k, hk, hkM, hper, -, hkn⟩ := kneser_holes hM (hXne.image _) (hYne.image _) hP hQ
  set P := resid X M
  set Q := resid Y M
  set E := resid (P + Q) M
  replace hper : ∀ s ∈ E, (s + k) % M ∈ E := hper
  replace hkn : M / k * ((resid X k).card : ℤ) + M / k * (resid Y k).card ≤ (E.card : ℤ) + M / k := by
    rw [resid_resid hkM, resid_resid hkM] at hkn; exact hkn
  have hEb : ∀ s ∈ E, 0 ≤ s ∧ s < M := fun s hs => resid_bd hM hs
  have hEle := card_le_of_periodic hM hk hkM hEb hper hlt
  set rX := ((resid X k).card : ℤ)
  set rY := ((resid Y k).card : ℤ)
  obtain ⟨q, hq⟩ := hkM
  have hq0 : 0 < q := by
    by_contra hc; push Not at hc
    have : k * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le hc
    omega
  have hMk : M / k = q := by rw [hq, Int.mul_ediv_cancel_left _ hk.ne']
  rw [hMk] at hkn hEle
  -- `rX + rY ≤ k`
  have hsum : rX + rY ≤ k := by
    have : q * (rX + rY) ≤ q * k := by nlinarith
    exact le_of_mul_le_mul_left this hq0
  -- `|P| ≤ q rX`, `|Q| ≤ q rY`
  have hPc : (P.card : ℤ) ≤ q * rX := by
    have hsub : P ⊆ clsU M k P := fun x hx =>
      mem_filter.2 ⟨mem_Ico.2 (hP x hx), mem_image.2 ⟨x, hx, rfl⟩⟩
    have := card_clsU (X := P) hk ⟨q, hq⟩ hM
    rw [hMk, show resid P k = resid X k from resid_resid ⟨q, hq⟩] at this
    have h := card_le_card hsub
    have : (P.card : ℤ) ≤ (clsU M k P).card := by exact_mod_cast h
    linarith
  have hQc : (Q.card : ℤ) ≤ q * rY := by
    have hsub : Q ⊆ clsU M k Q := fun x hx =>
      mem_filter.2 ⟨mem_Ico.2 (hQ x hx), mem_image.2 ⟨x, hx, rfl⟩⟩
    have := card_clsU (X := Q) hk ⟨q, hq⟩ hM
    rw [hMk, show resid Q k = resid Y k from resid_resid ⟨q, hq⟩] at this
    have h := card_le_card hsub
    have : (Q.card : ℤ) ≤ (clsU M k Q).card := by exact_mod_cast h
    linarith
  have hXP := card_resid_ge (e := 0) hM le_rfl (fun x hx => by
    have := hX x hx; constructor <;> linarith)
  have hYQ := card_resid_ge hM he hY
  -- density of `X` and `Y`
  have dX := card_le_classes (N := M + 1) hk (by linarith) (fun x hx => by
    have := hX x hx; constructor <;> linarith)
  have dY := card_le_classes (N := M + e + 1) hk (by linarith) (fun y hy => by
    have := hY y hy; constructor <;> linarith)
  have hrX : 0 ≤ rX := by positivity
  have hrY : 0 ≤ rY := by positivity
  refine ⟨k, hk, ⟨q, hq⟩, ?_, ?_, ?_⟩
  · rw [hMk]; linarith
  · intro c1 c2 h12
    set T := (((Ico c1 c2).filter (· ∈ X)).card : ℤ)
    have hT : k * T ≤ (c2 - c1 + 2 * k) * rX := by
      have hsub : (Ico c1 c2).filter (· ∈ X) ⊆ (Ico c1 c2).filter (fun z => z % k ∈ resid X k) :=
        fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, mem_image.2 ⟨z, (mem_filter.1 hz).2, rfl⟩⟩
      have h1 := card_classes_le hk (resid X k) h12
      have h2 := card_le_card hsub
      have : T ≤ ((Ico c1 c2).filter (fun z => z % k ∈ resid X k)).card := by
        show (((Ico c1 c2).filter (· ∈ X)).card : ℤ) ≤ _; exact_mod_cast h2
      have := mul_le_mul_of_nonneg_left this hk.le
      linarith
    have hl : 0 ≤ c2 - c1 + 2 * k := by linarith
    have hD : 0 < M + e + 1 + 2 * k := by linarith
    have h1 : k * T ≤ (c2 - c1 + 2 * k) * (k - rY) := by nlinarith
    have : k * (T * (M + e + 1 + 2 * k)) ≤ k * ((c2 - c1 + 2 * k) * (M + e + 1 + 2 * k - Y.card)) := by
      nlinarith [mul_le_mul_of_nonneg_right h1 hD.le, mul_le_mul_of_nonneg_left dY hl]
    exact le_of_mul_le_mul_left this hk
  · intro c1 c2 h12
    set T := (((Ico c1 c2).filter (· ∈ Y)).card : ℤ)
    have hT : k * T ≤ (c2 - c1 + 2 * k) * rY := by
      have hsub : (Ico c1 c2).filter (· ∈ Y) ⊆ (Ico c1 c2).filter (fun z => z % k ∈ resid Y k) :=
        fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, mem_image.2 ⟨z, (mem_filter.1 hz).2, rfl⟩⟩
      have h1 := card_classes_le hk (resid Y k) h12
      have h2 := card_le_card hsub
      have : T ≤ ((Ico c1 c2).filter (fun z => z % k ∈ resid Y k)).card := by
        show (((Ico c1 c2).filter (· ∈ Y)).card : ℤ) ≤ _; exact_mod_cast h2
      have := mul_le_mul_of_nonneg_left this hk.le
      linarith
    have hl : 0 ≤ c2 - c1 + 2 * k := by linarith
    have hD : 0 < M + 1 + 2 * k := by linarith
    have h1 : k * T ≤ (c2 - c1 + 2 * k) * (k - rX) := by nlinarith
    have : k * (T * (M + 1 + 2 * k)) ≤ k * ((c2 - c1 + 2 * k) * (M + 1 + 2 * k - X.card)) := by
      nlinarith [mul_le_mul_of_nonneg_right h1 hD.le, mul_le_mul_of_nonneg_left dX hl]
    exact le_of_mul_le_mul_left this hk

/-- **Missing sums** (w5): one residue. -/
theorem fold_point {PA PB PS : ℤ → Prop} (hsum : ∀ x y, PA x → PB y → PS (x + y))
    {a0 a1 b0 b1 : ℤ} (ha0 : PA a0) (ha1 : PA a1) (h01 : a0 < a1) {X Y : Finset ℤ}
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x ≤ a1 - a0 ∧ PA (x + a0)) (hY : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ b1 - b0 ∧ PB (y + b0))
    {c : ℤ} (hc1 : b1 - b0 - (a1 - a0) + 1 ≤ c) (hc2 : c < a1 - a0) :
    PB (c + b0) → PS (c + a0 + b0) ∧ PS (c + a1 + b0) := by
  intro hb
  constructor
  · have := hsum _ _ ha0 hb; rwa [show a0 + (c + b0) = c + a0 + b0 by ring] at this
  · have := hsum _ _ ha1 hb; rwa [show a1 + (c + b0) = c + a1 + b0 by ring] at this

theorem fold_point2 {PA PB PS : ℤ → Prop} (hsum : ∀ x y, PA x → PB y → PS (x + y))
    {a0 a1 b0 b1 : ℤ} (h01 : a0 < a1) {X Y : Finset ℤ}
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x ≤ a1 - a0 ∧ PA (x + a0)) (hY : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ b1 - b0 ∧ PB (y + b0))
    {c : ℤ} (hc1 : b1 - b0 - (a1 - a0) + 1 ≤ c) (hc2 : c < a1 - a0)
    (hcE : c ∈ resid (resid X (a1 - a0) + resid Y (a1 - a0)) (a1 - a0)) :
    PS (c + a0 + b0) ∨ PS (c + a1 + b0) := by
  set M := a1 - a0 with hMdef
  have hM : 0 < M := by omega
  obtain ⟨w, hw, hwc⟩ := mem_image.1 hcE
  obtain ⟨x', hx', y', hy', rfl⟩ := mem_add.1 hw
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hy'
  obtain ⟨hx0, hxM, hxA⟩ := hX x hx
  obtain ⟨hy0, hyM, hyB⟩ := hY y hy
  have hxy : (x + y) % M = c := by rw [Int.add_emod]; exact hwc
  have e := Int.emod_add_mul_ediv (x + y) M
  rw [hxy] at e
  generalize (x + y) / M = q at e
  have hq1 : M * (-1) < M * q := by linarith
  have hq2 : M * q < M * 2 := by linarith
  have hq1' := lt_of_mul_lt_mul_left hq1 hM.le
  have hq2' := lt_of_mul_lt_mul_left hq2 hM.le
  have hs := hsum _ _ hxA hyB
  rcases (show q = 0 ∨ q = 1 by omega) with h0 | h0
  · left
    rw [h0, mul_zero, add_zero] at e
    rwa [show x + a0 + (y + b0) = c + a0 + b0 by linarith] at hs
  · right
    rw [h0, mul_one] at e
    rwa [show x + a0 + (y + b0) = c + a1 + b0 by linarith] at hs

theorem card_filter_int (s : Finset ℤ) (p : ℤ → Prop) [DecidablePred p] :
    ((s.filter p).card : ℤ) = ∑ x ∈ s, (if p x then (1 : ℤ) else 0) := by
  rw [card_filter]; push_cast; rfl

/-- **Missing sums** (w5), counted on an interval `[c₁, c₂)` of residues. -/
theorem fold_missing {PA PB PS : ℤ → Prop} [DecidablePred PA] [DecidablePred PB] [DecidablePred PS]
    (hsum : ∀ x y, PA x → PB y → PS (x + y))
    {a0 a1 b0 b1 : ℤ} (ha0 : PA a0) (ha1 : PA a1) (h01 : a0 < a1) {X Y : Finset ℤ}
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x ≤ a1 - a0 ∧ PA (x + a0)) (hY : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ b1 - b0 ∧ PB (y + b0))
    (hMb : a1 - a0 ≤ b1 - b0)
    {c1 c2 : ℤ} (hc1 : b1 - b0 - (a1 - a0) + 1 ≤ c1) (hc12 : c1 ≤ c2) (hc2 : c2 ≤ a1 - a0) :
    (((Ico c1 c2).filter (fun c => PB (c + b0))).card : ℤ) +
      ((Ico c1 c2).filter (fun c => ¬ PS (c + a0 + b0))).card +
      ((Ico c1 c2).filter (fun c => ¬ PS (c + a1 + b0))).card ≤
      (c2 - c1) + ((a1 - a0) - (resid (resid X (a1 - a0) + resid Y (a1 - a0)) (a1 - a0)).card) := by
  classical
  set M := a1 - a0 with hMdef
  have hM : 0 < M := by omega
  set E := resid (resid X M + resid Y M) M
  have hEb : ∀ s ∈ E, 0 ≤ s ∧ s < M := fun s hs => resid_bd hM hs
  -- pointwise bound
  have hpt : ∀ c ∈ Ico c1 c2, ((if PB (c + b0) then 1 else 0 : ℤ) +
      (if ¬ PS (c + a0 + b0) then 1 else 0) + (if ¬ PS (c + a1 + b0) then 1 else 0)) ≤
      1 + (if c ∉ E then 1 else 0) := by
    intro c hc
    obtain ⟨h1, h2⟩ := mem_Ico.1 hc
    have hc1' : b1 - b0 - M + 1 ≤ c := by omega
    have hc2' : c < M := by omega
    by_cases hb : PB (c + b0)
    · obtain ⟨s1, s2⟩ := fold_point hsum ha0 ha1 h01 hX hY hc1' hc2' hb
      simp [hb, s1, s2]
      split_ifs <;> norm_num
    · by_cases hcE : c ∈ E
      · rcases fold_point2 hsum h01 hX hY hc1' hc2' hcE with s | s
        · simp [hb, s, hcE]; split_ifs <;> norm_num
        · simp [hb, s, hcE]; split_ifs <;> norm_num
      · simp only [hb, hcE, ite_false, not_false_eq_true, ite_true]
        split_ifs <;> norm_num
  have hsumle := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const] at hsumle
  rw [card_filter_int, card_filter_int, card_filter_int]
  -- the residues outside `E`
  have hout : (((Ico c1 c2).filter (fun c => c ∉ E)).card : ℤ) ≤ M - E.card := by
    have hsub : (Ico c1 c2).filter (fun c => c ∉ E) ⊆ Ico 0 M \ E := by
      intro c hc
      obtain ⟨hc', hcE⟩ := mem_filter.1 hc
      obtain ⟨h1, h2⟩ := mem_Ico.1 hc'
      exact mem_sdiff.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, hcE⟩
    have hEsub : E ⊆ Ico 0 M := fun s hs => mem_Ico.2 (hEb s hs)
    have := card_le_card hsub
    rw [card_sdiff_of_subset hEsub, Int.card_Ico] at this
    have h3 := card_le_card hEsub
    rw [Int.card_Ico] at h3
    omega
  have hI : ((Ico c1 c2).card : ℤ) = c2 - c1 := Int.card_Ico_of_le _ _ hc12
  rw [nsmul_eq_mul, hI] at hsumle
  have h4 := card_filter_int (Ico c1 c2) (fun c => c ∉ E)
  linarith

end BridgePlan.Above.Fold
