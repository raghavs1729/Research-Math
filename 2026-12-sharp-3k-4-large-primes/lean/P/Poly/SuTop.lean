import P.Poly.SuStep
import P.Poly.OrbitGraph
import P.Poly.SuGeneration

/-!
# M12 Step 4: the induction reaches the whole space

`suIn_top`: if `su(W) ⊆ L` for some `W` of dimension `≥ 2` containing a nonzero vector, `L` is closed under
the commutator and invariant under conjugation by every `R_{U^k p}`, then `su(ℂ^b) ⊆ L`. Each step uses an
"exit" vector `U^k p ∉ W` not orthogonal to `W`, which exists by Step 1 (`orbit_connected`): walk in the
connected graph from a line `ℂU^j p` meeting `W` to one outside `W`. `skewHermitian_mem_of_suIn_top` then gives
every traceless skew-Hermitian matrix (via `SuGeneration`).
-/

open Matrix Relation
open scoped ComplexOrder

namespace CirclePlan.Poly

variable {b : ℕ} {u p : Fin b → ℂ}

theorem span_orb_eq_top (hb : 0 < b) (hinj : Function.Injective u) (hp0 : ∀ i, p i ≠ 0) :
    Submodule.span ℂ (Set.range fun j : Fin b => orb u p (j : ℤ)) = ⊤ := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have hli : LinearIndependent ℂ (fun j : Fin b => orb u p (j : ℤ)) := by
    have := linearIndependent_pow_mulVec u hinj p hp0
    convert this using 2 with j
    funext i
    simp [orb, diagonal_pow, mulVec_diagonal]
  exact hli.span_eq_top_of_card_eq_finrank (by simp)

theorem norm_orb (hu : ∀ i, ‖u i‖ = 1) (k : ℤ) (i : Fin b) : ‖orb u p k i‖ = ‖p i‖ := by
  simp [orb, norm_zpow, hu i]

/-- an exit vector -/
theorem exists_exit (hb : 0 < b) (hinj : Function.Injective u)
    (hp0 : ∀ i, p i ≠ 0) (hconn : ∀ j k : ℤ, ReflTransGen (OrbRel u p) j k)
    (W : Submodule ℂ (Fin b → ℂ)) (hW : W ≠ ⊤) {v : Fin b → ℂ} (hvW : v ∈ W) (hv0 : v ≠ 0) :
    ∃ k : ℤ, orb u p k ∉ W ∧ ∃ y ∈ W, star (orb u p k) ⬝ᵥ y ≠ 0 := by
  have htop := span_orb_eq_top hb hinj hp0 (u := u) (p := p)
  -- some `U^{k₀} p ∉ W`
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, orb u p k₀ ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← htop, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact h _
  -- some `U^j p` not orthogonal to `v`
  obtain ⟨j, hj⟩ : ∃ j : ℤ, star (orb u p j) ⬝ᵥ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hv0
    have hall : ∀ x ∈ Submodule.span ℂ (Set.range fun j : Fin b => orb u p (j : ℤ)),
        star x ⬝ᵥ v = 0 := by
      intro x hx
      refine Submodule.span_induction (p := fun x _ => star x ⬝ᵥ v = 0) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨j, rfl⟩; exact h _
      · simp
      · intro x y _ _ hx hy; rw [star_add, add_dotProduct, hx, hy, add_zero]
      · intro a x _ hx; rw [star_smul, smul_dotProduct, hx, smul_zero]
    exact dotProduct_star_self_eq_zero.mp (hall v (htop ▸ Submodule.mem_top))
  by_cases hjW : orb u p j ∈ W
  · -- walk from `j` to `k₀`
    have key : ∀ k, ReflTransGen (OrbRel u p) j k →
        orb u p k ∈ W ∨ ∃ k : ℤ, orb u p k ∉ W ∧ ∃ y ∈ W, star (orb u p k) ⬝ᵥ y ≠ 0 := by
      intro k hk
      induction hk with
      | refl => exact Or.inl hjW
      | @tail c d _ hcd ih =>
        rcases ih with hc | hex
        · by_cases hd : orb u p d ∈ W
          · exact Or.inl hd
          · exact Or.inr ⟨d, hd, orb u p c, hc, orbRel_symm hcd⟩
        · exact Or.inr hex
    rcases key k₀ (hconn j k₀) with h | h
    · exact absurd h hk₀
    · exact h
  · exact ⟨j, hjW, v, hvW, hj⟩

/-- **Step 4, iterated** -/
theorem suIn_top (L : Submodule ℝ (Matrix (Fin b) (Fin b) ℂ))
    (hbr : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) (hb : 0 < b) (hu : ∀ i, ‖u i‖ = 1)
    (hinj : Function.Injective u) (hp0 : ∀ i, p i ≠ 0) (hpn : ∑ i, ‖p i‖ ^ 2 = 1)
    (hconn : ∀ j k : ℤ, ReflTransGen (OrbRel u p) j k)
    (hLorb : ∀ k : ℤ, ∀ X ∈ L,
      reflQuarter (orb u p k) * X * star (reflQuarter (orb u p k)) ∈ L)
    (W : Submodule ℂ (Fin b → ℂ)) (hW : SuIn L W) (hW2 : 2 ≤ Module.finrank ℂ W)
    {v : Fin b → ℂ} (hvW : v ∈ W) (hv0 : v ≠ 0) : SuIn L ⊤ := by
  suffices h : ∀ n : ℕ, ∀ W : Submodule ℂ (Fin b → ℂ), b - Module.finrank ℂ W = n → SuIn L W →
      2 ≤ Module.finrank ℂ W → v ∈ W → SuIn L ⊤ from h _ W rfl hW hW2 hvW
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn hW hW2 hvW
  by_cases htop : W = ⊤
  · rwa [htop] at hW
  obtain ⟨k, hkW, hky⟩ := exists_exit hb hinj hp0 hconn W htop hvW hv0
  have hun : ∑ i, ‖orb u p k i‖ ^ 2 = 1 := by simp only [norm_orb hu]; exact hpn
  obtain ⟨hW', hlt⟩ := suIn_step L hbr hW hW2 (orb u p k) hun (hLorb k) hkW hky
  set W' := W ⊔ W.map (reflQuarter (orb u p k)).mulVecLin
  have hfr : Module.finrank ℂ W < Module.finrank ℂ W' := Submodule.finrank_lt_finrank_of_lt hlt
  have hle : Module.finrank ℂ W' ≤ b := by
    have := Submodule.finrank_le W'
    simpa using this
  exact ih (b - Module.finrank ℂ W') (by omega) W' rfl hW' (by omega) (le_sup_left (a := W) hvW)

theorem vecMulVec_single_single {n : ℕ} (i j : Fin n) :
    vecMulVec (Pi.single i (1 : ℂ)) (star (Pi.single j (1 : ℂ))) = single i j 1 := by
  ext a c
  simp only [vecMulVec_apply, Pi.star_apply, Pi.single_apply, single_apply]
  by_cases h1 : a = i <;> by_cases h2 : c = j <;> simp_all [eq_comm]

theorem vecMulVec_single_single' {n : ℕ} (i j : Fin n) :
    vecMulVec (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) = single i j 1 := by
  have := vecMulVec_single_single i j
  rwa [Pi.star_single, star_one] at this

/-- `su(ℂ^{n+1}) ⊆ L` from the generators of the whole space -/
theorem skewHermitian_mem_of_suIn_top {n : ℕ} (L : Submodule ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (hbr : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) (h : SuIn L ⊤)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : Xᴴ = -X) (htr : X.trace = 0) : X ∈ L := by
  have horth : ∀ k : Fin (n + 1), k ≠ 0 → ∀ c : ℂ,
      star (Pi.single k (1 : ℂ)) ⬝ᵥ (c • Pi.single (0 : Fin (n + 1)) (1 : ℂ)) = 0 := by
    intro k hk c
    rw [dotProduct_smul, Pi.star_single, star_one]
    simp [dotProduct, Pi.single_apply, Ne.symm hk]
  refine mem_of_skewHermitian L hbr (fun k hk => ?_) (fun k hk => ?_) X hX htr
  · have := h (Pi.single 0 1) Submodule.mem_top (Pi.single k 1) Submodule.mem_top
      (by have := horth k hk 1; rwa [one_smul] at this)
    simp only [skw, Pi.star_single, star_one, vecMulVec_single_single'] at this
    exact this
  · have := h (Complex.I • Pi.single 0 1) Submodule.mem_top (Pi.single k 1) Submodule.mem_top
      (horth k hk Complex.I)
    simp only [skw, smul_vecMulVec, star_smul, vecMulVec_smul, Pi.star_single, star_one,
      vecMulVec_single_single', Complex.star_def, Complex.conj_I] at this
    convert this using 1
    rw [neg_smul, sub_neg_eq_add, smul_add]

end CirclePlan.Poly
