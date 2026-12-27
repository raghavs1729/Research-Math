import P.S45.SepCover

/-!
# S45/SepHLogDer — (P1) `ℓ(Y)·F_i(w,x) = d_i F_i(w,x)(Y)`, standalone

Source: w2-a7.tex l.781–782 ("By (c) and Lemma log, `ℓ(Y) = α_i(Y) = d_i log S_*(Y) = dF_i(Y)/F_i`"), with (c)
(l.771–780: the factors of `S_*` are on single lists) and (d) l.779–780 (`D_0(x + cY) = D_0(x)`, from
`lem:w2-tangdiv`(b)).

**`logDer_of_split`** gives `LogDerOn ED s₀ w i p 𝒴` (`P/S45/SepFacConj.lean`)
with its body written out: `λ_{s₀}(Y)·p(w,x) = Σ_{a∈i} ∂_a p(w,x)·Y_a` for `Y ∈ 𝒴` (polynomial kernel fields).
It needs:
* the log equations of `inp : SepCoverIn` (`hi`, `hiii`), `PdExt Dx`;
* a representation `S_*·Den(w,x) = Num(w,x)` with `Num = p·R`, `R ≠ 0`;
* the cut after (c) plus `lem:w2-tangdiv`(b), in the form used: `d_i R(Y) = 0` and `d_i Den(Y) = 0` along `𝒴`.
  (In the paper `R = ∏_{k≠i} F_k · ∏ D_j^{e_j}` over the numerator factors and `Den = ∏ D_j^{−e_j}`. A factor on a
  list `≠ i` has `d_i = 0`. A factor on list `i` has `dD(Y) = 0` by (d) l.779–780.)
Proof: `hi` gives `d_i S_*(Y) = α_i(Y)·S_*`, and `hiii` gives `α_i(Y) = ℓ(Y)`. So `d_i Num(Y) = ℓ(Y)·Num`. The
product rule gives `d_i Num = d_i p·R`. Then cancel `R(w,x) ≠ 0` (`evw_ne_zero`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **(P1)** `λ_{s₀}(Y)·p(w,x) = d_i p(w,x)(Y)` for `Y ∈ 𝒴`, from the split `Num = p·R` with `d_i R = d_i Den = 0`
along `𝒴` (`LogDerOn ED inp.s₀ inp.w i p 𝒴`, body written out) -/
theorem logDer_of_split (hDx : PdExt Dx) (inp : SepCoverIn MM S3 ED Δ Dx) (i : Fin 3)
    {Num Den p R : Pwx m₁ m₂ m₃}
    (hrat : Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num) (hNum : Num = p * R) (hR : R ≠ 0)
    (𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃))
    (h𝒴 : ∀ Y ∈ 𝒴, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen MM.T)
    (hRY : ∀ Y ∈ 𝒴, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      evw inp.w (pderiv (some a) R) * polyBar (Y a) = 0)
    (hDY : ∀ Y ∈ 𝒴, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      evw inp.w (pderiv (some a) Den) * polyBar (Y a) = 0) :
    ∀ Y ∈ 𝒴, ED.lam inp.s₀ (toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) * evw inp.w p =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        evw inp.w (pderiv (some a) p) * polyBar (Y a) := by
  classical
  intro Y hY
  set S := Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv
  set Li := Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i)
  set y : Idx m₁ m₂ m₃ → 𝕂 := toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))
  have hy : ∀ a, y a = polyBar (Y a) := fun a => rfl
  set L := ED.lam inp.s₀ y
  have hD : ∀ q : Pwx m₁ m₂ m₃, ∀ a, Dx a (evw inp.w q) = evw inp.w (pderiv (some a) q) :=
    fun q a => Dx_evw hDx inp.hd inp.hw a q
  -- `Σ_{a∈i} α_{i,a} y_a = ℓ(Y)`
  have hα : ∑ a ∈ Li, alphaLog 𝕂 MM.T inp.AF.nv i a * y a = L := by
    show _ = ED.lam inp.s₀ y
    rw [← inp.hiii i y (toBar_mem (h𝒴 Y hY)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rfl
    · rw [alphaLog, nv_off inp.AF i a h, zero_div, zero_mul]
  -- `d_i Num(Y) = ℓ(Y)·Num`
  have h1 : ∑ a ∈ Li, evw inp.w (pderiv (some a) Num) * polyBar (Y a) = L * evw inp.w Num := by
    have e : ∀ a ∈ Li, evw inp.w (pderiv (some a) Num) * polyBar (Y a) =
        alphaLog 𝕂 MM.T inp.AF.nv i a * y a * (S * evw inp.w Den) +
          S * (evw inp.w (pderiv (some a) Den) * polyBar (Y a)) := by
      intro a ha
      have hai : listOf a = i := (Finset.mem_filter.1 ha).2
      rw [← hD, ← hrat, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← inp.hi i a hai, hD, hy]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.sum_mul, hα, ← Finset.mul_sum, hDY Y hY,
      mul_zero, add_zero, hrat]
  -- product rule
  have h2 : ∑ a ∈ Li, evw inp.w (pderiv (some a) Num) * polyBar (Y a) =
      (∑ a ∈ Li, evw inp.w (pderiv (some a) p) * polyBar (Y a)) * evw inp.w R := by
    have e : ∀ a ∈ Li, evw inp.w (pderiv (some a) Num) * polyBar (Y a) =
        evw inp.w (pderiv (some a) p) * polyBar (Y a) * evw inp.w R +
          evw inp.w p * (evw inp.w (pderiv (some a) R) * polyBar (Y a)) := by
      intro a _
      rw [hNum, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, hRY Y hY, mul_zero, add_zero,
      Finset.sum_mul]
  have hRw : evw inp.w R ≠ 0 := evw_ne_zero inp.hd inp.hw hR
  have h3 := h1.symm.trans h2
  rw [hNum, map_mul, ← mul_assoc] at h3
  exact mul_right_cancel₀ hRw h3

end Sep

end S45

end Circle
