import P.S45.SepHLogDer
import P.S45.SepHFactor
import P.S45.CoverSource

/-!
# S45/SepHSplit — the split `Num = F_i·R` for `p = sepF` (input of `logDer_of_split`)

`logDer_sepF`: (P1) for `p = sepF S3 AF w i`, i.e. `LogDerOn ED s₀ w i (sepF …) 𝒴` with its body written out.
It is derived from `logDer_of_split` and:
* `hmult` of `SepInputs` : `Num = (∏_k F_k)·Num₁`. Then `R = (∏_{k≠i} F_k)·Num₁` and `R ≠ 0`;
* `d_i F_k = 0` for `k ≠ i`, proved: `F_k` divides `f_k(w^d,x)`, which involves only `(w, x_k)`
  (`onlyList_of_dvd_cover`);
* the remaining two inputs, which are prop:w2-sep (c) + (d) (w2-a7.tex l.771–780, cut after (c) plus
  `lem:w2-tangdiv`(b)): `d_i Num₁(Y) = 0` and `d_i Den(Y) = 0` along `𝒴`.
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

/-- a polynomial involving only `(w, x_l)` has zero derivative in the variables of the other lists -/
theorem pderiv_onlyList {l : Fin 3} {F : Pwx m₁ m₂ m₃} (hF : OnlyList l F) {a : Idx m₁ m₂ m₃}
    (ha : listOf a ≠ l) : pderiv (some a) F = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hv => ?_
  obtain ⟨c, hc, hca⟩ := (mem_vars_iff_mem_support _).1 hv
  exact ha (hF c hc a (Finsupp.mem_support_iff.1 hca))

/-- **(P1) for `p = sepF`**: `λ_{s₀}(Y)·F_i(w,x) = d_i F_i(w,x)(Y)` along `𝒴`, from `hmult` and the two inputs
of prop:w2-sep (c)+(d) (`d_i Num₁ = d_i Den = 0` along `𝒴`) -/
theorem logDer_sepF (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx) (inp : SepInputs MM S3 ED Δ Dx)
    (i : Fin 3) (𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃))
    (h𝒴 : ∀ Y ∈ 𝒴, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen MM.T)
    {Num Den Num₁ : Pwx m₁ m₂ m₃} (hDen : Den ≠ 0)
    (hrat : Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num)
    (hNum : Num = (∏ l, sepF S3 inp.AF inp.w l) * Num₁)
    (hN1 : ∀ Y ∈ 𝒴, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      evw inp.w (pderiv (some a) Num₁) * polyBar (Y a) = 0)
    (hDY : ∀ Y ∈ 𝒴, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      evw inp.w (pderiv (some a) Den) * polyBar (Y a) = 0) :
    ∀ Y ∈ 𝒴, ED.lam inp.s₀ (toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) *
        evw inp.w (sepF S3 inp.AF inp.w i) =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        evw inp.w (pderiv (some a) (sepF S3 inp.AF inp.w i)) * polyBar (Y a) := by
  classical
  set F := sepF S3 inp.AF inp.w
  set inq := (inp.toPreE.toPre hΔ).toIn hDx
  obtain ⟨hwE, hw, hch⟩ := inp.w_spec
  have hF := sepF_spec (inp.hfac _ hwE hw hch)
  have hpos : 0 < Δ.card := Finset.card_pos.2 ⟨inp.s₀, inp.hs₀⟩
  -- the other factors involve only their own list
  have hFk : ∀ k, k ≠ i → ∀ a, listOf a = i → pderiv (some a) (F k) = 0 := by
    intro k hk a ha
    have hfk := S3.hf k
    exact pderiv_onlyList (onlyList_of_dvd_cover hpos hfk.2.1.ne_zero hfk.1.1 (hF k).2.1)
      (by rw [ha]; exact Ne.symm hk)
  set P := ∏ k ∈ Finset.univ.erase i, F k
  have hP : ∀ a, listOf a = i → pderiv (some a) P = 0 := by
    intro a ha
    refine pderiv_eq_zero_of_notMem_vars fun hv => ?_
    obtain ⟨k, hk, hvk⟩ := Finset.mem_biUnion.1 (vars_prod _ hv)
    have := hFk k (Finset.ne_of_mem_erase hk) a ha
    obtain ⟨c, hc, hca⟩ := (mem_vars_iff_mem_support _).1 hvk
    have hon := onlyList_of_dvd_cover hpos (S3.hf k).2.1.ne_zero (S3.hf k).1.1 (hF k).2.1
    exact Finset.ne_of_mem_erase hk (by rw [← hon c hc a (Finsupp.mem_support_iff.1 hca), ha])
  set R := P * Num₁
  have hsplit : Num = F i * R := by
    rw [hNum, ← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i), mul_assoc]
  have hNum0 : Num ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hrat
    exact mul_ne_zero inq.hS (evw_ne_zero inq.hd inq.hw hDen) hrat
  have hR : R ≠ 0 := fun h0 => hNum0 (by rw [hsplit, h0, mul_zero])
  have hRY : ∀ Y ∈ 𝒴, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      evw inp.w (pderiv (some a) R) * polyBar (Y a) = 0 := by
    intro Y hY
    have e : ∀ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        evw inp.w (pderiv (some a) R) * polyBar (Y a) =
          evw inp.w P * (evw inp.w (pderiv (some a) Num₁) * polyBar (Y a)) := by
      intro a ha
      rw [Derivation.leibniz, hP a (Finset.mem_filter.1 ha).2, smul_zero, add_zero, smul_eq_mul, map_mul]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hN1 Y hY, mul_zero]
  exact logDer_of_split hDx inq i hrat hsplit hR 𝒴 h𝒴 hRY hDY

end Sep

end S45

end Circle
