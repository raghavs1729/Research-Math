import P.QPol.Ker
import P.QPol.Scalar
import P.S3.PolarBAdapt
import P.QC.QC2Resp
import P.S45.GenericOps

/-!
# QPol/Main — `QuarterPolarB` and `QuarterPolarExists` PROVED (w3-orbit.tex Lemma `lem:w3-polar`)

* **`quarterPolarB`** (`lem:w3-polar`(b) = `lem:w2-polar`(b)): `S3.PB.polarIIb_gen` (port of
  files `P/S3/PolarB*.lean`, `PolarIICut`, `PolarIIReg`, verbatim) for the
  quarter model's trio, with the line response `SD.hR` and `ScalarTest` (`S3.QP.scalarTest_QM`).
* **`quarterPolarExists`** (`lem:w3-polar`(a) and the proof of (c)): a regular section of `H` whose sums reduce to
  `r · 1`. Route of (a): the reduction `M̄` of `s⁻¹ ω` has the rank of `ω` (`ScalarTest`, via `exists_J`:
  a principal block `J` nonsingular for `ω` and for `M̄`, `|J| = rank ω`), so every vector of `ker M̄` lifts to a
  regular vector of `ker ω` (`lift_kernel`: solve the rows `J` with the regular inverse of `(s⁻¹ω)_J`; the rows `J`
  cut out `ker ω`, `rows_cut`); a vector of `ker ω` over `ℂ(s,v,t)` lies in the span of the substituted
  polynomial vectors of `H` (`ker_mem_span`); and `ker M̄` contains a vector with sums `r` (`S3.PI.kernel_vec`, the
  `⊇` half of `IsLineResponse`).
-/

open MvPolynomial Circle Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace S3.QP

open PV PII PI PB

variable {m₁ m₂ m₃ : ℕ}

local notation "Ks" => Kst m₁ m₂ m₃
local notation "Kv" => Kvt m₁ m₂ m₃

/-! ### (b) -/

/-- **`QuarterPolarB` PROVED** -/
theorem quarterPolarB : QC2.QuarterPolarB := by
  intro m₁ m₂ m₃ QM SD Y' hY g hg hs
  exact polarIIb_gen QM.T (QC2.exists_arc_QM QM) SD.Rsp SD.hR (scalarTest_QM QM) SD.Rsp Y' g hY hg hs

/-! ### kernel vectors over `ℂ(s,v,t)` lie in the span of `H` -/

/-- `ω` over `ℂ(s,v,t)` -/
abbrev omS (T : Trio m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) Ks := contract (T.tauZ (zsE : Ks)) xsE

theorem omegaGen_map (T : Trio m₁ m₂ m₃) : (omegaGen T).map ι = omS T := by
  ext a b; exact iota_omega T a b

theorem sum_split {R : Type*} [AddCommMonoid R] (J : Finset (Idx m₁ m₂ m₃)) (g : Idx m₁ m₂ m₃ → R) :
    ∑ b, g b = ∑ j : J, g j + ∑ c ∈ Finset.univ.filter (fun x => x ∉ J), g c := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J)]
  congr 1
  rw [show Finset.univ.filter (· ∈ J) = J by ext; simp]
  exact (Finset.sum_coe_sort J g).symm

theorem mem_cf {J : Finset (Idx m₁ m₂ m₃)} {c : Idx m₁ m₂ m₃} (hc : c ∉ J) :
    c ∈ Finset.univ.filter (fun x => x ∉ J) := by simp [hc]

theorem not_mem_of_cf {J : Finset (Idx m₁ m₂ m₃)} {c : Idx m₁ m₂ m₃}
    (hc : c ∈ Finset.univ.filter (fun x => x ∉ J)) : c ∉ J := by simpa using hc

/-- the kernel vector of `ω` with free coordinate `c ∉ J` (scaled by `det ω_J`) -/
def fK (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (c : Idx m₁ m₂ m₃) : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ :=
  fun a => if h : a ∈ J then -((blkA J (omegaGen T)).adjugate *ᵥ (fun i : J => omegaGen T i c)) ⟨a, h⟩
    else if a = c then (blkA J (omegaGen T)).det else 0

theorem fK_mem (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (hd : (blkA J (omegaGen T)).det ≠ 0)
    (hr : J.card = (omegaGen T).rank) (c : Idx m₁ m₂ m₃) (hc : c ∉ J) : fK T J c ∈ Hgen T := by
  classical
  show (omegaGen T).mulVecLin (fK T J c) = 0
  rw [Matrix.mulVecLin_apply]
  refine rows_cut (omegaGen T) J hd hr _ ?_
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Pi.zero_apply]
  rw [sum_split J]
  have h1 : ∑ j : J, omegaGen T i j * fK T J c j =
      -((blkA J (omegaGen T)) *ᵥ ((blkA J (omegaGen T)).adjugate *ᵥ (fun i : J => omegaGen T i c))) i := by
    rw [Finset.sum_congr rfl fun j _ => by rw [fK, dif_pos j.2]]
    simp only [Matrix.mulVec, dotProduct, blkA, Matrix.submatrix_apply, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib]
  have h2 : ∑ b ∈ Finset.univ.filter (fun x => x ∉ J), omegaGen T i b * fK T J c b =
      omegaGen T i c * (blkA J (omegaGen T)).det := by
    rw [Finset.sum_eq_single c]
    · simp [fK, hc]
    · intro b hb hbc
      have hbJ : b ∉ J := not_mem_of_cf hb
      simp [fK, hbJ, hbc]
    · intro h; exact absurd (mem_cf hc) h
  rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- the substituted vectors of `H` span its vectors over `ℂ(s,v,t)` (one direction, with denominators cleared) -/
theorem iota_mem_span (T : Trio m₁ m₂ m₃) (f : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) (hf : f ∈ Hgen T) :
    (fun a => ι (f a)) ∈ Submodule.span Ks (polarFields (Hgen T)) := by
  classical
  obtain ⟨⟨d, hd⟩, hint⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) (Finset.univ : Finset (Idx m₁ m₂ m₃)) f
  choose Y hY using fun i => hint i (Finset.mem_univ i)
  have hd0 : algebraMap _ (Kzx m₁ m₂ m₃) d ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact nonZeroDivisors.ne_zero hd
  have hYf : (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = algebraMap _ (Kzx m₁ m₂ m₃) d • f := by
    funext a; rw [hY a, Algebra.smul_def]; rfl
  have hmem : subVecE Y ∈ polarFields (Hgen T) :=
    ⟨Y, by rw [hYf]; exact Submodule.smul_mem _ _ hf, rfl⟩
  have hsub : subVecE Y = ι (algebraMap _ (Kzx m₁ m₂ m₃) d) • fun a => ι (f a) := by
    funext a
    simp only [subVecE, Pi.smul_apply, smul_eq_mul, ← map_mul]
    rw [← ι_alg, show algebraMap _ (Kzx m₁ m₂ m₃) (Y a) = algebraMap _ _ d * f a from congrFun hYf a]
  have hι0 : ι (algebraMap _ (Kzx m₁ m₂ m₃) d) ≠ 0 := (map_ne_zero ι).2 hd0
  have : (fun a => ι (f a)) = (ι (algebraMap _ (Kzx m₁ m₂ m₃) d))⁻¹ • subVecE Y := by
    rw [hsub, smul_smul, inv_mul_cancel₀ hι0, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

theorem iota_mulVec (T : Trio m₁ m₂ m₃) (f : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) :
    omS T *ᵥ (fun a => ι (f a)) = fun a => ι ((omegaGen T *ᵥ f) a) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, ← omegaGen_map, Matrix.map_apply]

/-- **kernel vectors of `ω` over `ℂ(s,v,t)` are in the span of the substituted vectors of `H`** -/
theorem ker_mem_span (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omS T).rank)
    (hd : (omJ T J).det ≠ 0) (k : Idx m₁ m₂ m₃ → Ks) (hk : omS T *ᵥ k = 0) :
    k ∈ Submodule.span Ks (polarFields (Hgen T)) := by
  classical
  set Ω := omegaGen T
  have hmapJ : (blkA J Ω).map ι = omJ T J := by
    ext a b; exact iota_omega T a.1 b.1
  have hdΩ : (blkA J Ω).det ≠ 0 := by
    intro h0; apply hd; rw [← hmapJ, Fuchs.det_map_ringHom, h0, map_zero]
  have hrΩ : J.card = Ω.rank := by
    rw [hJ, ← omegaGen_map, S45.rank_map_field]
  set δ : Ks := ι (blkA J Ω).det
  have hδ : δ ≠ 0 := (map_ne_zero ι).2 hdΩ
  set k' : Idx m₁ m₂ m₃ → Ks := ∑ c ∈ Finset.univ.filter (fun x => x ∉ J), (k c / δ) • fun a => ι (fK T J c a)
  have hk'mem : k' ∈ Submodule.span Ks (polarFields (Hgen T)) :=
    Submodule.sum_mem _ fun c hc =>
      Submodule.smul_mem _ _ (iota_mem_span T _ (fK_mem T J hdΩ hrΩ c (not_mem_of_cf hc)))
  have hk'ker : omS T *ᵥ k' = 0 := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [Matrix.mulVec_smul, iota_mulVec]
    have := fK_mem T J hdΩ hrΩ c (not_mem_of_cf hc)
    change Ω.mulVecLin (fK T J c) = 0 at this
    rw [Matrix.mulVecLin_apply] at this
    rw [this]
    funext a
    simp
  have hoff : ∀ c₀, c₀ ∉ J → k' c₀ = k c₀ := by
    intro c₀ hc₀
    simp only [k', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c₀]
    · simp only [fK, dif_neg hc₀, if_true]
      field_simp
      rfl
    · intro b hb hbc
      simp [fK, hc₀, Ne.symm hbc]
    · intro h; exact absurd (mem_cf hc₀) h
  set z := k - k'
  have hz : omS T *ᵥ z = 0 := by rw [Matrix.mulVec_sub, hk, hk'ker, sub_zero]
  have hzoff : ∀ c, c ∉ J → z c = 0 := fun c hc => by simp [z, hoff c hc]
  have hzJ : (omJ T J) *ᵥ (fun i : J => z i) = 0 := by
    funext i
    have h1 := congrFun hz i
    have hs := sum_split J (fun b => omS T i b * z b)
    have h3 : ∑ c ∈ Finset.univ.filter (fun x => x ∉ J), omS T i c * z c = 0 :=
      Finset.sum_eq_zero fun c hc => by rw [hzoff c (not_mem_of_cf hc), mul_zero]
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 ⊢
    rw [hs, h3, add_zero] at h1
    exact h1
  have hz0 := Matrix.eq_zero_of_mulVec_eq_zero hd hzJ
  have hzz : z = 0 := by
    funext a
    by_cases ha : a ∈ J
    · exact congrFun hz0 ⟨a, ha⟩
    · exact hzoff a ha
  have : k = k' := by rw [← sub_eq_zero]; exact hzz
  rw [this]; exact hk'mem

/-! ### lifting kernel vectors of `M̄` -/

/-- **every vector of `ker M̄` is the reduction of a regular section of `H`** (w3-orbit.tex `lem:w3-polar`(a):
"the reduction of `𝓗_𝒪` is the kernel of the reduction of `s⁻¹ ι_x τ_z`") -/
theorem lift_kernel (T : Trio m₁ m₂ m₃) (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l) (hsc : T.ScalarTest)
    (w : Idx m₁ m₂ m₃ → Kv) (hw : ∀ a, ∑ b, algebraMap _ Kv (Mbar T a b) * w b = 0) :
    ∃ k : Idx m₁ m₂ m₃ → Ks, RegSecE (Hgen T) k ∧ ∀ a, RegRed (k a) (w a) := by
  classical
  obtain ⟨J, hJr, hJd, hω, -⟩ := exists_J T hm hsc
  set A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) Ks := fun a b => omS T a b / svE
  have hA : ∀ a b, RegRed (A a b) (MbK T a b) := fun a b => regRed_omega_div T a b
  set AJ : Matrix J J Ks := blkA J A
  set MJ : Matrix J J Kv := blkA J (MbK T)
  have hAJ : MReg AJ MJ := fun i j => hA i j
  set v : J → Ks := fun i => ∑ c ∈ Finset.univ.filter (fun x => x ∉ J), A i c * emb (w c)
  set vb : J → Kv := fun i => ∑ c ∈ Finset.univ.filter (fun x => x ∉ J), MbK T i c * w c
  have hv : ∀ i, RegRed (v i) (vb i) := fun i =>
    regRed_sum _ _ _ fun c _ => regRed_mul (hA i c) (regRed_emb (w c))
  set kJ : J → Ks := -(AJ⁻¹ *ᵥ v)
  set k : Idx m₁ m₂ m₃ → Ks := fun a => if h : a ∈ J then kJ ⟨a, h⟩ else emb (w a)
  -- reduction
  have hMw : MJ *ᵥ (fun i : J => w i) = -vb := by
    funext i
    have := hw i
    rw [sum_split J (fun b => algebraMap _ Kv (Mbar T i b) * w b)] at this
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply]
    rw [eq_neg_iff_add_eq_zero]
    exact this
  have hdetMJ : IsUnit MJ.det := isUnit_iff_ne_zero.2 hJd
  have hwJ : (fun i : J => w i) = -(MJ⁻¹ *ᵥ vb) := by
    have : MJ⁻¹ *ᵥ (MJ *ᵥ (fun i : J => w i)) = fun i : J => w i := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetMJ, Matrix.one_mulVec]
    rw [← this, hMw, Matrix.mulVec_neg]
  have hinv := mreg_inv hAJ hJd
  have hred : ∀ a, RegRed (k a) (w a) := by
    intro a
    by_cases ha : a ∈ J
    · simp only [k, dif_pos ha, kJ, Pi.neg_apply]
      have e : w a = (fun i : J => w i) ⟨a, ha⟩ := rfl
      rw [e, hwJ, Pi.neg_apply]
      refine regRed_neg ?_
      exact regRed_sum _ _ _ fun j _ => regRed_mul (hinv _ j) (hv j)
    · simp only [k, dif_neg ha]; exact regRed_emb (w a)
  -- kernel
  have hdetAJ : AJ.det ≠ 0 := by
    intro h0
    have := mreg_det hAJ
    rw [h0] at this
    exact hJd (regRed_unique this regRed_zero)
  have hker : omS T *ᵥ k = 0 := by
    refine rows_cut (omS T) J hω hJr k ?_
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Pi.zero_apply]
    have hs0 : (svE : Ks) ≠ 0 := svE_ne
    have e1 : ∀ b, omS T i b * k b = svE * (A i b * k b) := fun b => by
      simp only [A]; field_simp
    rw [Finset.sum_congr rfl fun b _ => e1 b, ← Finset.mul_sum, sum_split J (fun b => A i b * k b)]
    have e2 : ∑ j : J, A i j * k j = (AJ *ᵥ kJ) i := by
      simp only [Matrix.mulVec, dotProduct, AJ, blkA, Matrix.submatrix_apply]
      exact Finset.sum_congr rfl fun j _ => by simp only [k, dif_pos j.2]
    have e3 : ∑ c ∈ Finset.univ.filter (fun x => x ∉ J), A i c * k c = v i := by
      refine Finset.sum_congr rfl fun c hc => ?_
      simp only [k, dif_neg (not_mem_of_cf hc)]
    rw [e2, e3]
    simp only [kJ, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetAJ), Matrix.one_mulVec, Pi.neg_apply]
    ring
  exact ⟨k, ⟨ker_mem_span T J hJr hω k hker, fun a => ⟨w a, hred a⟩⟩, hred⟩

/-! ### (a) -/

/-- **`QuarterPolarExists` PROVED** -/
theorem quarterPolarExists : QC2.QuarterPolarExists := by
  intro m₁ m₂ m₃ QM SD
  have hm := QC2.exists_arc_QM QM
  obtain ⟨w, hw, hsum⟩ := kernel_vec QM.T SD.Rsp SD.hR hm
  obtain ⟨k, hk, hkr⟩ := lift_kernel QM.T hm (scalarTest_QM QM) w hw
  refine ⟨k, hk, 1, one_ne_zero, fun l => ?_⟩
  rw [mul_one, ← hsum l]
  exact regRed_sum _ _ _ fun a _ => hkr a

/-- `QuarterPolar` (both halves) -/
theorem quarterPolar : QC2.QuarterPolar := QC2.quarterPolar_of quarterPolarExists quarterPolarB

end S3.QP
