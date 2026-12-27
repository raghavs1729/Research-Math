import P.S3.PolarIIReg
import P.S3.PolarBLin

/-!
# S3/PolarBReg — regular matrices at `s = 0`, and the coefficient conditions of B3.14 (iii)

`Oreg ⊆ ℂ(s,v,t)`: the elements regular at `s = 0` (a subring), `redO : Oreg → ℂ(v,t)` the reduction (a ring
hom). `MReg A B`: every entry of `A` is regular with reduction the entry of `B`. Determinants, products, inverses
and coefficients of characteristic polynomials of regular matrices are regular with the expected reductions.

**`polar_coeffs`** (the algebraic core of B3.14 (iii)): if `s A` is regular with reduction `g B₀`, `B₀`
idempotent of rank two, then `s^{n−i} χ_i(A)` is regular with reduction the coefficient of
`μ^{n−2}(μ − g)²`, and `s² χ_i(A)` is regular (`χ = charpoly`). Proof: `B₀ = U diag(1,1,0,…) U⁻¹`; after
conjugation by the lift of `U`, `A = s⁻¹ G + Q`, `G = g·diag(1,1,0,…)`, `Q` regular, and
`s² det(μ − A) = det(D_s (μ − A))` with `D_s = diag(s,s,1,…)`, a matrix of polynomials with regular
coefficients (the source's Schur-complement argument, in determinant form).
-/

open MvPolynomial Circle Matrix

noncomputable section

namespace S3.PB

open PV PII

variable {m₁ m₂ m₃ : ℕ}

local notation "Ks" => Kst m₁ m₂ m₃
local notation "Kv" => Kvt m₁ m₂ m₃

/-! ## the regular subring and the reduction -/

/-- elements regular at `s = 0` -/
def Oreg : Subring Ks where
  carrier := {f | ∃ g, RegRed f g}
  mul_mem' := fun ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g * g', regRed_mul hg hg'⟩
  one_mem' := ⟨1, regRed_one⟩
  add_mem' := fun ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g + g', PI.regRed_add hg hg'⟩
  zero_mem' := ⟨0, PI.regRed_zero⟩
  neg_mem' := fun ⟨g, hg⟩ => ⟨-g, regRed_neg hg⟩

theorem mem_Oreg {f : Ks} : f ∈ (Oreg : Subring Ks) ↔ ∃ g, RegRed f g := Iff.rfl

/-- the reduction -/
def redO : (Oreg : Subring Ks) →+* Kv where
  toFun x := Classical.choose x.2
  map_one' := regRed_unique (Classical.choose_spec (Oreg (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).one_mem) regRed_one
  map_mul' x y := regRed_unique (Classical.choose_spec (x * y).2)
    (regRed_mul (Classical.choose_spec x.2) (Classical.choose_spec y.2))
  map_zero' := regRed_unique (Classical.choose_spec (Oreg (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).zero_mem)
    PI.regRed_zero
  map_add' x y := regRed_unique (Classical.choose_spec (x + y).2)
    (PI.regRed_add (Classical.choose_spec x.2) (Classical.choose_spec y.2))

theorem regRed_redO (x : (Oreg : Subring Ks)) : RegRed (x : Ks) (redO x) := Classical.choose_spec x.2

theorem redO_of {f : Ks} {g : Kv} (h : RegRed f g) : redO (⟨f, g, h⟩ : (Oreg : Subring Ks)) = g :=
  regRed_unique (regRed_redO _) h

/-! ## regular matrices -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- entrywise regular with the given reductions -/
def MReg (A : Matrix n n Ks) (B : Matrix n n Kv) : Prop := ∀ i j, RegRed (A i j) (B i j)

/-- the lift of a regular matrix to `Oreg` -/
def liftO {A : Matrix n n Ks} {B : Matrix n n Kv} (h : MReg A B) : Matrix n n (Oreg : Subring Ks) :=
  fun i j => ⟨A i j, B i j, h i j⟩

theorem liftO_val {A : Matrix n n Ks} {B : Matrix n n Kv} (h : MReg A B) :
    (liftO h).map (Oreg : Subring Ks).subtype = A := by
  ext i j; rfl

theorem liftO_red {A : Matrix n n Ks} {B : Matrix n n Kv} (h : MReg A B) : (liftO h).map redO = B := by
  ext i j; exact redO_of (h i j)

theorem mreg_of_lift (A : Matrix n n (Oreg : Subring Ks)) :
    MReg (A.map (Oreg : Subring Ks).subtype) (A.map redO) := fun i j => regRed_redO (A i j)

theorem mreg_mul {A A' : Matrix n n Ks} {B B' : Matrix n n Kv} (h : MReg A B) (h' : MReg A' B') :
    MReg (A * A') (B * B') := by
  have := mreg_of_lift (liftO h * liftO h')
  rwa [Matrix.map_mul, Matrix.map_mul, liftO_val, liftO_val, liftO_red, liftO_red] at this

theorem mreg_smul {A : Matrix n n Ks} {B : Matrix n n Kv} {c : Ks} {d : Kv} (hc : RegRed c d) (h : MReg A B) :
    MReg (c • A) (d • B) := fun i j => regRed_mul hc (h i j)

theorem mreg_sub {A A' : Matrix n n Ks} {B B' : Matrix n n Kv} (h : MReg A B) (h' : MReg A' B') :
    MReg (A - A') (B - B') := fun i j => regRed_sub (h i j) (h' i j)

theorem mreg_emb (B : Matrix n n Kv) : MReg (B.map emb) B := fun i j => regRed_emb (B i j)

theorem det_liftO_val {A : Matrix n n Ks} {B : Matrix n n Kv} (h : MReg A B) :
    ((liftO h).det : Ks) = A.det := by
  have := RingHom.map_det (Oreg : Subring Ks).subtype (liftO h)
  rw [RingHom.mapMatrix_apply, liftO_val] at this
  exact this

theorem det_liftO_red {A : Matrix n n Ks} {B : Matrix n n Kv} (h : MReg A B) :
    redO (liftO h).det = B.det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, liftO_red]

theorem mreg_det {A : Matrix n n Ks} {B : Matrix n n Kv} (h : MReg A B) : RegRed A.det B.det := by
  have := regRed_redO (liftO h).det
  rwa [det_liftO_val, det_liftO_red] at this

theorem mreg_inv {A : Matrix n n Ks} {B : Matrix n n Kv} (h : MReg A B) (hB : B.det ≠ 0) :
    MReg A⁻¹ B⁻¹ := by
  set A' := liftO h
  have hdet : IsUnit A'.det := by
    have h1 : redO A'.det = B.det := det_liftO_red h
    have h2 : RegRed ((A'.det : Ks))⁻¹ (B.det)⁻¹ := by
      have := regRed_redO A'.det
      rw [h1] at this
      exact regRed_inv this hB
    refine isUnit_iff_exists_inv.2 ⟨⟨_, _, h2⟩, ?_⟩
    apply Subtype.ext
    show (A'.det : Ks) * (A'.det : Ks)⁻¹ = 1
    refine mul_inv_cancel₀ fun h0 => hB ?_
    rw [← h1]
    have := regRed_redO A'.det
    rw [h0] at this
    exact regRed_unique this PI.regRed_zero
  have hinv : A' * A'⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have e1 : A⁻¹ = A'⁻¹.map (Oreg : Subring Ks).subtype := by
    refine Matrix.inv_eq_right_inv ?_
    have := congrArg (fun M => M.map (Oreg : Subring Ks).subtype) hinv
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    rwa [liftO_val] at this
  have e2 : B⁻¹ = A'⁻¹.map redO := by
    refine Matrix.inv_eq_right_inv ?_
    have := congrArg (fun M => M.map redO) hinv
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    rwa [liftO_red] at this
  rw [e1, e2]; exact mreg_of_lift _

theorem mreg_charpoly {A : Matrix n n Ks} {B : Matrix n n Kv} (h : MReg A B) (i : ℕ) :
    RegRed (A.charpoly.coeff i) (B.charpoly.coeff i) := by
  have := regRed_redO ((liftO h).charpoly.coeff i)
  have e1 := Matrix.charpoly_map (liftO h) (Oreg : Subring Ks).subtype
  have e2 := Matrix.charpoly_map (liftO h) redO
  rw [liftO_val] at e1
  rw [liftO_red] at e2
  rw [e1, e2, Polynomial.coeff_map, Polynomial.coeff_map]
  exact this

/-! ## polynomials with regular coefficients -/

/-- polynomials over `ℂ(s,v,t)` with regular coefficients -/
def PO : Subring (Polynomial Ks) where
  carrier := {p | ∀ k, p.coeff k ∈ (Oreg : Subring Ks)}
  mul_mem' := fun {p q} hp hq k => by
    rw [Polynomial.coeff_mul]
    exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hp _) (hq _)
  one_mem' := fun k => by
    rw [Polynomial.coeff_one]; split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  add_mem' := fun {p q} hp hq k => by rw [Polynomial.coeff_add]; exact Subring.add_mem _ (hp k) (hq k)
  zero_mem' := fun k => by rw [Polynomial.coeff_zero]; exact Subring.zero_mem _
  neg_mem' := fun {p} hp k => by rw [Polynomial.coeff_neg]; exact Subring.neg_mem _ (hp k)

theorem det_mem_PO (M : Matrix n n (Polynomial Ks)) (h : ∀ i j, M i j ∈ (PO : Subring (Polynomial Ks))) :
    M.det ∈ (PO : Subring (Polynomial Ks)) := by
  rw [Matrix.det_apply]
  refine Subring.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  exact Subring.zsmul_mem _ (Subring.prod_mem _ fun i _ => h _ _) _

theorem C_mem_PO {f : Ks} (hf : f ∈ (Oreg : Subring Ks)) : Polynomial.C f ∈ (PO : Subring (Polynomial Ks)) :=
  fun k => by
    rw [Polynomial.coeff_C]; split_ifs
    · exact hf
    · exact Subring.zero_mem _

theorem X_mem_PO : (Polynomial.X : Polynomial Ks) ∈ (PO : Subring (Polynomial Ks)) := fun k => by
  rw [Polynomial.coeff_X]; split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

/-! ## the coefficient conditions -/

theorem prod_ite_one {R : Type*} [CommMonoid R] (d : n → Kv) (c : R) [DecidablePred fun j => d j = 1] :
    (∏ j, if d j = 1 then c else 1) = c ^ (Finset.univ.filter (fun j => d j = 1)).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem svE_ne : (svE : Ks) ≠ 0 := algs_ne (X_ne_zero _)

/-- `charpoly (g • B₀) = X^{n−2} (X − g)²` for `B₀` idempotent of rank two -/
theorem charpoly_idem (B0 : Matrix n n Kv) (hB : B0 * B0 = B0) (hrk : B0.rank = 2) (g : Kv) :
    (g • B0).charpoly = Polynomial.X ^ (Fintype.card n - 2) * (Polynomial.X - Polynomial.C g) ^ 2 := by
  classical
  obtain ⟨U, V, d, hUV, hd, h01, hcard⟩ := idem_diag B0 hB
  have e : V * (g • B0) * U = diagonal (g • d) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hd, ← diagonal_smul]
  rw [← charpoly_conj (g • B0) U V hUV, e, Matrix.charpoly_diagonal,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => d j = 1)]
  have h1 : ∏ x ∈ Finset.univ.filter (fun j => d j = 1), (Polynomial.X - Polynomial.C ((g • d) x)) =
      (Polynomial.X - Polynomial.C g) ^ 2 := by
    rw [Finset.prod_congr rfl (fun x hx => by
      rw [Pi.smul_apply, (Finset.mem_filter.1 hx).2, smul_eq_mul, mul_one]), Finset.prod_const, hcard, hrk]
  have h2 : ∏ x ∈ Finset.univ.filter (fun j => ¬ d j = 1), (Polynomial.X - Polynomial.C ((g • d) x)) =
      Polynomial.X ^ (Fintype.card n - 2) := by
    rw [Finset.prod_congr rfl (fun x hx => by
      rw [Pi.smul_apply, ((h01 x).resolve_right (Finset.mem_filter.1 hx).2), smul_eq_mul, mul_zero, map_zero,
        sub_zero]), Finset.prod_const]
    congr 1
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => d j = 1)
    rw [hcard, hrk, Finset.card_univ] at this
    omega
  rw [h1, h2, mul_comm]

/-- **the coefficient conditions of B3.14 (iii)** -/
theorem polar_coeffs (A : Matrix n n Ks) (B0 : Matrix n n Kv) (g : Kv) (hR : MReg ((svE : Ks) • A) (g • B0))
    (hB : B0 * B0 = B0) (hrk : B0.rank = 2) :
    (∀ i ≤ Fintype.card n, RegRed (svE ^ (Fintype.card n - i) * A.charpoly.coeff i)
      ((Polynomial.X ^ (Fintype.card n - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
        Polynomial Kv).coeff i)) ∧
    (∀ i, ∃ g', RegRed (svE ^ 2 * A.charpoly.coeff i) g') := by
  classical
  refine ⟨fun i hi => ?_, fun i => ?_⟩
  · rw [← charpoly_smul_coeff _ svE_ne A hi, ← charpoly_idem B0 hB hrk g]
    exact mreg_charpoly hR i
  · obtain ⟨U, V, d, hUV, hd, h01, hcard⟩ := idem_diag B0 hB
    set U' := U.map emb
    set V' := V.map emb
    have hUV' : U' * V' = 1 := by
      rw [← Matrix.map_mul, hUV, Matrix.map_one _ (map_zero _) (map_one _)]
    set A2 := V' * A * U'
    have hA2 : A2.charpoly = A.charpoly := charpoly_conj A U' V' hUV'
    -- `s A₂` is regular with reduction `diag(g d)`
    have hR2 : MReg ((svE : Ks) • A2) (diagonal (g • d)) := by
      have e1 : (svE : Ks) • A2 = V' * ((svE : Ks) • A) * U' := by
        simp only [A2, Matrix.mul_smul, Matrix.smul_mul]
      have e2 : diagonal (g • d) = V * (g • B0) * U := by
        rw [Matrix.mul_smul, Matrix.smul_mul, hd, ← diagonal_smul]
      rw [e1, e2]
      exact mreg_mul (mreg_mul (mreg_emb V) hR) (mreg_emb U)
    -- `Q = (s A₂ − G)/s`
    set G : Matrix n n Ks := (diagonal (g • d)).map emb
    have hQ : ∀ a b, ∃ q, RegRed (((svE : Ks) • A2 - G) a b / svE) q := fun a b =>
      regRed_div_s (by
        have h := regRed_sub (hR2 a b) (regRed_emb ((diagonal (g • d)) a b))
        rw [sub_self] at h
        exact h)
    -- the scaled characteristic matrix
    set Ds : Matrix n n (Polynomial Ks) := diagonal fun j => if d j = 1 then Polynomial.C svE else 1
    have hDs : Ds.det = Polynomial.C (svE ^ 2) := by
      rw [det_diagonal]
      have h1 := prod_ite_one (R := Polynomial Ks) d (Polynomial.C (svE : Ks))
      have h2 : (Finset.univ.filter (fun j => d j = 1)).card = 2 := by convert hcard.trans hrk
      rw [h2, ← Polynomial.C_pow] at h1
      convert h1
    have hmem : ∀ a b, (Ds * charmatrix A2) a b ∈ (PO : Subring (Polynomial Ks)) := by
      intro a b
      rw [diagonal_mul]
      have hA2ab : A2 a b = (svE : Ks)⁻¹ * G a b + ((svE : Ks) • A2 - G) a b / svE := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [svE_ne]
        ring
      obtain ⟨q, hq⟩ := hQ a b
      have hqm : ((svE : Ks) • A2 - G) a b / svE ∈ (Oreg : Subring Ks) := ⟨q, hq⟩
      have hGm : G a b ∈ (Oreg : Subring Ks) := ⟨_, regRed_emb _⟩
      have hsm : (svE : Ks) ∈ (Oreg : Subring Ks) := ⟨0, regRed_svE⟩
      by_cases hd1 : d a = 1
      · rw [if_pos hd1]
        have hsA : (svE : Ks) * A2 a b = G a b + svE * (((svE : Ks) • A2 - G) a b / svE) := by
          rw [hA2ab]; field_simp [svE_ne]
        have e : Polynomial.C svE * charmatrix A2 a b =
            Polynomial.C svE * (diagonal (fun _ => Polynomial.X) a b) - Polynomial.C (G a b) -
              Polynomial.C (svE * (((svE : Ks) • A2 - G) a b / svE)) := by
          rw [charmatrix, RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.scalar_apply, mul_sub, ← Polynomial.C_mul,
            hsA, Polynomial.C_add]
          ring
        rw [e]
        refine Subring.sub_mem _ (Subring.sub_mem _ (Subring.mul_mem _ (C_mem_PO hsm) ?_) (C_mem_PO hGm))
          (C_mem_PO (Subring.mul_mem _ hsm hqm))
        by_cases hab : a = b
        · subst hab; rw [diagonal_apply_eq]; exact X_mem_PO
        · rw [diagonal_apply_ne _ hab]; exact Subring.zero_mem _
      · rw [if_neg hd1, one_mul]
        have hG0 : G a b = 0 := by
          simp only [G, Matrix.map_apply, diagonal_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs with hab
          · subst hab; rw [(h01 a).resolve_right hd1, mul_zero, map_zero]
          · exact map_zero _
        have e : charmatrix A2 a b = diagonal (fun _ => Polynomial.X) a b -
            Polynomial.C (((svE : Ks) • A2 - G) a b / svE) := by
          rw [charmatrix, RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.scalar_apply, hA2ab, hG0, mul_zero,
            zero_add]
        rw [e]
        refine Subring.sub_mem _ ?_ (C_mem_PO hqm)
        by_cases hab : a = b
        · subst hab; rw [diagonal_apply_eq]; exact X_mem_PO
        · rw [diagonal_apply_ne _ hab]; exact Subring.zero_mem _
    have hdet := det_mem_PO _ hmem
    rw [det_mul, hDs] at hdet
    change Polynomial.C (svE ^ 2) * A2.charpoly ∈ _ at hdet
    obtain ⟨g', hg'⟩ := hdet i
    refine ⟨g', ?_⟩
    rw [Polynomial.coeff_C_mul] at hg'
    rw [← hA2]
    exact hg'

end S3.PB
