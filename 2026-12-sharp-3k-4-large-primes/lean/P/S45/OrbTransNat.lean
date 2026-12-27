import P.S45.OrbTransPhi

/-!
# S45/OrbTransNat — block (B3): `PhiR` is natural in the ring and equivariant under permutations of the indices
-/

open Matrix Polynomial

noncomputable section

namespace Circle

namespace S45

namespace OrbTrans

variable {m₁ m₂ m₃ : ℕ} {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

theorem ctr_map (f : R →+* S) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x : Idx m₁ m₂ m₃ → R) :
    (ctr τ x).map f = ctr (fun u v w => f (τ u v w)) (fun a => f (x a)) := by
  ext v w; simp [ctr, map_sum, map_mul]

theorem blk_map (f : R →+* S) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x : Idx m₁ m₂ m₃ → R)
    (J : Finset (Idx m₁ m₂ m₃)) :
    (blk τ x J).map f = blk (fun u v w => f (τ u v w)) (fun a => f (x a)) J := by
  ext a b; simp [blk, ctr, map_sum, map_mul]

theorem Aop_map (f : R →+* S) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x w : Idx m₁ m₂ m₃ → R)
    (J : Finset (Idx m₁ m₂ m₃)) :
    (Aop τ x w J).map f = Aop (fun u v w => f (τ u v w)) (fun a => f (x a)) (fun a => f (w a)) J := by
  unfold Aop
  rw [Matrix.map_mul, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, blk_map,
    blk_map]

theorem Pim_map (f : R →+* S) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x : Idx m₁ m₂ m₃ → R)
    (J : Finset (Idx m₁ m₂ m₃)) :
    (Pim τ x J).map f = Pim (fun u v w => f (τ u v w)) (fun a => f (x a)) J := by
  unfold Pim
  rw [Matrix.map_mul, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, blk_map]
  congr 1
  ext a v; simp [ctr, map_sum, map_mul]

theorem pencilPoly_map (f : R →+* S) (c : Fin n → R) (δ : R) (d : Fin n → ℕ) (s : Fin n) :
    (pencilPoly c δ d s).map f = pencilPoly (fun t => f (c t)) (f δ) d s := by
  simp [pencilPoly, Polynomial.map_prod]

theorem Psim_map (f : R →+* S) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x w : Idx m₁ m₂ m₃ → R)
    (c : Fin n → R) (d : Fin n → ℕ) (J : Finset (Idx m₁ m₂ m₃)) (s : Fin n) :
    (Psim τ x w c d J s).map f =
      Psim (fun u v w => f (τ u v w)) (fun a => f (x a)) (fun a => f (w a)) (fun t => f (c t)) d J s := by
  unfold Psim
  rw [Matrix.map_mul, Pim_map]
  congr 1
  have h := Polynomial.map_aeval_eq_aeval_map (φ := f) (ψ := (f.mapMatrix : Matrix J J R →+* Matrix J J S))
    (by ext r i j; simp [Matrix.algebraMap_matrix_apply]; split_ifs <;> simp)
    (pencilPoly c (blk τ x J).det d s) (Aop τ x w J)
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at h
  rw [h, pencilPoly_map, Aop_map, RingHom.map_det, RingHom.mapMatrix_apply, blk_map]

/-- **naturality** -/
theorem PhiR_map (f : R →+* S) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x w : Idx m₁ m₂ m₃ → R)
    (c : Fin n → R) (d : Fin n → ℕ) (J : Finset (Idx m₁ m₂ m₃)) (s : Fin n) (α β : Idx m₁ m₂ m₃) :
    f (PhiR τ x w c d J s α β) =
      PhiR (fun u v w => f (τ u v w)) (fun a => f (x a)) (fun a => f (w a)) (fun t => f (c t)) d J s α β := by
  unfold PhiR
  rw [← Psim_map, ← blk_map]
  simp [map_sum, map_mul]

theorem pencilPoly_perm (π : Equiv.Perm (Fin n)) (c : Fin n → R) (δ : R) (d : Fin n → ℕ) (hd : ∀ t, d (π t) = d t)
    (s : Fin n) : pencilPoly (fun t => c (π t)) δ d s = pencilPoly c δ d (π s) := by
  unfold pencilPoly
  refine Finset.prod_bij (fun t _ => π t) (fun t ht => ?_) (fun a _ b _ h => π.injective h) (fun t ht => ?_)
    (fun t _ => by rw [hd])
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht ⊢
    exact fun h => ht (π.injective h)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
    exact ⟨π.symm t, by simpa [Equiv.symm_apply_eq] using ht, by simp⟩

/-- **equivariance under a permutation of the indices preserving `d`** -/
theorem PhiR_perm (π : Equiv.Perm (Fin n)) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R)
    (x w : Idx m₁ m₂ m₃ → R) (c : Fin n → R) (d : Fin n → ℕ) (hd : ∀ t, d (π t) = d t)
    (J : Finset (Idx m₁ m₂ m₃)) (s : Fin n) (α β : Idx m₁ m₂ m₃) :
    PhiR τ x w (fun t => c (π t)) d J s α β = PhiR τ x w c d J (π s) α β := by
  unfold PhiR Psim
  rw [pencilPoly_perm π c _ d hd s]

end OrbTrans

end S45

end Circle
