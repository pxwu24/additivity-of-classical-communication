import Renyi.GeneralCompression
import Renyi.BlockAlgebra

/-! Passing from square compression to all rectangular block shapes by
independent row and column isometries. -/
noncomputable section
namespace Renyi.SquarePadding
open Matrix Renyi.GeneralCompression RenyiAntinorm
open scoped Matrix MatrixOrder ComplexOrder

private theorem gramNorm_embed {r t i k : Type*} [Fintype r] [Fintype t] [Fintype i] [Fintype k]
    [DecidableEq r] [DecidableEq t] [DecidableEq i] [DecidableEq k]
    {p : ℝ} (hp : p ≠ 0) (B : Matrix r t ℂ) (P : Matrix i r ℂ) (Q : Matrix k t ℂ)
    (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) : gramNorm p (P * B * Qᴴ) = gramNorm p B := by
  have h := BlockAlgebra.trace_gram_rpow_isometric_sandwich Bᴴ Q P hQ hP hp
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at h
  have eq : (P * B * Qᴴ) * (P * B * Qᴴ)ᴴ = (Q * Bᴴ * Pᴴ)ᴴ * (Q * Bᴴ * Pᴴ) := by
    simp [Matrix.mul_assoc]
  unfold gramNorm gramMass trPower
  rw [eq]
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
    congrArg (fun z : ℂ => z.re ^ (2*p)⁻¹) h

private theorem diag_iso {r s i j : Type*} [Fintype r] [Fintype s] [Fintype i] [Fintype j]
    [DecidableEq r] [DecidableEq s] (A : Matrix i r ℂ) (B : Matrix j s ℂ)
    (hA : Aᴴ*A=1) (hB : Bᴴ*B=1) : (fromBlocks A 0 0 B)ᴴ * fromBlocks A 0 0 B = 1 := by
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, hA, hB, fromBlocks_one]

/-- Any theorem on square matrices of the indicated common enlarged size
implies the same upper comparison for an arbitrary rectangular block shape. -/
theorem rectangular_upper_of_square {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u] {p : ℝ} (hp : p ≠ 0)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ)
    (hsq : let n := (r ⊕ s) ⊕ (t ⊕ u)
      ∀ X Y Z : Matrix n n ℂ, UpperCompressionAt p X Y Z) : UpperCompressionAt p L M N := by
  let n := (r ⊕ s) ⊕ (t ⊕ u)
  let I : Matrix n n ℂ := 1
  let A := I.submatrix id (Sum.inl ∘ Sum.inl : r → n)
  let B := I.submatrix id (Sum.inl ∘ Sum.inr : s → n)
  let C := I.submatrix id (Sum.inr ∘ Sum.inl : t → n)
  let D := I.submatrix id (Sum.inr ∘ Sum.inr : u → n)
  have hA : Aᴴ * A = 1 := Matrix.submatrix_one_id_right_isometry (Sum.inl_injective.comp Sum.inl_injective)
  have hB : Bᴴ * B = 1 := Matrix.submatrix_one_id_right_isometry (Sum.inl_injective.comp Sum.inr_injective)
  have hC : Cᴴ * C = 1 := Matrix.submatrix_one_id_right_isometry (Sum.inr_injective.comp Sum.inl_injective)
  have hD : Dᴴ * D = 1 := Matrix.submatrix_one_id_right_isometry (Sum.inr_injective.comp Sum.inr_injective)
  have hh := hsq (A*L*Cᴴ) (B*M*Cᴴ) (B*N*Dᴴ)
  have heq : fromBlocks (A*L*Cᴴ) 0 (B*M*Cᴴ) (B*N*Dᴴ) =
      fromBlocks A 0 0 B * fromBlocks L 0 M N * (fromBlocks C 0 0 D)ᴴ := by
    simp [fromBlocks_multiply,fromBlocks_conjTranspose]
  unfold UpperCompressionAt normTriangle at hh ⊢
  simpa only [heq, gramNorm_embed hp _ _ _ hA hC, gramNorm_embed hp _ _ _ hB hC,
    gramNorm_embed hp _ _ _ hB hD, gramNorm_embed hp _ _ _ (diag_iso _ _ hA hB) (diag_iso _ _ hC hD)] using hh

end Renyi.SquarePadding
