import Renyi.BlockAlgebra
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # Schatten-four norm compression of rectangular block triangles

The fourth power of the norm expands into three diagonal fourth powers and two
Hilbert–Schmidt pairings of Gram matrices. Cauchy–Schwarz bounds each pairing
by the corresponding product in the scalar triangle.
-/

namespace Renyi.FourthCompression

open Matrix
open scoped Matrix

noncomputable section

variable {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]

/-- The fourth Schatten moment, given by the trace of the squared Gram matrix. -/
def fourthMass (X : Matrix r t ℂ) : ℝ := ((Xᴴ * X) * (Xᴴ * X)).trace.re

/-- Schatten norm at order four. -/
def schattenFour (X : Matrix r t ℂ) : ℝ := √(√(fourthMass X))

private theorem fourthMass_nonneg (X : Matrix r t ℂ) : 0 ≤ fourthMass X := by
  have h := BlockAlgebra.trace_adjoint_mul_eq_hsMass (Xᴴ * X)
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at h
  rw [fourthMass, h, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem hilbertSchmidt_bound (A B : Matrix r t ℂ) :
    (Aᴴ * B).trace.re ≤
      √(BlockAlgebra.hsMass A) * √(BlockAlgebra.hsMass B) := by
  classical
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (t × r))
    (fun x => ‖A x.2 x.1‖) (fun x => ‖B x.2 x.1‖)
  simp only [Fintype.sum_prod_type, ← Complex.normSq_eq_norm_sq] at h
  calc
    _ = ∑ j, ∑ i, (star (A i j) * B i j).re := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ ≤ ∑ j, ∑ i, ‖A i j‖ * ‖B i j‖ := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      simpa only [norm_mul, norm_star] using Complex.re_le_norm (star (A i j) * B i j)
    _ ≤ _ := by
      have swap (X : Matrix r t ℂ) :
          (∑ j, ∑ i, Complex.normSq (X i j)) = BlockAlgebra.hsMass X := Finset.sum_comm
      simpa only [swap] using h

private theorem bound_hermitian (A B : Matrix t t ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (A * B).trace.re ≤ √((A * A).trace.re) * √((B * B).trace.re) := by
  have h := hilbertSchmidt_bound A B
  have h₁ := congrArg Complex.re (BlockAlgebra.trace_adjoint_mul_eq_hsMass A)
  have h₂ := congrArg Complex.re (BlockAlgebra.trace_adjoint_mul_eq_hsMass B)
  simp only [hA, hB, Complex.ofReal_re] at h h₁ h₂
  rwa [← h₁, ← h₂] at h

private theorem cross_rotate (A : Matrix r s ℂ) (B : Matrix r t ℂ) :
    ((Aᴴ * B) * (Bᴴ * A)).trace = ((A * Aᴴ) * (B * Bᴴ)).trace := by
  calc
    _ = (Aᴴ * (B * Bᴴ * A)).trace := by simp only [Matrix.mul_assoc]
    _ = ((B * Bᴴ * A) * Aᴴ).trace := Matrix.trace_mul_comm _ _
    _ = ((B * Bᴴ) * (A * Aᴴ)).trace := by rw [Matrix.mul_assoc]
    _ = _ := Matrix.trace_mul_comm _ _

private theorem trace_blocks (A : Matrix s s ℂ) (B : Matrix s t ℂ)
    (C : Matrix t s ℂ) (D : Matrix t t ℂ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

/-- The exact trace expansion, before applying Cauchy–Schwarz to its two overlaps. -/
theorem fourthMass_triangle (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) :
    fourthMass (Matrix.fromBlocks L 0 M N) =
      fourthMass L + fourthMass M + fourthMass N +
        2 * (((Lᴴ * L) * (Mᴴ * M)).trace.re + ((M * Mᴴ) * (N * Nᴴ)).trace.re) := by
  simp only [fourthMass, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, trace_blocks, Matrix.mul_add,
    Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  rw [Matrix.trace_mul_comm (Mᴴ * M) (Lᴴ * L), Matrix.trace_mul_comm (Nᴴ * M) (Mᴴ * N),
    cross_rotate M N]
  ring

private theorem fourthMass_scalar (a b c : ℝ) :
    fourthMass (!![(a : ℂ), 0; (b : ℂ), (c : ℂ)] : BlockAlgebra.Mat₂) =
      a ^ 4 + b ^ 4 + c ^ 4 + 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2) := by
  simp [fourthMass, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.add_re, Complex.mul_re, Complex.mul_im]
  ring

private theorem schattenFour_sq (A : Matrix s t ℂ) :
    schattenFour A ^ 2 = √(fourthMass A) := Real.sq_sqrt (Real.sqrt_nonneg _)

private theorem schattenFour_pow_four (A : Matrix s t ℂ) :
    schattenFour A ^ 4 = fourthMass A := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, schattenFour_sq,
      Real.sq_sqrt (fourthMass_nonneg A)]

/-- Upper triangular norm compression at order four for arbitrary compatible
rectangular complex blocks, including singular blocks. -/
theorem schattenFour_triangle_compression
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) :
    schattenFour (Matrix.fromBlocks L 0 M N) ≤
      schattenFour (!![(schattenFour L : ℂ), 0;
        (schattenFour M : ℂ), (schattenFour N : ℂ)] : BlockAlgebra.Mat₂) := by
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_sqrt
  rw [fourthMass_triangle, fourthMass_scalar]
  simp only [schattenFour_pow_four, schattenFour_sq]
  have h₁ := bound_hermitian (Lᴴ * L) (Mᴴ * M) (by simp) (by simp)
  have h₂ := bound_hermitian (M * Mᴴ) (N * Nᴴ) (by simp) (by simp)
  rw [← cross_rotate M M, ← cross_rotate N N] at h₂
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 2)) _

end

end Renyi.FourthCompression
