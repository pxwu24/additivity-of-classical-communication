import Renyi.HalfBranchBound
import Renyi.TriangularBranches
import Renyi.ScalarTriangle

/-! # Determinant comparison for the scalar compression of a Schmidt branch

The Hilbert–Schmidt sizes of the three occupied Kraus blocks define a scalar
triangular coefficient matrix. Its left Gram is a normalized qubit state. Its
determinant dominates the smaller determinant of the two qubit Gram matrices.
No Rényi order or Schatten norm compression hypothesis enters this estimate. -/

noncomputable section
namespace Renyi.BranchDeterminant

open Matrix RenyiChannels Renyi.PureOutput Renyi.HalfOrder Renyi.HalfBranchBound
open scoped Matrix ComplexOrder BigOperators

/-- Scalar triangular compression using the Hilbert–Schmidt size of each block. -/
def hsCompression {m n : Type*} [Fintype m] [Fintype n] (L M N : Matrix m n ℂ) : ScalarTriangle.Mat :=
  ScalarTriangle.triangle (coefficientSize L) (coefficientSize M) (coefficientSize N)

/-- Both elementary Gram invariants, without a normalization assumption. -/
theorem scalar_gram_invariants (x y z : ℝ) :
    let H := ScalarTriangle.triangle x y z
    (H * Hᴴ).trace = ((x^2+y^2+z^2 : ℝ) : ℂ) ∧ (H * Hᴴ).det.re = x^2*z^2 := by
  dsimp only
  constructor
  · simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    simp [ScalarTriangle.triangle, pow_two, add_assoc]
  · rw [Matrix.det_mul, Matrix.det_conjTranspose]
    simp [ScalarTriangle.triangle, Matrix.det_fin_two_of, Complex.mul_re, pow_two]
    ring

private theorem triangular_mass (T : ScalarTriangle.Mat) (hT : T 0 1 = 0)
    (ht : (T*Tᴴ).trace = 1) : ‖T 0 0‖^2 + ‖T 1 0‖^2 + ‖T 1 1‖^2 = 1 := by
  simpa [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    hT, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, add_assoc] using congrArg Complex.re ht

/-- The estimate for an already-triangular pair, in the Kraus-block notation
used for the joint channel output. Zero Schmidt weights are allowed. -/
theorem triangular_hsCompression_trace_det {J P : Basis} (D : Channel J P)
    (T S : ScalarTriangle.Mat) (Y : Matrix (Fin 2) J.ι ℂ) (w : Fin 2 → ℝ)
    (hY : Y * Yᴴ = diagonal (fun i => (w i : ℂ))) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hT : T 0 1 = 0) (hS : S 0 1 = 0) (ht : (T*Tᴴ).trace = 1) (hs : (S*Sᴴ).trace = 1) :
    let K := fun i j => T i j • coefficient D (Y 0) + S i j • coefficient D (Y 1)
    let H := hsCompression (K 0 0) (K 1 0) (K 1 1)
    (H * Hᴴ).trace = 1 ∧ min (‖T.det‖^2) (‖S.det‖^2) ≤ (H * Hᴴ).det.re := by
  let K := fun i j => T i j • coefficient D (Y 0) + S i j • coefficient D (Y 1)
  let a := coefficientSize (K 0 0)
  let b := coefficientSize (K 1 0)
  let c := coefficientSize (K 1 1)
  let H := ScalarTriangle.triangle a b c
  change (H*Hᴴ).trace = 1 ∧ min (‖T.det‖^2) (‖S.det‖^2) ≤ (H*Hᴴ).det.re
  have entry (i j : Fin 2) : coefficientSize (K i j)^2 = w 0 * ‖T i j‖^2 + w 1 * ‖S i j‖^2 := by
    simpa only [K, coefficient_combine] using
      coefficientSize_orthogonal_pair D Y w hY (T i j) (S i j)
  have ha : a^2 = _ := entry 0 0
  have hb : b^2 = _ := entry 1 0
  have hc : c^2 = _ := entry 1 1
  have hw' : w 0 + w 1 = 1 := by simpa only [Fin.sum_univ_two] using hsum
  have hsum' : a^2 + b^2 + c^2 = 1 := by
    rw [ha, hb, hc]
    calc
      _ = w 0 * (‖T 0 0‖^2 + ‖T 1 0‖^2 + ‖T 1 1‖^2) +
          w 1 * (‖S 0 0‖^2 + ‖S 1 0‖^2 + ‖S 1 1‖^2) := by ring
      _ = 1 := by rw [triangular_mass T hT ht, triangular_mass S hS hs, mul_one, mul_one, hw']
  let δ := min ‖T.det‖ ‖S.det‖
  have hδ : 0 ≤ δ := le_min (norm_nonneg _) (norm_nonneg _)
  have hδsq : δ^2 = min (‖T.det‖^2) (‖S.det‖^2) := by
    rcases le_total ‖T.det‖ ‖S.det‖ with h | h
    · rw [min_eq_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h)]
      simp [δ, min_eq_left h]
    · rw [min_eq_right ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h)]
      simp [δ, min_eq_right h]
  have hd := SplitPlanes.branch_determinant (w 0) (w 1) ‖T 0 0‖ ‖S 0 0‖ ‖T 1 1‖ ‖S 1 1‖ δ
    (hw 0) (hw 1) hw' hδ
    (by simpa only [Matrix.det_fin_two, hT, zero_mul, sub_zero, norm_mul] using
      (show δ ≤ ‖T.det‖ from min_le_left _ _))
    (by simpa only [Matrix.det_fin_two, hS, zero_mul, sub_zero, norm_mul] using
      (show δ ≤ ‖S.det‖ from min_le_right _ _))
  obtain ⟨htr, hdet⟩ := scalar_gram_invariants a b c
  exact ⟨htr.trans (by rw [hsum']; rfl), by rw [hdet, ← hδsq, ha, hc]; exact hd⟩

/-- The scalar Gram after simultaneous qubit rotations, with the right hand
bound expressed using the original pair before either basis change. -/
theorem rotated_hsCompression_trace_det {J P : Basis} (D : Channel J P)
    {T S : ScalarTriangle.Mat} (R : TriangularBranches.Rotations T S)
    (Y : Matrix (Fin 2) J.ι ℂ) (w : Fin 2 → ℝ)
    (hY : Y * Yᴴ = diagonal (fun i => (w i : ℂ))) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (ht : (T*Tᴴ).trace = 1) (hs : (S*Sᴴ).trace = 1) :
    let K := fun i j => R.block i j (coefficient D (Y 0)) (coefficient D (Y 1))
    let H := hsCompression (K 0 0) (K 1 0) (K 1 1)
    (H*Hᴴ).trace = 1 ∧ min (‖T.det‖^2) (‖S.det‖^2) ≤ (H*Hᴴ).det.re := by
  simpa only [R.rotate_det_norm, TriangularBranches.Rotations.block] using
    triangular_hsCompression_trace_det D (R.rotate T) (R.rotate S) Y w hY hw hsum
      R.zero_first R.zero_second ((R.rotate_gram_trace T).trans ht) ((R.rotate_gram_trace S).trans hs)

end Renyi.BranchDeterminant
