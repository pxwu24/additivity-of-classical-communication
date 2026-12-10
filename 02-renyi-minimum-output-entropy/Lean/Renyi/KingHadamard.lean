import Renyi.HermitianKlein
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace Renyi.KingHadamard
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem diagonal_entry (V : Matrix n n ℂ) (b : n → ℝ) (i : n) :
    ((V * diagonal (fun j => (b j : ℂ)) * Vᴴ) i i).re = ∑ j, ‖V i j‖ ^ 2 * b j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_right_comm]
  simp [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

private theorem row_weights (W : Matrix.unitaryGroup n ℂ) (i : n) : ∑ j, ‖W.val i j‖^2 = 1 := by
  have h : W.val * W.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp W.prop
  have hrow := congrArg (fun X : Matrix n n ℂ => (X i i).re) h
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow] using hrow

private theorem col_weights (W : Matrix.unitaryGroup n ℂ) (j : n) : ∑ i, ‖W.val i j‖^2 = 1 := by
  have h : W.valᴴ * W.val = 1 := Matrix.mem_unitaryGroup_iff'.mp W.prop
  have hcol := congrArg (fun X : Matrix n n ℂ => (X j j).re) h
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow] using hcol

/-- Hadamard's determinant inequality in the logarithmic form for definite Hermitian matrices. -/
theorem logdet_le_sum {A : Matrix n n ℂ} (h : A.PosDef) :
    Real.log A.det.re ≤ ∑ i, Real.log (A i i).re := by
  let U := h.isHermitian.eigenvectorUnitary
  let e := h.isHermitian.eigenvalues
  have hd : A.det.re = ∏ i, e i := by
    rw [h.isHermitian.det_eq_prod_eigenvalues]; change (∏ i, (e i : ℂ)).re = _; rw [← Complex.ofReal_prod]; rfl
  rw [hd,Real.log_prod (fun i _ => (h.eigenvalues_pos i).ne')]
  have hdiag (i : n) : (A i i).re = ∑ j, ‖U.val i j‖^2 * e j := by
    have hs := h.isHermitian.spectral_theorem
    calc
      _ = _ := congrArg (fun X : Matrix n n ℂ => (X i i).re) hs
      _ = _ := diagonal_entry _ _ _
  calc
    _ = ∑ i, ∑ j, ‖U.val i j‖^2 * Real.log (e j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [←Finset.sum_mul,col_weights,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [hdiag]
      exact strictConcaveOn_log_Ioi.concaveOn.le_map_sum
        (fun j _ => sq_nonneg _) (row_weights U i) (fun j _ => h.eigenvalues_pos j)

end Renyi.KingHadamard
