import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Klein's trace inequality for arbitrary finite Hermitian matrices

Squared absolute overlaps of the two orthonormal eigenbases form a doubly
stochastic matrix. Averaging the scalar tangent inequality against those
overlaps gives the supporting trace functional at the first matrix.
-/

noncomputable section
namespace Renyi.HermitianKlein

open Matrix
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem trace_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).trace.re = ∑ i, f (hA.eigenvalues i) := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal, Function.comp_apply,
    Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]

private theorem same_basis {A : Matrix n n ℂ} (hA : A.IsHermitian) (g : ℝ → ℝ) :
    hA.cfc g * A = hA.cfc (fun x => g x * x) := by
  unfold Matrix.IsHermitian.cfc
  conv_lhs => arg 2; rw [hA.spectral_theorem]
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext x
  simp

private theorem diagonal_entry (V : Matrix n n ℂ) (b : n → ℝ) (i : n) :
    ((V * diagonal (fun j => (b j : ℂ)) * Vᴴ) i i).re = ∑ j, ‖V i j‖ ^ 2 * b j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_right_comm]
  simp [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

private theorem mixed_trace (U V : Matrix n n ℂ) (g b : n → ℝ) :
    ((U * diagonal (fun i => (g i : ℂ)) * Uᴴ) *
        (V * diagonal (fun j => (b j : ℂ)) * Vᴴ)).trace.re =
      ∑ i, g i * ∑ j, ‖(Uᴴ * V) i j‖ ^ 2 * b j := by
  have hrot : ((U * diagonal (fun i => (g i : ℂ)) * Uᴴ) *
        (V * diagonal (fun j => (b j : ℂ)) * Vᴴ)).trace =
      (diagonal (fun i => (g i : ℂ)) *
        ((Uᴴ*V) * diagonal (fun j => (b j : ℂ)) * (Uᴴ*V)ᴴ)).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm U]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hrot]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, diagonal_entry]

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

private theorem transport (W : Matrix.unitaryGroup n ℂ) (a b : n → ℝ) (f g : ℝ → ℝ)
    (hh : ∀ x y, f x + g x * (y-x) ≤ f y) :
    (∑ i, f (a i)) + ((∑ i, g (a i) * ∑ j, ‖W.val i j‖^2 * b j) -
      ∑ i, g (a i) * a i) ≤ ∑ j, f (b j) := by
  let t (i j : n) := ‖W.val i j‖^2
  have row (i : n) : ∑ j, t i j = 1 := row_weights W i
  have col (j : n) : ∑ i, t i j = 1 := col_weights W j
  have each (i : n) :
      f (a i) + (g (a i) * (∑ j, t i j * b j) - g (a i)*a i) ≤ ∑ j, t i j * f (b j) := by
    calc
      _ = ∑ j, t i j * (f (a i) + g (a i)*(b j - a i)) := by
        simp_rw [mul_sub, mul_add, mul_sub]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, row, one_mul, ← Finset.sum_mul, row, one_mul]
        simp only [mul_left_comm (g (a i)) (t i _), Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hh _ _) (sq_nonneg _)
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => each i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
  rw [Finset.sum_comm (f := fun i j => t i j * f (b j))] at h
  simpa only [← Finset.sum_mul, col, one_mul] using h

/-- Klein's trace inequality in spectral functional calculus. The scalar
function g may select any supporting subgradient of f. -/
theorem trace_tangent {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f g : ℝ → ℝ) (htan : ∀ x y : ℝ, g x * (y-x) ≤ f y - f x) :
    ((hA.cfc g) * (B-A)).trace.re ≤ (hB.cfc f).trace.re - (hA.cfc f).trace.re := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let W : Matrix.unitaryGroup n ℂ := star U * V
  have hcross : ((hA.cfc g) * B).trace.re =
      ∑ i, g (hA.eigenvalues i) * ∑ j, ‖W.val i j‖^2 * hB.eigenvalues j := by
    conv_lhs => arg 1; arg 1; arg 2; rw [hB.spectral_theorem]
    exact mixed_trace U.val V.val (fun i => g (hA.eigenvalues i)) hB.eigenvalues
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hcross, same_basis hA g,
    trace_cfc, trace_cfc, trace_cfc]
  have h := transport W hA.eigenvalues hB.eigenvalues f g (fun x y => by linarith [htan x y])
  linarith

/-- Global CFC version, with the supporting affine functional on the left. -/
theorem support_le {h g : ℝ → ℝ} (hh : ∀ a b, h a + g a * (b-a) ≤ h b)
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (cfc h A).trace.re + ((cfc g A) * (B-A)).trace.re ≤ (cfc h B).trace.re := by
  rw [hA.cfc_eq, hA.cfc_eq, hB.cfc_eq]
  linarith [trace_tangent hA hB h g (fun x y => by linarith [hh x y])]

/-- A differentiable convex scalar function gives the supporting functional
with slope g at every Hermitian matrix, including matrices with zero or
repeated eigenvalues. -/
theorem support_le_of_convex {f g : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasDerivAt f (g x) x)
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (cfc f A).trace.re + ((cfc g A) * (B-A)).trace.re ≤ (cfc f B).trace.re := by
  apply support_le _ A B hA hB
  intro a b
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hs := hf.le_slope_of_hasDerivAt (Set.mem_univ a) (Set.mem_univ b) hab (hg a)
    rw [slope_def_field] at hs
    linarith [(le_div_iff₀ (sub_pos.mpr hab)).mp hs]
  · simp
  · have hs := hf.slope_le_of_hasDerivAt (Set.mem_univ b) (Set.mem_univ a) hba (hg a)
    rw [slope_def_field] at hs
    linarith [(div_le_iff₀ (sub_pos.mpr hba)).mp hs]

end Renyi.HermitianKlein
