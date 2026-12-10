import Mathlib.Basic.Real.Sign
import Renyi.VariationalKernel
import Renyi.GeneralCompression

/-! # Schatten powers of a Hermitian dilation

Functional calculus of the signed power on a Hermitian dilation gives the
rectangular Schatten gradient in its upper-right block, even at zero singular
values. Taking traces recovers the rectangular Gram moment and its real trace
pairing with a perturbation. -/
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Renyi.DilationPower
open Matrix RenyiAntinorm Renyi.GeneralCompression Renyi.VariationalKernel
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {r s : Type*}

def dilation (X : Matrix r s ℂ) : Matrix (r ⊕ s) (r ⊕ s) ℂ := fromBlocks 0 X Xᴴ 0

theorem dilation_isHermitian (X : Matrix r s ℂ) : (dilation X).IsHermitian := by
  change (dilation X)ᴴ = dilation X
  simp [dilation, fromBlocks_conjTranspose]

theorem dilation_add_smul (X E : Matrix r s ℂ) (a : ℝ) :
    dilation (X+a • E) = dilation X + a • dilation E := by
  simp [dilation, fromBlocks_smul, fromBlocks_add, conjTranspose_add, conjTranspose_smul]

variable [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

private theorem dilation_sq (X : Matrix r s ℂ) :
    (dilation X)^2 = fromBlocks (X*Xᴴ) 0 0 (Xᴴ*X) := by
  simp [dilation, pow_two, fromBlocks_multiply]

/-- An even function of the dilation that depends on the square is the direct
sum of the corresponding two Gram functions. -/
theorem cfc_square_dilation (X : Matrix r s ℂ) (p : ℝ) :
    cfc (fun x : ℝ => (x^2)^p) (dilation X) =
      fromBlocks ((X*Xᴴ)^p) 0 0 ((Xᴴ*X)^p) := by
  have hs : IsSelfAdjoint (dilation X) := dilation_isHermitian X
  rw [cfc_comp_pow (fun x : ℝ => x^p) 2 (dilation X)
      ((Set.toFinite _).continuousOn _) hs, dilation_sq,
    QubitAdditivity.BetaBlocks.cfc_diagonal _ _ (posSemidef_self_mul_conjTranspose X).1
      (posSemidef_conjTranspose_mul_self X).1,
    ← CFC.rpow_eq_cfc_real (posSemidef_self_mul_conjTranspose X).nonneg,
    ← CFC.rpow_eq_cfc_real (posSemidef_conjTranspose_mul_self X).nonneg]

private theorem scalar_even (x p : ℝ) : |x|^(2*p) = (x^2)^p := by
  rw [Real.rpow_mul (abs_nonneg x), Real.rpow_two, sq_abs]

private theorem scalar_odd (x p : ℝ) :
    Real.sign x * |x|^(2*p-1) = x * (x^2)^(p-1) := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := (abs_pos.mpr hx).ne'
  have hsign : Real.sign x * |x| = x := by
    rcases lt_or_gt_of_ne hx with h | h
    · simp [Real.sign_of_neg h, abs_of_neg h]
    · simp [Real.sign_of_pos h, abs_of_pos h]
  rw [show 2*p-1 = 2*(p-1)+1 by ring, Real.rpow_add_one hn, scalar_even, mul_comm _ |x|,
    ← mul_assoc, hsign]

omit [DecidableEq r] [DecidableEq s] in
private theorem trace_blocks (A : Matrix r r ℂ) (B : Matrix s s ℂ) :
    (fromBlocks A 0 0 B).trace = A.trace+B.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

/-- The even dilation trace is twice the mass used in triangular compression.
This equality applies also at zero singular values and to empty dimensions. -/
theorem trace_absPower_dilation (X : Matrix r s ℂ) {p : ℝ} (hp : p ≠ 0) :
    (cfc (fun x : ℝ => |x|^(2*p)) (dilation X)).trace.re = 2*gramMass p X := by
  rw [show (fun x : ℝ => |x|^(2*p)) = (fun x : ℝ => (x^2)^p) from funext (fun x => scalar_even x p),
    cfc_square_dilation, trace_blocks, Complex.add_re]
  have hl : trPower p (X*Xᴴ) = trPower p (Xᴴ*X) := by
    rw [trPower_eq_sum_eigenvalues _ (posSemidef_self_mul_conjTranspose X),
      trPower_eq_sum_eigenvalues _ (posSemidef_conjTranspose_mul_self X)]
    exact PureOutput.complementary_moment X hp
  change trPower p (X*Xᴴ) + trPower p (Xᴴ*X) = 2*trPower p (X*Xᴴ)
  rw [← hl, two_mul]

/-- The full signed-power matrix is the Hermitian dilation of the
rectangular Schatten gradient. -/
theorem cfc_signedPower_dilation (X : Matrix r s ℂ) (p : ℝ) :
    cfc (fun x : ℝ => Real.sign x * |x|^(2*p-1)) (dilation X) = dilation (slope X p) := by
  let f := fun x : ℝ => Real.sign x * |x|^(2*p-1)
  have hf : f = fun x : ℝ => x * (x^2)^(p-1) := funext (fun x => scalar_odd x p)
  have he : cfc f (dilation X) = fromBlocks 0 (slope X p) (Xᴴ*(X*Xᴴ)^(p-1)) 0 := by
    rw [hf, cfc_mul (fun x : ℝ => x) (fun x : ℝ => (x^2)^(p-1)) (dilation X)
      continuousOn_id ((Set.toFinite _).continuousOn _), cfc_id' ℝ _ (show IsSelfAdjoint _ from dilation_isHermitian X),
      cfc_square_dilation]
    simp [dilation, VariationalKernel.slope, fromBlocks_multiply]
  have hh : (cfc f (dilation X)).IsHermitian := cfc_predicate f (dilation X)
  rw [he] at hh
  have hb := congrArg Matrix.toBlocks₂₁ hh.eq
  simp only [fromBlocks_conjTranspose, toBlocks_fromBlocks₂₁] at hb
  rw [show (fun x : ℝ => Real.sign x * |x|^(2*p-1)) = f from rfl, he, ← hb]
  rfl

omit [DecidableEq r] [DecidableEq s] in
theorem trace_dilation_pair (X E : Matrix r s ℂ) :
    (dilation X * dilation E).trace.re = 2*(Xᴴ * E).trace.re := by
  have he : (dilation X * dilation E).trace = (X*Eᴴ).trace + (Xᴴ*E).trace := by
    simp [dilation, fromBlocks_multiply, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have hh : (X*Eᴴ).trace.re = (Xᴴ*E).trace.re := by
    rw [Matrix.trace_mul_comm X Eᴴ, ← conjTranspose_conjTranspose X, ← conjTranspose_mul, trace_conjTranspose]
    simp
  rw [he, Complex.add_re, hh, two_mul]

/-- The signed-power trace pairing on the Hermitian dilation is twice the
real Hilbert–Schmidt pairing used by the variational equations. -/
theorem trace_signedPower_dilation (X E : Matrix r s ℂ) (p : ℝ) :
    (cfc (fun x : ℝ => Real.sign x * |x|^(2*p-1)) (dilation X) * dilation E).trace.re =
      2*((slope X p)ᴴ*E).trace.re := by
  rw [cfc_signedPower_dilation, trace_dilation_pair]

/-- Trace identity in the derivative convention
`f′(x) = (2*p) * |x|^(2*p-2) * x`. -/
theorem trace_derivative_dilation (X E : Matrix r s ℂ) (p : ℝ) :
    (cfc (fun x : ℝ => (2*p)*|x|^(2*p-2)*x) (dilation X) * dilation E).trace.re =
      2*((2*p)*((slope X p)ᴴ*E).trace.re) := by
  let f := fun x : ℝ => Real.sign x * |x|^(2*p-1)
  have he : (fun x : ℝ => (2*p)*|x|^(2*p-2)*x) = fun x : ℝ => (2*p)*f x := by
    funext x
    rw [show f x = x*(x^2)^(p-1) from scalar_odd x p,
      show 2*p-2=2*(p-1) by ring, scalar_even]
    ring
  rw [he, cfc_const_mul (2*p) f _ ((Set.toFinite _).continuousOn _),
    Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, show (cfc f (dilation X)*dilation E).trace.re = _
      from trace_signedPower_dilation X E p]
  ring

end Renyi.DilationPower
