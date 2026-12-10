import Renyi.DilationPower
import Renyi.HermitianTrace
import Renyi.Variational

/-! # Directional derivative of a rectangular Schatten power sum

The Hermitian dilation transfers the derivative of the scalar function
`x ↦ |x|^(2p)` to an arbitrary rectangular matrix. No full-rank hypothesis
is necessary. -/
noncomputable section
namespace Renyi.SchattenDifferential
open Matrix Renyi.GeneralCompression Renyi.DilationPower Renyi.Variational Renyi.VariationalKernel
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- For any finite rectangular matrix, the directional derivative of its
Schatten `2p`-power sum is `(2p) Re Tr ((slope X p)ᴴ E)` throughout `p>1/2`. -/
theorem hasMassDerivative {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]
    {p : ℝ} (hp : 1/2 < p) (X : Matrix r s ℂ) : HasMassDerivative p X := by
  intro E
  have hp₀ : p ≠ 0 := by linarith
  have hq : 1 < 2*p := by linarith
  have dh := HermitianTrace.hasDerivAt_trace_abs_rpow hq (dilation X) (dilation E)
    (dilation_isHermitian X) (dilation_isHermitian E)
  simp only [← dilation_add_smul, trace_absPower_dilation _ hp₀, trace_derivative_dilation] at dh
  convert! dh.div_const 2 using 1
  · funext t
    ring
  · unfold tracePair
    ring

end Renyi.SchattenDifferential
