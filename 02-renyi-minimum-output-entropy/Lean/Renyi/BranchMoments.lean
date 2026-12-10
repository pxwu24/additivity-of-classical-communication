import Renyi.CoefficientFrames
import Renyi.GeneralCompression
import Renyi.TriangularBranches

/-! # Left Gram moments of a rotated Schmidt branch -/

noncomputable section
namespace Renyi.BranchMoments

open Matrix RenyiAntinorm Renyi.PureOutput Renyi.CoefficientFrames Renyi.GeneralCompression
open scoped Matrix MatrixOrder Kronecker ComplexOrder

private theorem right_gram {k f : Type*} [Fintype k] [Fintype f] [DecidableEq k] [DecidableEq f]
    (Z : Matrix k f ℂ) {p : ℝ} (hp : p ≠ 0) :
    trPower p (Z*Zᴴ) = trPower p (Zᴴ*Z) := by
  rw [trPower_eq_sum_eigenvalues _ (posSemidef_self_mul_conjTranspose Z),
    trPower_eq_sum_eigenvalues _ (posSemidef_conjTranspose_mul_self Z)]
  exact complementary_moment Z hp

/-- The trace power of the output-side Gram is preserved by the simultaneous
qubit rotations and the reindexing into the three-block triangle. -/
theorem trPower_jointOutput_eq_gramMass_triangle {k f : Type*}
    [Fintype k] [Fintype f] [DecidableEq k] [DecidableEq f]
    {T S : ScalarTriangle.Mat} (R : TriangularBranches.Rotations T S)
    (C D : Matrix k f ℂ) {p : ℝ} (hp : p ≠ 0) :
    trPower p (jointOutput T S C D) = gramMass p (R.triangle C D) := by
  let Z := T ⊗ₖ C + S ⊗ₖ D
  change trPower p (Z * Zᴴ) = trPower p (R.triangle C D * (R.triangle C D)ᴴ)
  rw [right_gram Z hp, right_gram (R.triangle C D) hp]
  exact congrArg Complex.re (R.trace_gram_rpow_triangle C D hp).symm

end Renyi.BranchMoments
