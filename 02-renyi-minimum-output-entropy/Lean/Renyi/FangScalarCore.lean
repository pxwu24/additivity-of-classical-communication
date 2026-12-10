import Renyi.GeneralCompression
import Renyi.ScalarWeights
import Renyi.BranchDeterminant

/-! The power sum of a scalar triangular Gram matrix from its two eigenvalues. -/

noncomputable section
namespace Renyi.FangScalarMass
open Renyi.GeneralCompression Renyi.ScalarWeights Renyi.BranchDeterminant Matrix
open scoped Matrix ComplexOrder

theorem scalar_mass_roots (p a b c : ℝ) :
    gramMass p (Renyi.ScalarTriangle.triangle a b c) =
      gramPower p (b^2+c^2+a^2) (c^2*a^2) := by
  unfold gramMass
  rw [← gramPower_eq_trPower _ _ (posSemidef_self_mul_conjTranspose _)]
  obtain ⟨ht, hd⟩ := scalar_gram_invariants a b c
  rw [ht, hd, Complex.ofReal_re]
  congr 1 <;> ring

end Renyi.FangScalarMass
