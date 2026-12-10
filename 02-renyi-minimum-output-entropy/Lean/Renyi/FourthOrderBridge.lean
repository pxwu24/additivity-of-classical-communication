import Renyi.GeneralCompression
import Renyi.FourthCompression

/-! The explicit trace expansion used for order-four compression equals
the CFC moment used for order-two output entropies. -/
namespace Renyi.FourthOrderBridge
open Matrix Renyi.GeneralCompression Renyi.FourthCompression RenyiAntinorm
open scoped Matrix MatrixOrder ComplexOrder Norms.L2Operator

/-- The second power of the left Gram has the same trace as the square of
the right Gram, including rectangular and singular coefficient matrices. -/
theorem gramMass_two {r t : Type*} [Fintype r] [Fintype t] [DecidableEq r]
    (X : Matrix r t ℂ) : gramMass 2 X = fourthMass X := by
  have h : (X * Xᴴ) ^ (2 : ℝ) = (X * Xᴴ) ^ (2 : ℕ) :=
    CFC.rpow_natCast (X * Xᴴ) 2 (posSemidef_self_mul_conjTranspose X).nonneg
  unfold gramMass trPower fourthMass
  rw [h,pow_two]
  apply congrArg Complex.re
  calc
    _ = (X * ((Xᴴ * X) * Xᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = (((Xᴴ * X) * Xᴴ) * X).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [Matrix.mul_assoc]

/-- The fourth root used in the CFC definition agrees with the nested square
roots used in the independent order-four expansion. -/
theorem gramNorm_two {r t : Type*} [Fintype r] [Fintype t] [DecidableEq r]
    (X : Matrix r t ℂ) : gramNorm 2 X = schattenFour X := by
  have hn := gramMass_nonneg 2 X
  rw [gramMass_two] at hn
  unfold gramNorm schattenFour
  rw [gramMass_two,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hn]
  norm_num

/-- Uniform forward compression in the precise Gram-norm form used by the
channel theorem at output order two. -/
theorem upperCompression_two {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    [DecidableEq r] [DecidableEq s] (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) :
    UpperCompressionAt 2 L M N := by
  unfold UpperCompressionAt normTriangle
  simp only [gramNorm_two]
  exact schattenFour_triangle_compression L M N

end Renyi.FourthOrderBridge
