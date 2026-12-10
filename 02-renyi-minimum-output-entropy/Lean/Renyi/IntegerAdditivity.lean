import Renyi.FromCompression
import Renyi.SquarePadding
import Renyi.IntegerCompressionSquare

/-! Strong minimum-output additivity at every integer order above one. -/
namespace Renyi.IntegerAdditivity
open Matrix RenyiChannels Renyi.HalfOrder Renyi.GeneralCompression

/-- Integer-order upper compression holds for every compatible rectangular
block shape, by the closed-walk Schatten–Hölder inequality after isometric padding. -/
theorem integer_upper_rectangular {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u]
    (k : ℕ) (hk : 0 < k) (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) :
    UpperCompressionAt (k : ℝ) L M N := by
  apply SquarePadding.rectangular_upper_of_square (by exact_mod_cast hk.ne') L M N
  exact IntegerCompressionSquare.square_upper k hk

/-- The primary proof at integer p≥2 takes only the channel arguments. -/
theorem qubit_integer_strongly_additive {J P : Basis} (k : ℕ) (hk : 1 < k)
    (C : Channel Qubit Qubit) (D : Channel J P) :
    minEntropy k (C.tensor D) = minEntropy k C + minEntropy k D := by
  apply FromCompression.qubit_additive_of_upper (by exact_mod_cast hk)
  intro A B a b c d e f
  exact integer_upper_rectangular k (by omega) _ _ _

end Renyi.IntegerAdditivity
