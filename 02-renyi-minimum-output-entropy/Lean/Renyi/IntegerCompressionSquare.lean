import Renyi.IntegerCompression
import Renyi.BlockPowerBridge

/-! # Integer-order triangular norm compression for square blocks -/

noncomputable section
namespace Renyi.IntegerCompressionSquare
open Matrix RenyiAntinorm Renyi.GeneralCompression Renyi.IntegerCompression Renyi.BlockPowerBridge
open scoped Matrix MatrixOrder ComplexOrder

/-- Every positive integer output order satisfies the exact forward triangular
compression inequality when the three blocks are square matrices of a common size. -/
theorem square_upper {d : Type*} [Fintype d] [DecidableEq d]
    (k : ℕ) (hk : 0 < k) (L M N : Matrix d d ℂ) : UpperCompressionAt (k:ℝ) L M N := by
  let A : Blocks d := !![L, 0; M, N]
  let S := entrySchatten (2*(k:ℝ)) A
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hq : (0:ℝ) < 2*k := by positivity
  have hz : gramNorm (k:ℝ) (0 : Matrix d d ℂ) = 0 := by
    simp [gramNorm, gramMass, trPower, CFC.rpow_natCast, hk.ne']
  have hS : normTriangle (k:ℝ) L M N = S.map Complex.ofReal := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [normTriangle, ScalarTriangle.triangle, S, A, entrySchatten, schattenNorm_eq_gramNorm hp, hz]
  have h := integer_block_trace_le A k hk
  change (((A*Aᴴ)^k).trace.trace).re ≤ ((S*Sᵀ)^k).trace at h
  have hm : gramMass (k:ℝ) (fromBlocks L 0 M N) ≤ gramMass (k:ℝ) (normTriangle (k:ℝ) L M N) := by
    unfold gramMass
    rw [triangle_gram_power_trace L M N k, hS, real_gram_power_trace S k]
    exact h
  exact Real.rpow_le_rpow (gramMass_nonneg _ _) hm (inv_nonneg.mpr hq.le)

end Renyi.IntegerCompressionSquare
