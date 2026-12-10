import Renyi.PositiveAntinorm
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Passing between a matrix with matrix entries and a matrix assembled
with `Matrix.fromBlocks` preserves products, adjoints, and iterated traces. -/
namespace Renyi.BlockPowerBridge
open Matrix RenyiAntinorm
open scoped Matrix MatrixOrder ComplexOrder Norms.L2Operator BigOperators

variable {d : Type*} [Fintype d] [DecidableEq d]
abbrev Blocks (d : Type*) := Matrix (Fin 2) (Fin 2) (Matrix d d ℂ)

def flatten (A : Blocks d) : Matrix (d ⊕ d) (d ⊕ d) ℂ :=
  fromBlocks (A 0 0) (A 0 1) (A 1 0) (A 1 1)

omit [DecidableEq d] in
theorem flatten_mul (A B : Blocks d) : flatten (A*B) = flatten A * flatten B := by
  simp only [flatten, Matrix.fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two]

omit [Fintype d] in
theorem flatten_one : flatten (1 : Blocks d) = 1 := by
  simp [flatten, Matrix.fromBlocks_one]

omit [Fintype d] [DecidableEq d] in
theorem flatten_adjoint (A : Blocks d) : flatten Aᴴ = (flatten A)ᴴ := by
  rw [flatten, flatten, fromBlocks_conjTranspose]
  rfl

theorem flatten_pow (A : Blocks d) (k : ℕ) : flatten (A^k) = (flatten A)^k := by
  induction k with
  | zero => simp [flatten_one]
  | succ k ih => rw [pow_succ, flatten_mul, ih, pow_succ]

omit [DecidableEq d] in
theorem flatten_trace (A : Blocks d) : (flatten A).trace = A.trace.trace := by
  rw [Matrix.trace_fin_two]
  simp [flatten, Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Finset.sum_add_distrib]

/-- In particular, the nested trace of an integer Gram power is the actual
CFC power sum on the flattened complex matrix. -/
theorem gram_power_trace (A : Blocks d) (k : ℕ) :
    trPower (k : ℝ) (flatten A * (flatten A)ᴴ) = (((A*Aᴴ)^k).trace.trace).re := by
  unfold trPower
  rw [CFC.rpow_natCast _ k (posSemidef_self_mul_conjTranspose (flatten A)).nonneg,
    ← flatten_adjoint, ← flatten_mul, ← flatten_pow, flatten_trace]

/-- The triangle specialization in the exact `fromBlocks` coordinates used
in the channel inequality. -/
theorem triangle_gram_power_trace (L M N : Matrix d d ℂ) (k : ℕ) :
    let A : Blocks d := !![L, 0; M, N]
    let Z := fromBlocks L (0 : Matrix d d ℂ) M N
    trPower (k : ℝ) (Z * Zᴴ) = (((A*Aᴴ)^k).trace.trace).re :=
  gram_power_trace (!![L, 0; M, N] : Blocks d) k

/-- Embedding a real scalar comparison matrix into complex matrices turns its
transpose into its adjoint and preserves the trace of every Gram power. -/
theorem real_gram_power_trace (S : Matrix d d ℝ) (k : ℕ) :
    let C := S.map Complex.ofReal
    trPower (k : ℝ) (C*Cᴴ) = ((S*Sᵀ)^k).trace := by
  let F : Matrix d d ℝ →+* Matrix d d ℂ := Complex.ofRealHom.mapMatrix
  have hstar : (F S)ᴴ = F Sᵀ := by
    ext i j
    change star ((S j i : ℝ) : ℂ) = (S j i : ℂ)
    simp
  change trPower (k : ℝ) (F S*(F S)ᴴ) = _
  unfold trPower
  rw [CFC.rpow_natCast _ k (posSemidef_self_mul_conjTranspose _).nonneg,
      hstar, ← map_mul, ← map_pow]
  exact congrArg Complex.re (AddMonoidHom.map_trace Complex.ofRealHom ((S*Sᵀ)^k)).symm

end Renyi.BlockPowerBridge
