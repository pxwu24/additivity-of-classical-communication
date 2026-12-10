import Renyi.PureOutput
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Actual bipartite input amplitudes, their Schmidt rows, and the output
of two finite Kraus channels on a superposition of two product vectors. -/
noncomputable section
namespace Renyi.SchmidtInputs
open Matrix RenyiChannels Renyi.PureOutput
open scoped Matrix Kronecker ComplexOrder BigOperators

/-- Left-unitary Schmidt coordinates in the qubit input. The two partner rows
are orthogonal, with squared norms given by their weights. Zero rows are allowed. -/
theorem schmidt_rows {d : Type*} [Fintype d] (P : Matrix (Fin 2) d ℂ)
    (h : (P * Pᴴ).trace = 1) :
    ∃ (U : Matrix.unitaryGroup (Fin 2) ℂ) (Y : Matrix (Fin 2) d ℂ) (w : Fin 2 → ℝ),
      P = U.val * Y ∧ Y * Yᴴ = diagonal (fun i => (w i : ℂ)) ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := by
  have hP := Matrix.posSemidef_self_mul_conjTranspose P
  let U := hP.isHermitian.eigenvectorUnitary
  let w := hP.isHermitian.eigenvalues
  have hU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.prop
  have hU' : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.prop
  have hs : P * Pᴴ = U.val * diagonal (fun i => (w i : ℂ)) * U.valᴴ :=
    hP.isHermitian.spectral_theorem
  refine ⟨U,U.valᴴ * P,w,?_,?_,hP.eigenvalues_nonneg,?_⟩
  · rw [← Matrix.mul_assoc,hU',Matrix.one_mul]
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P Pᴴ,hs]
    simp only [Matrix.mul_assoc, hU, mul_one, ← Matrix.mul_assoc U.valᴴ U.val, Matrix.one_mul]
  · have ht := hP.isHermitian.trace_eq_sum_eigenvalues.symm.trans h
    simpa only [w, Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re ht

/-- The reduced cross term for two different partner inputs, in coefficient
matrix form. This identity also identifies their Hilbert–Schmidt inner product. -/
theorem coefficient_cross {I O : Basis} (C : Channel I O) (v w : I.ι → ℂ) :
    C.apply (Matrix.vecMulVec v (star w)) = coefficient C v * (coefficient C w)ᴴ := by
  ext i j
  simp only [Channel.apply, Matrix.sum_apply, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, coefficient]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  simp [vecMul, mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]

theorem coefficient_cross_trace {I O : Basis} (C : Channel I O) (v w : I.ι → ℂ) :
    (coefficient C v * (coefficient C w)ᴴ).trace = ∑ i, v i * star (w i) := by
  rw [← coefficient_cross, C.preserves_trace]
  rfl

/-- Coordinates of a pure input that is a product of two vectors. -/
def productVec {i j : Type*} (a : i → ℂ) (b : j → ℂ) : i × j → ℂ :=
  fun x => a x.1 * b x.2

private lemma cross_product {i j : Type*} (a c : i → ℂ) (b d : j → ℂ) :
    vecMulVec (productVec a b) (star (productVec c d)) =
      vecMulVec a (star c) ⊗ₖ vecMulVec b (star d) := by
  ext ⟨r,s⟩ ⟨t,u⟩
  simp [vecMulVec_apply, productVec, mul_mul_mul_comm]

private lemma apply_add {I O : Basis} (C : Channel I O) (X Y : Matrix I.ι I.ι ℂ) :
    C.apply (X+Y) = C.apply X + C.apply Y := by
  simp [Channel.apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

/-- The actual tensor-channel output on a two-term pure input is a single
Stinespring Gram. Normalization and orthogonality are unnecessary for this identity. -/
theorem tensor_two_term_output {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    (a c : I.ι → ℂ) (b d : J.ι → ℂ) :
    let ψ := productVec a b + productVec c d
    let Z := coefficient C a ⊗ₖ coefficient D b + coefficient C c ⊗ₖ coefficient D d
    (C.tensor D).apply (vecMulVec ψ (star ψ)) = Z * Zᴴ := by
  dsimp only
  simp only [star_add, add_vecMulVec, vecMulVec_add, cross_product, apply_add (C.tensor D),
    Channel.tensor_apply C D, coefficient_cross C, coefficient_cross D, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul]

end Renyi.SchmidtInputs
