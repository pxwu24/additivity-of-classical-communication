import Renyi.GeneralCompression
import Renyi.OperatorCompression
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Finite-power compression with an output-dimension factor

Operator-norm compression of compatible blocks gives a uniform multiplicative
factor for Gram moments at every positive order. The factor is the dimension
of the output of the block matrix and is independent of the exponent.
-/

noncomputable section
namespace Renyi.DimensionCompression

open Matrix RenyiAntinorm Renyi.ScalarTriangle Renyi.GeneralCompression
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {r s t u : Type*} [Fintype r] [Fintype t]
  [DecidableEq r] [DecidableEq t]

private theorem left_gram_norm (B : Matrix r t ℂ) : ‖B * Bᴴ‖ = ‖B‖ ^ 2 := by
  simpa only [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, pow_two] using
    Matrix.l2_opNorm_conjTranspose_mul_self Bᴴ

private theorem op_power (B : Matrix r t ℂ) (p : ℝ) :
    ‖B‖ ^ (2*p) = ‖B * Bᴴ‖ ^ p := by
  rw [left_gram_norm, Real.rpow_mul (norm_nonneg _), Real.rpow_two]

/-- A Gram moment is bounded by the output dimension times the largest
squared singular value to that power. Empty outputs are allowed. -/
theorem gramMass_le_card_op_power {p : ℝ} (hp : 0 < p) (B : Matrix r t ℂ) :
    gramMass p B ≤ (Fintype.card r : ℝ) * ‖B‖ ^ (2*p) := by
  let G := B * Bᴴ
  have hG := posSemidef_self_mul_conjTranspose B
  have each (i : r) : hG.isHermitian.eigenvalues i ≤ ‖G‖ := by
    let : Nonempty r := ⟨i⟩
    have hmem : hG.isHermitian.eigenvalues i ∈ spectrum ℝ G := by
      rw [hG.isHermitian.spectrum_real_eq_range_eigenvalues]
      exact ⟨i, rfl⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hG.eigenvalues_nonneg i)] using
      spectrum.norm_le_norm_of_mem hmem
  rw [gramMass, trPower_eq_sum_eigenvalues _ hG, op_power]
  exact (Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow (hG.eigenvalues_nonneg i)
    (each i) hp.le)).trans_eq (by simp [G])

/-- The operator norm of a rectangular matrix is at most its finite positive
Schatten expression. This includes empty rectangular shapes. -/
theorem op_le_gramNorm {p : ℝ} (hp : 0 < p) (B : Matrix r t ℂ) : ‖B‖ ≤ gramNorm p B := by
  cases isEmpty_or_nonempty r with
  | inl hh =>
    let := hh
    have hz : B = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero]
    exact gramNorm_nonneg _ _
  | inr hh =>
    let := hh
    have hG := posSemidef_self_mul_conjTranspose B
    have hmem := CStarAlgebra.norm_mem_spectrum_of_nonneg (B * Bᴴ) hG.nonneg
    rw [hG.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨i, hi⟩ := hmem
    have hpeak : ‖B‖ ^ (2*p) ≤ gramMass p B := by
      rw [op_power, ← hi, gramMass, trPower_eq_sum_eigenvalues _ hG]
      exact Finset.single_le_sum
        (fun j _ => Real.rpow_nonneg (hG.eigenvalues_nonneg j) p) (Finset.mem_univ i)
    have hq : 0 < 2*p := by positivity
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpeak (inv_nonneg.mpr hq.le)
    rwa [Real.rpow_rpow_inv (norm_nonneg _) hq.ne'] at h

variable [Fintype s] [Fintype u] [DecidableEq s] [DecidableEq u]

/-- The finite-order triangular moment inequality, with a single
exponent-independent factor equal to the number of output eigenvalues. -/
theorem dimension_compression {p : ℝ} (hp : 0 < p)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) :
    gramMass p (fromBlocks L 0 M N) ≤
      (Fintype.card (r ⊕ s) : ℝ) * gramMass p (normTriangle p L M N) := by
  let Z := fromBlocks L 0 M N
  let T := triangle ‖L‖ ‖M‖ ‖N‖
  have hop : ‖Z‖ ≤ ‖T‖ := by
    simpa only [Z,T,triangle,norm_zero,Complex.ofReal_zero] using
      OperatorCompression.block_norm_le L (0 : Matrix r u ℂ) M N
  have hq : 0 < 2*p := by positivity
  have ht : gramNorm p T ≤ gramNorm p (normTriangle p L M N) := by
    rw [gramNorm_scalar hp, gramNorm_scalar hp]
    exact schatten_triangle_mono hq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (op_le_gramNorm hp L) (op_le_gramNorm hp M) (op_le_gramNorm hp N)
  have hc := Real.rpow_le_rpow (norm_nonneg _)
    (hop.trans ((op_le_gramNorm hp T).trans ht)) hq.le
  rw [gramNorm, Real.rpow_inv_rpow (gramMass_nonneg _ _) hq.ne'] at hc
  exact (gramMass_le_card_op_power hp Z).trans
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))

end Renyi.DimensionCompression
