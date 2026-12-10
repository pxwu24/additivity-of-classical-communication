import Renyi.FrameSplitting
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Factorization and splitting of two coefficient matrices

For two full-row-rank coefficient matrices the positive square roots of their
row Gram matrices yield two isometric environment frames. Splitting their
overlap gives two square coefficient pairs. Each pair preserves the two
diagonal reduced states, and their cross terms recover the original cross
term on average. This remains true after including arbitrary tensor partners.
-/

noncomputable section
namespace Renyi.CoefficientFrames

open Matrix
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {n e : Type*} [Fintype n] [DecidableEq n] [Fintype e]

/-- The row polar factor of a full-row-rank coefficient matrix, constructed from
the positive square root and its inverse. -/
theorem sqrt_frame_factorization (X : Matrix n e ℂ) (hX : IsUnit (X * Xᴴ)) :
    let P := CFC.sqrt (X * Xᴴ)
    let A := Xᴴ * P⁻¹
    Aᴴ * A = 1 ∧ X = P * Aᴴ := by
  let P := CFC.sqrt (X * Xᴴ)
  change (Xᴴ * P⁻¹)ᴴ * (Xᴴ * P⁻¹) = 1 ∧ X = P * (Xᴴ * P⁻¹)ᴴ
  have hsq : P * P = X * Xᴴ :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose X).nonneg
  have hP : Pᴴ = P := (CFC.sqrt_nonneg (X * Xᴴ)).posSemidef.isHermitian.eq
  have hd : IsUnit (P.det * P.det) := by
    rw [← Matrix.det_mul, hsq]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hX
  have hdet : IsUnit P.det := isUnit_of_mul_isUnit_left hd
  have hinv : (P⁻¹)ᴴ = P⁻¹ := by rw [conjTranspose_nonsing_inv, hP]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hinv]
  constructor
  · rw [← Matrix.mul_assoc _ Xᴴ, Matrix.mul_assoc P⁻¹ X, ← hsq,
      ← Matrix.mul_assoc P⁻¹ P, nonsing_inv_mul P hdet, one_mul, mul_nonsing_inv P hdet]
  · rw [← Matrix.mul_assoc, mul_nonsing_inv P hdet, Matrix.one_mul]

/-- The two pairs are `(first, plus)` and `(first, minus)`. Each pair
preserves the two diagonal reduced Grams, and the cross Grams average correctly. -/
structure Branches (X Y : Matrix n e ℂ) where
  first : Matrix n n ℂ
  plus : Matrix n n ℂ
  minus : Matrix n n ℂ
  first_gram : first * firstᴴ = X * Xᴴ
  plus_gram : plus * plusᴴ = Y * Yᴴ
  minus_gram : minus * minusᴴ = Y * Yᴴ
  cross_sum : first * plusᴴ + first * minusᴴ = X * Yᴴ + X * Yᴴ

/-- Square coefficient branches exist whenever both row Grams are invertible.
In particular, for two qubit-output coefficient matrices all three matrices of
the two resulting pairs have size two by two. -/
theorem exists_coefficient_branches (X Y : Matrix n e ℂ)
    (hX : IsUnit (X * Xᴴ)) (hY : IsUnit (Y * Yᴴ)) : Nonempty (Branches X Y) := by
  let P := CFC.sqrt (X * Xᴴ)
  let Q := CFC.sqrt (Y * Yᴴ)
  let A := Xᴴ * P⁻¹
  let B := Yᴴ * Q⁻¹
  obtain ⟨hA, hPX⟩ : Aᴴ * A = 1 ∧ X = P * Aᴴ := sqrt_frame_factorization X hX
  obtain ⟨hB, hQY⟩ : Bᴴ * B = 1 ∧ Y = Q * Bᴴ := sqrt_frame_factorization Y hY
  obtain ⟨U, V, hm⟩ := FrameSplitting.exists_unitary_overlap A B hA hB
  have gram (W : Matrix.unitaryGroup n ℂ) : (Q * W.valᴴ) * (Q * W.valᴴ)ᴴ = Y * Yᴴ := by
    have hW := (Matrix.mem_unitaryGroup_iff_isometry W.val |>.mp W.prop).1
    conv_rhs => rw [hQY]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W.valᴴ W.val, ← Matrix.mul_assoc Bᴴ B, hW, hB]
  refine ⟨⟨P, Q * U.valᴴ, Q * V.valᴴ, ?_, gram U, gram V, ?_⟩⟩
  · conv_rhs => rw [hPX]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A, hA, Matrix.one_mul]
  · conv_rhs => rw [hPX, hQY]
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.mul_add, Matrix.add_mul] using congrArg (fun T => P * T * Qᴴ) hm

variable {k f : Type*} [Fintype f]

/-- Output-side reduced operator of a two-term tensor of coefficient matrices.
The two partner matrices may already incorporate the Schmidt amplitudes. -/
def jointOutput (X Y : Matrix n e ℂ) (C D : Matrix k f ℂ) : Matrix (n × k) (n × k) ℂ :=
  (X ⊗ₖ C + Y ⊗ₖ D) * (X ⊗ₖ C + Y ⊗ₖ D)ᴴ

omit [DecidableEq n] in
/-- The same branches work for every pair of tensor partners, with no
orthogonality or normalization hypotheses needed for the reduced-output identity. -/
theorem Branches.tensor_reduced_output_split {X Y : Matrix n e ℂ} (T : Branches X Y)
    (C D : Matrix k f ℂ) :
    jointOutput T.first T.plus C D + jointOutput T.first T.minus C D =
      jointOutput X Y C D + jointOutput X Y C D := by
  have h₁ := congrArg (fun H : Matrix n n ℂ => H ⊗ₖ (C * Dᴴ)) T.cross_sum
  have h' : T.plus * T.firstᴴ + T.minus * T.firstᴴ = Y * Xᴴ + Y * Xᴴ := by
    simpa only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose T.cross_sum
  have h₂ := congrArg (fun H : Matrix n n ℂ => H ⊗ₖ (D * Cᴴ)) h'
  simp only [add_kronecker] at h₁ h₂
  simp only [jointOutput, conjTranspose_add, conjTranspose_kronecker, Matrix.add_mul,
    Matrix.mul_add, ← mul_kronecker_mul, T.first_gram, T.plus_gram, T.minus_gram]
  grind only [add_comm, add_assoc, add_left_comm]

omit [DecidableEq n] in
/-- For orthogonal Schmidt partners the branch outputs are themselves density
matrices when the initial output is normalized, and their midpoint equals it. -/
theorem Branches.tensor_density_midpoint [Fintype k] {X Y : Matrix n e ℂ}
    (T : Branches X Y) (C D : Matrix k f ℂ) (hCD : (C * Dᴴ).trace = 0)
    (hnorm : (jointOutput X Y C D).trace = 1) :
    let plusOutput := jointOutput T.first T.plus C D
    let minusOutput := jointOutput T.first T.minus C D
    plusOutput.PosSemidef ∧ plusOutput.trace = 1 ∧
      minusOutput.PosSemidef ∧ minusOutput.trace = 1 ∧
      jointOutput X Y C D = (1 / 2 : ℂ) • (plusOutput + minusOutput) := by
  dsimp only
  have hDC : (D * Cᴴ).trace = 0 := by
    have h := Matrix.trace_conjTranspose (C * Dᴴ)
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hCD, star_zero] using h
  have htrace (S : Matrix n n ℂ) (hS : S * Sᴴ = Y * Yᴴ) :
      (jointOutput T.first S C D).trace = (jointOutput X Y C D).trace := by
    simp only [jointOutput, conjTranspose_add, conjTranspose_kronecker, Matrix.add_mul,
      Matrix.mul_add, ← mul_kronecker_mul, Matrix.trace_add, Matrix.trace_kronecker,
      hCD, hDC, mul_zero, zero_add, add_zero, T.first_gram, hS]
  refine ⟨posSemidef_self_mul_conjTranspose _, (htrace _ T.plus_gram).trans hnorm,
    posSemidef_self_mul_conjTranspose _, (htrace _ T.minus_gram).trans hnorm, ?_⟩
  rw [T.tensor_reduced_output_split, smul_add, ← add_smul]
  norm_num

end Renyi.CoefficientFrames
