import Renyi.BlockAlgebra
import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Simultaneous triangularization of a two-term tensor branch

Two common qubit basis changes triangularize both square coefficient matrices.
Lifting these unitaries to the tensor factors gives the explicit lower triangular
block coefficient matrix and preserves its Schatten moments and trace norm.
-/

noncomputable section
namespace Renyi.TriangularBranches

open Matrix Renyi.BlockAlgebra
open scoped Matrix MatrixOrder Kronecker

/-- A common pair of unitaries which makes both two-by-two matrices lower triangular. -/
structure Rotations (A B : Mat₂) where
  left : Matrix.unitaryGroup (Fin 2) ℂ
  right : Matrix.unitaryGroup (Fin 2) ℂ
  zero_first : (left.val * A * right.val) 0 1 = 0
  zero_second : (left.val * B * right.val) 0 1 = 0

theorem exists_rotations (A B : Mat₂) : Nonempty (Rotations A B) := by
  obtain ⟨U, V, hU, hV, hA, hB⟩ := simultaneous_unitary_triangularization A B
  exact ⟨⟨⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU.1⟩,
          ⟨V, Matrix.mem_unitaryGroup_iff'.mpr hV.1⟩, hA, hB⟩⟩

variable {A B : Mat₂} {k f : Type*}

/-- Apply the same output and environment basis changes to a coefficient matrix. -/
def Rotations.rotate (R : Rotations A B) (T : Mat₂) : Mat₂ := R.left.val * T * R.right.val

theorem Rotations.rotate_gram_trace (R : Rotations A B) (T : Mat₂) :
    (R.rotate T * (R.rotate T)ᴴ).trace = (T * Tᴴ).trace := by
  have hL : R.left.valᴴ * R.left.val = 1 := Matrix.mem_unitaryGroup_iff'.mp R.left.prop
  have hV : R.right.val * R.right.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp R.right.prop
  simp only [Rotations.rotate, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R.right.val R.right.valᴴ, hV, Matrix.one_mul,
    Matrix.trace_mul_comm R.left.val, Matrix.mul_assoc, Matrix.mul_assoc, hL, Matrix.mul_one]

theorem Rotations.rotate_det_norm (R : Rotations A B) (T : Mat₂) :
    ‖(R.rotate T).det‖ = ‖T.det‖ := by
  have h (W : Matrix.unitaryGroup (Fin 2) ℂ) : ‖W.val.det‖ = 1 :=
    CStarRing.norm_coe_unitary (⟨_, Matrix.det_of_mem_unitary W.prop⟩ : unitary ℂ)
  simp only [Rotations.rotate, Matrix.det_mul, norm_mul, h, one_mul, mul_one]

/-- The partner matrix in position `(i,j)` after both basis changes. -/
def Rotations.block (R : Rotations A B) (i j : Fin 2) (C D : Matrix k f ℂ) : Matrix k f ℂ :=
  (R.rotate A i j) • C + (R.rotate B i j) • D

/-- The actual rectangular branch, written as a matrix on two direct sums. -/
def Rotations.triangle (R : Rotations A B) (C D : Matrix k f ℂ) : Matrix (k ⊕ k) (f ⊕ f) ℂ :=
  fromBlocks (R.block 0 0 C D) 0 (R.block 1 0 C D) (R.block 1 1 C D)

/-- Direct-sum indices in two-factor tensor coordinates. -/
def tensorIndex (k : Type*) : (k ⊕ k) ≃ Fin 2 × k where
  toFun := Sum.elim (fun x => (0,x)) (fun x => (1,x))
  invFun := fun x => if x.1 = 0 then .inl x.2 else .inr x.2
  left_inv := by rintro (x|x) <;> simp
  right_inv := by rintro ⟨i,x⟩; fin_cases i <;> simp

/-- Lift a qubit basis change and label its rows by the two direct summands. -/
def lift (k : Type*) [DecidableEq k] (W : Mat₂) : Matrix (k ⊕ k) (Fin 2 × k) ℂ :=
  (W ⊗ₖ (1 : Matrix k k ℂ)).submatrix (tensorIndex k) id

variable [Fintype k] [Fintype f] [DecidableEq k] [DecidableEq f]

private theorem lift_isometry (W : Mat₂) (hW : Wᴴ * W = 1) : (lift k W)ᴴ * lift k W = 1 := by
  simp only [lift, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hW,
    Matrix.one_mul, one_kronecker_one]

/-- A concrete isometric sandwich turns the tensor coefficient matrix into its
three-block form. Both isometries are explicit lifts of the original qubit unitaries. -/
theorem Rotations.sandwich (R : Rotations A B) (C D : Matrix k f ℂ) :
    lift k R.left.val * (A ⊗ₖ C + B ⊗ₖ D) * (lift f R.right.valᴴ)ᴴ = R.triangle C D := by
  let Z := A ⊗ₖ C + B ⊗ₖ D
  let U := R.left.val ⊗ₖ (1 : Matrix k k ℂ)
  let V := R.right.val ⊗ₖ (1 : Matrix f f ℂ)
  have hcenter : U * Z * V = R.rotate A ⊗ₖ C + R.rotate B ⊗ₖ D := by
    simp only [U, Z, V, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Rotations.rotate]
  have hreindex : lift k R.left.val * Z * (lift f R.right.valᴴ)ᴴ =
      (U * Z * V).submatrix (tensorIndex k) (tensorIndex f) := by
    simp only [lift, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_conjTranspose]
    change U.submatrix _ id * Z * V.submatrix id _ = _
    rw [Matrix.submatrix_mul (U * Z) V (tensorIndex k) id (tensorIndex f) Function.bijective_id,
      Matrix.submatrix_mul U Z (tensorIndex k) id id Function.bijective_id,
      Matrix.submatrix_id_id]
  change lift k R.left.val * Z * (lift f R.right.valᴴ)ᴴ = _
  rw [hreindex, hcenter]
  have hA : R.rotate A 0 1 = 0 := R.zero_first
  have hB : R.rotate B 0 1 = 0 := R.zero_second
  ext (i|i) (j|j) <;>
    simp [Matrix.submatrix_apply, tensorIndex, Rotations.triangle, Rotations.block,
      Matrix.kroneckerMap_apply, hA, hB]

/-- Trace norm of the original rectangular coefficient matrix equals that of
the actual three-block triangle. -/
theorem Rotations.traceNorm_triangle (R : Rotations A B) (C D : Matrix k f ℂ) :
    (R.triangle C D).traceNorm = (A ⊗ₖ C + B ⊗ₖ D).traceNorm := by
  have hL := lift_isometry (k := k) R.left.val (Matrix.mem_unitaryGroup_iff'.mp R.left.prop)
  have hV := lift_isometry (k := f) R.right.valᴴ
    (by simpa only [conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp R.right.prop)
  rw [← R.sandwich C D]
  refine (Matrix.traceNorm_isometry_right (u := lift f R.right.valᴴ) ?_).trans
    (Matrix.traceNorm_isometry_left (u := lift k R.left.val) ?_)
  · unfold Matrix.Isometry
    rw [hV]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · unfold Matrix.Isometry
    rw [hL]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- The same unitary equivalence preserves every nonzero real Gram trace power. -/
theorem Rotations.trace_gram_rpow_triangle (R : Rotations A B) (C D : Matrix k f ℂ)
    {p : ℝ} (hp : p ≠ 0) :
    let Z := A ⊗ₖ C + B ⊗ₖ D
    (((R.triangle C D)ᴴ * R.triangle C D) ^ p).trace = ((Zᴴ * Z) ^ p).trace := by
  dsimp only
  rw [← R.sandwich C D]
  exact trace_gram_rpow_isometric_sandwich _ _ _
    (lift_isometry _ (Matrix.mem_unitaryGroup_iff'.mp R.left.prop))
    (lift_isometry _ (by simpa only [conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp R.right.prop)) hp

end Renyi.TriangularBranches
