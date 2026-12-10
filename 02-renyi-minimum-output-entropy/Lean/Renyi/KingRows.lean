import QuantumInfo.ForMathlib.HermitianMat.Sqrt

/-! Pointwise row Cauchy--Schwarz estimates in the positive-block trace-power comparison. -/
noncomputable section
namespace Renyi.KingRows
open Matrix HermitianMat
open scoped Matrix MatrixOrder ComplexOrder BigOperators
variable {d : Type*} [Fintype d] [DecidableEq d]

omit [Fintype d] [DecidableEq d] in
theorem row_cauchy {e : Type*} [Fintype e] (U V : Matrix d e ℂ) (i : d) :
    ‖(U*Vᴴ) i i‖^2 ≤ ((U*Uᴴ) i i).re * ((V*Vᴴ) i i).re := by
  have normsum : ‖(U*Vᴴ) i i‖ ≤ ∑ j, ‖U i j‖ * ‖V i j‖ := by
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply] using
      norm_sum_le (Finset.univ : Finset e) (fun j => U i j * star (V i j))
  have row (X : Matrix d e ℂ) :
      ((X*Xᴴ) i i).re = ∑ j, ‖X i j‖^2 := by
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.mul_conj',←Complex.ofReal_pow]
  rw [row,row]
  exact (pow_le_pow_left₀ (norm_nonneg _) normsum 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)

private theorem scalar_row (A : Matrix d d ℂ) (i : d) :
    ‖A i i‖^2 ≤ ((A*Aᴴ) i i).re := by
  simpa using row_cauchy A (1 : Matrix d d ℂ) i

/-- The diagonal inverse estimate obtained by Cauchy--Schwarz at the half
and quarter powers. -/
theorem inverse_sqrt_diagonal (A : HermitianMat d ℂ) (hA : A.mat.PosDef) (i : d) :
    1 ≤ ‖A.sqrt.mat⁻¹ i i‖^2 * (A.mat i i).re := by
  let B := A.sqrt
  have b : B.mat.PosDef := HermitianMat.sqrt_posDef hA
  have bz : 0 ≤ B := HermitianMat.zero_le_iff.mpr b.posSemidef
  let D := B.sqrt.mat
  have dpos : D.PosDef := HermitianMat.sqrt_posDef b
  have di := (D.isUnit_iff_isUnit_det).mp dpos.isUnit
  have dinv : D⁻¹*D=1 := nonsing_inv_mul D di
  have dherm : Dᴴ=D := B.sqrt.H
  have ih : (D⁻¹)ᴴ=D⁻¹ := dpos.inv.isHermitian
  have sq : D*D=B.mat := HermitianMat.sqrt_sq bz
  have isq : D⁻¹*D⁻¹=B.mat⁻¹ := by rw [←sq,Matrix.mul_inv_rev]
  have first := row_cauchy D⁻¹ D i
  rw [dherm,ih,dinv,sq,isq] at first
  simp only [Matrix.one_apply_eq,NormOneClass.norm_one,_root_.one_pow] at first
  have second := scalar_row B.mat i
  rw [HermitianMat.conjTranspose_mat,HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr hA.posSemidef)] at second
  have hbn : 0 ≤ (B.mat i i).re := (Complex.nonneg_iff.mp b.posSemidef.diag_nonneg).1
  have whole : 1 ≤ ‖B.mat⁻¹ i i‖ * ‖B.mat i i‖ :=
    first.trans (mul_le_mul (Complex.re_le_norm _) (Complex.re_le_norm _) hbn (norm_nonneg _))
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) whole 2
  rw [_root_.one_pow,mul_pow] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_left second (sq_nonneg _))

/-- If U is obtained by normalizing a real diagonal middle block by the two
positive square roots, the squared middle entry is bounded by the row Gram
of U times the two original diagonal entries. -/
theorem inverse_sqrt_row_bound (A C : Matrix d d ℂ) (hA : A.PosDef) (hC : C.PosDef)
    (b : d → ℝ) (i : d) :
    let P := (HermitianMat.sqrt (⟨A,hA.isHermitian⟩ : HermitianMat d ℂ)).mat
    let Q := (HermitianMat.sqrt (⟨C,hC.isHermitian⟩ : HermitianMat d ℂ)).mat
    let Y := diagonal (fun j => (b j : ℂ))
    let U := P⁻¹ * Y * Q⁻¹
    (b i)^2 ≤ ((U*Uᴴ) i i).re * (A i i).re * (C i i).re := by
  let A' : HermitianMat d ℂ := ⟨A,hA.isHermitian⟩
  let C' : HermitianMat d ℂ := ⟨C,hC.isHermitian⟩
  let P := A'.sqrt.mat
  let Q := C'.sqrt.mat
  let Y := diagonal (fun j => (b j : ℂ))
  let U := P⁻¹*Y*Q⁻¹
  have qpos : Q.PosDef := HermitianMat.sqrt_posDef hC
  have qinv : Q⁻¹*Q=1 := nonsing_inv_mul Q ((Q.isUnit_iff_isUnit_det).mp qpos.isUnit)
  have us : U*Qᴴ=P⁻¹*Y := by
    change P⁻¹*Y*Q⁻¹*Qᴴ=P⁻¹*Y
    rw [show Qᴴ=Q from C'.sqrt.H,Matrix.mul_assoc _ Q⁻¹ Q,qinv,Matrix.mul_one]
  have qs : Q*Qᴴ=C := by
    rw [show Qᴴ=Q from C'.sqrt.H]
    exact HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr hC.posSemidef)
  have h1 := row_cauchy U Q i
  rw [us,qs,Matrix.mul_diagonal] at h1
  have h2 := inverse_sqrt_diagonal A' hA i
  change 1 ≤ ‖P⁻¹ i i‖^2 * (A i i).re at h2
  have ha : 0 ≤ (A i i).re := (Complex.nonneg_iff.mp hA.posSemidef.diag_nonneg).1
  calc
    (b i)^2 ≤ (b i)^2 * (‖P⁻¹ i i‖^2 * (A i i).re) :=
      le_mul_of_one_le_right (sq_nonneg _) h2
    _ = ‖P⁻¹ i i * (b i : ℂ)‖^2 * (A i i).re := by
      rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      ring
    _ ≤ (((U*Uᴴ) i i).re * (C i i).re) * (A i i).re :=
      mul_le_mul_of_nonneg_right h1 ha
    _ = _ := by change _ = ((U*Uᴴ) i i).re * (A i i).re * (C i i).re; ring

end Renyi.KingRows
