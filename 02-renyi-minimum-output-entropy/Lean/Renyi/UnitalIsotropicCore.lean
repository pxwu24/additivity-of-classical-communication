import Renyi.UnitalGeometryCore

/-! The isotropic and transposed isotropic maps intertwine a unitary with
itself and its complex conjugate, respectively. -/
noncomputable section
namespace Renyi.UnitalIsotropic
open Matrix Renyi.UnitalForm Renyi.UnitalGeometry
open scoped Matrix ComplexOrder

private theorem formula (l : ℝ) (X : QMat) :
    normal l l 0 X = (l:ℂ) • X + (((1-(l:ℂ))/2)*X.trace) • (1:QMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [normal,Matrix.trace_fin_two] <;> ring

theorem covariance (l : ℝ) (U : U2) (X : QMat) :
    normal l l 0 (conj U X) = conj U (normal l l 0 X) := by
  rw [formula,formula,conj_trace]
  have hu : U.val*U.valᴴ=1 := U.property.2
  simp [conj,Matrix.mul_add,Matrix.add_mul,hu]

private theorem transpose_eq (l : ℝ) (X : QMat) : normal l 0 l X = normal l l 0 Xᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [normal]

private theorem transpose_conj (U : U2) (X : QMat) :
    (conj U X)ᵀ = conj (Matrix.UnitaryGroup.map_star U) Xᵀ := by
  have left : (U.valᴴ)ᵀ = (Matrix.UnitaryGroup.map_star U).val := rfl
  have right : (Matrix.UnitaryGroup.map_star U).valᴴ = U.valᵀ := by
    ext i j
    change star (star (U.val j i)) = U.val j i
    simp
  rw [conj,conj,Matrix.transpose_mul,Matrix.transpose_mul,left,right,Matrix.mul_assoc]

theorem transposed_covariance (l : ℝ) (U : U2) (X : QMat) :
    normal l 0 l (conj U X) = conj (Matrix.UnitaryGroup.map_star U) (normal l 0 l X) := by
  rw [transpose_eq,transpose_conj,covariance,transpose_eq]

end Renyi.UnitalIsotropic
