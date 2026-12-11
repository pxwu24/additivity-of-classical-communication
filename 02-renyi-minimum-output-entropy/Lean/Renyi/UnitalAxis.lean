import Renyi.UnitalGeometryCore
import Renyi.QubitRotations

/-! The two Pauli edges are covariant under rotations about their respective
symmetry axes, for arbitrary complex input matrices. -/
noncomputable section
namespace Renyi.UnitalAxis
open Matrix Renyi.UnitalForm Renyi.UnitalGeometry
open scoped Matrix

private def axisMap (l : ℝ) (P A : QMat) : QMat :=
  ((l-(1-l)/2 : ℝ):ℂ) • A + (((1-l:ℝ):ℂ)*A.trace) • 1 -
    (((1-l)/2 : ℝ):ℂ) • (P*A*P)

private theorem normal_Y (l : ℝ) (A : QMat) :
    normal l (l-(1-l)/2) ((1-l)/2) A = axisMap l QubitRotations.Y A := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [normal,axisMap,QubitRotations.Y,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.trace,Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem normal_X (l : ℝ) (A : QMat) :
    normal l (l-(1-l)/2) (-((1-l)/2)) A = axisMap l QubitRotations.X A := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [normal,axisMap,QubitRotations.X,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.trace,Fin.sum_univ_two] <;> ring

private theorem axis_covariant (l : ℝ) (U : U2) {P : QMat} (hP : P.IsHermitian)
    (hu : Commute U.val P) (A : QMat) : conj U (axisMap l P A) = axisMap l P (conj U A) := by
  have h' : P*U.valᴴ = U.valᴴ*P := by
    have h := congrArg Matrix.conjTranspose hu.eq
    simpa only [conjTranspose_mul,hP.eq] using h
  have h₁ : U.val*U.valᴴ=1 := Unitary.coe_mul_star_self U
  have h₂ : U.val*(P*A*P)*U.valᴴ = P*(U.val*A*U.valᴴ)*P := by
    calc
      _ = (U.val*P)*(A*(P*U.valᴴ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu.eq,h']; simp only [Matrix.mul_assoc]
  unfold axisMap
  rw [conj_trace]
  simp only [conj,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,h₁,h₂]

private theorem Yherm : QubitRotations.Y.IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [QubitRotations.Y]

private theorem Xherm : QubitRotations.X.IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [QubitRotations.X]

theorem axisY (l : ℝ) (U : U2) (h : Commute U.val QubitRotations.Y) (A : QMat) :
    conj U (normal l (l-(1-l)/2) ((1-l)/2) A) =
    normal l (l-(1-l)/2) ((1-l)/2) (conj U A) := by
  rw [normal_Y,normal_Y]
  exact axis_covariant l U Yherm h A

theorem axisX (l : ℝ) (U : U2) (h : Commute U.val QubitRotations.X) (A : QMat) :
    conj U (normal l (l-(1-l)/2) (-((1-l)/2)) A) =
    normal l (l-(1-l)/2) (-((1-l)/2)) (conj U A) := by
  rw [normal_X,normal_X]
  exact axis_covariant l U Xherm h A

end Renyi.UnitalAxis
