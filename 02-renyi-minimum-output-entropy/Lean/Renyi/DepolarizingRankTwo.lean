import Renyi.GeneralInput
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
namespace Renyi.DepolarizingRankTwo
open Matrix
open scoped Matrix ComplexOrder
abbrev Q := Fin 2 × Fin 2

def outer (x : Q → ℂ) := vecMulVec x (star x)
def pair (x y : Q → ℂ) := ∑ i, star (x i) * y i

theorem det_two_updates {s u v : ℂ} (hs : s≠0) (x y : Q → ℂ)
    (hx : pair x x = 1) (hy : pair y y = 1) :
    (s • (1 : Matrix Q Q ℂ) + u • outer x - v • outer y).det =
      s^2*((s+u)*(s-v)+u*v*(pair x y*star (pair x y))) := by
  let A : Matrix Q (Fin 2) ℂ := fun i j => ![(u/s)*x i,-(v/s)*y i] j
  let B : Matrix (Fin 2) Q ℂ := fun i j => ![star (x j),star (y j)] i
  have hAB : s • (1 + A*B) = s • (1 : Matrix Q Q ℂ) + u • outer x - v • outer y := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
    simp [A,B,Fin.sum_univ_two,outer,vecMulVec_apply]
    field_simp
    ring
  have hstar : pair y x = star (pair x y) := by simp [pair,mul_comm]
  have hBA : B*A = !![(u/s)*pair x x,-(v/s)*pair x y;(u/s)*pair y x,-(v/s)*pair y y] := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [A,B,pair,Q,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring
  rw [← hAB,det_smul,Fintype.card_prod, Fintype.card_fin,det_one_add_mul_comm,hBA,det_fin_two,hx,hy,hstar]
  simp
  field_simp
  ring

end Renyi.DepolarizingRankTwo
