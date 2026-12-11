import Renyi.GeneralInput
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Basis

noncomputable section
namespace Renyi.DepolarizingSquare
open Matrix RenyiChannels Renyi.HalfOrder
open scoped Matrix Kronecker
abbrev Q := Fin 2 × Fin 2

def flip (x : Q → ℂ) : Q → ℂ := fun ⟨i,j⟩ =>
  (if i=j then 1 else -1) * star (x (1-i,1-j))

def depol (l b : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) := l • X + (b*X.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

private theorem apply_sum {I O : Basis} (C : Channel I O) {ι : Type*} [Fintype ι] (f : ι → Matrix I.ι I.ι ℂ) :
    C.apply (∑ i, f i) = ∑ i, C.apply (f i) := by
  unfold Channel.apply
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]

private theorem tensor_entries (C : Channel Qubit Qubit) (l b : ℂ)
    (hc : ∀ X, C.apply X = depol l b X) (X : Matrix Q Q ℂ) :
    (C.tensor C).apply X = ∑ i : Q, ∑ j : Q,
      (depol l b (single i.1 j.1 (X i j))) ⊗ₖ (depol l b (single i.2 j.2 1)) := by
  have hs (i j : Q) : single i j (X i j) = single i.1 j.1 (X i j) ⊗ₖ single i.2 j.2 1 := by
    simp [single_kronecker_single]
  conv_lhs => rw [matrix_eq_sum_single X]
  rw [apply_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [apply_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hs,Channel.tensor_apply,hc,hc]

private theorem trace_single (i j : Fin 2) (z : ℂ) : (single i j z).trace = if i=j then z else 0 := by
  by_cases h : i=j
  · subst j; simp
  · simp [h]

set_option maxHeartbeats 8000000 in
theorem spin_output (C : Channel Qubit Qubit) (l b : ℂ)
    (hc : ∀ X, C.apply X = depol l b X) (x : Q → ℂ) :
    let X := vecMulVec x (star x)
    (C.tensor C).apply X =
      (b*(l+b)*X.trace) • (1 : Matrix Q Q ℂ) + (l*(l+b)) • X -
        (l*b) • vecMulVec (flip x) (star (flip x)) := by
  dsimp only
  rw [tensor_entries C l b hc]
  ext ⟨i,j⟩ ⟨k,h⟩
  simp only [Matrix.sum_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.kronecker_apply,
    depol,trace_single,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases h <;>
    norm_num [Matrix.single,Matrix.trace,Matrix.diag,Pi.star_apply,vecMulVec_apply,
      flip,Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

theorem flip_length (x : Q → ℂ) :
    (vecMulVec (flip x) (star (flip x))).trace = (vecMulVec x (star x)).trace := by
  simp [Matrix.trace,Matrix.diag,vecMulVec_apply,Fintype.sum_prod_type,Fin.sum_univ_two,flip]
  ring

end Renyi.DepolarizingSquare
