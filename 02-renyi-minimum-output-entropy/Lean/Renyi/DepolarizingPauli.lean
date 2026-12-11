import Renyi.DepolarizingMinimum

/-! Four Pauli Kraus operators realize every physically admissible qubit
depolarizing parameter, including the negative part of the interval. -/
noncomputable section
namespace Renyi.DepolarizingChannel
open Matrix RenyiChannels Renyi.HalfOrder
open scoped Matrix ComplexOrder

private abbrev pauliEnv : Basis where ι := Fin 4

private def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1,!![0,1;1,0],!![0,-1;1,0],!![1,0;0,-1]]

private theorem pauli_unitary (i : Fin 4) : (pauli i)ᴴ * pauli i = 1 := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [pauli,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.one_apply]

private def weight (l : ℝ) (i : Fin 4) : ℝ := if i=0 then (1+3*l)/4 else (1-l)/4

private theorem weight_nonneg {l : ℝ} (hl : -1/3 ≤ l) (hl' : l ≤ 1) (i : Fin 4) : 0 ≤ weight l i := by
  unfold weight
  split <;> linarith

private def pauliKraus (l : ℝ) (i : Fin 4) := (Real.sqrt (weight l i) : ℂ) • pauli i

private theorem conjugation_weight {l : ℝ} (hl : -1/3 ≤ l) (hl' : l ≤ 1) (i : Fin 4)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliKraus l i * X * (pauliKraus l i)ᴴ = (weight l i : ℂ) • (pauli i * X * (pauli i)ᴴ) := by
  have h : (Real.sqrt (weight l i) : ℂ) * Real.sqrt (weight l i) = weight l i := by
    exact_mod_cast Real.mul_self_sqrt (weight_nonneg hl hl' i)
  simp only [pauliKraus,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,h]

/-- Kraus channel throughout the complete positive parameter interval. -/
def pauliChannel (l : ℝ) (hl : -1/3 ≤ l) (hl' : l ≤ 1) : Channel Qubit Qubit where
  env := pauliEnv
  K := pauliKraus l
  complete := by
    have hp (i : Fin 4) : (pauliKraus l i)ᴴ * pauliKraus l i = (weight l i : ℂ) • 1 := by
      have h : (Real.sqrt (weight l i) : ℂ) * Real.sqrt (weight l i) = weight l i := by
        exact_mod_cast Real.mul_self_sqrt (weight_nonneg hl hl' i)
      simp only [pauliKraus,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
        Matrix.mul_smul,smul_smul,h,pauli_unitary]
    change ∑ i : Fin 4, _ = _
    simp_rw [hp]
    rw [← Finset.sum_smul]
    have hw : (∑ i : Fin 4, (weight l i : ℂ)) = 1 := by
      simp [Fin.sum_univ_succ,weight]
      ring
    rw [hw,one_smul]

theorem pauliChannel_apply (l : ℝ) (hl : -1/3 ≤ l) (hl' : l ≤ 1) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliChannel l hl hl').apply X =
      (l : ℂ) • X + ((((1-l)/2 : ℝ) : ℂ)*X.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  change (∑ i : Fin 4, pauliKraus l i * X * (pauliKraus l i)ᴴ) = _
  simp_rw [conjugation_weight hl hl']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ,Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.vecMul,dotProduct,Matrix.trace,pauli,weight] <;> ring

/-- Unconditional two-copy additivity for every physical parameter, including
the extreme value −1/3, and every fractional Rényi order. -/
theorem pauliChannel_square_additivity {l p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hl : -1/3 ≤ l) (hl' : l ≤ 1) :
    minEntropy p ((pauliChannel l hl hl').tensor (pauliChannel l hl hl')) =
      minEntropy p (pauliChannel l hl hl') + minEntropy p (pauliChannel l hl hl') :=
  square_additivity _ hp hp' (by linarith) hl' (pauliChannel_apply l hl hl')

end Renyi.DepolarizingChannel
