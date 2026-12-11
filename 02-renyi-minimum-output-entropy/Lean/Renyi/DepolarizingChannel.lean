import Renyi.GeneralInput
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases

/-! The depolarizing qubit channel and its single-copy product witness. -/
noncomputable section
namespace Renyi.DepolarizingChannel
open Matrix RenyiChannels Renyi.GeneralInput Renyi.HalfOrder RenyiAntinorm
open scoped BigOperators Matrix ComplexOrder

abbrev environment : Basis where
  ι := Unit ⊕ (Fin 2 × Fin 2)

/-- The identity branch and the four matrix units of the completely depolarizing branch. -/
def kraus (l : ℝ) : environment.ι → Matrix (Fin 2) (Fin 2) ℂ
  | .inl _ => (Real.sqrt l : ℂ) • 1
  | .inr ij => single ij.1 ij.2 (Real.sqrt ((1-l)/2) : ℂ)

private theorem sq_sqrt {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) * Real.sqrt x = x := by
  exact_mod_cast Real.mul_self_sqrt hx

/-- The Kraus representation of depolarization for a nonnegative shrinking factor. -/
def channel (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) : Channel Qubit Qubit where
  env := environment
  K := kraus l
  complete := by
    have h := sq_sqrt hl
    have h' := sq_sqrt (show 0 ≤ (1-l)/2 by linarith)
    change ∑ k : Unit ⊕ (Fin 2 × Fin 2), (kraus l k)ᴴ * kraus l k = _
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_unique,
      kraus, conjTranspose_smul, conjTranspose_one, conjTranspose_single,
      Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul, mul_one, smul_smul,
      single_mul_single_same, h, h']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply,Matrix.smul_apply]

theorem channel_apply (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (channel l hl hl').apply X =
      (l : ℂ) • X + ((((1-l)/2 : ℝ) : ℂ)*X.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := sq_sqrt hl
  have h' := sq_sqrt (show 0 ≤ (1-l)/2 by linarith)
  have sandwich (z : ℂ) :
      (Real.sqrt ((1-l)/2) : ℂ) * z * Real.sqrt ((1-l)/2) = (((1-l)/2 : ℝ) : ℂ) * z := by
    linear_combination z * h'
  change (∑ k : Unit ⊕ (Fin 2 × Fin 2), kraus l k * X * (kraus l k)ᴴ) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_unique,
    kraus, conjTranspose_smul, conjTranspose_one, conjTranspose_single, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, single_mul_mul_single, h, sandwich]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply,Matrix.smul_apply,Matrix.trace,Fin.sum_univ_two] <;> ring

/-- Moment of the output on the first standard basis state. -/
def value (l p : ℝ) : ℝ := ((1+l)/2)^p + ((1-l)/2)^p

private def diagonalState (w : Fin 2 → ℝ) (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    SpectralState Qubit := ⟨1,by simp,w,hn,hs⟩

theorem attains_value (C : Channel Qubit Qubit) {l : ℝ} (hl : -1 ≤ l) (hl' : l ≤ 1)
    (hc : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, C.apply X =
      (l : ℂ) • X + ((((1-l)/2 : ℝ) : ℂ)*X.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (p : ℝ) : AttainsMoment p C (value l p) := by
  let ρ := diagonalState ![1,0] (by intro i; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two])
  let σ := diagonalState ![(1+l)/2,(1-l)/2]
    (by intro i; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_two]; ring)
  refine ⟨ρ,σ,?_,?_⟩
  · rw [hc,ρ.matrix_trace]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρ,σ,diagonalState,SpectralState.matrix,Matrix.add_apply,Matrix.smul_apply]
    ring
  · simp [value,σ,diagonalState,RenyiBounds.moment,Fin.sum_univ_two]

/-- A uniform bound on vector inputs gives a bound on the optimized channel moment. -/
theorem minMoment_ge_of_vectors {I O : Basis} (C : Channel I O) {p k : ℝ}
    (hp : 0 < p) (hp' : p < 1)
    (h : ∀ ψ : I.ι → ℂ, (vecMulVec ψ (star ψ)).trace = 1 →
      k ≤ trPower p (C.apply (vecMulVec ψ (star ψ)))) :
    k ≤ minMoment p C := by
  classical
  obtain ⟨i⟩ := I.nonempty
  let ρ : SpectralState I :=
    ⟨1, by simp, (fun j => if j=i then 1 else 0), (by intro j; split <;> norm_num), (by simp)⟩
  obtain ⟨σ,he⟩ := SpectralState.exists_of_density (I := O) (C.apply ρ.matrix)
    (C.preserves_positive ρ.matrix_positive) ((C.preserves_trace _).trans ρ.matrix_trace)
  apply le_csInf (s := {m | AttainsMoment p C m}) ⟨_,ρ,σ,he.symm,rfl⟩
  rintro _ ⟨ρ,σ,ho,rfl⟩
  apply moment_lower_of_pure hp.le hp'.le C _ ρ σ ho
  intro τ υ ht hu
  obtain ⟨j,hj⟩ := ht
  let ψ := fun k => τ.U k j
  have hv : τ.matrix = vecMulVec ψ (star ψ) := by
    ext a b
    rw [SpectralState.matrix, Matrix.mul_apply]
    simp [Matrix.mul_diagonal,hj,Matrix.conjTranspose_apply,Matrix.vecMulVec_apply,ψ,apply_ite Complex.ofReal]
  rw [state_moment_eq_trPower,← hu,hv]
  exact h ψ (hv ▸ τ.matrix_trace)

theorem minima_of_square_lower (C : Channel Qubit Qubit) {l p : ℝ}
    (hp' : p < 1) (hl : -1 ≤ l) (hl' : l ≤ 1)
    (hc : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, C.apply X =
      (l : ℂ) • X + ((((1-l)/2 : ℝ) : ℂ)*X.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hs : (value l p)^2 ≤ minMoment p (C.tensor C)) :
    minMoment p C = value l p ∧ minMoment p (C.tensor C) = (value l p)^2 := by
  have ha := attains_value C hl hl' hc p
  have hv : minMoment p C ≤ value l p := by
    apply csInf_le (s := {m | AttainsMoment p C m}) _ ha
    exact ⟨1, by rintro m ⟨_,σ,_,rfl⟩; exact σ.one_le_moment hp'.le⟩
  have hpos := minMoment_ge_one hp' C
  have ht := minMoment_tensor_le_product hp' C C
  have ht' : minMoment p (C.tensor C) ≤ (value l p)^2 := by
    rw [pow_two]
    exact ht.trans (mul_self_le_mul_self (by linarith) hv)
  have hEq := le_antisymm ht' hs
  exact ⟨by rw [hEq] at ht; nlinarith [sq_nonneg (minMoment p C - value l p)],hEq⟩

end Renyi.DepolarizingChannel
