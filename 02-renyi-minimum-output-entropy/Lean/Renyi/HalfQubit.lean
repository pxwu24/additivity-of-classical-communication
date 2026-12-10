import Renyi.PureOutput
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-! One-copy determinant and invertibility estimates for the half-order proof.
The output dimension is two; the channel input and environment are arbitrary. -/
namespace Renyi.HalfQubit
open Matrix RenyiChannels Renyi.PureOutput
open scoped Matrix ComplexOrder BigOperators

abbrev Qubit : Basis where
  ι := Fin 2

private theorem det_product (σ : SpectralState Qubit) :
    σ.matrix.det.re = σ.w 0 * σ.w 1 := by
  have h : σ.matrix.det = (diagonal fun i => (σ.w i : ℂ)).det * (σ.Uᴴ * σ.U).det := by
    simp only [SpectralState.matrix, det_mul]
    ring
  rw [h, σ.unitary, det_one, mul_one, det_diagonal, Fin.prod_univ_two,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem weights_sum (σ : SpectralState Qubit) : σ.w 0 + σ.w 1 = 1 := by
  have h := σ.total
  change (∑ i : Fin 2, σ.w i) = 1 at h
  simpa only [Fin.sum_univ_two] using h

/-- The square of the half moment in dimension two is determined by the
determinant of the state matrix. -/
theorem half_moment_sq_eq (σ : SpectralState Qubit) :
    (RenyiBounds.moment (1/2) σ.w)^2 = 1 + 2 * Real.sqrt σ.matrix.det.re := by
  change (∑ i : Fin 2, σ.w i ^ (1/2 : ℝ)) ^ 2 = _
  rw [Fin.sum_univ_two, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    det_product, Real.sqrt_mul (σ.nonneg 0)]
  nlinarith only [Real.sq_sqrt (σ.nonneg 0), Real.sq_sqrt (σ.nonneg 1), weights_sum σ]

/-- Quantitative determinant bound from any two-by-two coefficient matrix
whose left Gram is a realized channel output. -/
theorem half_minMoment_sq_le_one_add_two_norm_det {I : Basis} (C : Channel I Qubit)
    (ρ : SpectralState I) (T : Matrix (Fin 2) (Fin 2) ℂ) (h : C.apply ρ.matrix = T*Tᴴ) :
    (minMoment (1/2) C)^2 ≤ 1 + 2 * ‖T.det‖ := by
  obtain ⟨σ,hσ⟩ := SpectralState.exists_of_density (I := Qubit) (C.apply ρ.matrix)
    (C.preserves_positive ρ.matrix_positive) ((C.preserves_trace _).trans ρ.matrix_trace)
  have hd : σ.matrix.det.re = ‖T.det‖^2 := by
    rw [hσ,h,det_mul,det_conjTranspose]
    simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
  have hlo : minMoment (1/2) C ≤ RenyiBounds.moment (1/2) σ.w := by
    apply csInf_le (s := {m | AttainsMoment (1/2) C m})
    · refine ⟨1, ?_⟩
      rintro m ⟨_,τ,_,rfl⟩
      exact τ.one_le_moment (by norm_num)
    · exact ⟨ρ,σ,hσ.symm,rfl⟩
  have hnonneg := (show (0:ℝ) ≤ 1 by norm_num).trans (minMoment_ge_one (p := 1/2) (by norm_num) C)
  calc
    _ ≤ (RenyiBounds.moment (1/2) σ.w)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (add_nonneg (hnonneg.trans hlo) hnonneg)]
    _ = _ := by rw [half_moment_sq_eq, hd, Real.sqrt_sq (norm_nonneg _)]

theorem isPure_of_det_zero (σ : SpectralState Qubit) (hd : σ.matrix.det = 0) : σ.IsPure := by
  have hz : σ.w 0 * σ.w 1 = 0 := by rw [← det_product σ, hd, Complex.zero_re]
  have hs := weights_sum σ
  rcases mul_eq_zero.mp hz with h | h
  · have h1 : σ.w 1 = 1 := by linarith
    exact ⟨1, fun j => by fin_cases j <;> simp [h,h1]⟩
  · have h0 : σ.w 0 = 1 := by linarith
    exact ⟨0, fun j => by fin_cases j <;> simp [h,h0]⟩

/-- In absence of a pure output every normalized input has invertible output. -/
theorem output_isUnit_of_no_pure_output {I : Basis} (C : Channel I Qubit)
    (hn : ¬ ∃ (ρ : SpectralState I) (σ : SpectralState Qubit),
      C.apply ρ.matrix = σ.matrix ∧ σ.IsPure) (ρ : SpectralState I) :
    IsUnit (C.apply ρ.matrix) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  obtain ⟨σ,hσ⟩ := SpectralState.exists_of_density (I := Qubit) (C.apply ρ.matrix)
    (C.preserves_positive ρ.matrix_positive) ((C.preserves_trace _).trans ρ.matrix_trace)
  exact hn ⟨ρ,σ,hσ.symm,isPure_of_det_zero σ (by rw [hσ,h])⟩

/-- The two full-row-rank hypotheses needed by the frame splitting theorem
can each be discharged by applying this to the corresponding Schmidt column. -/
theorem coefficient_gram_isUnit_of_no_pure_output {I : Basis} (C : Channel I Qubit)
    (hn : ¬ ∃ (ρ : SpectralState I) (σ : SpectralState Qubit),
      C.apply ρ.matrix = σ.matrix ∧ σ.IsPure)
    (v : I.ι → ℂ) (hv : ∑ i, v i * star (v i) = 1) :
    IsUnit (coefficient C v * (coefficient C v)ᴴ) := by
  obtain ⟨ρ,hρ⟩ := SpectralState.exists_of_density (I := I) (vecMulVec v (star v))
    (posSemidef_vecMulVec_self_star v) (show (vecMulVec v (star v)).trace = 1 from hv)
  rw [← partner_output_gram, ← hρ]
  exact output_isUnit_of_no_pure_output C hn ρ

/-- Variant for a square coefficient with the same left Gram as the actual
rectangular Stinespring coefficient of a unit input vector. -/
theorem coefficient_half_minMoment_sq_le {I : Basis} (C : Channel I Qubit)
    (v : I.ι → ℂ) (hv : ∑ i, v i * star (v i) = 1)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (h : T*Tᴴ = coefficient C v * (coefficient C v)ᴴ) :
    (minMoment (1/2) C)^2 ≤ 1 + 2 * ‖T.det‖ := by
  obtain ⟨ρ,hρ⟩ := SpectralState.exists_of_density (I := I) (vecMulVec v (star v))
    (posSemidef_vecMulVec_self_star v) (show (vecMulVec v (star v)).trace = 1 from hv)
  exact half_minMoment_sq_le_one_add_two_norm_det C ρ T
    (by rw [hρ, partner_output_gram, h])

end Renyi.HalfQubit
