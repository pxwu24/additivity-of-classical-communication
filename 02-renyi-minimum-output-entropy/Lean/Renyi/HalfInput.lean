import Renyi.SchmidtInputs
import Renyi.HalfOrder

/-! Channel-level reduction at order one half to orthogonal Schmidt coordinates
and the left Gram matrix of the ordinary tensor Kraus coefficient. -/

namespace Renyi.HalfInput
open Matrix RenyiChannels Renyi.PureOutput Renyi.HalfOrder Renyi.SchmidtInputs RenyiAntinorm
open scoped Matrix MatrixOrder ComplexOrder BigOperators Kronecker Norms.L2Operator
noncomputable section

/-- The tensor Kraus coefficient for the two orthogonal Schmidt terms. -/
def schmidtCoefficient {O J B : Basis} (C : Channel Qubit O) (D : Channel J B)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (Y : Matrix (Fin 2) J.ι ℂ) :
    Matrix (O.ι × B.ι) (C.env.ι × D.env.ι) ℂ :=
  coefficient C (U.val.col 0) ⊗ₖ coefficient D (Y.row 0) +
    coefficient C (U.val.col 1) ⊗ₖ coefficient D (Y.row 1)

def schmidtGram {O J B : Basis} (C : Channel Qubit O) (D : Channel J B)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (Y : Matrix (Fin 2) J.ι ℂ) :
    Matrix (O.ι × B.ι) (O.ι × B.ι) ℂ :=
  schmidtCoefficient C D U Y * (schmidtCoefficient C D U Y)ᴴ

/-- A pure joint input admits normalized Schmidt data and its actual channel
output is exactly that data's left Gram matrix. -/
theorem pure_input_schmidt_gram {O J B : Basis} (C : Channel Qubit O) (D : Channel J B)
    (ρ : SpectralState (Qubit.prod J)) (hρ : ρ.IsPure) :
    ∃ (U : Matrix.unitaryGroup (Fin 2) ℂ) (Y : Matrix (Fin 2) J.ι ℂ) (w : Fin 2 → ℝ),
      Y * Yᴴ = diagonal (fun i => (w i : ℂ)) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (C.tensor D).apply ρ.matrix = schmidtGram C D U Y := by
  classical
  obtain ⟨k,hk⟩ := hρ
  let v := ρ.U.col k
  have hv : ρ.matrix = vecMulVec v (star v) := by
    ext i j
    rw [SpectralState.matrix, Matrix.mul_apply]
    simp [Matrix.mul_diagonal,hk,Matrix.conjTranspose_apply,Matrix.vecMulVec_apply,v,Matrix.col,
      apply_ite Complex.ofReal]
  let P : Matrix (Fin 2) J.ι ℂ := fun i j => v (i,j)
  have ht : (P * Pᴴ).trace = 1 := by
    have h := ρ.matrix_trace
    rw [hv] at h
    change (∑ i : Fin 2, ∑ j : J.ι, v (i,j) * star (v (i,j))) = 1
    change (∑ z : Fin 2 × J.ι, v z * star (v z)) = 1 at h
    simpa only [Fintype.sum_prod_type] using h
  obtain ⟨U,Y,w,hP,hY,hw,h1⟩ := schmidt_rows P ht
  refine ⟨U,Y,w,hY,hw,h1,?_⟩
  have he : v = productVec (U.val.col 0) (Y.row 0) + productVec (U.val.col 1) (Y.row 1) := by
    funext ⟨i,j⟩
    have hh := congrArg (fun X : Matrix (Fin 2) J.ι ℂ => X i j) hP
    change v (i,j) = U.val i 0 * Y 0 j + U.val i 1 * Y 1 j
    simpa only [Matrix.mul_apply,Fin.sum_univ_two,P] using hh
  rw [hv,he]
  exact tensor_two_term_output C D _ _ _ _

/-- From the Schmidt-coordinate Gram bound to strong additivity of actual
minimum output entropy. Mixed joint inputs are covered by moment concavity.
The Schmidt weights may include zero. -/
theorem additive_of_schmidt_gram {O J B : Basis} (C : Channel Qubit O) (D : Channel J B)
    (lower : ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) (Y : Matrix (Fin 2) J.ι ℂ) (w : Fin 2 → ℝ),
      Y * Yᴴ = diagonal (fun i => (w i : ℂ)) → (∀ i, 0 ≤ w i) → (∑ i,w i) = 1 →
      minMoment (1/2) C * minMoment (1/2) D ≤ trPower (1/2) (schmidtGram C D U Y)) :
    minEntropy (1/2) (C.tensor D) = minEntropy (1/2) C + minEntropy (1/2) D := by
  apply (tensor_additive_iff (by norm_num) C D).mpr
  rintro s ⟨ρ,σ,hout,rfl⟩
  have pureLower (ξ : SpectralState (Qubit.prod J)) (τ : SpectralState (O.prod B)) (hξ : ξ.IsPure)
      (he : (C.tensor D).apply ξ.matrix = τ.matrix) :
      minMoment (1/2) C * minMoment (1/2) D ≤ RenyiBounds.moment (1/2) τ.w := by
    obtain ⟨U,Y,w,hY,hw,h1,hG⟩ := pure_input_schmidt_gram C D ξ hξ
    rw [state_half_moment,← he,hG]
    exact lower U Y w hY hw h1
  have hx := moment_lower_of_pure (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (C.tensor D) pureLower ρ σ hout
  rw [minEntropy_eq_log_minMoment (by norm_num) C,minEntropy_eq_log_minMoment (by norm_num) D,
    ← add_div,← Real.log_mul (lt_of_lt_of_le zero_lt_one (minMoment_ge_one (by norm_num) C)).ne'
      (lt_of_lt_of_le zero_lt_one (minMoment_ge_one (by norm_num) D)).ne']
  change _ ≤ Real.log (RenyiBounds.moment (1/2) σ.w) / (1-(1/2:ℝ)) / Real.log 2
  rw [div_div]
  apply div_le_div_of_nonneg_right
  · exact Real.log_le_log (mul_pos (lt_of_lt_of_le zero_lt_one (minMoment_ge_one (by norm_num) C))
      (lt_of_lt_of_le zero_lt_one (minMoment_ge_one (by norm_num) D))) hx
  · exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))

end
end Renyi.HalfInput
