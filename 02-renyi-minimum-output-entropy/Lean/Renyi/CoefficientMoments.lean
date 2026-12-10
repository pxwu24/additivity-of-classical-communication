import Renyi.HalfOrder

/-! # Homogeneous moment bounds for channel coefficients

The norm of a Kraus coefficient matrix fixes the scale of its unnormalized
output state. Normalizing that state gives the channel moment bounds above
and below order one. All statements include zero coefficient matrices.
-/

noncomputable section
namespace Renyi.CoefficientMoments

open Matrix RenyiChannels RenyiAntinorm Renyi.PureOutput Renyi.HalfOrder Renyi.ScalarTriangle
open scoped Matrix ComplexOrder MatrixOrder

private theorem scaled_gram {J P : Basis} (D : Channel J P) (v : J.ι → ℂ)
    {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) (σ : SpectralState P)
    (hσ : coefficient D v * (coefficient D v)ᴴ = t • σ.matrix) :
    trPower p (coefficient D v * (coefficient D v)ᴴ) = t ^ p * RenyiBounds.moment p σ.w ∧
      coefficientSize (coefficient D v) ^ (2*p) = t ^ p := by
  constructor
  · rw [hσ, trPower_smul hp ht σ.matrix_positive,
      trPower_eq_sum_eigenvalues _ σ.matrix_positive, state_moment_eq_spectral]
  · rw [coefficientSize, hσ, Matrix.trace_smul, σ.matrix_trace, Complex.real_smul,
      mul_one, Complex.ofReal_re, Real.sqrt_eq_rpow, ← Real.rpow_mul ht]
    congr 1
    ring

/-- Upper bound for every unnormalized input vector at orders above one. -/
theorem coefficient_moment_upper {J P : Basis} (D : Channel J P) {p : ℝ}
    (hp : 1 < p) (v : J.ι → ℂ) :
    trPower p (coefficient D v * (coefficient D v)ᴴ) ≤
      maxMoment p D * coefficientSize (coefficient D v) ^ (2*p) := by
  obtain ⟨t, σ, ht, hσ, hk⟩ := partner_bound_of_normalized D
    (p := p) (f := fun x => -x) (k := -maxMoment p D) (fun ρ σ h => neg_le_neg
      (le_csSup (bounded_moments D hp) (show AttainsMoment p D _ from ⟨ρ,σ,h,rfl⟩))) v
  rw [partner_output_gram] at hσ
  obtain ⟨hm, hs⟩ := scaled_gram D v (zero_lt_one.trans hp) ht σ hσ
  rw [hm, hs, mul_comm (maxMoment p D)]
  rcases hk with rfl | h
  · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  · exact mul_le_mul_of_nonneg_left (neg_le_neg_iff.mp h) (Real.rpow_nonneg ht _)

/-- Lower bound for every unnormalized input vector at orders strictly between
zero and one. -/
theorem coefficient_moment_lower {J P : Basis} (D : Channel J P) {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) (v : J.ι → ℂ) :
    minMoment p D * coefficientSize (coefficient D v) ^ (2*p) ≤
      trPower p (coefficient D v * (coefficient D v)ᴴ) := by
  obtain ⟨t, σ, ht, hσ, hk⟩ := partner_above D hp' v
  rw [partner_output_gram] at hσ
  obtain ⟨hm, hs⟩ := scaled_gram D v hp ht σ hσ
  rw [hm, hs, mul_comm (minMoment p D)]
  rcases hk with rfl | h
  · simp [Real.zero_rpow hp.ne']
  · exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht _)

private theorem schatten_eq_right (q : ℝ) (T : Mat) :
    schatten q T = (trPower (q/2) (Tᴴ * T)) ^ (1/q) := by
  rw [trPower_eq_sum_eigenvalues _ (posSemidef_conjTranspose_mul_self T)]
  rfl

/-- The scalar coefficient's left Gram trace power is its `2p` Schatten power. -/
theorem scalar_moment_eq_schatten_pow {p : ℝ} (hp : 0 < p) (T : Mat) :
    trPower p (T * Tᴴ) = schatten (2*p) T ^ (2*p) := by
  rw [schatten_eq_right, show 2*p/2 = p by ring, one_div,
      Real.rpow_inv_rpow (trPower_nonneg _ _) (by positivity : 2*p ≠ 0)]
  rw [trPower_eq_sum_eigenvalues _ (posSemidef_self_mul_conjTranspose _),
      trPower_eq_sum_eigenvalues _ (posSemidef_conjTranspose_mul_self _)]
  exact complementary_moment T hp.ne'

/-- Simultaneous nonnegative rescaling of the three entries rescales the
scalar Schatten expression at every positive order. -/
theorem scalar_triangle_homogeneous {q a : ℝ} (hq : 0 < q) (ha : 0 ≤ a)
    (x y z : ℝ) : schatten q (triangle (a*x) (a*y) (a*z)) = a * schatten q (triangle x y z) := by
  have he : triangle (a*x) (a*y) (a*z) = a • triangle x y z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triangle, Matrix.smul_apply, Complex.real_smul]
  let T := triangle x y z
  have hg : (a • T)ᴴ * (a • T) = (a*a) • (Tᴴ * T) := by
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [he]
  change schatten q (a • T) = a * schatten q T
  rw [schatten_eq_right, schatten_eq_right, hg,
      trPower_smul (half_pos hq) (mul_nonneg ha ha) (posSemidef_conjTranspose_mul_self T),
      Real.mul_rpow (Real.rpow_nonneg (mul_nonneg ha ha) _) (trPower_nonneg _ _),
      ← Real.rpow_mul (mul_nonneg ha ha), show (q/2)*(1/q) = 1/2 by field_simp,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul_self ha]

end Renyi.CoefficientMoments
