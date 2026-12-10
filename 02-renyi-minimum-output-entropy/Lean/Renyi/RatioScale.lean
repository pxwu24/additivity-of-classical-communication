import Renyi.Variational

/-! Positive real rescaling preserves the compression ratio, including the
case in which all blocks vanish. -/

noncomputable section
namespace Renyi.RatioScale

open Matrix RenyiAntinorm Renyi.GeneralCompression Renyi.Variational
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem gramMass_smul {r t : Type*} [Fintype r] [Fintype t] [DecidableEq r]
    {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (X : Matrix r t ℂ) :
    gramMass p (a • X) = a ^ (2*p) * gramMass p X := by
  have hg : (a • X)*(a • X)ᴴ = (a*a) • (X*Xᴴ) := by
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [gramMass, hg, trPower_smul hp (mul_nonneg ha ha) (posSemidef_self_mul_conjTranspose _),
    Real.rpow_mul ha, Real.rpow_two, pow_two]
  rfl

private theorem gramNorm_smul {r t : Type*} [Fintype r] [Fintype t] [DecidableEq r]
    {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (X : Matrix r t ℂ) :
    gramNorm p (a • X) = a * gramNorm p X := by
  simp only [gramNorm, gramMass_smul hp ha, Real.mul_rpow (Real.rpow_nonneg ha _) (gramMass_nonneg _ _),
    Real.rpow_rpow_inv ha (mul_pos (by norm_num : (0:ℝ)<2) hp).ne']

variable {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]
  [DecidableEq r] [DecidableEq s]

/-- The scalar denominator is the actual Gram moment of the norm triangle. -/
theorem compressedMass_eq {p : ℝ} (hp : 0 < p)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) :
    compressedMass p L M N = gramMass p (normTriangle p L M N) := by
  simpa only [compressedMass,normTriangle,gramNorm,one_div,gramMass] using
    ScalarWeights.mass_eq_triangle_trPower hp (gramMass_nonneg p L) (gramMass_nonneg p M) (gramMass_nonneg p N)

theorem compressedMass_smul {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) :
    compressedMass p (a • L) (a • M) (a • N) = a ^ (2*p) * compressedMass p L M N := by
  rw [compressedMass_eq hp, compressedMass_eq hp]
  have he : normTriangle p (a • L) (a • M) (a • N) = a • normTriangle p L M N := by
    simp only [normTriangle, gramNorm_smul hp ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ScalarTriangle.triangle,Matrix.smul_apply,Complex.real_smul]
  rw [he, gramMass_smul hp ha]

/-- The natural ratio is invariant along each ray, without an assumption on
the denominator. -/
theorem triangleRatio_smul {p a : ℝ} (hp : 0 < p) (ha : 0 < a)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) :
    triangleRatio p (a • L) (a • M) (a • N) = triangleRatio p L M N := by
  have he : fromBlocks (a • L) (0 : Matrix r u ℂ) (a • M) (a • N) = a • fromBlocks L 0 M N := by
    simp [Matrix.fromBlocks_smul]
  simp only [triangleRatio, he, gramMass_smul hp ha.le, compressedMass_smul hp ha.le,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos ha (2*p)).ne']

end Renyi.RatioScale
