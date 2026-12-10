import Renyi.RatioScale
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Global support of the scalar triangle mass. The only external input is the
two-summand scalar direct-sum specialization of the King–Nathanson diagonal
block inequality (I1). Homogeneity and contact at the point of differentiation
are proved independently of that input. -/

noncomputable section
namespace Renyi.ScalarSupport

open Matrix Filter Renyi.ScalarWeights Renyi.Variational Renyi.GeneralCompression
open scoped Matrix MatrixOrder Topology

/-- The two-diagonal-entry instance of (I1), written in the masses of the two
scalar triangles. It applies in the manuscript at 1 < 2p < 2. -/
def DiagonalSubadditivity (p : ℝ) : Prop :=
  ∀ {x y z X Y Z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ X → 0 ≤ Y → 0 ≤ Z →
    mass p (x+X) (y+Y) (z+Z) ≤ mass p x y z + mass p X Y Z

/-- Degree-one homogeneity holds throughout the closed nonnegative octant. -/
theorem mass_homogeneous {p t x y z : ℝ} (hp : 0 < p) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    mass p (t*x) (t*y) (t*z) = t*mass p x y z := by
  let e := 1/(2*p)
  let D := ScalarTriangle.triangle (x^e) (y^e) (z^e)
  have he : ScalarTriangle.triangle ((t*x)^e) ((t*y)^e) ((t*z)^e) = (t^e) • D := by
    simp only [Real.mul_rpow ht hx, Real.mul_rpow ht hy, Real.mul_rpow ht hz, D]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ScalarTriangle.triangle, Matrix.smul_apply, Complex.real_smul]
  have hg : (t^e)^(2*p) = t := by
    rw [← Real.rpow_mul ht, show e*(2*p)=1 by dsimp [e]; field_simp, Real.rpow_one]
  rw [mass_eq_triangle_trPower hp (mul_nonneg ht hx) (mul_nonneg ht hy) (mul_nonneg ht hz),
    mass_eq_triangle_trPower hp hx hy hz]
  change gramMass p (ScalarTriangle.triangle ((t*x)^e) ((t*y)^e) ((t*z)^e)) =
    t * gramMass p D
  rw [he, RatioScale.gramMass_smul hp (Real.rpow_nonneg ht _), hg]

private theorem ray_gradient {p x y z : ℝ} (hp : 0 < p) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (X Y Z : ℝ) :
    HasDerivAt (fun t : ℝ => mass p (x+t*X) (y+t*Y) (z+t*Z))
      (weightL p x y z * X + weightM p x y z * Y + weightN p x y z * Z) 0 := by
  have hd (a b : ℝ) : HasDerivAt (fun t : ℝ => a+t*b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  simpa only [zero_mul, add_zero, weightL,weightM,weightN] using
    mass_gradient hp (hd x X) (hd y Y) (hd z Z) (by simpa) (by simpa) (by simpa)

/-- Global tangent inequality. The comparison point may have zero coordinates. -/
theorem tangent_support {p x y z X Y Z : ℝ} (hp : 0 < p) (hI1 : DiagonalSubadditivity p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    weightL p x y z * X + weightM p x y z * Y + weightN p x y z * Z ≤ mass p X Y Z := by
  have hd := (ray_gradient hp hx hy hz X Y Z).tendsto_slope_zero_right
  simp only [zero_add, zero_mul, add_zero, smul_eq_mul] at hd
  apply le_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h := hI1 hx.le hy.le hz.le (mul_nonneg ht.le hX) (mul_nonneg ht.le hY) (mul_nonneg ht.le hZ)
  rw [mass_homogeneous hp ht.le hX hY hZ] at h
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ ht).mpr (by linarith)

/-- The tangent agrees with the mass at the point of differentiation.
No diagonal compression hypothesis is required for this Euler identity. -/
theorem tangent_contact {p x y z : ℝ} (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    weightL p x y z * x + weightM p x y z * y + weightN p x y z * z = mass p x y z := by
  have hd := ray_gradient hp hx hy hz x y z
  have hlin : HasDerivAt (fun t : ℝ => (1+t)*mass p x y z) (mass p x y z) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (mass p x y z))
  apply hd.unique (hlin.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (show (-1 : ℝ)<0 by norm_num)] with t ht
  rw [← mass_homogeneous hp (show 0 ≤ 1+t by linarith) hx.le hy.le hz.le]
  simp only [add_mul, one_mul]

end Renyi.ScalarSupport
