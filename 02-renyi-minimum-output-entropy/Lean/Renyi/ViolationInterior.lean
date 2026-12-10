import Renyi.ScalarWeights
import Renyi.DimensionCompression

/-! Boundary triples obey reverse compression below order one. A strict
violation therefore lies in the positive domain of the scalar gradient. -/

noncomputable section
namespace Renyi.ViolationInterior

open Matrix RenyiAntinorm Renyi.GeneralCompression Renyi.ScalarWeights
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

private theorem gramPower_det_zero {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    gramPower p t 0 = t^p := by
  simp only [gramPower, high, low, mul_zero, sub_zero, Real.sqrt_sq ht, sub_self, zero_div,
    Real.zero_rpow hp.ne', add_zero]
  congr 1
  ring

private theorem gramPower_pair (p x z : ℝ) : gramPower p (x+z) (x*z) = x^p + z^p := by
  simp only [gramPower, high, low, show (x+z)^2 - 4*(x*z) = (x-z)^2 by ring,
    Real.sqrt_sq_eq_abs]
  rcases le_total z x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), show (x+z+(x-z))/2 = x by ring,
      show (x+z-(x-z))/2 = z by ring]
  · rw [abs_of_nonpos (sub_nonpos.mpr h), show (x+z+ -(x-z))/2 = z by ring,
      show (x+z- -(x-z))/2 = x by ring, add_comm]

private theorem mass_zero_left {p y z : ℝ} (hp : 0 < p) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    mass p 0 y z = (y ^ p⁻¹ + z ^ p⁻¹)^p := by
  simp only [mass, massTrace, massDet, one_div, Real.zero_rpow (inv_pos.mpr hp).ne', zero_add,
    zero_mul]
  exact gramPower_det_zero hp (add_nonneg (Real.rpow_nonneg hy _) (Real.rpow_nonneg hz _))

private theorem mass_zero_right {p x y : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mass p x y 0 = (x ^ p⁻¹ + y ^ p⁻¹)^p := by
  simp only [mass, massTrace, massDet, one_div, Real.zero_rpow (inv_pos.mpr hp).ne', add_zero,
    mul_zero]
  exact gramPower_det_zero hp (add_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _))

private theorem mass_zero_middle {p x z : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    mass p x 0 z = x+z := by
  simp only [mass, massTrace, massDet, one_div, Real.zero_rpow (inv_pos.mpr hp).ne', add_zero,
    gramPower_pair, Real.rpow_inv_rpow hx hp.ne', Real.rpow_inv_rpow hz hp.ne']

private theorem gramMass_zero {r t : Type*} [Fintype r] [Fintype t] [DecidableEq r]
    {p : ℝ} (hp : 0 < p) : gramMass p (0 : Matrix r t ℂ) = 0 := by
  simp [gramMass, trPower_zero hp.ne']

/-- A rectangular block has zero Gram mass exactly when it is the zero block. -/
theorem gramMass_eq_zero_iff {r t : Type*} [Fintype r] [Fintype t] [DecidableEq r] [DecidableEq t]
    {p : ℝ} (hp : 0 < p) (X : Matrix r t ℂ) : gramMass p X = 0 ↔ X = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ gramMass_zero hp⟩
  have hX := DimensionCompression.op_le_gramNorm hp X
  rw [gramNorm, h, Real.zero_rpow (inv_ne_zero (mul_pos (by norm_num) hp).ne')] at hX
  exact norm_eq_zero.mp (le_antisymm hX (norm_nonneg _))

private theorem gramMass_right {r t : Type*} [Fintype r] [Fintype t] [DecidableEq r] [DecidableEq t]
    {p : ℝ} (hp : 0 < p) (X : Matrix r t ℂ) : gramMass p X = trPower p (Xᴴ * X) := by
  rw [gramMass, trPower_eq_sum_eigenvalues _ (posSemidef_self_mul_conjTranspose _),
    trPower_eq_sum_eigenvalues _ (posSemidef_conjTranspose_mul_self _)]
  exact PureOutput.complementary_moment X hp.ne'

/-- A strict violation has three strictly positive block masses. This holds
on every finite rectangular shape, without a minimizing assumption. -/
theorem masses_pos_of_violation {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u]
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ)
    (hv : gramMass p (fromBlocks L 0 M N) < mass p (gramMass p L) (gramMass p M) (gramMass p N)) :
    0 < gramMass p L ∧ 0 < gramMass p M ∧ 0 < gramMass p N := by
  refine ⟨(gramMass_nonneg _ _).lt_of_ne ?_, (gramMass_nonneg _ _).lt_of_ne ?_,
    (gramMass_nonneg _ _).lt_of_ne ?_⟩
  · intro h
    obtain rfl := (gramMass_eq_zero_iff hp L).mp h.symm
    rw [gramMass_zero hp, mass_zero_left hp (gramMass_nonneg _ _) (gramMass_nonneg _ _)] at hv
    exact hv.not_ge (zero_left_triangle (i := r) hp hp'.le M N)
  · intro h
    obtain rfl := (gramMass_eq_zero_iff hp M).mp h.symm
    rw [gramMass_zero hp, mass_zero_middle hp (gramMass_nonneg _ _) (gramMass_nonneg _ _)] at hv
    exact hv.ne (zero_middle_triangle (j := t) (k := s) p L N)
  · intro h
    obtain rfl := (gramMass_eq_zero_iff hp N).mp h.symm
    rw [gramMass_zero hp, mass_zero_right hp (gramMass_nonneg _ _) (gramMass_nonneg _ _),
      gramMass_right hp, gramMass_right hp, gramMass_right hp] at hv
    exact hv.not_ge (zero_right_triangle (l := u) hp hp'.le L M)

end Renyi.ViolationInterior
