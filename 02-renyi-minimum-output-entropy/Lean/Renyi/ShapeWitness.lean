import Renyi.Variational
import Renyi.ScalarWeightBounds
import Renyi.BoundedCompression

/-! Assembly of the analytic and geometric parts of the minimum-ratio argument. -/
noncomputable section
namespace Renyi.ShapeWitness
open Matrix Renyi.GeneralCompression Renyi.Variational Renyi.BoundedCompression
open scoped Matrix MatrixOrder ComplexOrder
variable {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]
  [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u]

omit [DecidableEq t] [DecidableEq u] in
/-- The mass ratio uses exactly the scalar Schatten comparison of the manuscript. -/
theorem lower_iff_mass {p : ℝ} (hp : 0 < p) (L : Matrix r t ℂ)
    (M : Matrix s t ℂ) (N : Matrix s u ℂ) :
    LowerCompressionAt p L M N ↔ compressedMass p L M N ≤ gramMass p (fromBlocks L 0 M N) := by
  have h : compressedMass p L M N = gramMass p (normTriangle p L M N) := by
    simpa only [compressedMass, gramMass, normTriangle, gramNorm, one_div] using
      ScalarWeights.mass_eq_triangle_trPower hp (gramMass_nonneg p L) (gramMass_nonneg p M)
        (gramMass_nonneg p N)
  rw [h]
  exact Real.rpow_le_rpow_iff (gramMass_nonneg p _) (gramMass_nonneg p _)
    (inv_pos.mpr (mul_pos (by norm_num) hp))

/-- A violating minimizer satisfies the precise weighted inequalities that
yield reduction to its middle rank. The analytic differential hypotheses
are displayed on its three blocks and the full triangle. -/
theorem weighted_minimizer {p δ : ℝ} (hp : 0 < p) (hp' : p < 1) (hδ : δ < 1)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) (hm : MinimizesRatio p δ L M N)
    (hL : HasMassDerivative p L) (hM : HasMassDerivative p M) (hN : HasMassDerivative p N)
    (hZ : HasMassDerivative p (fromBlocks L (0 : Matrix r u ℂ) M N)) :
    ¬ LowerCompressionAt p L M N ∧ WeightedGrams p L M N := by
  have hv := (hm.attains_mass L M N).trans_lt (mul_lt_of_lt_one_left hm.domain hδ)
  have hstat := stationary_of_violating_minimum L M N hp hp' hδ hm hL hM hN hZ
  have he := VariationalKernel.weighted_bounds_of_stationary L M N hp hp'.le hstat
  obtain ⟨hx,hy,hz⟩ := ViolationInterior.masses_pos_of_violation hp hp' L M N hv
  obtain ⟨hu,hw⟩ := ScalarWeightBounds.kernel_coefficients_pos hp hp' hx hy hz hδ
  exact ⟨fun hl => hv.not_ge ((lower_iff_mass hp L M N).mp hl), _, _, _, hu, hw, he⟩

end Renyi.ShapeWitness
