import Renyi.CompressionContinuity

/-!
# Explicit interpolation kernels

The two affine interpolants and the interpolant in the powers 1 and
w^d are specified below. If the evaluation point coincides with a node,
the interpolation error vanishes. The residual equations then hold for
any choice of kernel value. We use the integral formulas at these points.
-/

noncomputable section

namespace Renyi.TwoCompressions

open MeasureTheory StieltjesKernel OuterPinching TriangularHessian

/-- Slope with respect to the coordinate w^d. For d = 1 this is the
ordinary divided difference, with the derivative at repeated nodes. -/
def interpolationSlope (d : ℝ) (f : ℝ → ℝ) (s u : ℝ) :=
  if s = u then deriv f s / (d * s ^ (d - 1))
  else (f u - f s) / (u ^ d - s ^ d)

private theorem slope_identity {d : ℝ} (hd : 0 < d) (f : ℝ → ℝ)
    {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    interpolationSlope d f s u * (u ^ d - s ^ d) = f u - f s := by
  by_cases h : s = u
  · subst u
    simp
  · have hne : u ^ d ≠ s ^ d := by
      rcases lt_or_gt_of_ne h with h₁ | h₁
      · exact (Real.rpow_lt_rpow hs.le h₁ hd).ne'
      · exact (Real.rpow_lt_rpow hu.le h₁ hd).ne
    simp only [interpolationSlope, h, ite_false, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]

/-- The negative second divided difference of f. -/
def affineKernel (f : ℝ → ℝ) (boundary : ℝ → ℝ → ℝ → ℝ) (z s u : ℝ) :=
  if (s-z)*(u-z) = 0 then boundary z s u
  else (f s + interpolationSlope 1 f s u * (z-s) - f z) / ((s-z)*(u-z))

def affineData (f : ℝ → ℝ) (boundary : ℝ → ℝ → ℝ → ℝ) :
    DiagonalData f (affineKernel f boundary) where
  slope := interpolationSlope 1 f
  residual := by
    intro s u z hs hu _
    unfold affineKernel
    split
    · rename_i he
      rw [he, zero_mul]
      rcases mul_eq_zero.mp he with h | h
      · rw [← sub_eq_zero.mp h]
        ring
      · have h₁ := slope_identity zero_lt_one f hs hu
        rw [Real.rpow_one, Real.rpow_one] at h₁
        rw [← sub_eq_zero.mp h, h₁]
        ring
    · rename_i he
      rw [mul_div_cancel₀ _ he]

/-- Mixed residual for the two powers z^a and z^b. -/
def powerKernel (a b : ℝ) (h : ℝ → ℝ) (boundary : ℝ → ℝ → ℝ → ℝ) (z s u : ℝ) :=
  if (s-z)*(u-z) = 0 then boundary z s u
  else z ^ b * (h z - (h s + interpolationSlope (a-b) h s u * (z ^ (a-b) - s ^ (a-b)))) /
    ((s-z)*(u-z))

def powerData {a b : ℝ} (hab : 0 < a-b) (h : ℝ → ℝ) (boundary : ℝ → ℝ → ℝ → ℝ) :
    MixedData a b h (powerKernel a b h boundary) where
  hi := interpolationSlope (a-b) h
  lo := fun s u => h s - interpolationSlope (a-b) h s u * s ^ (a-b)
  residual := by
    intro s u z hs hu hz
    have ha : z ^ a = z ^ (a-b) * z ^ b := by
      rw [← Real.rpow_add hz, sub_add_cancel]
    rw [ha]
    unfold powerKernel
    split
    · rename_i he
      rw [he, zero_mul]
      rcases mul_eq_zero.mp he with h₀ | h₀
      · rw [← sub_eq_zero.mp h₀]
        ring
      · rw [← sub_eq_zero.mp h₀]
        linear_combination -(u ^ b) * slope_identity hab h hs hu
    · rename_i he
      rw [mul_div_cancel₀ _ he]
      ring


def diagonalBoundary (μ : Measure HalfLine) (d e z s u : ℝ) :=
  ∫ t : HalfLine, StieltjesKernel.weight d z e t / ((s + (t : ℝ)) * (u + (t : ℝ))) ∂μ

def mixedBoundary (μ : Measure HalfLine) (d z s u : ℝ) :=
  ∫ t : HalfLine, ∫ v : HalfLine, density d z t v /
    ((s + (t : ℝ)) * (u + (v : ℝ))) ∂μ ∂μ

/-- Analytic inputs for the explicit scalar kernels. The first two are
negative second divided differences, the third is the mixed residual. -/
def InterpolationInputs (μ : Measure HalfLine) (r : ℝ) :=
  KernelToCost.Hypotheses μ (r-1)
    (affineKernel (outerPower (profile r) (1-r/2)) (diagonalBoundary μ (r-1) (1-(r-1))))
    (affineKernel (profile r) (diagonalBoundary μ (r-1) (1+(r-1))))
    (powerKernel (r/2) (1-r/2) (profile r) (mixedBoundary μ (r-1)))

/-- The scalar inputs here involve the integral identities and changes of
variables, with no additional interpolation or kernel positivity premise. -/
theorem jointConvexity_of_interpolation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) {p : ℝ} (hp : 0 < p) {μ : Measure HalfLine} [SFinite μ]
    (H : InterpolationInputs μ p⁻¹)
    (hd : ∀ x ∈ pdPairs ι, ∀ y ∈ pdPairs ι,
      DifferentiableOn ℝ (chord (pairPhi p s) x y) (Set.Ioo 0 1))
    (hdd : ∀ x ∈ pdPairs ι, ∀ y ∈ pdPairs ι, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ d : CompressionPoint p⁻¹ ι ι (ι ⊕ ι),
        HasDerivAt (deriv (chord (pairPhi p s) x y)) (p * d.raw) t) :
    JointConvexity p s := by
  unfold InterpolationInputs at H
  have he : 0 < p⁻¹/2 - (1 - p⁻¹/2) := by linarith only [H.pos]
  exact jointConvexity_of_stieltjes s hp H (affineData _ _) (affineData _ _)
    (powerData he _ _) hd hdd

/-- Differentiation along positive definite chords and the spectral
second derivative formula, including the two variational tangent lines. -/
structure SpectralInputs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (s : ι → ℝ) : Prop where
  differentiable : ∀ x ∈ pdPairs ι, ∀ y ∈ pdPairs ι,
    DifferentiableOn ℝ (chord (pairPhi p s) x y) (Set.Ioo 0 1)
  second : ∀ x ∈ pdPairs ι, ∀ y ∈ pdPairs ι, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    ∃ d : CompressionPoint p⁻¹ ι ι (ι ⊕ ι),
      HasDerivAt (deriv (chord (pairPhi p s) x y)) (p * d.raw) t

theorem jointConvexity_of_inputs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} {s : ι → ℝ} {μ : Measure HalfLine} [SFinite μ] (hp : 0 < p)
    (H : InterpolationInputs μ p⁻¹) (D : SpectralInputs p s) : JointConvexity p s :=
  jointConvexity_of_interpolation s hp H D.differentiable D.second

end Renyi.TwoCompressions

