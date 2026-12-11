import Renyi.SpectrumQuartic
import Renyi.QubitBenchmark
import Renyi.ClassicalInput
import Renyi.FromCompression
import Renyi.HalfAdditivity

/-! A spectral obstruction on an actual output of two uses of a qubit channel.
Take a one-copy output optimal at one half and two. A tensor-square output
with determinant at most the product benchmark cannot improve on it at any
intermediate order. -/
noncomputable section
namespace Renyi.TensorSquareSpectrum
open RenyiChannels Renyi.HalfOrder RenyiBounds
open scoped BigOperators

private theorem maximum_two (C : Channel Qubit Qubit) :
    maxMoment 2 (C.tensor C) = maxMoment 2 C * maxMoment 2 C := by
  have h := (tensor_additive_iff_maxOutputNorm_multiplicative (by norm_num : (1:ℝ)<2) C C).mp
    (FromCompression.qubit_two_strongly_additive C C)
  unfold maxOutputNorm at h
  have hc := (maxMoment_pos (by norm_num : (1:ℝ)<2) C).le
  rw [← Real.mul_rpow hc hc] at h
  exact (Real.rpow_left_inj (maxMoment_pos (by norm_num : (1:ℝ)<2) _).le (mul_nonneg hc hc)
    (by norm_num : (2:ℝ)⁻¹ ≠ 0)).mp h

/-- One determinant comparison suffices for the actual joint output once the
one-copy benchmark realizes the endpoint optima. -/
theorem output_bound {p : ℝ} (hp : 1/2<p) (hp' : p<1) (C : Channel Qubit Qubit)
    (w : SpectralState Qubit)
    (hhalf : minMoment (1/2) C = moment (1/2) w.w)
    (htwo : maxMoment 2 C = moment 2 w.w)
    (ρ σ : SpectralState (Qubit.prod Qubit)) (hout : (C.tensor C).apply ρ.matrix = σ.matrix)
    (hdet : ∏ i, σ.w i ≤ ∏ i,(w.tensor w).w i) :
    moment p w.w * moment p w.w ≤ moment p σ.w := by
  have prod (r : ℝ) : moment r (w.tensor w).w = moment r w.w * moment r w.w :=
    moment_prod r w.nonneg w.nonneg
  have half := ClassicalInput.moment_ge_min (by norm_num : (1:ℝ)/2<1) (C.tensor C) ρ σ hout
  rw [(tensor_additive_iff_moment_multiplicative (by norm_num : (1:ℝ)/2<1) C C).mp
    (HalfAdditivity.qubit_half_strongly_additive C C),hhalf,← prod] at half
  have two : moment 2 σ.w ≤ maxMoment 2 (C.tensor C) :=
    le_csSup (PureOutput.bounded_moments _ (by norm_num : (1:ℝ)<2)) ⟨ρ,σ,hout,rfl⟩
  rw [maximum_two,htwo,← prod] at two
  have pur : (∑ i, (σ.w i)^2) ≤ ∑ i, ((w.tensor w).w i)^2 := by
    simpa only [moment,Real.rpow_two] using two
  have rt : (∑ i,Real.sqrt ((w.tensor w).w i)) ≤ ∑ i,Real.sqrt (σ.w i) := by
    simpa only [moment,Real.sqrt_eq_rpow] using half
  rw [← prod]
  exact SpectrumQuartic.two_qubit hp hp' σ.w (w.tensor w).w σ.nonneg (w.tensor w).nonneg
    σ.total (w.tensor w).total pur hdet rt

/-- It suffices to compare determinants for pure inputs to the tensor square.
Mixed inputs follow by concavity, with the same one-copy benchmark. -/
theorem tensor_square_of_determinants {p : ℝ} (hp : 1/2<p) (hp' : p<1)
    (C : Channel Qubit Qubit) (v w : SpectralState Qubit) (hw : C.apply v.matrix = w.matrix)
    (hhalf : minMoment (1/2) C = moment (1/2) w.w) (htwo : maxMoment 2 C = moment 2 w.w)
    (det : ∀ (ρ σ : SpectralState (Qubit.prod Qubit)), ρ.IsPure → (C.tensor C).apply ρ.matrix = σ.matrix →
      ∏ i, σ.w i ≤ ∏ i,(w.tensor w).w i) :
    minEntropy p (C.tensor C) = 2 * minEntropy p C := by
  rw [two_mul]
  apply (tensor_additive_iff_moment_multiplicative hp' C C).mpr
  apply le_antisymm (GeneralInput.minMoment_tensor_le_product hp' C C)
  apply le_csInf (ClassicalInput.moments_nonempty p _)
  rintro s ⟨ρ,σ,h,rfl⟩
  have hc := ClassicalInput.moment_ge_min hp' C v w hw
  have hm : 0 ≤ minMoment p C := zero_le_one.trans (minMoment_ge_one hp' _)
  refine (mul_le_mul hc hc hm (hm.trans hc)).trans ?_
  apply moment_lower_of_pure (by linarith : 0 ≤ p) hp'.le (C.tensor C) _ ρ σ h
  intro u e hu he
  exact output_bound hp hp' C w hhalf htwo u e he (det u e hu he)
/-- Every qubit channel has an actual one-copy benchmark such that any joint
output with no larger determinant obeys the desired lower moment bound,
simultaneously throughout the intermediate interval. -/
theorem exists_benchmark (C : Channel Qubit Qubit) :
    ∃ (v w : SpectralState Qubit), C.apply v.matrix = w.matrix ∧
      ∀ (p : ℝ), 1/2<p → p<1 → ∀ (ρ σ : SpectralState (Qubit.prod Qubit)),
        (C.tensor C).apply ρ.matrix = σ.matrix →
        (∏ i, σ.w i) ≤ ∏ i,(w.tensor w).w i →
        minMoment p C * minMoment p C ≤ moment p σ.w := by
  obtain ⟨v,w,hw,hhalf,htwo⟩ := QubitBenchmark.exists_output C
  refine ⟨v,w,hw,?_⟩
  intro p hp hp' ρ σ he hd
  have h := ClassicalInput.moment_ge_min hp' C v w hw
  have hm := zero_le_one.trans (minMoment_ge_one hp' C)
  exact (mul_le_mul h h hm (hm.trans h)).trans
    (output_bound hp hp' C w hhalf htwo ρ σ he hd)

end Renyi.TensorSquareSpectrum
