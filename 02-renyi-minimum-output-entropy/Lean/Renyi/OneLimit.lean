import Renyi.EntropyBounds
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Continuity at order one for a fixed finite spectrum -/

namespace Renyi.OneLimit

open Filter
open scoped Topology

/-- At order one the logarithmic moment has derivative equal to the negative
Shannon entropy in nats. A zero weight vanishes identically near one. -/
theorem log_moment_deriv_one {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    HasDerivAt (fun p => Real.log (RenyiBounds.moment p w)) (∑ i, w i * Real.log (w i)) 1 := by
  have each (i : ι) : HasDerivAt (fun p : ℝ => (w i)^p) (w i * Real.log (w i)) 1 := by
    rcases (hw i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
      apply (hasDerivAt_const (1:ℝ) (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with p hp
      exact Real.zero_rpow hp.ne'
    · simpa only [Real.rpow_one] using (Real.hasStrictDerivAt_const_rpow hi 1).hasDerivAt
  have hM : HasDerivAt (fun p => RenyiBounds.moment p w) (∑ i, w i * Real.log (w i)) 1 :=
    HasDerivAt.fun_sum fun i _ => each i
  have hone : RenyiBounds.moment 1 w = 1 := by simpa [RenyiBounds.moment] using hs
  simpa only [hone, div_one] using hM.log (by rw [hone]; norm_num)

/-- The fixed-spectrum Rényi entropy converges to base-two von Neumann
entropy along orders on either side of one. -/
theorem entropy_tendsto_one_punctured {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    Tendsto (fun p => RenyiBounds.entropy p w) (𝓝[≠] (1:ℝ))
      (𝓝 ((∑ i, Real.negMulLog (w i))/Real.log 2)) := by
  have hd := (log_moment_deriv_one w hw hs).tendsto_slope.neg.div_const (Real.log 2)
  have hone : RenyiBounds.moment 1 w = 1 := by simpa [RenyiBounds.moment] using hs
  have he (p : ℝ) : RenyiBounds.entropy p w =
      (-slope (fun x => Real.log (RenyiBounds.moment x w)) 1 p) / Real.log 2 := by
    rw [slope_def_field, hone, Real.log_one, sub_zero, RenyiBounds.entropy, RenyiBounds.fromMoment]
    rw [← neg_sub p 1, div_neg]
  simpa only [he, Real.negMulLog_eq_neg, Finset.sum_neg_distrib] using hd

/-- One-sided form for comparison arguments known only below order one. -/
theorem entropy_tendsto_one {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    Tendsto (fun p => RenyiBounds.entropy p w) (𝓝[<] (1:ℝ))
      (𝓝 ((∑ i, Real.negMulLog (w i))/Real.log 2)) :=
  (entropy_tendsto_one_punctured w hw hs).mono_left (nhdsLT_le_nhdsNE _)

end Renyi.OneLimit
