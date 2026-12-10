import Renyi.GeneralInput
import Renyi.InfinityEndpoint

/-! A factor independent of the Rényi order in the maximal joint output
moment gives exact additivity of minimum output min-entropy. -/
namespace Renyi.InfinityDefect
open RenyiChannels Renyi.GeneralInput Renyi.InfinityEndpoint Filter
open scoped Topology

/-- The finite-order loss, in bits, is at most log₂(d)/(p−1). -/
theorem finite_entropy_gap_of_moment_factor {I O J B : Basis} {p d : ℝ}
    (C : Channel I O) (D : Channel J B) (hp : 1 < p) (hd : 1 ≤ d)
    (h : maxMoment p (C.tensor D) ≤ d * maxMoment p C * maxMoment p D) :
    0 ≤ minEntropy p C + minEntropy p D - minEntropy p (C.tensor D) ∧
    minEntropy p C + minEntropy p D - minEntropy p (C.tensor D) ≤
      Real.log d / ((p-1) * Real.log 2) := by
  have hC := maxMoment_pos hp C
  have hD := maxMoment_pos hp D
  have hT := maxMoment_pos hp (C.tensor D)
  have hprod := Real.log_le_log (mul_pos hC hD) (maxMoment_tensor_ge_product hp C D)
  rw [Real.log_mul hC.ne' hD.ne'] at hprod
  have hbound := Real.log_le_log hT h
  have hd' : 0 < d := zero_lt_one.trans_le hd
  rw [Real.log_mul (mul_pos hd' hC).ne' hD.ne', Real.log_mul hd'.ne' hC.ne'] at hbound
  have hK : (1-p)*Real.log 2 < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hp) (Real.log_pos (by norm_num))
  rw [minEntropy_eq_log_maxMoment hp C, minEntropy_eq_log_maxMoment hp D,
    minEntropy_eq_log_maxMoment hp (C.tensor D), ← add_div, ← sub_div]
  constructor
  · exact div_nonneg_of_nonpos (by linarith only [hprod]) hK.le
  · rw [show (p-1)*Real.log 2 = -((1-p)*Real.log 2) by ring, div_neg, ← neg_div]
    exact div_le_div_of_nonpos_of_le hK.le (by linarith only [hbound])

/-- It suffices to control moment multiplicativity by the same finite
factor at the integer orders 2,3,4,... . -/
theorem additive_at_infinity_of_moment_factor {I O J B : Basis}
    (C : Channel I O) (D : Channel J B) (d : ℝ) (hd : 1 ≤ d)
    (h : ∀ n : ℕ, maxMoment ((n : ℝ)+2) (C.tensor D) ≤
      d * maxMoment ((n : ℝ)+2) C * maxMoment ((n : ℝ)+2) D) :
    minimum (C.tensor D) = minimum C + minimum D := by
  have hsmall : Tendsto (fun n : ℕ => Real.log d / ((((n : ℝ)+2)-1) * Real.log 2))
      atTop (𝓝 0) := by
    have t := (tendsto_const_div_atTop_nhds_zero_nat (Real.log d)).comp (tendsto_add_atTop_nat 1)
    have t' := t.div_const (Real.log 2)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, zero_div, div_div,
      show ∀ n : ℕ, (n : ℝ)+2-1 = (n : ℝ)+1 by intro n; ring] using t'
  have g (n : ℕ) := finite_entropy_gap_of_moment_factor C D
    (p := (n : ℝ)+2) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hd (h n)
  have hz := squeeze_zero (fun n : ℕ => (g n).1) (fun n : ℕ => (g n).2) hsmall
  have hl := ((tendsto_minEntropy C).add (tendsto_minEntropy D)).sub (tendsto_minEntropy (C.tensor D))
  have he := tendsto_nhds_unique hl hz
  linarith

end Renyi.InfinityDefect
