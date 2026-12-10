import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Positive logarithmic integral for fractional powers between zero and one. -/
noncomputable section
namespace Renyi.SubunitIntegral
open Real Set MeasureTheory Filter
open scoped Topology

def kernel (p x t : ℝ) : ℝ := t^(p-1) * Real.log (1+x/t)

private theorem kernel_nonneg {p x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) : 0 ≤ kernel p x t :=
  mul_nonneg (Real.rpow_nonneg ht.le _) (Real.log_nonneg (by linarith [div_nonneg hx ht.le]))

private theorem kernel_pos {p x t : ℝ} (hx : 0 < x) (ht : 0 < t) : 0 < kernel p x t :=
  mul_pos (Real.rpow_pos_of_pos ht _) (Real.log_pos (by linarith [div_pos hx ht]))

theorem integrable_kernel {p x : ℝ} (hp : 0 < p) (hp' : p < 1) (hx : 0 ≤ x) :
    IntegrableOn (kernel p x) (Ioi 0) := by
  have hmeas : Measurable (kernel p x) := by unfold kernel; fun_prop
  have he : 0 < p/2 := by linarith
  have lo : IntegrableOn (kernel p x) (Ioo 0 1) := by
    refine ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.mono' (g := fun t : ℝ => t^(p/2-1)*((1+x)^(p/2)/(p/2))) ?_ ?_⟩
    · exact (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith : -1 < p/2-1)).mul_const _).hasFiniteIntegral
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
      rw [Real.norm_of_nonneg (kernel_nonneg hx ht.1)]
      have ht' : 0 < t := ht.1
      have hpos : 0 ≤ 1+x/t := by positivity
      have hb : 1+x/t ≤ (1+x)/t := by
        calc
          1+x/t = (t+x)/t := by rw [add_div,div_self ht'.ne']
          _ ≤ (1+x)/t := div_le_div_of_nonneg_right (by linarith [ht.2]) ht'.le
      have hl := (Real.log_le_rpow_div hpos he).trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow hpos hb he.le) he.le)
      calc
        _ ≤ t^(p-1)*(((1+x)/t)^(p/2)/(p/2)) := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg ht.1.le _)
        _ = _ := by
          rw [Real.div_rpow (by positivity) ht.1.le,show p-1 = (p/2-1)+p/2 by ring,Real.rpow_add ht.1]
          field_simp [ne_of_gt (Real.rpow_pos_of_pos ht.1 (p/2))]
  have hi : IntegrableOn (kernel p x) (Ioi 1) := by
    refine ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.mono' (g := fun t : ℝ => t^(p-2)*x) ?_ ?_⟩
    · exact ((integrableOn_Ioi_rpow_of_lt (by linarith : p-2 < -1) zero_lt_one).mul_const x).hasFiniteIntegral
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) => ?_
      have ht' : 0 < t := by linarith
      rw [Real.norm_of_nonneg (kernel_nonneg hx ht')]
      have hl := Real.log_le_sub_one_of_pos (show 0 < 1+x/t by positivity)
      calc
        _ ≤ t^(p-1)*(x/t) := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg ht'.le _)
        _ = _ := by
          have hpow : t^(p-2) = t^(p-1)/t := by rw [show p-2=p-1-1 by ring, Real.rpow_sub_one ht'.ne']
          rw [hpow]
          ring
  have lo' : IntegrableOn (kernel p x) (Ioc 0 1) := IntegrableOn.congr_set_ae lo Ioo_ae_eq_Ioc.symm
  simpa using lo'.union hi

def normalization (p : ℝ) := ∫ t in Ioi 0, kernel p 1 t

theorem normalization_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) : 0 < normalization p := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (kernel_pos zero_lt_one ht).le)
    (integrable_kernel hp hp' zero_le_one)).mpr
  have he : Function.support (kernel p 1) ∩ Ioi 0 = Ioi 0 := by
    ext t
    exact ⟨fun h => h.2, fun h => ⟨(kernel_pos zero_lt_one h).ne',h⟩⟩
  rw [he, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem integral_kernel {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    ∫ t in Ioi 0, kernel p x t = x^p * normalization p := by
  rcases hx.eq_or_lt with he | h
  · subst x; simp [kernel,Real.zero_rpow (by linarith : p ≠ 0)]
  · have eq (t : ℝ) (ht : t ∈ Ioi 0) : kernel p x (x*t) = x^(p-1) * kernel p 1 t := by
      unfold kernel
      rw [Real.mul_rpow h.le ht.le]
      have hc : x/(x*t) = 1/t := by field_simp
      rw [hc]
      ring
    have changeVar := integral_comp_mul_left_Ioi' (kernel p x) 0 h
    simp only [mul_zero, smul_eq_mul] at changeVar
    rw [← changeVar, setIntegral_congr_fun measurableSet_Ioi eq, integral_const_mul]
    unfold normalization
    rw [← mul_assoc, mul_comm x (x^(p-1)), ← Real.rpow_add_one h.ne', sub_add_cancel]

/-- A signed logarithmic comparison controls the signed difference of the corresponding fractional moments. -/
theorem moment_nonneg_of_log_nonneg {ι : Type*} [Fintype ι] {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) (c x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hlog : ∀ t : ℝ, 0 < t → 0 ≤ ∑ i, c i * Real.log (1+x i/t)) :
    0 ≤ ∑ i, c i * (x i)^p := by
  have hi : 0 ≤ ∫ t in Ioi 0, ∑ i, c i * kernel p (x i) t := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    convert mul_nonneg (Real.rpow_nonneg ht.le (p-1)) (hlog t ht) using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold kernel
    ring
  rw [integral_finsetSum _ (fun i _ => (integrable_kernel hp hp' (hx i)).const_mul _)] at hi
  simp only [integral_const_mul,integral_kernel hp (hx _),←mul_assoc,←Finset.sum_mul] at hi
  exact nonneg_of_mul_nonneg_left hi (normalization_pos hp hp')

end Renyi.SubunitIntegral
