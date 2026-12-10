import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! A positive normalized log-determinant kernel for fractional powers
between one and two. A change of variables suffices, without evaluating the
normalization in terms of Euler's beta function. -/

noncomputable section
namespace Renyi.FangIntegral
open Real Set MeasureTheory Filter
open scoped Topology

def kernel (p x t : ℝ) : ℝ :=
  t^(p-1) * (x/t - Real.log (1+x/t))

private theorem kernel_nonneg {p x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) : 0 ≤ kernel p x t := by
  have hxt : 0 ≤ x/t := div_nonneg hx ht.le
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+x/t by positivity)
  exact mul_nonneg (Real.rpow_nonneg ht.le _) (by linarith)

private theorem kernel_pos {p x t : ℝ} (hx : 0 < x) (ht : 0 < t) : 0 < kernel p x t := by
  have hxt : 0 < x/t := div_pos hx ht
  have h := Real.log_lt_sub_one_of_pos (show 0 < 1+x/t by positivity) (by linarith : 1+x/t ≠ 1)
  exact mul_pos (Real.rpow_pos_of_pos ht _) (by linarith)

private theorem kernel_bounds {p x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    kernel p x t ≤ t^(p-2)*x ∧ kernel p x t ≤ t^(p-3)*x^2 := by
  have hxt : 0 ≤ x/t := div_nonneg hx ht.le
  have hl := Real.log_nonneg (show 1 ≤ 1+x/t by linarith)
  have hl' := Real.le_log_one_add_of_nonneg hxt
  have hdiv : x/t - Real.log (1+x/t) ≤ (x/t)^2 := by
    let a := x/t
    change 0 ≤ a at hxt
    change 2*a/(a+2) ≤ log (1+a) at hl'
    change a-log (1+a) ≤ a^2
    have cmp : a - a^2 ≤ 2*a/(a+2) := by
      apply (le_div_iff₀ (by linarith : 0 < a+2)).mpr
      nlinarith [mul_nonneg (sq_nonneg a) hxt]
    linarith
  have hpow : t^(p-2) = t^(p-1)/t := by
    rw [show p-2=p-1-1 by ring, Real.rpow_sub_one ht.ne']
  have hpow' : t^(p-3)=t^(p-2)/t := by
    rw [show p-3=p-2-1 by ring, Real.rpow_sub_one ht.ne']
  constructor
  · calc
      _ ≤ t^(p-1)*(x/t) := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg ht.le _)
      _ = _ := by rw [hpow]; ring
  · calc
      _ ≤ t^(p-1)*(x/t)^2 := mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg ht.le _)
      _ = _ := by rw [hpow',hpow]; ring

theorem integrable_kernel {p x : ℝ} (hp : 1 < p) (hp' : p < 2) (hx : 0 ≤ x) :
    IntegrableOn (kernel p x) (Ioi 0) := by
  have hmeas : Measurable (kernel p x) := by unfold kernel; fun_prop
  have lo : IntegrableOn (kernel p x) (Ioo 0 1) := by
    refine ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.mono' (g := fun t : ℝ => t^(p-2)*x) ?_ ?_⟩
    · apply Integrable.hasFiniteIntegral
      exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith : -1 < p-2)).mul_const x
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
      rw [Real.norm_of_nonneg (kernel_nonneg hx ht.1)]
      exact (kernel_bounds hx ht.1).1
  have hi : IntegrableOn (kernel p x) (Ioi 1) := by
    refine ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.mono' (g := fun t : ℝ => t^(p-3)*x^2) ?_ ?_⟩
    · exact ((integrableOn_Ioi_rpow_of_lt (by linarith : p-3 < -1) zero_lt_one).mul_const (x^2)).hasFiniteIntegral
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) => ?_
      rw [Real.norm_of_nonneg (kernel_nonneg hx (by linarith : 0 < t))]
      exact (kernel_bounds hx (by linarith : 0 < t)).2
  have lo' : IntegrableOn (kernel p x) (Ioc 0 1) := IntegrableOn.congr_set_ae lo Ioo_ae_eq_Ioc.symm
  simpa using lo'.union hi

def normalization (p : ℝ) := ∫ t in Ioi 0, kernel p 1 t

theorem normalization_pos {p : ℝ} (hp : 1 < p) (hp' : p < 2) : 0 < normalization p := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (kernel_pos zero_lt_one ht).le)
    (integrable_kernel hp hp' zero_le_one)).mpr
  have he : Function.support (kernel p 1) ∩ Ioi 0 = Ioi 0 := by
    ext t
    exact ⟨fun h => h.2, fun h => ⟨(kernel_pos zero_lt_one h).ne',h⟩⟩
  rw [he, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem integral_kernel {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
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

/-- A signed linear combination of log determinants with vanishing trace term
controls the opposite signed combination of fractional powers. -/
theorem moment_nonneg_of_log_nonpos {ι : Type*} [Fintype ι] {p : ℝ}
    (hp : 1 < p) (hp' : p < 2) (c x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (htrace : ∑ i, c i * x i = 0)
    (hlog : ∀ t : ℝ, 0 < t → ∑ i, c i * Real.log (1+x i/t) ≤ 0) :
    0 ≤ ∑ i, c i * (x i)^p := by
  have hi : 0 ≤ ∫ t in Ioi 0, ∑ i, c i * kernel p (x i) t := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    calc
      _ = t^(p-1) * ((∑ i, c i*x i)/t - ∑ i, c i * Real.log (1+x i/t)) := by
        simp only [kernel,Finset.sum_div, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
        rw [← Finset.sum_sub_distrib]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≥ 0 := by rw [htrace,zero_div,zero_sub]; exact mul_nonneg (Real.rpow_nonneg ht.le _) (neg_nonneg.mpr (hlog t ht))
  rw [integral_finsetSum _ (fun i _ => (integrable_kernel hp hp' (hx i)).const_mul _)] at hi
  simp only [integral_const_mul,integral_kernel hp (hx _),←mul_assoc,←Finset.sum_mul] at hi
  exact nonneg_of_mul_nonneg_left hi (normalization_pos hp hp')

end Renyi.FangIntegral
