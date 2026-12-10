import Renyi.HermitianKlein
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith

/-! Directional derivatives of the trace of a convex function of a Hermitian matrix. -/

namespace Renyi.HermitianTrace

open Matrix Filter Set
open scoped Matrix MatrixOrder Norms.L2Operator Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem deriv_of_two_supports {F G : ℝ → ℝ}
    (hG : ContinuousAt G 0)
    (hlo : ∀ t, t * G 0 ≤ F t - F 0) (hhi : ∀ t, F t - F 0 ≤ t * G t) :
    HasDerivAt F (G 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_left_right, slope_fun_def_field]
  simp only [sub_zero]
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hG.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      exact (le_div_iff_of_neg ht).2 (by simpa only [mul_comm] using hhi t)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      exact (div_le_iff_of_neg ht).2 (by simpa only [mul_comm] using hlo t)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (hG.tendsto.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (le_div_iff₀ ht).2 (by simpa only [mul_comm] using hlo t)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (div_le_iff₀ ht).2 (by simpa only [mul_comm] using hhi t)

private theorem trace_deriv_of_matrix_support {h g : ℝ → ℝ} (hg : Continuous g)
    (hs : ∀ (U V : Matrix n n ℂ), U.IsHermitian → V.IsHermitian →
      (cfc h U).trace.re + ((cfc g U)*(V-U)).trace.re ≤ (cfc h V).trace.re)
    (A E : Matrix n n ℂ) (hA : A.IsHermitian) (hE : E.IsHermitian) :
    HasDerivAt (fun t : ℝ => (cfc h (A+t • E)).trace.re)
      (((cfc g A)*E).trace.re) 0 := by
  let B := fun t : ℝ => A + t • E
  let F := fun t : ℝ => (cfc h (B t)).trace.re
  let G := fun t : ℝ => ((cfc g (B t))*E).trace.re
  have hB (t : ℝ) : (B t).IsHermitian := hA.add (hE.smul (IsSelfAdjoint.all t))
  have hB₀ : B 0 = A := by simp [B]
  have hBc : Continuous B := continuous_const.add (continuous_id.smul continuous_const)
  have hC : Continuous (fun t : ℝ => cfc g (B t)) :=
    hBc.cfc_of_mem_nhdsSet (s := Set.univ) g (by simp) hB hg.continuousOn
  have hGc : Continuous G :=
    Complex.continuous_re.comp ((hC.mul continuous_const).matrix_trace)
  have hlow (t : ℝ) : t*G 0 ≤ F t - F 0 := by
    have h₁ := hs (B 0) (B t) (hB 0) (hB t)
    have ht : B t - B 0 = t • E := by simp [B]
    rw [ht, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul] at h₁
    simpa [F,G] using (le_sub_iff_add_le'.mpr h₁)
  have hhigh (t : ℝ) : F t - F 0 ≤ t*G t := by
    have h₁ := hs (B t) (B 0) (hB t) (hB 0)
    have ht : B 0 - B t = -(t • E) := by simp [B]
    rw [ht, Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul,
      Complex.real_smul] at h₁
    change (cfc h (B t)).trace.re - (cfc h (B 0)).trace.re ≤ t*((cfc g (B t))*E).trace.re
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at h₁
    linarith
  simpa only [F,G,hB₀] using deriv_of_two_supports hGc.continuousAt hlow hhigh

/-- A continuous scalar supporting slope gives a directional derivative through
Hermitian matrices. Repeated eigenvalues and zero eigenvalues are allowed. -/
theorem hasDerivAt_trace_of_support {h g : ℝ → ℝ} (hg : Continuous g)
    (hs : ∀ a b, h a + g a*(b-a) ≤ h b)
    (A E : Matrix n n ℂ) (hA : A.IsHermitian) (hE : E.IsHermitian) :
    HasDerivAt (fun t : ℝ => (cfc h (A+t • E)).trace.re)
      (((cfc g A)*E).trace.re) 0 :=
  trace_deriv_of_matrix_support hg (Renyi.HermitianKlein.support_le hs) A E hA hE

/-- Trace derivative for any continuously differentiable convex real function. -/
theorem hasDerivAt_trace_of_convex {h g : ℝ → ℝ} (hc : ConvexOn ℝ univ h)
    (hd : ∀ t, HasDerivAt h (g t) t) (hg : Continuous g)
    (A E : Matrix n n ℂ) (hA : A.IsHermitian) (hE : E.IsHermitian) :
    HasDerivAt (fun t : ℝ => (cfc h (A+t • E)).trace.re)
      (((cfc g A)*E).trace.re) 0 :=
  trace_deriv_of_matrix_support hg (Renyi.HermitianKlein.support_le_of_convex hc hd) A E hA hE

private theorem abs_pow_convex {q : ℝ} (hq : 1 < q) :
    ConvexOn ℝ univ (fun u : ℝ => |u|^q) := by
  constructor
  · exact convex_univ
  · intro a _ b _ s t hs ht hsum
    have h := (convexOn_rpow hq.le).2 (abs_nonneg a) (abs_nonneg b) hs ht hsum
    apply le_trans _ h
    apply Real.rpow_le_rpow (abs_nonneg _) _ (zero_le_one.trans hq.le)
    simpa only [Real.norm_eq_abs] using
      (convexOn_univ_norm (E := ℝ)).2 (mem_univ a) (mem_univ b) hs ht hsum

private theorem continuous_abs_pow_slope {q : ℝ} (hq : 1 < q) :
    Continuous (fun x : ℝ => q * |x|^(q-2) * x) := by
  have h : Continuous (deriv (fun x : ℝ => |x|^q)) := by
    simpa only [Real.norm_eq_abs] using
      (contDiff_norm_rpow (E := ℝ) hq).continuous_deriv_one
  have e : deriv (fun x : ℝ => |x|^q) = fun x : ℝ => q * |x|^(q-2) * x :=
    funext (fun x => (hasDerivAt_abs_rpow x hq).deriv)
  rwa [e] at h

/-- Directional derivative of the trace of the absolute q-th power for every q>1. -/
theorem hasDerivAt_trace_abs_rpow {q : ℝ} (hq : 1 < q)
    (A E : Matrix n n ℂ) (hA : A.IsHermitian) (hE : E.IsHermitian) :
    HasDerivAt (fun t : ℝ => (cfc (fun u : ℝ => |u|^q) (A+t • E)).trace.re)
      (((cfc (fun u : ℝ => q * |u|^(q-2) * u) A)*E).trace.re) 0 :=
  hasDerivAt_trace_of_convex (abs_pow_convex hq) (fun x => hasDerivAt_abs_rpow x hq)
    (continuous_abs_pow_slope hq) A E hA hE

end Renyi.HermitianTrace
