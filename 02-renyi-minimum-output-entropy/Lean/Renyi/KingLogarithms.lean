import Renyi.HermitianKlein
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace Renyi.KingLogarithms
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-- Diagonal correlation estimate gives the desired scalar determinant quotient. -/
theorem log_diagonal_bound {f r a c b : ℝ} (hf : 0<f) (ha : 0<a) (hc : 0<c)
    (hfr : f=1-r) (hcor : b^2 ≤ r*a*c) :
    Real.log f ≤ Real.log (a*c-b^2) - Real.log a - Real.log c := by
  have hac : 0<a*c := mul_pos ha hc
  have e : f ≤ (a*c-b^2)/(a*c) := (le_div_iff₀ hac).mpr (by rw [hfr]; linarith only [hcor])
  have hpos := hf.trans_le e
  have hz : 0<a*c-b^2 := (div_pos_iff_of_pos_right hac).mp hpos
  have h := Real.log_le_log hf e
  rw [Real.log_div hz.ne' hac.ne',Real.log_mul ha.ne' hc.ne'] at h
  linarith

/-- A definite determinant is real; splitting the determinant factorization
gives an identity of real logarithms. -/
theorem log_ratio {x a c f : ℂ} (ha : 0<a) (hc : 0<c) (hf : 0<f)
    (h : x=a*c*f) : Real.log x.re-Real.log a.re-Real.log c.re=Real.log f.re := by
  obtain ⟨ha,ha'⟩ := Complex.pos_iff.mp ha
  obtain ⟨hc,hc'⟩ := Complex.pos_iff.mp hc
  obtain ⟨hf,hf'⟩ := Complex.pos_iff.mp hf
  subst x
  simp only [Complex.mul_re,Complex.mul_im,← ha',← hc',← hf',zero_mul,mul_zero,add_zero,sub_zero]
  rw [Real.log_mul (mul_pos ha hc).ne' hf.ne',Real.log_mul ha.ne' hc.ne']
  ring

end Renyi.KingLogarithms
