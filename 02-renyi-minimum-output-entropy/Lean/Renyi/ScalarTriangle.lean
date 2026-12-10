import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Monotonicity of the Schatten norm of a real nonnegative scalar triangle,
viewed as a complex matrix.  The argument also works for positive exponents
below one, for which the spectral expression is a quasi-norm. -/

namespace Renyi.ScalarTriangle
open scoped ComplexOrder BigOperators Matrix
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def triangle (x y z : ℝ) : Mat := !![(x : ℂ), 0; (y : ℂ), (z : ℂ)]

noncomputable def gramSpec (T : Mat) : Fin 2 → ℝ :=
  (Matrix.posSemidef_conjTranspose_mul_self T).isHermitian.eigenvalues

/-- Schatten expression via the eigenvalues of the positive Gram matrix. -/
noncomputable def schatten (q : ℝ) (T : Mat) : ℝ :=
  (∑ i, (gramSpec T i) ^ (q/2)) ^ (1/q)

private noncomputable def top (T : Mat) : ℝ := max (gramSpec T 0) (gramSpec T 1)
private noncomputable def bot (T : Mat) : ℝ := min (gramSpec T 0) (gramSpec T 1)

private theorem bot_nonneg (T : Mat) : 0 ≤ bot T :=
  le_min ((Matrix.posSemidef_conjTranspose_mul_self T).eigenvalues_nonneg 0)
         ((Matrix.posSemidef_conjTranspose_mul_self T).eigenvalues_nonneg 1)

private theorem bot_le_top (T : Mat) : bot T ≤ top T :=
  (min_le_left _ _).trans (le_max_left _ _)

private theorem pair_spec (T : Mat) :
    (top T = gramSpec T 0 ∧ bot T = gramSpec T 1) ∨
    (top T = gramSpec T 1 ∧ bot T = gramSpec T 0) := by
  rcases le_total (gramSpec T 1) (gramSpec T 0) with h | h <;> simp [h, top, bot]

private theorem invariants (x y z : ℝ) :
    let T := triangle x y z
    top T + bot T = x^2+y^2+z^2 ∧ top T * bot T = x^2*z^2 := by
  let T := triangle x y z
  change top T + bot T = _ ∧ top T * bot T = _
  have ht := (Matrix.posSemidef_conjTranspose_mul_self T).isHermitian.trace_eq_sum_eigenvalues
  have hd := (Matrix.posSemidef_conjTranspose_mul_self T).isHermitian.det_eq_prod_eigenvalues
  change (Tᴴ * T).trace = ∑ i, (gramSpec T i : ℂ) at ht
  change (Tᴴ * T).det = ∏ i, (gramSpec T i : ℂ) at hd
  have htr : (Tᴴ * T).trace = ((x^2+y^2+z^2 : ℝ) : ℂ) := by
    simp [T, triangle, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, pow_two]
  have hdet : (Tᴴ * T).det = ((x^2*z^2 : ℝ) : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose]
    simp [T, triangle, Matrix.det_fin_two_of, pow_two]
    ring
  rw [htr, Fin.sum_univ_two] at ht
  rw [hdet, Fin.prod_univ_two] at hd
  have hsum : gramSpec T 0 + gramSpec T 1 = x^2+y^2+z^2 := by
    simpa only [Complex.add_re, Complex.ofReal_re] using congrArg Complex.re ht.symm
  have hprod : gramSpec T 0 * gramSpec T 1 = x^2*z^2 := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using congrArg Complex.re hd.symm
  rcases pair_spec T with h | h <;> rw [h.1, h.2] <;>
    exact ⟨by linarith, by nlinarith⟩

private theorem characteristic (x y z t : ℝ) :
    let T := triangle x y z
    (t-top T)*(t-bot T) = (t-x^2)*(t-z^2) - y^2*t := by
  obtain ⟨hs, hd⟩ := invariants x y z
  dsimp only
  nlinarith only [congrArg (fun u : ℝ => t * u) hs, hd]

private theorem diagonal_le_top (x y z : ℝ) :
    x^2 ≤ top (triangle x y z) ∧ z^2 ≤ top (triangle x y z) := by
  let T := triangle x y z
  have help (t : ℝ) (h : (t-top T)*(t-bot T) ≤ 0) : t ≤ top T := by
    by_contra! hn
    exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hn) (sub_pos.mpr ((bot_le_top T).trans_lt hn)))
  constructor
  · apply help
    rw [characteristic]
    nlinarith [mul_nonneg (sq_nonneg y) (sq_nonneg x)]
  · apply help
    rw [characteristic]
    nlinarith [mul_nonneg (sq_nonneg y) (sq_nonneg z)]

private theorem top_mono {x y z X Y Z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hx' : x ≤ X) (hy' : y ≤ Y) (hz' : z ≤ Z) :
    top (triangle x y z) ≤ top (triangle X Y Z) := by
  let T := triangle x y z
  let U := triangle X Y Z
  change top T ≤ top U
  have diag := diagonal_le_top X Y Z
  have hx2 : x^2 ≤ X^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ X+x by linarith)]
  have hy2 : y^2 ≤ Y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy') (show 0 ≤ Y+y by linarith)]
  have hz2 : z^2 ≤ Z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ Z+z by linarith)]
  by_contra! hn
  have hX : X^2 ≤ top T := le_of_lt (diag.1.trans_lt hn)
  have hZ : Z^2 ≤ top T := le_of_lt (diag.2.trans_lt hn)
  have hab := mul_le_mul (sub_le_sub_left hx2 (top T)) (sub_le_sub_left hz2 (top T))
    (sub_nonneg.mpr hZ) (sub_nonneg.mpr (hx2.trans hX))
  have hmid := mul_le_mul_of_nonneg_right hy2 ((bot_nonneg T).trans (bot_le_top T))
  have hp := mul_pos (sub_pos.mpr hn) (sub_pos.mpr ((bot_le_top U).trans_lt hn))
  have h0 := characteristic x y z (top T)
  have h1 := characteristic X Y Z (top T)
  change (top T-top T)*(top T-bot T) = _ at h0
  change (top T-top U)*(top T-bot U) = _ at h1
  linarith [show (top T-top T)*(top T-bot T) = 0 by ring]

private theorem powered_sum_mono {a b c d p : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hba : b ≤ a) (hac : a ≤ c) (hab : a*b ≤ c*d) (hp : 0 < p) :
    a^p+b^p ≤ c^p+d^p := by
  have ha := hb.trans hba
  have hc := ha.trans hac
  have h₁ := Real.rpow_le_rpow ha hac hp.le
  have h₂ := Real.rpow_le_rpow hb (hba.trans hac) hp.le
  have h₃ := Real.rpow_le_rpow (mul_nonneg ha hb) hab hp.le
  rw [Real.mul_rpow ha hb, Real.mul_rpow hc hd] at h₃
  rcases lt_or_eq_of_le hc with h | h
  · have hpos := Real.rpow_pos_of_pos h p
    by_contra! hn
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),
      mul_neg_of_pos_of_neg hpos (sub_neg.mpr hn), h₃]
  · have hA : a = 0 := le_antisymm (hac.trans h.ge) ha
    have hB : b = 0 := le_antisymm (hba.trans hA.le) hb
    simp [hA, hB, ← h, Real.zero_rpow hp.ne', Real.rpow_nonneg hd p]

private theorem schatten_top_bot (q : ℝ) (T : Mat) :
    schatten q T = ((top T)^(q/2) + (bot T)^(q/2))^(1/q) := by
  simp only [schatten, Fin.sum_univ_two]
  rcases pair_spec T with h | h
  · rw [h.1, h.2]
  · rw [h.1, h.2, add_comm]

/-- Lemma 2.2. Every scalar coordinate can be increased independently. -/
theorem schatten_triangle_mono {q x y z X Y Z : ℝ} (hq : 0 < q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hx' : x ≤ X) (hy' : y ≤ Y) (hz' : z ≤ Z) :
    schatten q (triangle x y z) ≤ schatten q (triangle X Y Z) := by
  let T := triangle x y z
  let U := triangle X Y Z
  rw [schatten_top_bot, schatten_top_bot]
  apply Real.rpow_le_rpow
  · exact add_nonneg (Real.rpow_nonneg ((bot_nonneg T).trans (bot_le_top T)) _)
      (Real.rpow_nonneg (bot_nonneg T) _)
  · apply powered_sum_mono (bot_nonneg T) (bot_nonneg U) (bot_le_top T)
      (top_mono hx hy hz hx' hy' hz') _ (by linarith : 0 < q/2)
    rw [(invariants x y z).2, (invariants X Y Z).2]
    exact mul_le_mul (by nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ X+x by linarith)])
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ Z+z by linarith)])
      (sq_nonneg z) (sq_nonneg X)
  · positivity

/-- The largest singular value, i.e. the operator-norm endpoint. -/
noncomputable def largestSingular (T : Mat) : ℝ :=
  Real.sqrt (max (gramSpec T 0) (gramSpec T 1))

theorem largestSingular_triangle_mono {x y z X Y Z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hx' : x ≤ X) (hy' : y ≤ Y) (hz' : z ≤ Z) :
    largestSingular (triangle x y z) ≤ largestSingular (triangle X Y Z) :=
  Real.sqrt_le_sqrt (top_mono hx hy hz hx' hy' hz')

/-- The scalar trace norm in the order-one compression endpoint. -/
theorem schatten_one_triangle {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    schatten 1 (triangle x y z) = Real.sqrt ((x+z)^2+y^2) := by
  let T := triangle x y z
  rw [schatten_top_bot]
  simp only [div_one, Real.rpow_one, ← Real.sqrt_eq_rpow]
  change Real.sqrt (top T) + Real.sqrt (bot T) = _
  have hb := bot_nonneg T
  have ha := hb.trans (bot_le_top T)
  have hm : Real.sqrt (top T) * Real.sqrt (bot T) = x*z := by
    rw [← Real.sqrt_mul ha, (invariants x y z).2]
    rw [show x^2*z^2 = (x*z)^2 by ring, Real.sqrt_sq (mul_nonneg hx hz)]
  have hs := (invariants x y z).1
  have h₁ := Real.sq_sqrt ha
  have h₂ := Real.sq_sqrt hb
  have h₃ := Real.sq_sqrt (show 0 ≤ (x+z)^2+y^2 by positivity)
  have hn₁ := Real.sqrt_nonneg (top T)
  have hn₂ := Real.sqrt_nonneg (bot T)
  have hn₃ := Real.sqrt_nonneg ((x+z)^2+y^2)
  apply (sq_eq_sq₀ (add_nonneg hn₁ hn₂) hn₃).mp
  nlinarith only [hm, hs, h₁, h₂, h₃]

end Renyi.ScalarTriangle
