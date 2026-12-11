import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The spectral Hessian in triangular norm compression

The first part verifies the divided-difference identities, including coincident
eigenvalues. The second part proves the finite complex dual estimate and
the deduction of convexity from spectral Hessian data along affine lines.
The hypotheses of that criterion record the analytical inputs still needed
to apply it to a Schatten trace.
-/

noncomputable section

namespace Renyi.TriangularHessian

/-- Divided difference of the positive real power, with the derivative on the diagonal. -/
def powerSlope (r x y : ℝ) : ℝ :=
  if x = y then r * x ^ (r - 1) else (x ^ r - y ^ r) / (x - y)

/-- The divided difference of the gradient, in the spectral variables
of the p-th power of the Gram matrix, where p = 1/r. -/
def gradSlope (r x y : ℝ) : ℝ :=
  if x = y then (1 / r - 1) * x ^ (1 - r) / x ^ r
  else (x ^ (1 - r) - y ^ (1 - r)) / (x ^ r - y ^ r)

theorem powerSlope_symm (r x y : ℝ) : powerSlope r x y = powerSlope r y x := by
  by_cases h : x = y
  · rw [h]
  simp only [powerSlope, h, Ne.symm h, ↓reduceIte]
  rw [← neg_div_neg_eq]
  simp only [neg_sub]

theorem gradSlope_symm (r x y : ℝ) : gradSlope r x y = gradSlope r y x := by
  by_cases h : x = y
  · rw [h]
  simp only [gradSlope, h, Ne.symm h, ↓reduceIte]
  rw [← neg_div_neg_eq]
  simp only [neg_sub]

theorem powerSlope_pos {r x y : ℝ} (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    0 < powerSlope r x y := by
  unfold powerSlope
  rcases lt_trichotomy x y with h | h | h
  · simp only [h.ne, ↓reduceIte]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.rpow_lt_rpow hx.le h hr)) (sub_neg.mpr h)
  · simp only [h, ↓reduceIte]
    exact mul_pos hr (Real.rpow_pos_of_pos hy _)
  · simp only [h.ne', ↓reduceIte]
    exact div_pos (sub_pos.mpr (Real.rpow_lt_rpow hy.le h hr)) (sub_pos.mpr h)

private theorem rpow_cancel {x : ℝ} (hx : 0 < x) (r : ℝ) :
    x ^ r * x ^ (1 - r) = x := by
  rw [← Real.rpow_add hx, show r + (1 - r) = 1 by ring, Real.rpow_one]

theorem gradSlope_identity {r x y : ℝ} (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    y ^ r * gradSlope r x y + x ^ (1 - r) = 1 / powerSlope r x y := by
  have X := Real.rpow_pos_of_pos hx r
  by_cases h : x = y
  · subst y
    have hi : x ^ (1 - r) = (x ^ (r - 1))⁻¹ := by
      rw [← Real.rpow_neg hx.le, neg_sub]
    simp only [powerSlope, gradSlope, ↓reduceIte, hi]
    have Y := Real.rpow_pos_of_pos hx (r - 1)
    field_simp
    ring
  have hxy : x ^ r ≠ y ^ r := by
    rcases lt_or_gt_of_ne h with h | h
    · exact (Real.rpow_lt_rpow hx.le h hr).ne
    · exact (Real.rpow_lt_rpow hy.le h hr).ne'
  simp only [gradSlope, powerSlope, h, ↓reduceIte, one_div, inv_div]
  have hne := sub_ne_zero.mpr hxy
  field_simp
  linear_combination rpow_cancel hx r - rpow_cancel hy r

/-- The pure Hessian coefficient. -/
theorem diagonal_coefficient {r x y : ℝ} (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    (x*y) ^ r * gradSlope r x y = x ^ r / powerSlope r x y - x := by
  rw [Real.mul_rpow hx.le hy.le]
  linear_combination (x ^ r) * gradSlope_identity hr hx hy - rpow_cancel hx r

/-- The factor appearing twice in the mixed Hessian. -/
theorem cross_coefficient {r x y : ℝ} (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    (x*y) ^ (r/2) * ((x ^ r + y ^ r)/2) * gradSlope r x y =
    (x*y) ^ (r/2) / powerSlope r x y -
      (x ^ (1-r/2) * y ^ (r/2) + x ^ (r/2) * y ^ (1-r/2))/2 := by
  have H := gradSlope_identity hr hy hx
  rw [gradSlope_symm r y x, powerSlope_symm r y x] at H
  have mul (t : ℝ) (ht : 0 < t) : t ^ (1-r/2) = t ^ (r/2) * t ^ (1-r) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [Real.mul_rpow hx.le hy.le, mul x hx, mul y hy]
  linear_combination
    (x ^ (r/2) * y ^ (r/2) / 2) * H +
    (x ^ (r/2) * y ^ (r/2) / 2) * gradSlope_identity hr hx hy


/-- Symmetric coefficient for the tangent functional of the paper. -/
def tangentCoeff (r x y : ℝ) := x - x ^ r / powerSlope r x y

theorem tangentCoeff_symm {r x y : ℝ} (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    tangentCoeff r x y = tangentCoeff r y x := by
  have h := diagonal_coefficient hr hy hx
  rw [gradSlope_symm r y x, mul_comm y x] at h
  unfold tangentCoeff
  linear_combination diagonal_coefficient hr hx hy - h

/-- Cancellation in the tangent gradient for two distinct outer nodes.
The middle node may agree with either of them. -/
theorem tangent_difference {r x y z : ℝ} (hr : 0 < r)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (tangentCoeff r x y - tangentCoeff r z y)/(x-z) =
      y ^ r * ((powerSlope r x y - powerSlope r z y)/(x-z)) /
        (powerSlope r x y * powerSlope r z y) := by
  rw [tangentCoeff_symm hr hx hy, tangentCoeff_symm hr hz hy]
  unfold tangentCoeff
  rw [powerSlope_symm r y x, powerSlope_symm r y z]
  have d₁ := powerSlope_pos hr hx hy
  have d₂ := powerSlope_pos hr hz hy
  by_cases h : x = z
  · simp [h]
  have hne := sub_ne_zero.mpr h
  field_simp
  ring

/-- Normalization by the inverse square roots of the two outer powers.
Here dd is the second divided difference, also permitted at repeated nodes. -/
theorem gradient_cancellation {r x y z : ℝ} (hr : 0 < r)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (dd : ℝ) (a b : ℂ) :
    ((y ^ r * dd / (powerSlope r x y * powerSlope r z y) : ℝ) : ℂ) *
      ((powerSlope r x y : ℂ) * a / (((x*y) ^ (r/2) : ℝ) : ℂ)) *
      ((powerSlope r y z : ℂ) * b / (((y*z) ^ (r/2) : ℝ) : ℂ)) =
    (dd : ℂ) * a * b / (((x*z) ^ (r/2) : ℝ) : ℂ) := by
  have h : y ^ r = y ^ (r/2) * y ^ (r/2) := by
    rw [← Real.rpow_add hy, add_halves]
  rw [powerSlope_symm r y z, Real.mul_rpow hx.le hy.le, Real.mul_rpow hy.le hz.le,
    Real.mul_rpow hx.le hz.le, h]
  have d₁ := Complex.ofReal_ne_zero.mpr (powerSlope_pos hr hx hy).ne'
  have d₃ := Complex.ofReal_ne_zero.mpr (powerSlope_pos hr hz hy).ne'
  have h₁ := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx (r/2)).ne'
  have h₂ := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hy (r/2)).ne'
  have h₃ := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hz (r/2)).ne'
  simp only [Complex.ofReal_div, Complex.ofReal_mul]
  field_simp

section Weighted
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-- Weighted squared Hilbert--Schmidt norm in spectral coordinates. -/
def energy (d : ι → ℝ) (c : ι → ℂ) : ℝ := ∑ i, d i * Complex.normSq (c i)

/-- Squared dual norm of the data in spectral coordinates. -/
def dualEnergy (d : ι → ℝ) (h : ι → ℂ) : ℝ := ∑ i, Complex.normSq (h i) / d i

def pair (c h : ι → ℂ) : ℝ := ∑ i, ((starRingEnd ℂ) (c i) * h i).re

def optimizer (d : ι → ℝ) (h : ι → ℂ) : ι → ℂ := fun i => h i / d i

theorem complete_square (d : ι → ℝ) (hd : ∀ i, 0 < d i) (c h : ι → ℂ) :
    2 * pair c h - energy d c ≤ dualEnergy d h := by
  unfold pair energy dualEnergy
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hi := hd i
  apply (le_div_iff₀ hi).mpr
  have hn := Complex.normSq_nonneg (h i - (d i : ℂ) * c i)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] at hn ⊢
  linear_combination hn

theorem attain (d : ι → ℝ) (hd : ∀ i, 0 < d i) (h : ι → ℂ) :
    2 * pair (optimizer d h) h - energy d (optimizer d h) = dualEnergy d h := by
  unfold pair energy dualEnergy optimizer
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := hd i
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp
  ring

/-- Sharp dual estimate for two independent test matrices. The cost and
pairing hypotheses are precisely the two estimates used to test a
spectral Hessian in the proof of joint convexity. -/
theorem dual_two_cost (d : ι → ℝ) (e : κ → ℝ) (w : τ → ℝ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) (hw : ∀ i, 0 < w i)
    (l : ι → ℂ) (r : κ → ℂ) (h : τ → ℂ)
    (test : (ι → ℂ) → (κ → ℂ) → (τ → ℂ))
    (hcost : ∀ c k, energy w (test c k) ≤ energy d c + energy e k)
    (hpair : ∀ c k, pair (test c k) h = pair c l + pair k r) :
    dualEnergy d l + dualEnergy e r ≤ dualEnergy w h := by
  let c := optimizer d l
  let k := optimizer e r
  have hbound := complete_square w hw (test c k) h
  rw [hpair] at hbound
  have hl : 2 * pair c l - energy d c = dualEnergy d l := attain d hd l
  have hr : 2 * pair k r - energy e k = dualEnergy e r := attain e he r
  linarith only [hbound, hl, hr, hcost c k]

/-- Second derivatives from the Gram matrix before completing the square.
The order of arguments is the left and right eigenvalues x,y followed by
the two entries of the lifted Hermitian directions. -/
def gramTerm (r x y : ℝ) (a b : ℂ) : ℝ :=
  (x*y)^r * gradSlope r x y * (Complex.normSq a + Complex.normSq b) +
    2 * ((x*y)^(r/2) * ((x^r+y^r)/2) * gradSlope r x y) * ((starRingEnd ℂ) a * b).re

private theorem square_expand {r x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b : ℂ) :
    Complex.normSq (((x^(r/2) : ℝ) : ℂ)*a + ((y^(r/2) : ℝ) : ℂ)*b) =
    x^r * Complex.normSq a + y^r * Complex.normSq b +
      2 * (x*y)^(r/2) * ((starRingEnd ℂ) a * b).re := by
  have h (t : ℝ) (ht : 0 < t) : t^r = t^(r/2) * t^(r/2) := by
    rw [← Real.rpow_add ht, add_halves]
  rw [h x hx, h y hy, Real.mul_rpow hx.le hy.le]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Exact scalar form of the completed square, before summing the two
zero-corner terms. The coincident-eigenvalue case needs no limiting argument. -/
theorem gramTerm_eq {r x y : ℝ} (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) (a b : ℂ) :
    gramTerm r x y a b =
      Complex.normSq (((x^(r/2) : ℝ) : ℂ)*a + ((y^(r/2) : ℝ) : ℂ)*b) / powerSlope r x y -
      x * Complex.normSq a - y * Complex.normSq b -
      (x^(1-r/2) * y^(r/2) + x^(r/2) * y^(1-r/2)) * ((starRingEnd ℂ) a * b).re := by
  have h := diagonal_coefficient hr hy hx
  rw [gradSlope_symm r y x, mul_comm y x, powerSlope_symm r y x] at h
  rw [gramTerm, square_expand hx hy, cross_coefficient hr hx hy]
  linear_combination
    Complex.normSq a * diagonal_coefficient hr hx hy + Complex.normSq b * h

/-- Sum the raw second derivative, cancelling the mixed terms with left
and right powers a,b = r/2,1-r/2. The indices can be pairs of eigenvectors. -/
theorem gram_sum {r : ℝ} (hr : 0 < r) (x y : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (a b : ι → ℂ)
    (h₁ : ∑ i, (x i)^(1-r/2) * (y i)^(r/2) * ((starRingEnd ℂ) (a i) * b i).re = 0)
    (h₂ : ∑ i, (x i)^(r/2) * (y i)^(1-r/2) * ((starRingEnd ℂ) (a i) * b i).re = 0) :
    ∑ i, gramTerm r (x i) (y i) (a i) (b i) =
      dualEnergy (fun i => powerSlope r (x i) (y i))
        (fun i => (((x i)^(r/2) : ℝ) : ℂ) * a i + (((y i)^(r/2) : ℝ) : ℂ) * b i)
        - energy x a - energy y b := by
  rw [Finset.sum_congr rfl (fun i _ => gramTerm_eq hr (hx i) (hy i) (a i) (b i))]
  simp only [add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁, h₂,
    add_zero, sub_zero, dualEnergy, energy]


/-- Coordinates of the tangent functional along the segment from R to U.
The basis of eigenvectors may change with t. Only the fixed test matrix
is constant in the variational argument. -/
structure TangentLine (I : Type*) where
  tr : ℝ → ℝ
  weights : ℝ → I → ℝ
  input : ℝ → I → ℂ
  basis : ℝ → (I → ℂ) → (I → ℂ)
  positive : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < weights t i
  onto : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Surjective (basis t)

def TangentLine.value (L : TangentLine ι) (t : ℝ) : ℝ :=
  L.tr t - dualEnergy (L.weights t) (L.input t)

def TangentLine.trial (L : TangentLine ι) (c : ι → ℂ) (t : ℝ) : ℝ :=
  L.tr t - 2 * pair (L.basis t c) (L.input t) + energy (L.weights t) (L.basis t c)

theorem TangentLine.lower (L : TangentLine ι) (c : ι → ℂ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : L.value t ≤ L.trial c t := by
  unfold value trial
  linarith only [complete_square (L.weights t) (L.positive t ht) (L.basis t c) (L.input t)]

theorem TangentLine.attained (L : TangentLine ι)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃ c, L.value t = L.trial c t := by
  obtain ⟨c, hc⟩ := L.onto t ht (optimizer (L.weights t) (L.input t))
  refine ⟨c, ?_⟩
  unfold value trial
  rw [hc]
  linarith only [attain (L.weights t) (L.positive t ht) (L.input t)]

/-- Concavity survives the optimization over all fixed complex tests. -/
theorem TangentLine.concave (L : TangentLine ι)
    (hc : ∀ c, ConcaveOn ℝ (Set.Icc 0 1) (L.trial c)) :
    ConcaveOn ℝ (Set.Icc 0 1) L.value := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc _ _) hx hy ha hb hab
  obtain ⟨c, he⟩ := L.attained hz
  rw [he]
  refine le_trans ?_ ((hc c).2 hx hy ha hb hab)
  exact add_le_add (mul_le_mul_of_nonneg_left (L.lower c hx) ha)
    (mul_le_mul_of_nonneg_left (L.lower c hy) hb)

/-- The derivative at the initial point of the chord is tr(UJ) - G(R).
This lemma uses it to estimate G(U) without differentiating the optimizers. -/
theorem TangentLine.support (L : TangentLine ι) {j : ℝ}
    (hc : ∀ c, ConcaveOn ℝ (Set.Icc 0 1) (L.trial c))
    (hd : HasDerivAt L.value (j - L.value 0) 0) :
    L.value 1 ≤ j := by
  have h := (L.concave hc).slope_le_of_hasDerivAt
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one hd
  rw [slope_def_field, sub_zero, div_one] at h
  exact (sub_le_sub_iff_right _).mp h

/-- The data for the normalized Hessian at one point. The two lines are
the separate tangent comparisons. The common weights and test map
describe the joint Gram matrix. -/
structure SpectralData (I J K : Type*) [Fintype I] [Fintype J] [Fintype K] where
  left : TangentLine I
  right : TangentLine J
  jL : ℝ
  jR : ℝ
  h : K → ℂ
  w : K → ℝ
  test : (I → ℂ) → (J → ℂ) → (K → ℂ)
  positive : ∀ i, 0 < w i
  cost : ∀ c k, energy w (test c k) ≤
    energy (left.weights 1) c + energy (right.weights 1) k
  pairing : ∀ c k, pair (test c k) h = pair c (left.input 1) + pair k (right.input 1)
  concaveLeft : ∀ c, ConcaveOn ℝ (Set.Icc 0 1) (left.trial c)
  concaveRight : ∀ c, ConcaveOn ℝ (Set.Icc 0 1) (right.trial c)
  derivativeLeft : HasDerivAt left.value (jL - left.value 0) 0
  derivativeRight : HasDerivAt right.value (jR - right.value 0) 0

def SpectralData.hessian (D : SpectralData ι κ τ) : ℝ :=
  (D.jL - D.left.tr 1) + (D.jR - D.right.tr 1) + dualEnergy D.w D.h

theorem SpectralData.hessian_nonneg (D : SpectralData ι κ τ) : 0 ≤ D.hessian := by
  have left := D.left.support D.concaveLeft D.derivativeLeft
  have right := D.right.support D.concaveRight D.derivativeRight
  have h₁ : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
  have bound := dual_two_cost _ _ _ (D.left.positive 1 h₁) (D.right.positive 1 h₁)
    D.positive _ _ _ _ D.cost D.pairing
  unfold TangentLine.value at left right
  unfold hessian
  linarith only [left, right, bound]

end Weighted


section Parallel

open MeasureTheory

variable {I : Type*} [Fintype I]

/-- The spectral multiplier of the parallel sum of Y and X/t. -/
def parallel (x y : I → ℝ) (t : ℝ) (i : I) :=
  x i * y i / (x i + t*y i)

private theorem split_identity {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) (z u : ℂ) :
    y * Complex.normSq u + t⁻¹ * (x * Complex.normSq (z-u)) =
      x*y / (x+t*y) * Complex.normSq z +
      (x+t*y)/t * Complex.normSq (u - ((x/(x+t*y) : ℝ) : ℂ) * z) := by
  have hxy : 0 < x+t*y := by positivity
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    sub_zero]
  field_simp
  ring

theorem parallel_lower {x y : I → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    {t : ℝ} (ht : 0 < t) (z u : I → ℂ) :
    energy (parallel x y t) z ≤ energy y u + t⁻¹ * energy x (z-u) := by
  unfold energy parallel
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply, split_identity (hx i) (hy i) ht]
  exact le_add_of_nonneg_right (mul_nonneg
    (div_pos (add_pos (hx i) (mul_pos ht (hy i))) ht).le (Complex.normSq_nonneg _))

theorem parallel_attained {x y : I → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    {t : ℝ} (ht : 0 < t) (z : I → ℂ) :
    ∃ u, energy (parallel x y t) z = energy y u + t⁻¹ * energy x (z-u) := by
  refine ⟨fun i => ((x i / (x i + t*y i) : ℝ) : ℂ) * z i, ?_⟩
  unfold energy parallel
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.sub_apply, split_identity (hx i) (hy i) ht]
  simp

/-- When the two original quadratic forms are concave for each fixed test,
their parallel sum remains concave, even in a moving spectral basis. -/
theorem parallel_concave (L : TangentLine I) (x y : ℝ → I → ℝ)
    (hx : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < x u i)
    (hy : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < y u i)
    (sub : ∀ u c k, L.basis u (c-k) = L.basis u c - L.basis u k)
    (cx : ∀ c, ConcaveOn ℝ (Set.Icc 0 1) fun u => energy (x u) (L.basis u c))
    (cy : ∀ c, ConcaveOn ℝ (Set.Icc 0 1) fun u => energy (y u) (L.basis u c))
    {t : ℝ} (ht : 0 < t) (c : I → ℂ) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun u => energy (parallel (x u) (y u) t) (L.basis u c)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro u hu v hv a b ha hb hab
  let w := a • u + b • v
  have hw : w ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc _ _) hu hv ha hb hab
  obtain ⟨k', hk'⟩ := parallel_attained (hx w hw) (hy w hw) ht (L.basis w c)
  obtain ⟨k, rfl⟩ := L.onto w hw k'
  have aux (j : ℝ) (hj : j ∈ Set.Icc (0 : ℝ) 1) :=
    parallel_lower (hx j hj) (hy j hj) ht (L.basis j c) (L.basis j k)
  have xx := (cx (c-k)).2 hu hv ha hb hab
  have yy := (cy k).2 hu hv ha hb hab
  simp only [sub, smul_eq_mul] at xx yy
  simp only [smul_eq_mul, w] at hk' ⊢
  linear_combination a * aux u hu + b * aux v hv + t⁻¹ * xx + yy - hk'

private theorem integral_concave {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → Ω → ℝ}
    (hi : ∀ u ∈ Set.Icc (0 : ℝ) 1, Integrable (f u) μ)
    (hc : ∀ j, ConcaveOn ℝ (Set.Icc 0 1) (fun u => f u j)) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun u => ∫ j, f u j ∂μ) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro u hu v hv a b ha hb hab
  have hw := (convex_Icc (0 : ℝ) 1) hu hv ha hb hab
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi u hu).const_mul a) ((hi v hv).const_mul b)]
  apply integral_mono (((hi u hu).const_mul a).add ((hi v hv).const_mul b)) (hi _ hw)
  intro j
  exact (hc j).2 hu hv ha hb hab

/-- Fixed-test concavity for a positive Stieltjes integral of parallel sums.
Here x and y are eigenvalues of the left and right multiplication maps.
The integral may use any positive measure on positive parameters. -/
theorem TangentLine.trial_concave_of_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (L : TangentLine I) (x y : ℝ → I → ℝ) (t : Ω → ℝ)
    (hx : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < x u i)
    (hy : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < y u i)
    (ht : ∀ j, 0 < t j)
    (sub : ∀ u c k, L.basis u (c-k) = L.basis u c - L.basis u k)
    (cx : ∀ c, ConcaveOn ℝ (Set.Icc 0 1) fun u => energy (x u) (L.basis u c))
    (cy : ∀ c, ConcaveOn ℝ (Set.Icc 0 1) fun u => energy (y u) (L.basis u c))
    (cbase : ∀ c, ConcaveOn ℝ (Set.Icc 0 1) fun u =>
      L.tr u - 2 * pair (L.basis u c) (L.input u))
    (hi : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      Integrable (fun j => parallel (x u) (y u) (t j) i) μ)
    (rep : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, L.weights u i =
      x u i + ∫ j, parallel (x u) (y u) (t j) i ∂μ)
    (c : I → ℂ) : ConcaveOn ℝ (Set.Icc 0 1) (L.trial c) := by
  let q : ℝ → Ω → ℝ := fun u j => energy (parallel (x u) (y u) (t j)) (L.basis u c)
  have hint : ∀ u ∈ Set.Icc (0 : ℝ) 1, Integrable (q u) μ := by
    intro u hu
    exact integrable_finsetSum _ fun i _ => (hi u hu i).mul_const _
  have hq := integral_concave hint (fun j => parallel_concave L x y hx hy sub cx cy (ht j) c)
  refine ((cbase c).add ((cx c).add hq)).congr ?_
  intro u hu
  simp only [Pi.add_apply, q, energy, trial]
  rw [integral_finsetSum _ (fun i _ => (hi u hu i).mul_const _), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rep u hu i, add_mul, integral_mul_const]

end Parallel

section Convexity
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A restriction to a chord. For joint convexity E is a product space. -/
def chord (Φ : E → ℝ) (x y : E) (t : ℝ) := Φ ((1 - t) • x + t • y)

/-- Sufficient differential criterion for joint convexity on a convex
domain. The affine-line spectral derivative formula is explicit among the
hypotheses, together with continuity and differentiability. -/
theorem convexOn_of_spectral_data {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    {p : ℝ} (hp : 0 < p) {S : Set E} (hS : Convex ℝ S) (Φ : E → ℝ)
    (data : E → E → ℝ → SpectralData ι κ τ)
    (hc : ∀ x ∈ S, ∀ y ∈ S, ContinuousOn (chord Φ x y) (Set.Icc 0 1))
    (hd : ∀ x ∈ S, ∀ y ∈ S, DifferentiableOn ℝ (chord Φ x y) (Set.Ioo 0 1))
    (hdd : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (deriv (chord Φ x y)) (p * (data x y t).hessian) t) :
    ConvexOn ℝ S Φ := by
  refine ⟨hS, ?_⟩
  intro x hx y hy a b ha hb hab
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (chord Φ x y) := by
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _) (hc x hx y hy) ?_ ?_ ?_
    · rw [interior_Icc]
      exact hd x hx y hy
    · rw [interior_Icc]
      exact fun t ht => (hdd x hx y hy t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      change 0 ≤ deriv (deriv (chord Φ x y)) t
      rw [(hdd x hx y hy t ht).deriv]
      exact mul_nonneg hp.le (data x y t).hessian_nonneg
  have h := hconv.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    ha hb hab
  have hsub : 1 - b = a := by linarith
  simpa only [chord, smul_zero, smul_eq_mul, mul_zero, mul_one, zero_add, hsub, sub_zero,
    one_smul, zero_smul, add_zero, sub_self] using h

end Convexity
end Renyi.TriangularHessian
